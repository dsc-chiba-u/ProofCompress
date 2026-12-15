"""LLM access with budget accounting and a response cache that allows API-free replay.

Providers (LLMConfig.provider):
  openrouter  any OpenAI-compatible API; key from the variable named by api_key_env
  bedrock     Amazon Bedrock Converse API through boto3; boto3 reads the bearer token
              from AWS_BEARER_TOKEN_BEDROCK (or uses the normal AWS credential chain)

Credentials are read from the environment at call time and are never written to the
cache, logs or exceptions. Every response is written to the cache as soon as it arrives,
so an interrupted run (expired key, exhausted credits) resumes from the cache when it is
started again: only the calls that were never answered are sent.
"""
from __future__ import annotations

import hashlib
import json
import os
import threading
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path


@dataclass
class LLMConfig:
    model: str                            # bedrock: model ID or inference profile ID
    provider: str = "openrouter"          # openrouter | bedrock
    base_url: str = "https://openrouter.ai/api/v1"
    api_key_env: str = "OPENROUTER_API_KEY"
    region: str = ""                      # bedrock only
    temperature: float | None = 0.2       # None: not sent (some models reject the parameter)
    max_output_tokens: int = 8000
    max_attempts: int = 4                 # generate/repair rounds per generalization task
    token_budget: int = 400_000           # total prompt+completion tokens for a run
    cost_limit_usd: float = 1.0           # hard stop for a run
    # USD per million tokens; used only if the API does not report cost
    price_in_per_m: float = 0.0
    price_out_per_m: float = 0.0
    request_timeout: float = 600
    # openrouter: merged into the request body; bedrock: additionalModelRequestFields
    extra_body: dict = field(default_factory=dict)

    @classmethod
    def from_dict(cls, d: dict) -> "LLMConfig":
        known = {k: v for k, v in d.items() if k in cls.__dataclass_fields__}
        return cls(**known)


class BudgetExceeded(RuntimeError):
    pass


class CacheMiss(RuntimeError):
    pass


class AuthError(RuntimeError):
    """Credentials rejected (expired or invalid key, no access, no credits). Never
    retried: the run stops, and resumes from the response cache once the key is renewed."""


@dataclass
class LLMResponse:
    text: str
    prompt_tokens: int
    completion_tokens: int
    cost_usd: float
    cached: bool
    model: str
    seconds: float = 0.0


@dataclass
class Usage:
    calls: int = 0
    prompt_tokens: int = 0
    completion_tokens: int = 0
    cost_usd: float = 0.0
    seconds: float = 0.0

    @property
    def total_tokens(self) -> int:
        return self.prompt_tokens + self.completion_tokens


class LLMClient:
    """mode: 'live' (call API, write cache), 'replay' (cache only; a miss is an error)."""

    def __init__(self, config: LLMConfig, cache_dir: Path | None = None, mode: str = "live"):
        assert mode in ("live", "replay")
        self.config = config
        self.cache_dir = Path(cache_dir) if cache_dir else None
        self.mode = mode
        self.usage = Usage()
        self._lock = threading.Lock()

    # -- cache -------------------------------------------------------------
    def _key(self, messages: list[dict]) -> str:
        c = self.config
        d = {"model": c.model, "temperature": c.temperature,
             "max_tokens": c.max_output_tokens, "extra": c.extra_body, "messages": messages}
        if c.provider != "openrouter":      # keys of older OpenRouter recordings stay valid
            d["provider"] = c.provider
        blob = json.dumps(d, sort_keys=True, ensure_ascii=False)
        return hashlib.sha256(blob.encode()).hexdigest()[:24]

    def _cache_path(self, key: str) -> Path | None:
        return self.cache_dir / f"{key}.json" if self.cache_dir else None

    # -- budget ------------------------------------------------------------
    def check_budget(self) -> None:
        c, u = self.config, self.usage
        if u.cost_usd >= c.cost_limit_usd:
            raise BudgetExceeded(f"cost limit reached: ${u.cost_usd:.4f} >= ${c.cost_limit_usd}")
        if u.total_tokens >= c.token_budget:
            raise BudgetExceeded(f"token budget reached: {u.total_tokens} >= {c.token_budget}")

    def _account(self, r: LLMResponse) -> None:
        # Replayed responses are accounted at their recorded cost, so that a replay
        # reproduces the same budget behaviour as the live run.
        with self._lock:
            u = self.usage
            u.calls += 1
            u.prompt_tokens += r.prompt_tokens
            u.completion_tokens += r.completion_tokens
            u.cost_usd += r.cost_usd
            u.seconds += r.seconds

    # -- call --------------------------------------------------------------
    def chat(self, messages: list[dict]) -> LLMResponse:
        self.check_budget()
        key = self._key(messages)
        path = self._cache_path(key)
        if path and path.exists():
            rec = json.loads(path.read_text(encoding="utf-8"))
            r = LLMResponse(**{**rec["response"], "cached": True})
            self._account(r)
            return r
        if self.mode == "replay":
            raise CacheMiss(f"no recorded response for request {key}")
        r = self._call_api(messages)
        self._account(r)
        if path:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps({
                "key": key,
                "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                "request": {"model": self.config.model, "provider": self.config.provider,
                            "base_url": self.config.base_url if self.config.provider == "openrouter" else None,
                            "region": self.config.region,
                            "temperature": self.config.temperature,
                            "max_tokens": self.config.max_output_tokens,
                            "extra_body": self.config.extra_body, "messages": messages},
                "response": asdict(r),
            }, ensure_ascii=False, indent=1), encoding="utf-8")
        return r

    def _call_api(self, messages: list[dict]) -> LLMResponse:
        assert self.config.provider in ("openrouter", "bedrock"), self.config.provider
        call = self._bedrock_once if self.config.provider == "bedrock" else self._openai_once
        t0 = time.time()
        for retry in range(8):
            r, err = call(messages)        # AuthError and request errors propagate at once
            if r is not None:
                r.seconds = time.time() - t0
                return r
            if retry < 7:
                import sys
                print(f"[llm] transient error ({err}), retry {retry + 1}", file=sys.stderr, flush=True)
                time.sleep(min(120, 5 * 2 ** retry))
        raise RuntimeError(f"LLM API failed after retries: {err}")

    def _price(self, pt: int, ct: int) -> float:
        c = self.config
        return (pt * c.price_in_per_m + ct * c.price_out_per_m) / 1e6

    # Each *_once returns (response, None) or (None, name of a transient error). Error
    # texts never include request details (headers hold the key).
    def _openai_once(self, messages):
        import openai

        c = self.config
        api_key = os.environ.get(c.api_key_env)
        if not api_key:
            raise AuthError(f"environment variable {c.api_key_env} is not set")
        client = openai.OpenAI(base_url=c.base_url, api_key=api_key, timeout=c.request_timeout)
        kw = {} if c.temperature is None else {"temperature": c.temperature}
        try:
            resp = client.chat.completions.create(
                model=c.model, messages=messages, max_tokens=c.max_output_tokens,
                extra_body={"usage": {"include": True}, **c.extra_body}, **kw)
        except (openai.RateLimitError, openai.APIConnectionError, openai.APITimeoutError,
                openai.InternalServerError) as e:
            return None, type(e).__name__
        except (openai.AuthenticationError, openai.PermissionDeniedError) as e:
            raise AuthError(f"{c.provider}: {type(e).__name__}") from None
        except openai.APIStatusError as e:
            if e.status_code == 402:
                raise AuthError(f"{c.provider}: HTTP 402 (insufficient credits)") from None
            raise RuntimeError(f"LLM API error: HTTP {e.status_code}") from None
        if not resp.choices:               # some upstream errors arrive as an empty 200
            return None, "response without choices"
        u = resp.usage
        pt = getattr(u, "prompt_tokens", 0) or 0
        ct = getattr(u, "completion_tokens", 0) or 0
        cost = getattr(u, "cost", None)
        if cost is None:
            cost = (getattr(u, "model_extra", None) or {}).get("cost")
        if cost is None:
            cost = self._price(pt, ct)
        return LLMResponse(text=resp.choices[0].message.content or "", prompt_tokens=pt,
                           completion_tokens=ct, cost_usd=float(cost), cached=False,
                           model=getattr(resp, "model", c.model)), None

    _BEDROCK_AUTH = {"AccessDeniedException", "ExpiredTokenException",
                     "UnrecognizedClientException", "InvalidSignatureException"}
    _BEDROCK_TRANSIENT = {"ThrottlingException", "ServiceUnavailableException",
                          "InternalServerException", "ModelTimeoutException",
                          "ModelNotReadyException", "ModelErrorException"}

    def _bedrock_client(self):
        with self._lock:
            if getattr(self, "_bedrock", None) is None:
                import boto3
                from botocore.config import Config

                if not self.config.region:
                    raise RuntimeError("bedrock: `region` is not set in the configuration")
                self._bedrock = boto3.client(
                    "bedrock-runtime", region_name=self.config.region,
                    config=Config(retries={"max_attempts": 1}, connect_timeout=30,
                                  read_timeout=self.config.request_timeout))
            return self._bedrock

    def _bedrock_once(self, messages):
        import botocore.exceptions as bx

        c = self.config
        if c.model.startswith("global."):
            raise RuntimeError("bedrock: global.* inference profiles are not allowed here")
        kw = {"modelId": c.model, "inferenceConfig": {"maxTokens": c.max_output_tokens},
              "messages": [{"role": m["role"], "content": [{"text": m["content"] or "(empty)"}]}
                           for m in messages if m["role"] != "system"]}
        system = [{"text": m["content"]} for m in messages if m["role"] == "system"]
        if system:
            kw["system"] = system
        if c.temperature is not None:
            kw["inferenceConfig"]["temperature"] = c.temperature
        if c.extra_body:
            kw["additionalModelRequestFields"] = c.extra_body
        try:
            resp = self._bedrock_client().converse(**kw)
        except bx.NoCredentialsError:
            raise AuthError("bedrock: no credentials (is AWS_BEARER_TOKEN_BEDROCK set?)") from None
        except bx.ClientError as e:
            code = e.response.get("Error", {}).get("Code", "")
            status = e.response.get("ResponseMetadata", {}).get("HTTPStatusCode")
            if code in self._BEDROCK_AUTH or status in (401, 403):
                raise AuthError(f"bedrock: {code} (HTTP {status}); the key may have expired "
                                f"or may belong to another region") from None
            if code in self._BEDROCK_TRANSIENT or (status or 0) >= 500:
                return None, code
            msg = e.response.get("Error", {}).get("Message", "")[:300]
            raise RuntimeError(f"bedrock: {code} (HTTP {status}): {msg}") from None
        except (bx.ConnectionError, bx.HTTPClientError) as e:
            return None, type(e).__name__
        text = "".join(b["text"] for b in resp["output"]["message"]["content"] if "text" in b)
        pt, ct = resp["usage"]["inputTokens"], resp["usage"]["outputTokens"]
        return LLMResponse(text=text, prompt_tokens=pt, completion_tokens=ct,
                           cost_usd=self._price(pt, ct), cached=False, model=c.model), None


class MockLLM:
    """Scripted responses for API-free tests. Same interface as LLMClient."""

    def __init__(self, responses: list[str], config: LLMConfig | None = None):
        self.responses = list(responses)
        self.config = config or LLMConfig(model="mock")
        self.usage = Usage()
        self.requests: list[list[dict]] = []

    def check_budget(self) -> None:
        if self.usage.total_tokens >= self.config.token_budget:
            raise BudgetExceeded("mock token budget reached")

    def chat(self, messages: list[dict]) -> LLMResponse:
        self.check_budget()
        self.requests.append(messages)
        if not self.responses:
            raise CacheMiss("mock LLM ran out of scripted responses")
        text = self.responses.pop(0)
        pt = sum(len(m["content"]) for m in messages) // 4
        r = LLMResponse(text, pt, len(text) // 4, 0.0, True, "mock")
        self.usage.calls += 1
        self.usage.prompt_tokens += r.prompt_tokens
        self.usage.completion_tokens += r.completion_tokens
        return r
