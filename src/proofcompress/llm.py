"""LLM access through an OpenAI-compatible API (OpenRouter), with budget accounting
and a response cache that allows API-free replay.

The API key is read from an environment variable at call time and is never
written to the cache, logs or exceptions.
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
    model: str
    base_url: str = "https://openrouter.ai/api/v1"
    api_key_env: str = "OPENROUTER_API_KEY"
    temperature: float = 0.2
    max_output_tokens: int = 8000
    max_attempts: int = 4                 # generate/repair rounds per generalization task
    token_budget: int = 400_000           # total prompt+completion tokens for a run
    cost_limit_usd: float = 1.0           # hard stop for a run
    # USD per million tokens; used only if the API does not report cost
    price_in_per_m: float = 0.0
    price_out_per_m: float = 0.0
    request_timeout: float = 600
    extra_body: dict = field(default_factory=dict)

    @classmethod
    def from_dict(cls, d: dict) -> "LLMConfig":
        known = {k: v for k, v in d.items() if k in cls.__dataclass_fields__}
        return cls(**known)


class BudgetExceeded(RuntimeError):
    pass


class CacheMiss(RuntimeError):
    pass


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
        blob = json.dumps({"model": c.model, "temperature": c.temperature,
                           "max_tokens": c.max_output_tokens, "extra": c.extra_body,
                           "messages": messages}, sort_keys=True, ensure_ascii=False)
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
                "request": {"model": self.config.model, "base_url": self.config.base_url,
                            "temperature": self.config.temperature,
                            "max_tokens": self.config.max_output_tokens,
                            "extra_body": self.config.extra_body, "messages": messages},
                "response": asdict(r),
            }, ensure_ascii=False, indent=1), encoding="utf-8")
        return r

    def _call_api(self, messages: list[dict]) -> LLMResponse:
        from openai import OpenAI

        c = self.config
        api_key = os.environ.get(c.api_key_env)
        if not api_key:
            raise RuntimeError(f"environment variable {c.api_key_env} is not set")
        client = OpenAI(base_url=c.base_url, api_key=api_key, timeout=c.request_timeout)
        t0 = time.time()
        import openai
        transient = (openai.RateLimitError, openai.APIConnectionError, openai.APITimeoutError,
                     openai.InternalServerError)
        for retry in range(6):
            try:
                resp = client.chat.completions.create(
                    model=c.model, messages=messages, temperature=c.temperature,
                    max_tokens=c.max_output_tokens,
                    extra_body={"usage": {"include": True}, **c.extra_body},
                )
                if resp.choices:           # some upstream errors arrive as an empty 200
                    break
                err = "response without choices"
            except transient as e:
                err = type(e).__name__     # never include request details (headers hold the key)
            if retry == 5:
                raise RuntimeError(f"LLM API failed after retries: {err}")
            time.sleep(min(120, 5 * 2 ** retry))
        dt = time.time() - t0
        u = resp.usage
        pt = getattr(u, "prompt_tokens", 0) or 0
        ct = getattr(u, "completion_tokens", 0) or 0
        cost = getattr(u, "cost", None)
        if cost is None:
            cost = (getattr(u, "model_extra", None) or {}).get("cost")
        if cost is None:
            cost = (pt * c.price_in_per_m + ct * c.price_out_per_m) / 1e6
        return LLMResponse(text=resp.choices[0].message.content or "", prompt_tokens=pt,
                           completion_tokens=ct, cost_usd=float(cost), cached=False,
                           model=getattr(resp, "model", c.model), seconds=dt)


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
