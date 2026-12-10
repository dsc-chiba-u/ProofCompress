"""API-free, Lean-free unit tests."""
import json

import pytest

from proofcompress.generalize import ResponseFormatError, parse_response
from proofcompress.llm import BudgetExceeded, CacheMiss, LLMClient, LLMConfig, MockLLM
from proofcompress.metrics import compression
from proofcompress.verify import syntax_policy_violations

RESP = """<analysis>abstract the base</analysis>
<new_declarations>
theorem G (a : ℕ) : a = a := rfl
</new_declarations>
<proof name="Ns.A">
:= G 1
</proof>
<proof name="B">
```lean
:= by
  exact G 2
```
</proof>"""


def test_parse_response():
    p = parse_response(RESP, ["Ns.A", "Ns.B"])
    assert p.new_declarations == "theorem G (a : ℕ) : a = a := rfl"
    assert p.proofs == {"Ns.A": ":= G 1", "Ns.B": ":= by\n  exact G 2"}
    assert p.analysis == "abstract the base"


@pytest.mark.parametrize("bad", [
    "no tags at all",
    RESP.replace('<proof name="B">', '<proof name="C">'),
    RESP.replace(":= G 1", "G 1"),
    RESP.replace("theorem G (a : ℕ) : a = a := rfl", ""),
])
def test_parse_response_rejects(bad):
    with pytest.raises(ResponseFormatError):
        parse_response(bad, ["Ns.A", "Ns.B"])


def test_compression_accounting():
    c = compression({"tokens": 200, "chars": 10, "nodes": 4, "term_size": 0},
                    {"tokens": 150, "chars": 12, "nodes": 4, "term_size": 0})
    assert c["tokens"] == {"before": 200, "after": 150, "net": 50, "ratio": 0.25}
    assert c["chars"]["net"] == -2 and c["term_size"]["ratio"] == 0.0


def test_replay_and_budget(tmp_path, monkeypatch):
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)
    cfg = LLMConfig(model="some/model", token_budget=25)
    client = LLMClient(cfg, cache_dir=tmp_path, mode="replay")
    msgs = [{"role": "user", "content": "hi"}]
    with pytest.raises(CacheMiss):
        client.chat(msgs)
    rec = {"response": {"text": "pong", "prompt_tokens": 10, "completion_tokens": 20,
                        "cost_usd": 0.01, "cached": False, "model": "some/model", "seconds": 1}}
    (tmp_path / f"{client._key(msgs)}.json").write_text(json.dumps(rec))
    r = client.chat(msgs)
    assert r.text == "pong" and r.cached
    assert client.usage.total_tokens == 30 and client.usage.cost_usd == 0.01
    with pytest.raises(BudgetExceeded):     # 30 >= 25
        client.chat(msgs)


def test_cost_limit(tmp_path):
    client = LLMClient(LLMConfig(model="m", cost_limit_usd=0.5), cache_dir=tmp_path, mode="replay")
    client.usage.cost_usd = 0.5
    with pytest.raises(BudgetExceeded):
        client.chat([{"role": "user", "content": "x"}])


def test_live_without_key_fails_without_leaking(tmp_path, monkeypatch):
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)
    client = LLMClient(LLMConfig(model="m"), cache_dir=tmp_path, mode="live")
    with pytest.raises(RuntimeError, match="OPENROUTER_API_KEY is not set"):
        client.chat([{"role": "user", "content": "x"}])


def test_mock_llm():
    m = MockLLM(["a", "b"])
    assert m.chat([{"role": "user", "content": "q"}]).text == "a"
    assert m.chat([{"role": "user", "content": "q"}]).text == "b"
    with pytest.raises(CacheMiss):
        m.chat([{"role": "user", "content": "q"}])


def _parse(src: bytes, cmds):
    out, pos = [], 0
    for text, kind, extra in cmds:
        start = src.index(text, pos)
        out.append({"kind": kind, "start": start, "stop": start + len(text), "atoms": [],
                    **extra})
        pos = start + len(text)
    return {"imports": ["Init", "Mathlib"], "parseErrors": [], "commands": out}


def test_syntax_policy():
    decl = "Lean.Parser.Command.declaration"
    thm = {"declKind": "Lean.Parser.Command.theorem"}
    before = b"theorem a : True := trivial"
    bp = _parse(before, [(before, decl, thm)])
    # unchanged command is fine even if it contains otherwise forbidden tokens
    same = dict(bp, commands=[dict(bp["commands"][0], atoms=["sorry"])])
    assert syntax_policy_violations(bp, before, same, before) == []
    after = b"theorem g : True := sorry\naxiom x : False\ntheorem a : True := trivial"
    ap = _parse(after, [(b"theorem g : True := sorry", decl, {**thm, "atoms": ["sorry"]}),
                        (b"axiom x : False", decl, {"declKind": "Lean.Parser.Command.axiom"}),
                        (before, decl, thm)])
    v = syntax_policy_violations(bp, before, ap, after)
    assert len(v) == 2 and "sorry" in v[0] and "axiom" in v[1]
    ap2 = dict(_parse(before, [(before, decl, thm)]), imports=["Init", "Mathlib", "Evil"])
    assert "Evil" in syntax_policy_violations(bp, before, ap2, before)[0]


def test_parse_statements_and_proof():
    from proofcompress.generate import parse_proof, parse_statements
    recs = parse_statements("<theorem>\ntheorem a (n : ℕ) : n = n\n</theorem>\n"
                            "<theorem>lemma b : True</theorem>"
                            "<theorem>theorem c : True := trivial</theorem>"
                            "<theorem>theorem a : 1 = 1</theorem>")
    assert [r["status"] for r in recs] == [None, "format_invalid", "format_invalid",
                                           "format_invalid"]
    assert recs[0]["name"] == "a"
    assert parse_proof("x <proof>\n```lean\n:= by simp\n```\n</proof>") == ":= by simp"
    assert parse_proof("<proof>by simp</proof>") is None and parse_proof("no") is None


def test_candidate_groups():
    from proofcompress.candidates import groups_from_similarity, groups_random
    names = list("abcdef")
    sim = {("a", "b"): 0.9, ("a", "c"): 0.6, ("b", "c"): 0.5, ("d", "e"): 0.4, ("a", "d"): 0.1}
    assert groups_from_similarity(names, sim, k=5) == [["a", "b", "c"], ["d", "e"]]
    assert groups_from_similarity(names, sim, k=1, max_size=2) == [["a", "b"]]
    g1, g2 = groups_random(names, 3, seed=1), groups_random(names, 3, seed=1)
    assert g1 == g2 and all(2 <= len(g) <= 4 for g in g1)
    assert len({x for g in g1 for x in g}) == sum(len(g) for g in g1)


def test_decline_is_not_a_format_error():
    from proofcompress.generalize import Declined
    with pytest.raises(Declined):
        parse_response("<decline>\nnothing in common\n</decline>", ["Ns.A"])


# -- Bedrock provider (no network: the boto3 client is replaced) ---------------------
class _FakeBedrock:
    def __init__(self, outcomes):
        self.outcomes, self.calls = list(outcomes), []

    def converse(self, **kw):
        self.calls.append(kw)
        o = self.outcomes.pop(0)
        if isinstance(o, Exception):
            raise o
        return {"output": {"message": {"content": [{"reasoningContent": {}}, {"text": o}]}},
                "usage": {"inputTokens": 1000, "outputTokens": 2000}, "stopReason": "end_turn"}


def _bedrock_error(code, status):
    import botocore.exceptions as bx
    return bx.ClientError({"Error": {"Code": code, "Message": "m"},
                           "ResponseMetadata": {"HTTPStatusCode": status}}, "Converse")


def _bedrock_llm(tmp_path, outcomes, **kw):
    from proofcompress.llm import LLMClient, LLMConfig
    cfg = LLMConfig(model="jp.some-model", provider="bedrock", region="ap-northeast-1",
                    temperature=None, price_in_per_m=4.0, price_out_per_m=20.0,
                    extra_body={"output_config": {"effort": "medium"}}, **kw)
    llm = LLMClient(cfg, cache_dir=tmp_path / "cache")
    llm._bedrock = _FakeBedrock(outcomes)
    return llm


def test_bedrock_request_cost_and_cache(tmp_path):
    llm = _bedrock_llm(tmp_path, ["hello"])
    msgs = [{"role": "system", "content": "s"}, {"role": "user", "content": "u"}]
    r = llm.chat(msgs)
    kw = llm._bedrock.calls[0]
    assert r.text == "hello" and abs(r.cost_usd - 0.044) < 1e-9
    assert kw["system"] == [{"text": "s"}] and kw["messages"][0]["role"] == "user"
    assert "temperature" not in kw["inferenceConfig"]
    assert kw["additionalModelRequestFields"] == {"output_config": {"effort": "medium"}}
    again = llm.chat(msgs)                       # second call: from the cache, no API call
    assert again.cached and len(llm._bedrock.calls) == 1


def test_bedrock_auth_error_is_not_retried_and_run_resumes(tmp_path):
    from proofcompress.llm import AuthError
    llm = _bedrock_llm(tmp_path, ["first", _bedrock_error("AccessDeniedException", 403)])
    a, b = [{"role": "user", "content": "a"}], [{"role": "user", "content": "b"}]
    llm.chat(a)
    with pytest.raises(AuthError):
        llm.chat(b)
    assert len(llm._bedrock.calls) == 2          # one attempt only for the rejected call
    resumed = _bedrock_llm(tmp_path, ["second"])     # key renewed: same cache directory
    assert resumed.chat(a).cached and resumed.chat(b).text == "second"
    assert len(resumed._bedrock.calls) == 1


def test_bedrock_refuses_global_profiles(tmp_path):
    from proofcompress.llm import LLMClient, LLMConfig
    llm = LLMClient(LLMConfig(model="global.x", provider="bedrock", region="us-east-1"))
    with pytest.raises(RuntimeError, match="global"):
        llm.chat([{"role": "user", "content": "x"}])


def test_openrouter_cache_key_unchanged():
    # recorded tiny-PoC responses must stay replayable
    from proofcompress.llm import LLMClient, LLMConfig
    import hashlib, json
    c = LLMConfig(model="m")
    msgs = [{"role": "user", "content": "x"}]
    blob = json.dumps({"model": "m", "temperature": 0.2, "max_tokens": 8000, "extra": {},
                       "messages": msgs}, sort_keys=True, ensure_ascii=False)
    assert LLMClient(c)._key(msgs) == hashlib.sha256(blob.encode()).hexdigest()[:24]
