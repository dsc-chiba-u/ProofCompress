"""Mock-LLM runs of library generation, golfing and group search. Needs Lean (slow)."""
import json

import pytest

from conftest import TINY_TARGETS
from proofcompress import candidates
from proofcompress.compress import golf, search
from proofcompress.generate import generate_library, parse_statements, save_generation
from proofcompress.llm import MockLLM
from test_controls import gold_response

pytestmark = pytest.mark.lean

STATEMENTS = """
<theorem>theorem add_zero' (n : ℕ) : n + 0 = n</theorem>
<theorem>theorem broken (n : ℕ) : n + undefined_thing = n</theorem>
<theorem>theorem add_zero_again (m : ℕ) : m + 0 = m</theorem>
<theorem>theorem two_mul' (n : ℕ) : n + n = 2 * n</theorem>
<theorem>theorem false_claim (n : ℕ) : n + 1 = n</theorem>
"""


@pytest.mark.parametrize("mode", ["independent", "sequential"])
def test_generate_library(mode, tmp_path):
    recs = parse_statements(STATEMENTS)
    prover = MockLLM([
        "<proof>\n:= by sorry\n</proof>",                 # add_zero': rejected (sorry)
        "<proof>\n:= by simp\n</proof>",                  # add_zero': accepted
        "<proof>\n:= by omega\n</proof>",                 # two_mul': accepted
        "<proof>\n:= by omega\n</proof>",                 # false_claim: Lean error
        "no proof",                                       # false_claim: format error
    ])
    lib = generate_library("Mock", recs, prover, tmp_path / "w", mode, max_attempts=2, workers=1)
    assert [r["status"] for r in recs] == ["accepted", "statement_invalid", "duplicate",
                                           "accepted", "proof_failed"]
    assert [a["status"] for a in recs[0]["attempts"]] == ["check_failed", "accepted"]
    assert [a["status"] for a in recs[4]["attempts"]] == ["compile_error", "format_error"]
    assert sorted(lib.decls) == ["Mock.add_zero'", "Mock.two_mul'"]
    assert "sorry" not in lib.source
    if mode == "sequential":      # the earlier theorem is shown when proving the next one
        assert "theorem add_zero'" in prover.requests[2][1]["content"]
    else:
        assert "add_zero'" not in prover.requests[2][1]["content"]
    save_generation(tmp_path / "out", "Mock", lib, recs, {"mode": mode})
    meta = json.loads((tmp_path / "out" / "meta.json").read_text())
    assert meta["status_counts"] == {"accepted": 2, "statement_invalid": 1, "duplicate": 1,
                                     "proof_failed": 1}


def test_groups_on_tiny(tiny):
    names = candidates.eligible(tiny)
    assert len(names) == 5
    syn = candidates.make_groups("syntactic", tiny, 2, 4, 0)
    # the four statements of the shape `c ∣ a ^ n - 1` come first
    assert syn[0] == TINY_TARGETS + ["Tiny.six_dvd_fortynine_pow_sub_one"]
    dep = candidates.make_groups("dependency", tiny, 2, 4, 0)
    assert all(2 <= len(g) <= 4 for g in dep)
    llm = MockLLM(["<group>\nsix_dvd_seven_pow_sub_one, `Tiny.four_dvd_five_pow_sub_one`, nope\n"
                   "</group><group>six_dvd_seven_pow_sub_one, sum_odd_eq_sq</group>"])
    assert candidates.make_groups("llm", tiny, 3, 4, 0, llm) == [TINY_TARGETS[:2]]


def test_golf_and_search_with_mock_llm(tiny, tmp_path):
    llm = MockLLM(["<decline></decline>"] * 3
                  + ["<proof>\n:= by sorry\n</proof>", "<decline></decline>"]   # 49^n theorem
                  + ["<decline></decline>"])
    golfed = golf(tiny, llm, tmp_path / "gw", tmp_path / "golf")
    assert golfed.source == tiny.source
    ev = [json.loads(x) for x in (tmp_path / "golf" / "events.jsonl").read_text().splitlines()]
    assert len(ev) == 5 and not any(e["accepted"] for e in ev)
    assert [a["status"] for a in ev[3]["attempts"]] == ["check_failed", "declined"]
    assert ev[-1]["cum_llm_calls"] == 6 and ev[-1]["cum_lean_verifications"] == 1

    llm = MockLLM([gold_response(), "<decline>\nunrelated\n</decline>"])
    groups = [TINY_TARGETS, ["Tiny.six_dvd_fortynine_pow_sub_one", "Tiny.sum_odd_eq_sq"]]
    after = search(tiny, groups, llm, tmp_path / "sw", tmp_path / "search", "manual",
                   max_attempts=2)
    ev = [json.loads(x) for x in (tmp_path / "search" / "events.jsonl").read_text().splitlines()]
    assert [e["accepted"] for e in ev] == [True, False]
    assert ev[0]["net_tokens"] == 29 and ev[1]["stop_reason"] == "declined"
    assert ev[1]["cum_net_tokens"] == 29 == tiny.totals()["tokens"] - after.totals()["tokens"]
    assert "Tiny.sub_one_dvd_pow_sub_one" in after.decls
    assert (tmp_path / "search" / "task01" / "Tiny.after.lean").exists()
