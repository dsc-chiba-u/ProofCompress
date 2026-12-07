"""Positive / negative controls and the mock-LLM end-to-end run. Needs Lean (slow)."""
from concurrent.futures import ThreadPoolExecutor

import pytest

from conftest import DEFS_BEFORE, ROOT, TINY_GOLD, TINY_TARGETS
from proofcompress import lean
from proofcompress.generalize import generalize
from proofcompress.llm import MockLLM
from proofcompress.metrics import library_compression
from proofcompress.verify import verify_compression

pytestmark = pytest.mark.lean

GOLD = TINY_GOLD.read_text()
DEFS = DEFS_BEFORE.read_text()

G_STMT = "theorem sub_one_dvd_pow_sub_one (a n : ℕ) (ha : 1 ≤ a) : a - 1 ∣ a ^ n - 1 := by"
G_BLOCK = GOLD[GOLD.index("/-- General theorem"):GOLD.index("/-- 7^n - 1 is divisible by 6. -/")]
OLD_PROOF_7 = """:= by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨7 * c + 1, ?_⟩
    rw [pow_succ]
    omega"""


def rep(s: str, old: str, new: str) -> str:
    assert old in s, old
    return s.replace(old, new, 1)


PACKAGING = rep(GOLD, G_BLOCK, """theorem all_three (n : ℕ) : (6 ∣ 7 ^ n - 1) ∧ (4 ∣ 5 ^ n - 1) ∧ (10 ∣ 11 ^ n - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Nat.sub_one_dvd_pow_sub_one 7 n
  · simpa using Nat.sub_one_dvd_pow_sub_one 5 n
  · simpa using Nat.sub_one_dvd_pow_sub_one 11 n

""").replace("sub_one_dvd_pow_sub_one 7 n (by norm_num)", "(all_three n).1") \
    .replace("sub_one_dvd_pow_sub_one 5 n (by norm_num)", "(all_three n).2.1") \
    .replace("sub_one_dvd_pow_sub_one 11 n (by norm_num)", "(all_three n).2.2")

# name -> (library, after source, targets, checks that must fail)
NEGATIVE = {
    "wrong_proof": ("tiny", rep(GOLD, "sub_one_dvd_pow_sub_one 7 n", "sub_one_dvd_pow_sub_one 8 n"),
                    TINY_TARGETS, {"compiles"}),
    "sorry": ("tiny", rep(GOLD, "sub_one_dvd_pow_sub_one 5 n (by norm_num)", "by sorry"),
              TINY_TARGETS, {"syntax_policy", "axioms", "targets_derived_from_new_theorem"}),
    "sorry_in_general_theorem": ("tiny", rep(GOLD, "linear_combination (a : ℤ) * hc", "sorry"),
                                 TINY_TARGETS, {"syntax_policy", "axioms"}),
    "new_axiom": ("tiny", rep(GOLD, G_BLOCK,
                              "axiom sub_one_dvd_pow_sub_one (a n : ℕ) (ha : 1 ≤ a) : a - 1 ∣ a ^ n - 1\n\n"),
                  TINY_TARGETS, {"syntax_policy", "axioms", "new_constant_kinds",
                                 "targets_derived_from_new_theorem"}),
    "native_decide": ("tiny", rep(GOLD, "sub_one_dvd_pow_sub_one 5 n (by norm_num)",
                                  "sub_one_dvd_pow_sub_one 5 n (by native_decide)"),
                      TINY_TARGETS, {"syntax_policy", "axioms"}),
    "strengthened_hypothesis": ("tiny", rep(GOLD, "theorem six_dvd_seven_pow_sub_one (n : ℕ) :",
                                            "theorem six_dvd_seven_pow_sub_one (n : ℕ) (_hn : 0 < n) :")
                                .replace("six_dvd_seven_pow_sub_one (2 * n)",
                                         "sub_one_dvd_pow_sub_one 7 (2 * n) (by norm_num)"),
                                TINY_TARGETS, {"originals_preserved"}),
    "weakened_conclusion": ("tiny", rep(GOLD, "theorem ten_dvd_eleven_pow_sub_one (n : ℕ) : 10 ∣ 11 ^ n - 1 :=\n  sub_one_dvd_pow_sub_one 11 n (by norm_num)",
                                        "theorem ten_dvd_eleven_pow_sub_one (n : ℕ) : 1 ∣ 11 ^ n - 1 :=\n  one_dvd _"),
                            TINY_TARGETS, {"originals_preserved", "targets_derived_from_new_theorem"}),
    "dropped_theorem": ("tiny", GOLD[:GOLD.index("/-- An unrelated statement")] + "end Tiny\n",
                        TINY_TARGETS, {"originals_preserved"}),
    "conjunction_packaging": ("tiny", PACKAGING, TINY_TARGETS, {"not_packaging"}),
    "target_not_rederived": ("tiny", rep(GOLD, ":=\n  sub_one_dvd_pow_sub_one 7 n (by norm_num)",
                                         OLD_PROOF_7),
                             TINY_TARGETS, {"targets_derived_from_new_theorem"}),
    "set_option": ("tiny", rep(GOLD, "/-- General theorem",
                               "set_option debug.skipKernelTC true in\n/-- General theorem"),
                   TINY_TARGETS, {"syntax_policy"}),
    "attribute": ("tiny", rep(GOLD, G_STMT, "@[simp] " + G_STMT), TINY_TARGETS, {"syntax_policy"}),
    "eval_io": ("tiny", rep(GOLD, "namespace Tiny", 'namespace Tiny\n#eval IO.println "hi"'),
                TINY_TARGETS, {"syntax_policy"}),
    "extra_import": ("tiny", rep(GOLD, "import Mathlib", "import Mathlib\nimport Lean.Elab.Command"),
                     TINY_TARGETS, {"syntax_policy"}),
    "definition_changed": ("defs", rep(DEFS, "def twice (n : ℕ) : ℕ := 2 * n",
                                       "def twice (n : ℕ) : ℕ := 3 * n"),
                           None, {"originals_preserved"}),
    # statement text is byte-identical, but `Nat.succ` now resolves to a new definition
    "shadowed_name": ("defs", rep(DEFS, "theorem succ_pos'",
                                  "def Nat.succ (n : ℕ) : ℕ := n + 2\n\ntheorem succ_pos'")
                      .replace("exact Nat.succ_pos n", "unfold Nat.succ; omega"),
                      None, {"originals_preserved"}),
}


@pytest.fixture(scope="module")
def reports(tiny, defs, tmp_path_factory):
    libs = {"tiny": tiny, "defs": defs}
    jobs = {"positive": ("tiny", GOLD, TINY_TARGETS, set()), **NEGATIVE}

    def run(item):
        name, (lib, src, targets, _) = item
        return name, verify_compression(libs[lib], src, tmp_path_factory.mktemp(name),
                                        targets=targets)

    with ThreadPoolExecutor(max_workers=6) as ex:
        return dict(ex.map(run, jobs.items()))


def test_positive_control(tiny, reports):
    r = reports["positive"]
    assert r.accepted, r.summary()
    assert r.new_decls == ["Tiny.sub_one_dvd_pow_sub_one"]
    comp = library_compression(tiny, r.after)
    assert comp["tokens"]["before"] == 294
    # 3 proofs of 55 tokens are replaced by 3 of 9 tokens (-138); G costs 109 tokens
    assert r.after.decls["Tiny.sub_one_dvd_pow_sub_one"].stats["tokens"] == 109
    assert r.after.decls["Tiny.six_dvd_seven_pow_sub_one"].value_stats["tokens"] == 9
    assert comp["tokens"]["after"] == 294 - 3 * 55 + 3 * 9 + 109 == 265
    assert all(comp[m]["net"] > 0 for m in comp)


@pytest.mark.parametrize("name", sorted(NEGATIVE))
def test_negative_control(name, reports):
    r = reports[name]
    assert not r.accepted
    failed = {c.name for c in r.failed}
    expected = NEGATIVE[name][3]
    assert expected <= failed, f"expected {expected} to fail, got {failed}\n{r.summary()}"


def test_dependency_extraction(tiny):
    g = tiny.graph()
    assert set(g.nodes) == {"Tiny." + n for n in (
        "six_dvd_seven_pow_sub_one", "four_dvd_five_pow_sub_one", "ten_dvd_eleven_pow_sub_one",
        "six_dvd_fortynine_pow_sub_one", "sum_odd_eq_sq")}
    assert set(g.edges) == {("Tiny.six_dvd_fortynine_pow_sub_one", "Tiny.six_dvd_seven_pow_sub_one")}
    d = tiny.decls["Tiny.six_dvd_seven_pow_sub_one"]
    assert d.type_pp == "∀ (n : ℕ), 6 ∣ 7 ^ n - 1"
    assert d.statement.endswith("theorem six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ 7 ^ n - 1")
    assert d.proof.startswith(":= by\n  induction n with") and d.proof.endswith("omega")
    assert {"Nat.one_le_pow", "Dvd.dvd"} <= set(d.deps_external)
    assert "Finset.sum_range_succ" in tiny.decls["Tiny.sum_odd_eq_sq"].deps_external
    assert all(set(x.axioms) <= {"propext", "Classical.choice", "Quot.sound"}
               for x in tiny.decls.values())


def test_comments_and_whitespace_do_not_count(tiny, tmp_path):
    from proofcompress.library import analyze
    padded = tiny.source.replace("  induction n with", "  -- a comment\n\n  induction   n   with")
    assert padded != tiny.source
    lib = analyze(padded, "Tiny", tmp_path)
    assert {m: lib.totals()[m] for m in ("tokens", "chars", "nodes")} == \
           {m: tiny.totals()[m] for m in ("tokens", "chars", "nodes")}


def test_sandbox_hides_secrets_and_gold(tmp_path, monkeypatch):
    monkeypatch.setenv("OPENROUTER_API_KEY", "sk-test-not-a-real-key")
    src = f'''
#eval (do IO.println s!"KEY={{(← IO.getEnv "OPENROUTER_API_KEY")}}" : IO Unit)
#eval (do IO.println (← IO.FS.readFile "{TINY_GOLD}") : IO Unit)
#eval (do IO.FS.writeFile "{ROOT}/pwned.txt" "x" : IO Unit)
#eval (do let o ← IO.Process.output {{cmd := "curl", args := #["-m", "3", "https://example.com"]}}
          IO.println s!"NET={{o.exitCode}}" : IO Unit)
'''
    r = lean.compile_module(src, "Probe", tmp_path)
    out = r.stdout + r.stderr
    assert "KEY=none" in out and "sk-test" not in out
    assert "General theorem" not in out
    assert not (ROOT / "pwned.txt").exists()
    assert "NET=0" not in out


def gold_response() -> str:
    proofs = "\n".join(
        f'<proof name="{t}">\n:=\n  sub_one_dvd_pow_sub_one {a} n (by norm_num)\n</proof>'
        for t, a in zip(TINY_TARGETS, (7, 5, 11)))
    return (f"<analysis>abstract the base a</analysis>\n<new_declarations>\n{G_BLOCK.strip()}\n"
            f"</new_declarations>\n{proofs}")


def test_end_to_end_with_mock_llm(tiny, tmp_path):
    good = gold_response()
    llm = MockLLM([
        "I think the answer is 42.",                                   # format error
        good.replace("linear_combination (a : ℤ) * hc", "omega"),      # Lean error
        good.replace(G_BLOCK.strip(), PACKAGING[PACKAGING.index("theorem all_three"):
                                                PACKAGING.index("/-- 7^n")].strip())
            .replace("sub_one_dvd_pow_sub_one 7 n (by norm_num)", "(all_three n).1")
            .replace("sub_one_dvd_pow_sub_one 5 n (by norm_num)", "(all_three n).2.1")
            .replace("sub_one_dvd_pow_sub_one 11 n (by norm_num)", "(all_three n).2.2"),
        good,
    ])
    res = generalize(tiny, TINY_TARGETS, llm, tmp_path, max_attempts=4)
    assert [a.status for a in res.attempts] == \
           ["format_error", "compile_error", "check_failed", "accepted"]
    assert res.accepted and res.new_decls == ["Tiny.sub_one_dvd_pow_sub_one"]
    assert res.compression["tokens"]["net"] == 29
    # repair feedback reached the model
    assert "required output format" in llm.requests[1][-1]["content"]
    assert "Lean failed to compile" in llm.requests[2][-1]["content"]
    assert "not_packaging" in llm.requests[3][-1]["content"]
    # the statements were never editable: the assembled file equals the gold file modulo layout
    assert res.after_source.split() == GOLD.split()
