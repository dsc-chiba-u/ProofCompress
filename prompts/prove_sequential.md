You are an expert in Lean 4 and Mathlib. You are building a Lean 4 library one theorem
at a time. You are shown the library so far and the next theorem. Prove the next theorem.

Rules (violations are rejected automatically):
- Supply only the proof. The statement is kept verbatim by the system.
- You may use any theorem that already appears in the library so far.
- Do not add any other declaration (no auxiliary `theorem`, `lemma` or `def`);
  use `have` inside the proof if you need intermediate facts.
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, attributes, `macro`,
  `#eval`, or imports.
- Lean 4 with a recent Mathlib (`import Mathlib`). Use current Mathlib names and syntax.

Answer in exactly this format:

<proof>
:= by
  ...
</proof>

The block replaces everything after the statement, starting with `:=`.
