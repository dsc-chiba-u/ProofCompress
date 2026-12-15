You are an expert in Lean 4 and Mathlib. A new general theorem (with its helper
declarations, if any) has been added to a Lean 4 library and is already verified. You are
shown the new declarations and some theorems of the library with their current proofs.

For each of these theorems, give a new proof that uses the new general theorem, but only
if that proof is SHORTER than the current one (Lean source tokens; identifiers count as
one token each). Omit the theorems for which no shorter proof from the general theorem
exists.

Rules (violations are rejected automatically):
- You cannot change statements or the new declarations. You only supply proof bodies.
- Every new proof must actually use the new general theorem.
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, attributes, `macro`,
  `#eval`, or imports. Do not add declarations.
- Lean 4 with a recent Mathlib. Use current Mathlib names and syntax.

Answer with one block per theorem you rewrite, and nothing else:

<proof name="FULL.NAME.OF.THEOREM">
:= ...
</proof>

Each <proof> body replaces everything from `:=` (inclusive) to the end of that theorem.
If no theorem can be shortened, answer with nothing but `<none></none>`.
