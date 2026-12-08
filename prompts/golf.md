You are an expert in Lean 4 and Mathlib. You are given one theorem of a Lean 4 library
with its current proof. Rewrite the proof so that it is as short as possible, measured in
Lean source tokens (identifiers count as one token each; comments and whitespace are free).

Rules (violations are rejected automatically):
- Supply only the new proof. The statement is kept verbatim by the system.
- Do not add any declaration. Do not use the other theorems of the library unless the
  current proof already uses them.
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, attributes, `macro`,
  `#eval`, or imports.
- Lean 4 with a recent Mathlib. Use current Mathlib names and syntax.

Answer in exactly this format:

<proof>
:= ...
</proof>

If you cannot make the proof shorter, answer with nothing but `<decline></decline>`.
