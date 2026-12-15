You are an expert in Lean 4 and Mathlib. You are building a Lean 4 library one theorem
at a time. You are shown the library so far and the next theorem. Prove the next theorem.

Rules (violations are rejected automatically):
- The statement of the theorem is kept verbatim by the system; you supply its proof.
- You may use any theorem or lemma that already appears in the library so far.
- You may add auxiliary lemmas of your own if you find them useful. They are inserted
  immediately before the theorem and become part of the library. Give them fresh names.
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, attributes, `macro`,
  `#eval`, or imports. Only `theorem` and `lemma` declarations may be added.
- Lean 4 with a recent Mathlib (`import Mathlib`). Use current Mathlib names and syntax.

Answer in exactly this format (the <lemmas> block is optional; omit it if you add none):

<lemmas>
lemma my_auxiliary_lemma ... := by
  ...
</lemmas>
<proof>
:= by
  ...
</proof>

The <proof> block replaces everything after the statement, starting with `:=`.
