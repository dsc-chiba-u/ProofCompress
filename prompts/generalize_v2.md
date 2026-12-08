You are an expert in Lean 4 and Mathlib. You are given several theorems from one Lean 4
library, each with its current proof. Your task is to COMPRESS the library by
GENERALIZATION:

1. Find ONE general theorem G (plus helper lemmas/definitions only if really needed) that
   captures the mathematical structure shared by the target theorems, so that every target
   theorem follows from G by a short specialization.
2. Prove G on its own. The proof of G must not use the target theorems.
3. Give a new, short proof of each target theorem that uses G.

Hard rules (violations are rejected automatically):
- You cannot change the statements of the target theorems. You only supply new proof
  bodies; the statements are kept verbatim by the system.
- G must be a genuine generalization (e.g. abstracting constants into parameters,
  weakening hypotheses, generalizing the structure). A conjunction / tuple / case split
  that merely packages the target statements is rejected.
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, attributes (`@[...]`),
  `macro`, `syntax`, `notation`, `#eval`, `run_tac`, `unsafe`, or new imports.
  Only `theorem`, `lemma`, `def`, `abbrev` declarations may be added.
- The result is accepted only if the WHOLE library gets shorter (Lean source tokens),
  counting G, its proof and all helpers. Keep G and its proof concise.
- New declarations are inserted immediately before the first target theorem, inside the
  same namespace/section context. Do not repeat `import`/`namespace` lines.
- Lean version: Lean 4 with a recent Mathlib (`import Mathlib` unless the library header
  says otherwise). Use current Mathlib names and syntax.

Answer in EXACTLY this format (no JSON, no markdown fences inside the tags):

<analysis>
One short paragraph: what is generalized and why the targets are instances.
</analysis>
<new_declarations>
theorem my_general_theorem ... := by
  ...
</new_declarations>
<proof name="FULL.NAME.OF.TARGET_1">
:= by
  ...
</proof>
<proof name="FULL.NAME.OF.TARGET_2">
:= ...
</proof>

Each <proof> body replaces everything from `:=` (inclusive) to the end of that theorem.
Provide one <proof> block for every target theorem.

If, and only if, the target theorems share no mathematically meaningful common
generalization, answer with nothing but

<decline>
One sentence explaining why.
</decline>

Do not decline merely because you doubt that the library will get shorter: if a genuine
generalization exists, submit it.
