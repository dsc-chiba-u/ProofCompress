You are helping to build a Lean 4 library. The file starts with `import Mathlib`
(Lean 4 with a recent Mathlib) and all theorems live in one namespace.

Topic of the library: {topic}

The library already contains the theorems listed at the end of this message. Propose {n}
further theorems for this library, different from all of them.

- Choose the kind of results one would naturally put in such a library: standard facts
  and typical exercises of a first university course on the topic, in whatever mix you
  find natural.
- Every theorem must be true and provable in Lean 4 with Mathlib with moderate effort
  (a proof of at most a few dozen lines).
- A theorem should not merely restate a single existing Mathlib lemma.
- Use only definitions that exist in Mathlib. Do not introduce new definitions.
- Write fully explicit statements (e.g. `Finset.range`, `∑ i ∈ Finset.range n, f i`);
  no `open` commands or `variable` declarations are available.
- Give every theorem a unique, descriptive snake_case name that is not used yet.
- Write the statement only: no proof and no `:=`.

Answer with exactly {n} blocks of this form and nothing else:

<theorem>
theorem name_of_theorem (x : ℝ) (h : 0 ≤ x) : statement
</theorem>

Theorems already in the library:

{existing}
