You are an expert in Lean 4 and Mathlib. You are given a Lean 4 library. Identify groups
of theorems that share mathematical structure, such that all theorems of a group could be
derived as short special cases of ONE new general theorem (which is not yet in the library).

- Propose at most {k} groups, the most promising first.
- Each group has between 2 and {max_size} theorems. A theorem may appear in one group only.
- Only propose a group if you see a genuine common generalization (abstracting constants
  into parameters, weakening hypotheses, a common underlying lemma, ...), not a mere
  conjunction of the statements. Propose fewer groups, or none, if there are none.

Answer with one block per group and nothing else:

<group>
full_name_1, full_name_2, full_name_3
</group>
