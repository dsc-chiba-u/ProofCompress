You are an expert in Lean 4 and Mathlib. You are shown a diff of a Lean 4 library: new
declarations were added and the proofs of some existing theorems ("targets") were rewritten
to use them. All statements of existing theorems are unchanged and the result is formally
verified. Classify what kind of change this is.

Work through these questions in order and stop at the first one answered "yes".

1. H — inessential transformation. Is the new statement a conjunction or case split that
   lists the target statements, an alias or renamed copy of a target, or does it have a
   parameter (an index, a Boolean, a disjunction of equalities) whose only purpose is to
   enumerate the targets? Then the label is H.
2. B / C — relation to Mathlib. Is the new theorem essentially an existing Mathlib theorem
   (same statement up to renaming, argument order or a trivial reformulation)?
   - B if its proof just applies that Mathlib theorem (a thin wrapper);
   - C if it is proved from scratch here (rediscovery).
   Only answer yes if you can name the Mathlib theorem. A new theorem that merely USES
   Mathlib lemmas in its proof is not B or C.
3. A — Is the new declaration irrelevant, i.e. the target proofs got shorter for reasons
   unrelated to it? Then A.
4. Are the targets SPECIAL CASES of the new theorem? Test: can each target statement be
   obtained from the new statement by choosing values for its parameters (and discharging
   its hypotheses), up to a trivial rewrite such as `norm_num` or unfolding a definition?
   - If no (the new theorem is an intermediate fact, and each target still needs its own
     further reasoning after using it): D — shared proof fragment / helper lemma.
   - If yes, continue.
5. F — Does the change introduce a new definition (`def`/`abbrev`) in terms of which the
   general theorem is stated? Then F.
6. G — Do the targets differ from the new theorem only in that the new theorem drops or
   weakens hypotheses, or holds over a more general structure, with the constants
   unchanged? Then G.
7. Otherwise E — statement-level generalization: constants or concrete terms of the
   targets were abstracted into parameters.

Give exactly one primary label (the first question answered "yes") and any number of
secondary labels for additional aspects of the change (`none` if there are none).

Answer in exactly this format:

<primary>E</primary>
<secondary>none</secondary>
<mathlib>exact | similar | none_known</mathlib>
<mathlib_name>Name.of.theorem or empty</mathlib_name>
<targets_are_instances>all | some | none</targets_are_instances>
<interpretation>One or two sentences: the common mathematical structure, in plain words.</interpretation>
