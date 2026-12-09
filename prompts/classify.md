You are an expert in Lean 4 and Mathlib. You are shown a diff of a Lean 4 library: new
declarations were added and the proofs of some existing theorems ("targets") were rewritten
to use them. All statements of existing theorems are unchanged and the result is formally
verified. Classify what kind of change this is.

Labels:
A  syntactic shortening / proof golfing only (the new declaration plays no real role)
B  lookup and reuse of an existing Mathlib theorem (the new declaration is a thin wrapper
   around one Mathlib theorem, proved by directly applying it)
C  rediscovery of a theorem that essentially already exists in Mathlib (same statement up
   to trivial reformulation), but proved from scratch here
D  extraction of a proof fragment shared by several proofs: a helper lemma used inside the
   target proofs, where the targets are NOT special cases of the new statement
E  statement-level generalization: the new theorem has the targets as special cases
   (instances obtained by specializing parameters, possibly after a short rewrite)
F  generalization that introduces a new auxiliary concept or definition
G  generalization by removing or weakening hypotheses
H  inessential transformation: packaging (conjunction, case split listing the targets),
   alias, renaming, or a "generalization" whose parameters merely enumerate the targets

Give exactly one primary label and any number of secondary labels. Judge the relation to
Mathlib from your knowledge of Mathlib; name the Mathlib theorem if you know one.

Answer in exactly this format:

<primary>E</primary>
<secondary>C</secondary>
<mathlib>exact | similar | none_known</mathlib>
<mathlib_name>Name.of.theorem or empty</mathlib_name>
<targets_are_instances>all | some | none</targets_are_instances>
<interpretation>One or two sentences: the common mathematical structure, in plain words.</interpretation>
