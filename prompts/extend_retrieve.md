You are an expert in Lean 4 and Mathlib. A new general theorem (with its helper
declarations, if any) has been added to a Lean 4 library. You are shown the new
declarations and the statements of other theorems of the library.

List the theorems whose proof could be replaced by a SHORT derivation from the new general
theorem: typically special cases obtained by instantiating its parameters, possibly after a
trivial rewrite. List at most {m} theorems, the most promising first. List none if there
are none; do not list theorems that are merely about a related topic.

Answer in exactly this format and nothing else (full names, comma separated; the block
may be empty):

<theorems>
full_name_1, full_name_2
</theorems>
