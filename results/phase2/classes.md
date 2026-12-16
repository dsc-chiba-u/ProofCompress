## Agreement between the three LLM classifiers

- items 4370; Fleiss κ (8 labels) 0.309; κ for E/F/G vs the rest 0.388; unanimous 38.9%; a majority exists 94.1%; pairwise haiku55-opus48 57.7%, haiku55-sonnet46 43.8%, opus48-sonnet46 70.5%

## Verified candidates by majority label (main libraries, all runs)

| majority | candidates | net_c_positive | median_net_c | adopted | sum_adopted_net_c | share_of_adopted_net |
|---|---|---|---|---|---|---|
|  | 257 | 73 | -29.0 | 52 | 2377 | 0.048 |
| B | 240 | 88 | -13.0 | 56 | 2177 | 0.044 |
| C | 1 | 1 | 34.0 | 1 | 34 | 0.001 |
| D | 2356 | 774 | -34.0 | 557 | 32086 | 0.65 |
| E | 1256 | 332 | -38.0 | 248 | 11515 | 0.233 |
| G | 136 | 25 | -47.0 | 18 | 1151 | 0.023 |
| H | 26 | 0 | -66.5 | 0 | 0 | 0.0 |

## Lean judgments by majority label (1529 of 4272 candidates judged)

| majority | judged | net_c_positive | instance_majority | instance_all_targets | mathlib_exact | mathlib_hit | nontrivial |
|---|---|---|---|---|---|---|---|
|  | 102 | 36 | 15 | 11 | 34 | 35 | 0 |
| B | 103 | 28 | 18 | 14 | 85 | 85 | 0 |
| D | 787 | 322 | 12 | 5 | 119 | 155 | 0 |
| E | 477 | 142 | 77 | 54 | 30 | 38 | 66 |
| G | 46 | 12 | 4 | 3 | 7 | 7 | 4 |
| H | 14 | 0 | 0 | 0 | 0 | 0 | 0 |

Coverage of the Lean judgments by condition:

| mode | size | base | method | judged | candidates |
|---|---|---|---|---|---|
| independent | 32 | golfed | antiunif | 0 | 72 |
| independent | 32 | golfed | dep_sem | 0 | 62 |
| independent | 32 | golfed | dep_syn | 0 | 65 |
| independent | 32 | golfed | dependency | 46 | 69 |
| independent | 32 | golfed | llm | 52 | 75 |
| independent | 32 | golfed | random | 0 | 29 |
| independent | 32 | golfed | semantic | 0 | 74 |
| independent | 32 | golfed | syntactic | 0 | 57 |
| independent | 32 | raw | llm | 0 | 82 |
| independent | 64 | golfed | dependency | 80 | 152 |
| independent | 64 | golfed | llm | 96 | 150 |
| independent | 128 | golfed | antiunif | 0 | 120 |
| independent | 128 | golfed | dep_sem | 0 | 128 |
| independent | 128 | golfed | dep_syn | 0 | 134 |
| independent | 128 | golfed | dependency | 189 | 342 |
| independent | 128 | golfed | llm | 151 | 301 |
| independent | 128 | golfed | random | 0 | 51 |
| independent | 128 | golfed | semantic | 0 | 122 |
| independent | 128 | golfed | syntactic | 0 | 132 |
| independent | 256 | golfed | dependency | 555 | 754 |
| independent | 256 | golfed | llm | 360 | 628 |
| sequential | 32 | golfed | dependency | 0 | 212 |
| sequential | 32 | golfed | llm | 0 | 226 |
| sequential | 32 | raw | llm | 0 | 235 |

## Non-trivial generalizations (judged candidates only)

- 70 of 1529 judged candidates; net > 0 (rule c): 23; net ≤ 0: 47; adopted: 19
- Mathlib: `exact?` closes G for 18.0% of the judged candidates; any Mathlib test 20.9%; majority label C 0.0% of all candidates

## Per library, by condition (means over libraries that have at least one verified candidate)

| mode | size | base | method | libraries | verified | efg | nontrivial | nontrivial_net_pos |
|---|---|---|---|---|---|---|---|---|
| independent | 32 | golfed | dependency | 13 | 3.54 | 0.62 | 0.08 | 0.0 |
| independent | 32 | golfed | llm | 13 | 4.0 | 1.92 | 0.08 | 0.0 |
| independent | 64 | golfed | dependency | 10 | 8.0 | 1.2 | 0.2 | 0.0 |
| independent | 64 | golfed | llm | 11 | 8.73 | 3.0 | 0.45 | 0.18 |
| independent | 128 | golfed | dependency | 10 | 18.9 | 4.4 | 0.7 | 0.2 |
| independent | 128 | golfed | llm | 9 | 16.78 | 7.0 | 0.78 | 0.22 |
| independent | 256 | golfed | dependency | 13 | 42.69 | 11.62 | 1.46 | 0.54 |
| independent | 256 | golfed | llm | 10 | 36.0 | 18.7 | 2.8 | 1.0 |

