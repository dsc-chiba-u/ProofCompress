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

## Lean judgments by majority label (2492 of 4272 candidates judged)

| majority | judged | net_c_positive | instance_majority | instance_all_targets | mathlib_exact | mathlib_hit | nontrivial |
|---|---|---|---|---|---|---|---|
|  | 168 | 54 | 20 | 13 | 45 | 46 | 0 |
| B | 163 | 53 | 24 | 19 | 135 | 136 | 0 |
| D | 1247 | 486 | 17 | 6 | 175 | 222 | 0 |
| E | 804 | 223 | 136 | 100 | 44 | 53 | 123 |
| G | 92 | 21 | 9 | 5 | 8 | 8 | 9 |
| H | 18 | 0 | 0 | 0 | 0 | 0 | 0 |

Coverage of the Lean judgments by condition:

| mode | size | base | method | judged | candidates |
|---|---|---|---|---|---|
| independent | 32 | golfed | antiunif | 0 | 72 |
| independent | 32 | golfed | dep_sem | 0 | 62 |
| independent | 32 | golfed | dep_syn | 0 | 65 |
| independent | 32 | golfed | dependency | 54 | 69 |
| independent | 32 | golfed | llm | 62 | 75 |
| independent | 32 | golfed | random | 0 | 29 |
| independent | 32 | golfed | semantic | 0 | 74 |
| independent | 32 | golfed | syntactic | 0 | 57 |
| independent | 32 | raw | llm | 50 | 82 |
| independent | 64 | golfed | dependency | 125 | 152 |
| independent | 64 | golfed | llm | 130 | 150 |
| independent | 128 | golfed | antiunif | 0 | 120 |
| independent | 128 | golfed | dep_sem | 0 | 128 |
| independent | 128 | golfed | dep_syn | 0 | 134 |
| independent | 128 | golfed | dependency | 279 | 342 |
| independent | 128 | golfed | llm | 246 | 301 |
| independent | 128 | golfed | random | 0 | 51 |
| independent | 128 | golfed | semantic | 0 | 122 |
| independent | 128 | golfed | syntactic | 0 | 132 |
| independent | 256 | golfed | dependency | 643 | 754 |
| independent | 256 | golfed | llm | 543 | 628 |
| sequential | 32 | golfed | dependency | 112 | 212 |
| sequential | 32 | golfed | llm | 123 | 226 |
| sequential | 32 | raw | llm | 125 | 235 |

## Non-trivial generalizations (judged candidates only)

- 132 of 2492 judged candidates; net > 0 (rule c): 39; net ≤ 0: 93; adopted: 33
- Mathlib: `exact?` closes G for 16.3% of the judged candidates; any Mathlib test 18.7%; majority label C 0.0% of all candidates

## Per library, by condition (means over libraries that have at least one verified candidate)

| mode | size | base | method | libraries | verified | efg | nontrivial | nontrivial_net_pos |
|---|---|---|---|---|---|---|---|---|
| independent | 32 | golfed | dependency | 15 | 3.6 | 0.6 | 0.13 | 0.0 |
| independent | 32 | golfed | llm | 15 | 4.13 | 2.07 | 0.13 | 0.0 |
| independent | 32 | raw | llm | 11 | 4.55 | 1.91 | 0.09 | 0.0 |
| independent | 64 | golfed | dependency | 15 | 8.33 | 1.6 | 0.27 | 0.0 |
| independent | 64 | golfed | llm | 15 | 8.67 | 3.73 | 0.73 | 0.2 |
| independent | 128 | golfed | dependency | 15 | 18.6 | 4.53 | 0.73 | 0.2 |
| independent | 128 | golfed | llm | 15 | 16.4 | 7.6 | 1.27 | 0.27 |
| independent | 256 | golfed | dependency | 15 | 42.87 | 12.07 | 1.8 | 0.6 |
| independent | 256 | golfed | llm | 15 | 36.2 | 18.33 | 3.13 | 1.2 |
| sequential | 32 | golfed | dependency | 31 | 3.61 | 0.68 | 0.0 | 0.0 |
| sequential | 32 | golfed | llm | 31 | 3.97 | 1.65 | 0.06 | 0.0 |
| sequential | 32 | raw | llm | 30 | 4.17 | 1.5 | 0.2 | 0.07 |

