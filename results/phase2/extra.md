## Generation

| condition | domain | libraries | statements | proof_success | attempts_per_proved | theorems_with_aux | aux_lemmas | prover_cost_usd | prover_tokens |
|---|---|---|---|---|---|---|---|---|---|
| independent (pool) | ineq | 5 | 290.8 | 0.987 | 1.038 | 0 | 0 | 11.35 | 656561 |
| independent (pool) | nt | 5 | 299.8 | 0.964 | 1.099 | 0 | 0 | 16.35 | 960797 |
| independent (pool) | sums | 5 | 287.4 | 0.971 | 1.035 | 0 | 0 | 11.71 | 760927 |
| sequential (32) | ineq | 15 | 32 | 0.998 | 1.042 | 1.867 | 2 | 7.465 | 1966141 |
| sequential (32) | nt | 15 | 32 | 0.981 | 1.051 | 1.6 | 1.6 | 8.295 | 2093244 |
| sequential (32) | sums | 15 | 32 | 0.994 | 1.031 | 1.067 | 1.067 | 7.528 | 2058153 |

## Statements with the same elaborated type in another set of the same domain

| set | valid_statements | also_in_another_set_of_the_domain | fraction |
|---|---|---|---|
| ineq1 | 256 | 200 | 0.7812 |
| ineq2 | 300 | 215 | 0.7167 |
| ineq3 | 299 | 215 | 0.7191 |
| ineq4 | 300 | 212 | 0.7067 |
| ineq5 | 299 | 223 | 0.7458 |
| nt1 | 300 | 199 | 0.6633 |
| nt2 | 299 | 181 | 0.6054 |
| nt3 | 300 | 178 | 0.5933 |
| nt4 | 300 | 181 | 0.6033 |
| nt5 | 300 | 185 | 0.6167 |
| sums1 | 258 | 190 | 0.7364 |
| sums2 | 285 | 183 | 0.6421 |
| sums3 | 296 | 194 | 0.6554 |
| sums4 | 298 | 215 | 0.7215 |
| sums5 | 299 | 204 | 0.6823 |

## Pairwise overlap of the statement sets within a domain (same elaborated type), by library size

| domain | statements | mean_pairwise_overlap | max_pairwise_overlap |
|---|---|---|---|
| nt | 32 | 0.044 | 0.094 |
| nt | 64 | 0.086 | 0.156 |
| nt | 128 | 0.163 | 0.234 |
| nt | 256 | 0.289 | 0.32 |
| sums | 32 | 0.044 | 0.094 |
| sums | 64 | 0.094 | 0.125 |
| sums | 128 | 0.197 | 0.227 |
| sums | 256 | 0.367 | 0.418 |
| ineq | 32 | 0.066 | 0.188 |
| ineq | 64 | 0.131 | 0.203 |
| ineq | 128 | 0.235 | 0.305 |
| ineq | 256 | 0.421 | 0.449 |

## Independent vs sequential: tokens of the theorems proved in both (means over 15 sets; sequential = mean of 3 orders)

| version | common | independent | sequential | aux | shorter_in_sequential | longer_in_sequential | rel_with_aux | rel_without_aux | wilcoxon_p_with_aux | wilcoxon_p_without_aux |
|---|---|---|---|---|---|---|---|---|---|---|
| raw | 30.91 | 3398 | 3144 | 172.1 | 13.22 | 9.511 | -0.022 | -0.073 | 0.2293 | 0.0009 |
| golfed | 30.91 | 2288 | 2162 | 115.8 | 10.96 | 8.267 | -0.003 | -0.054 | 0.7615 | 0.0034 |

## Reuse inside the generated libraries (per library)

| mode | domain | n_theorems | n_aux | edges | theorems_using_library | theorems_using_earlier_theorem | decls_reused | max_in_degree | aux_used_more_than_once |
|---|---|---|---|---|---|---|---|---|---|
| independent | ineq | 31.4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| independent | nt | 30.8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| independent | sums | 31.2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| sequential | ineq | 31.93 | 2 | 3 | 2.87 | 1 | 3 | 1 | 0 |
| sequential | nt | 31.4 | 1.6 | 1.6 | 1.6 | 0 | 1.6 | 0.67 | 0 |
| sequential | sums | 31.8 | 1.07 | 2.33 | 2.2 | 0.27 | 1.47 | 1.2 | 0.53 |

## Verified candidates by domain and size (golfed, llm + dependency groups; means over sets of per-set statistics)

| domain | size | verified | net_a_pos | net_c_pos | intro | group_saving | saving_c | targets_c | ext_pos | ext_retrieved |
|---|---|---|---|---|---|---|---|---|---|---|
| ineq | 32 | 8.8 | 0.166 | 0.222 | 55.8 | 13.2 | 25.7 | 1.593 | 0.23 | 1.645 |
| ineq | 64 | 19.6 | 0.156 | 0.208 | 65.1 | 17.3 | 31.2 | 2.406 | 0.729 | 2.812 |
| ineq | 128 | 41.2 | 0.176 | 0.372 | 64.4 | 19.3 | 45.5 | 3.467 | 1.608 | 4.817 |
| ineq | 256 | 93.6 | 0.204 | 0.39 | 66.1 | 18.2 | 47.2 | 3.858 | 1.963 | 6.182 |
| nt | 32 | 7.2 | 0.129 | 0.129 | 73.5 | 26.5 | 37.9 | 1.729 | 0.097 | 0.869 |
| nt | 64 | 16.2 | 0.249 | 0.325 | 60.1 | 26.6 | 39 | 2.014 | 0.409 | 1.488 |
| nt | 128 | 35.4 | 0.342 | 0.455 | 62 | 35.8 | 52.8 | 2.776 | 0.997 | 3.013 |
| nt | 256 | 85.4 | 0.324 | 0.452 | 63.3 | 26.4 | 50.8 | 3.113 | 1.318 | 3.947 |
| sums | 32 | 12.8 | 0.149 | 0.165 | 82.5 | -21.6 | 14.7 | 1.597 | 0.439 | 2.964 |
| sums | 64 | 24.6 | 0.1 | 0.206 | 84.8 | -0.9 | 20.7 | 1.779 | 0.52 | 3.989 |
| sums | 128 | 52 | 0.139 | 0.215 | 81.9 | 0.4 | 24.1 | 2.127 | 0.703 | 5.218 |
| sums | 256 | 97.4 | 0.137 | 0.254 | 84.6 | 5.3 | 23.5 | 2.788 | 1.152 | 6.284 |

## Candidates applied to three or more theorems (rule c, all runs)

| candidates_with_3+_targets | net_c<=0 | median_intro_cost_net<=0 | median_intro_cost_net>0 | median_saving_per_target_net<=0 | median_saving_per_target_net>0 |
|---|---|---|---|---|---|
| 1665 | 727 | 78 | 64.5 | 10.25 | 26 |

## Efficiency by size (golfed, independent)

| method | size | runs | groups | verified | adopted_c | targets_c | net_c | llm_tokens | cost_usd | net_per_1k_llm_tokens | net_per_hour_of_task_time | wall_seconds |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| dependency | 32 | 15 | 8 | 4.6 | 0.467 | 2.133 | 20.4 | 1.135e+05 | 1.477 | 0.19 | 71.4 | 372.4 |
| dependency | 64 | 15 | 16 | 10.13 | 2 | 8.2 | 87.13 | 2.903e+05 | 3.662 | 0.319 | 112.3 | 699.3 |
| dependency | 128 | 15 | 32 | 22.8 | 4.267 | 19.87 | 237 | 7.968e+05 | 9.199 | 0.365 | 133.7 | 1299 |
| dependency | 256 | 15 | 64 | 50.27 | 8.333 | 40.27 | 538.7 | 2.251e+06 | 22.31 | 0.265 | 118.6 | 4412 |
| llm | 32 | 15 | 5.067 | 5 | 1.067 | 2.867 | 29.53 | 9.682e+04 | 1.222 | 0.288 | 110 | 347 |
| llm | 64 | 15 | 10.27 | 10 | 2.133 | 6.467 | 83.33 | 2.243e+05 | 2.612 | 0.456 | 162.6 | 574.8 |
| llm | 128 | 15 | 20.33 | 20.07 | 5.933 | 22 | 320.1 | 5.678e+05 | 5.94 | 0.629 | 258.6 | 1096 |
| llm | 256 | 15 | 42.87 | 41.87 | 12.07 | 47.13 | 663.5 | 1.609e+06 | 14.2 | 0.437 | 219.2 | 4421 |

## Positive control (ctrl12: 4 families x 12 theorems + 6 others)

| method | n_groups | groups_verified | adopted_a | adopted_c | targets_c | ratio_a | ratio_c | cost_usd |
|---|---|---|---|---|---|---|---|---|
| antiunif | 14 | 13 | 3 | 4 | 47 | 0.02389 | 0.1383 | 3.104 |
| dep_sem | 14 | 14 | 2 | 1 | 12 | 0.01389 | 0.02611 | 4.389 |
| dep_syn | 14 | 13 | 2 | 4 | 47 | 0.02778 | 0.1644 | 4.233 |
| dependency | 14 | 13 | 2 | 4 | 47 | 0.025 | 0.1406 | 3.82 |
| llm | 12 | 12 | 2 | 4 | 45 | 0.01667 | 0.08611 | 3.272 |
| random | 14 | 7 | 1 | 2 | 25 | 0.00944 | 0.08389 | 1.875 |
| semantic | 14 | 13 | 2 | 4 | 48 | 0.03556 | 0.1567 | 3.818 |
| syntactic | 14 | 13 | 3 | 4 | 48 | 0.04444 | 0.1733 | 2.846 |

## Estimated cost by item (classification excluded)

| item | estimated_usd |
|---|---|
| statements + proofs | 86.31 |
| golf (pools, sequential libraries) | 128.1 |
| generalization search (incl. grouping, extension) | 1635 |
| golf after generalization | 10.61 |

## Totals of the search runs

| search_runs | groups | verified | final_check_failures | candidates_dropped_on_whole_library_c | llm_tokens_millions | task_hours |
|---|---|---|---|---|---|---|
| 404 | 5857 | 4370 | 0 | 63 | 144.7 | 401.9 |

