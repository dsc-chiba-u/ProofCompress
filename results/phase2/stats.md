## Libraries

| domain | size | sets | theorems | tokens_raw | tokens_golfed | golf_ratio | golf_ratio_sd |
|---|---|---|---|---|---|---|---|
| ineq | 32 | 5 | 31.4 | 3523 | 2308 | 0.3414 | 0.04357 |
| ineq | 64 | 5 | 62.4 | 6988 | 4696 | 0.3262 | 0.03233 |
| ineq | 128 | 5 | 125.6 | 1.385e+04 | 9635 | 0.3046 | 0.02945 |
| ineq | 256 | 5 | 252.6 | 2.713e+04 | 1.907e+04 | 0.297 | 0.01792 |
| nt | 32 | 5 | 30.8 | 3021 | 1860 | 0.3792 | 0.08757 |
| nt | 64 | 5 | 61.6 | 6251 | 3853 | 0.3826 | 0.05188 |
| nt | 128 | 5 | 123.6 | 1.264e+04 | 7750 | 0.3869 | 0.03437 |
| nt | 256 | 5 | 246.6 | 2.535e+04 | 1.56e+04 | 0.385 | 0.02024 |
| sums | 32 | 5 | 31.2 | 3769 | 2765 | 0.2666 | 0.06864 |
| sums | 64 | 5 | 61.8 | 7458 | 5405 | 0.2756 | 0.0501 |
| sums | 128 | 5 | 123.4 | 1.478e+04 | 1.045e+04 | 0.2925 | 0.03912 |
| sums | 256 | 5 | 248.4 | 2.89e+04 | 2.065e+04 | 0.2859 | 0.01955 |

## H1 scale (golfed library, extension, budget proportional to size)

| method | size | rule | sets | mean_% | sd_% | nt_% | sums_% | ineq_% |
|---|---|---|---|---|---|---|---|---|
| llm | 32 | a | 15 | 1.067 | 1.605 | 0.9186 | 0.8872 | 1.394 |
| llm | 32 | b | 15 | 1.091 | 1.591 | 0.9186 | 0.8872 | 1.466 |
| llm | 32 | c | 15 | 1.215 | 1.638 | 0.9186 | 1.112 | 1.616 |
| llm | 32 | c, first 8 groups | 15 | 1.215 | 1.638 | 0.9186 | 1.112 | 1.616 |
| llm | 64 | a | 15 | 1.447 | 1.707 | 2.508 | 1.219 | 0.6136 |
| llm | 64 | b | 15 | 1.442 | 1.71 | 2.582 | 1.223 | 0.5218 |
| llm | 64 | c | 15 | 1.843 | 2.171 | 3.354 | 1.444 | 0.7308 |
| llm | 64 | c, first 8 groups | 15 | 1.653 | 2.175 | 3.354 | 1.002 | 0.603 |
| llm | 128 | a | 15 | 1.952 | 1.183 | 3.202 | 1.366 | 1.287 |
| llm | 128 | b | 15 | 1.999 | 1.176 | 3.213 | 1.436 | 1.348 |
| llm | 128 | c | 15 | 3.533 | 2.089 | 5.507 | 2.734 | 2.356 |
| llm | 128 | c, first 8 groups | 15 | 1.897 | 1.598 | 3.055 | 2.003 | 0.6336 |
| llm | 256 | a | 15 | 2.023 | 1.479 | 3.696 | 1.1 | 1.272 |
| llm | 256 | b | 15 | 2.135 | 1.601 | 3.928 | 1.115 | 1.361 |
| llm | 256 | c | 15 | 3.795 | 2.254 | 6.345 | 1.976 | 3.065 |
| llm | 256 | c, first 8 groups | 15 | 1.276 | 0.8776 | 2.126 | 0.9192 | 0.783 |
| dependency | 32 | a | 15 | 0.5855 | 1.258 | 0.9068 | 0.6414 | 0.2082 |
| dependency | 32 | b | 15 | 0.5334 | 1.254 | 0.9068 | 0.6414 | 0.052 |
| dependency | 32 | c | 15 | 0.8676 | 1.761 | 1.379 | 1 | 0.223 |
| dependency | 32 | c, first 8 groups | 15 | 0.8676 | 1.761 | 1.379 | 1 | 0.223 |
| dependency | 64 | a | 15 | 1.136 | 1.642 | 2.002 | 1.003 | 0.4018 |
| dependency | 64 | b | 15 | 1.097 | 1.518 | 2.058 | 0.7328 | 0.501 |
| dependency | 64 | c | 15 | 1.893 | 1.559 | 2.536 | 1.931 | 1.211 |
| dependency | 64 | c, first 8 groups | 15 | 1.476 | 1.629 | 2.536 | 1.339 | 0.5518 |
| dependency | 128 | a | 15 | 1.129 | 1.073 | 2.26 | 0.736 | 0.3922 |
| dependency | 128 | b | 15 | 1.34 | 1.133 | 2.61 | 0.9088 | 0.5022 |
| dependency | 128 | c | 15 | 2.721 | 2.101 | 4.953 | 2.166 | 1.043 |
| dependency | 128 | c, first 8 groups | 15 | 1.594 | 1.749 | 3.46 | 0.926 | 0.3966 |
| dependency | 256 | a | 15 | 1.313 | 1.097 | 2.353 | 0.7774 | 0.8088 |
| dependency | 256 | b | 15 | 1.482 | 1.196 | 2.597 | 0.8662 | 0.9838 |
| dependency | 256 | c | 15 | 3.017 | 1.84 | 4.816 | 2.235 | 2.001 |
| dependency | 256 | c, first 8 groups | 15 | 0.4813 | 0.4273 | 0.7498 | 0.3298 | 0.3644 |

- **H1: net compression ratio (rule c, llm) at 256 vs 32 statements** (primary): 3.80 vs 1.22; mean difference +2.58 pt (95% CI +1.55 to +3.52), median +1.61; sets +/−: 13/2 of 15; Wilcoxon p = 0.00427; by domain: nt +5.43, sums +0.86, ineq +1.45
- **secondary: same, dependency groups**: 3.02 vs 0.87; mean difference +2.15 pt (95% CI +1.46 to +2.79), median +1.88; sets +/−: 14/1 of 15; Wilcoxon p = 0.00286; by domain: nt +3.44, sums +1.23, ineq +1.78
- **secondary: same, llm, fixed budget (first 8 groups)**: 1.28 vs 1.22; mean difference +0.06 pt (95% CI -0.93 to +0.86), median +0.15; sets +/−: 9/6 of 15; Wilcoxon p = 0.454; by domain: nt +1.21, sums -0.19, ineq -0.83
- **secondary: same, llm, pilot rule a (no selective derivation, no extension)**: 2.02 vs 1.07; mean difference +0.96 pt (95% CI +0.00 to +1.72), median +0.91; sets +/−: 11/4 of 15; Wilcoxon p = 0.0554; by domain: nt +2.78, sums +0.21, ineq -0.12
- **secondary: 64 vs 32 statements, llm**: 1.84 vs 1.22; mean difference +0.63 pt (95% CI -0.58 to +1.86), median +0.25; sets +/−: 9/5 of 15; Wilcoxon p = 0.245; by domain: nt +2.44, sums +0.33, ineq -0.89
- **secondary: 128 vs 32 statements, llm**: 3.53 vs 1.22; mean difference +2.32 pt (95% CI +1.06 to +3.52), median +2.75; sets +/−: 11/4 of 15; Wilcoxon p = 0.0125; by domain: nt +4.59, sums +1.62, ineq +0.74

Candidates (verified G), golfed library, llm and dependency groups pooled; means over sets:

| size | sets | verified_per_set | frac_net_a_pos | frac_net_c_pos | median_intro_cost | median_saving_per_target | ext_targets_per_G | targets_per_G_rule_c |
|---|---|---|---|---|---|---|---|---|
| 32 | 15 | 9.6 | 0.1484 | 0.1722 | 70.6 | 1.558 | 0.2554 | 1.639 |
| 64 | 15 | 20.13 | 0.1686 | 0.2463 | 70 | 5.286 | 0.5526 | 2.066 |
| 128 | 15 | 42.87 | 0.2189 | 0.3474 | 69.43 | 6.089 | 1.103 | 2.79 |
| 256 | 15 | 92.13 | 0.2215 | 0.3651 | 71.33 | 5.744 | 1.478 | 3.253 |

## H2 independent vs sequential (32 statements)

- **H2: net compression ratio after golf (rule c, llm): independent vs sequential** (primary): 1.22 vs 0.55; mean difference +0.67 pt (95% CI +0.02 to +1.44), median +0.19; sets +/−: 9/5 of 15; Wilcoxon p = 0.177; by domain: nt +0.02, sums +0.50, ineq +1.47
- **secondary: same, dependency groups**: 0.87 vs 0.91; mean difference -0.05 pt (95% CI -0.79 to +0.72), median -0.06; sets +/−: 4/8 of 15; Wilcoxon p = 0.695; by domain: nt +0.38, sums -0.23, ineq -0.28
- **secondary: generalization without golf (llm)**: 5.56 vs 4.33; mean difference +1.23 pt (95% CI -0.44 to +2.84), median +1.54; sets +/−: 11/4 of 15; Wilcoxon p = 0.0833; by domain: nt -0.30, sums +2.57, ineq +1.42
- **secondary: after golf, pilot rule a**: 1.07 vs 0.38; mean difference +0.69 pt (95% CI +0.09 to +1.47), median +0.19; sets +/−: 9/5 of 15; Wilcoxon p = 0.0736; by domain: nt +0.34, sums +0.45, ineq +1.27
- order dependence: SD of the ratio between the 3 presentation orders, mean over sets 0.58 pt; SD between independent sets 1.64 pt
- **secondary: generated size (tokens)**: 3437.87 vs 3440.16; mean difference -2.29 tokens (95% CI -121.58 to +117.56), median +32.00; sets +/−: 8/7 of 15; Wilcoxon p = 0.804; by domain: nt -78.27, sums -46.53, ineq +117.93
- **secondary: size after golf (tokens)**: 2311.07 vs 2348.07; mean difference -37.00 tokens (95% CI -90.53 to +15.16), median -32.33; sets +/−: 5/10 of 15; Wilcoxon p = 0.252; by domain: nt -58.07, sums -12.53, ineq -40.40
- **secondary: golf compression ratio**: 32.91 vs 31.83; mean difference +1.08 pt (95% CI -1.25 to +3.44), median +1.48; sets +/−: 9/6 of 15; Wilcoxon p = 0.359; by domain: nt +0.03, sums -0.19, ineq +3.39

## H3 domains (32 statements, golfed, llm, rule c)

- **H3 (primary)**: Kruskal–Wallis p = 0.934
| domain | mean | sd | min | max | n_positive | n |
|---|---|---|---|---|---|---|
| nt | 0.009186 | 0.01122 | 0 | 0.02163 | 3 | 5 |
| sums | 0.01112 | 0.01172 | 0 | 0.0272 | 4 | 5 |
| ineq | 0.01616 | 0.02538 | 0 | 0.06043 | 4 | 5 |

- secondary, golf ratio: nt 37.9%, sums 26.7%, ineq 34.1%; Kruskal–Wallis p = 0.075
- secondary, 64 statements: nt 3.35%, sums 1.44%, ineq 0.73%; Kruskal–Wallis p = 0.21
- secondary, 128 statements: nt 5.51%, sums 2.73%, ineq 2.36%; Kruskal–Wallis p = 0.0358
- secondary, 256 statements: nt 6.35%, sums 1.98%, ineq 3.06%; Kruskal–Wallis p = 0.00919

## H4 methods (32 statements, golfed, rule c, 8 groups)

- **H4 (primary)**: Friedman p = 0.0751 (15 sets)
| method | mean_net_tokens | sets_with_net>0 | mean_ratio_% | adopted_per_set | verified_per_set | cost_usd_per_set | net_per_1k_llm_tokens | dependency_minus_this | ci_low | ci_high | wilcoxon_p |
|---|---|---|---|---|---|---|---|---|---|---|---|
| random | 11.47 | 6 | 0.3745 | 0.4 | 1.933 | 0.9224 | 0.09141 | 8.933 | -9.868 | 29.4 | 0.1614 |
| syntactic | 23.4 | 10 | 1.112 | 0.8 | 3.8 | 1.563 | 0.2546 | -3 | -16.67 | 12.67 | 0.388 |
| dependency | 20.4 | 7 | 0.8676 | 0.4667 | 4.6 | 1.477 | 0.1905 | 0 | nan | nan | nan |
| llm | 29.53 | 11 | 1.215 | 1.067 | 5 | 1.222 | 0.2881 | -9.133 | -35.73 | 16.67 | 0.3737 |
| semantic | 33 | 8 | 1.346 | 0.6667 | 4.933 | 2.253 | 0.1955 | -12.6 | -36.73 | 10.4 | 0.2477 |
| antiunif | 5.933 | 5 | 0.2266 | 0.4 | 4.8 | 1.647 | 0.04481 | 14.47 | 0.4 | 34.07 | 0.1235 |
| dep_syn | 24.53 | 10 | 1.155 | 0.8 | 4.333 | 1.524 | 0.2798 | -4.133 | -16.27 | 9.2 | 0.3264 |
| dep_sem | 15.6 | 7 | 0.6717 | 0.6667 | 4.133 | 1.902 | 0.1401 | 4.8 | -12.4 | 23.13 | 0.8785 |

## H4 methods (128 statements, golfed, rule c, 32 groups)

- **secondary**: Friedman p = 0.0375 (6 sets)
| method | mean_net_tokens | sets_with_net>0 | mean_ratio_% | adopted_per_set | verified_per_set | cost_usd_per_set | net_per_1k_llm_tokens | dependency_minus_this | ci_low | ci_high | wilcoxon_p |
|---|---|---|---|---|---|---|---|---|---|---|---|
| random | 62.83 | 5 | 0.684 | 1.333 | 8.5 | 4.162 | 0.1913 | 180.2 | 137.8 | 222.5 | 0.03125 |
| syntactic | 195 | 6 | 2.365 | 4.333 | 22 | 9.31 | 0.2906 | 48 | -2.333 | 98.33 | 0.3125 |
| dependency | 243 | 6 | 2.964 | 4.833 | 22.33 | 8.698 | 0.4277 | 0 | nan | nan | nan |
| llm | 259 | 6 | 2.969 | 6 | 20.67 | 6.226 | 0.4682 | -16 | -84.67 | 52.67 | 1 |
| semantic | 241 | 6 | 2.979 | 4.5 | 20.33 | 10.22 | 0.3508 | 2 | -98.5 | 102.5 | 1 |
| antiunif | 150.3 | 6 | 1.732 | 3.5 | 20 | 7.734 | 0.2585 | 92.67 | 53.83 | 131.5 | 0.1562 |
| dep_syn | 244 | 6 | 2.882 | 3.833 | 22.33 | 9.611 | 0.3282 | -1 | -27.17 | 25.17 | 1 |
| dep_sem | 198.3 | 6 | 2.352 | 3 | 21.33 | 10.54 | 0.2511 | 44.67 | -45.83 | 135.2 | 1 |

## Primary tests with Holm correction

| hypothesis | p | p_holm |
|---|---|---|
| H1 | 0.004272 | 0.01709 |
| H4 | 0.07509 | 0.2253 |
| H2 | 0.1771 | 0.3542 |
| H3 | 0.9336 | 0.9336 |

## Golf and processing order (32 statements, llm groups, rule c)

| domain | generated | golf_only | golf_then_generalize | generalize_only | generalize_then_golf |
|---|---|---|---|---|---|
| ineq | 3523 | 2308 | 2267 | 3394 | 2398 |
| nt | 3021 | 1860 | 1843 | 2815 | 1947 |
| sums | 3769 | 2765 | 2735 | 3523 | 2829 |

- **exploratory: total compression, golf→generalize vs generalize→golf**: 33.76 vs 30.60; mean difference +3.16 pt (95% CI +1.35 to +5.25), median +2.11; sets +/−: 12/3 of 15; Wilcoxon p = 0.00537; by domain: nt +3.39, sums +2.65, ineq +3.45
- **exploratory: gain from generalization, without golf vs after golf**: 5.56 vs 1.22; mean difference +4.35 pt (95% CI +2.80 to +5.86), median +4.35; sets +/−: 14/1 of 15; Wilcoxon p = 0.000854; by domain: nt +5.69, sums +5.44, ineq +1.91
- **exploratory: total compression, generalize→golf vs golf only**: 30.60 vs 32.90; mean difference -2.31 pt (95% CI -4.31 to -0.56), median -2.01; sets +/−: 3/12 of 15; Wilcoxon p = 0.0256; by domain: nt -2.75, sums -1.81, ineq -2.37

