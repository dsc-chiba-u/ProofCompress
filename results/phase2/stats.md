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
| dependency | 32 | a | 15 | 0.5855 | 1.258 | 0.9068 | 0.6414 | 0.2082 |
| dependency | 32 | b | 15 | 0.5334 | 1.254 | 0.9068 | 0.6414 | 0.052 |
| dependency | 32 | c | 15 | 0.8676 | 1.761 | 1.379 | 1 | 0.223 |
| dependency | 32 | c, first 8 groups | 15 | 0.8676 | 1.761 | 1.379 | 1 | 0.223 |


Candidates (verified G), golfed library, llm and dependency groups pooled; means over sets:

| size | sets | verified_per_set | frac_net_a_pos | frac_net_c_pos | median_intro_cost | median_saving_per_target | ext_targets_per_G | targets_per_G_rule_c |
|---|---|---|---|---|---|---|---|---|
| 32 | 15 | 9.6 | 0.1484 | 0.1722 | 70.6 | 1.558 | 0.2554 | 1.639 |

## H2 independent vs sequential (32 statements)

- **H2: net compression ratio after golf (rule c, llm): independent vs sequential** (primary): 1.22 vs 0.55; mean difference +0.67 pt (95% CI +0.03 to +1.46), median +0.19; sets +/−: 9/5 of 15; Wilcoxon p = 0.177; by domain: nt +0.02, sums +0.50, ineq +1.47
- **secondary: same, dependency groups**: 0.87 vs 0.91; mean difference -0.05 pt (95% CI -0.80 to +0.72), median -0.06; sets +/−: 4/8 of 15; Wilcoxon p = 0.695; by domain: nt +0.38, sums -0.23, ineq -0.28
- **secondary: generalization without golf (llm)**: 5.56 vs 4.33; mean difference +1.23 pt (95% CI -0.47 to +2.88), median +1.54; sets +/−: 11/4 of 15; Wilcoxon p = 0.0833; by domain: nt -0.30, sums +2.57, ineq +1.42
- **secondary: after golf, pilot rule a**: 1.07 vs 0.38; mean difference +0.69 pt (95% CI +0.09 to +1.49), median +0.19; sets +/−: 9/5 of 15; Wilcoxon p = 0.0736; by domain: nt +0.34, sums +0.45, ineq +1.27
- order dependence: SD of the ratio between the 3 presentation orders, mean over sets 0.58 pt; SD between independent sets 1.64 pt
- **secondary: generated size (tokens)**: 3437.87 vs 3440.16; mean difference -2.29 tokens (95% CI -120.47 to +118.71), median +32.00; sets +/−: 8/7 of 15; Wilcoxon p = 0.804; by domain: nt -78.27, sums -46.53, ineq +117.93
- **secondary: size after golf (tokens)**: 2311.07 vs 2348.07; mean difference -37.00 tokens (95% CI -90.05 to +15.93), median -32.33; sets +/−: 5/10 of 15; Wilcoxon p = 0.252; by domain: nt -58.07, sums -12.53, ineq -40.40
- **secondary: golf compression ratio**: 32.91 vs 31.83; mean difference +1.08 pt (95% CI -1.26 to +3.45), median +1.48; sets +/−: 9/6 of 15; Wilcoxon p = 0.359; by domain: nt +0.03, sums -0.19, ineq +3.39

## H3 domains (32 statements, golfed, llm, rule c)

- **H3 (primary)**: Kruskal–Wallis p = 0.934
| domain | mean | sd | min | max | n_positive | n |
|---|---|---|---|---|---|---|
| nt | 0.009186 | 0.01122 | 0 | 0.02163 | 3 | 5 |
| sums | 0.01112 | 0.01172 | 0 | 0.0272 | 4 | 5 |
| ineq | 0.01616 | 0.02538 | 0 | 0.06043 | 4 | 5 |

- secondary, golf ratio: nt 37.9%, sums 26.7%, ineq 34.1%; Kruskal–Wallis p = 0.075

## H4 methods (32 statements, golfed, rule c, 8 groups)

- **H4 (primary)**: Friedman p = 0.0751 (15 sets)
| method | mean_net_tokens | sets_with_net>0 | mean_ratio_% | adopted_per_set | verified_per_set | cost_usd_per_set | net_per_1k_llm_tokens | dependency_minus_this | ci_low | ci_high | wilcoxon_p |
|---|---|---|---|---|---|---|---|---|---|---|---|
| random | 11.47 | 6 | 0.3745 | 0.4 | 1.933 | 0.9224 | 0.09141 | 8.933 | -9.733 | 30.07 | 0.1614 |
| syntactic | 23.4 | 10 | 1.112 | 0.8 | 3.8 | 1.563 | 0.2546 | -3 | -16.73 | 13 | 0.388 |
| dependency | 20.4 | 7 | 0.8676 | 0.4667 | 4.6 | 1.477 | 0.1905 | 0 | nan | nan | nan |
| llm | 29.53 | 11 | 1.215 | 1.067 | 5 | 1.222 | 0.2881 | -9.133 | -35.67 | 16 | 0.3737 |
| semantic | 33 | 8 | 1.346 | 0.6667 | 4.933 | 2.253 | 0.1955 | -12.6 | -35.8 | 10.27 | 0.2477 |
| antiunif | 5.933 | 5 | 0.2266 | 0.4 | 4.8 | 1.647 | 0.04481 | 14.47 | 0.3333 | 33.6 | 0.1235 |
| dep_syn | 24.53 | 10 | 1.155 | 0.8 | 4.333 | 1.524 | 0.2798 | -4.133 | -16.33 | 9.2 | 0.3264 |
| dep_sem | 15.6 | 7 | 0.6717 | 0.6667 | 4.133 | 1.902 | 0.1401 | 4.8 | -12.33 | 22.93 | 0.8785 |

## Primary tests with Holm correction

| hypothesis | p | p_holm |
|---|---|---|
| H4 | 0.07509 | 0.2253 |
| H2 | 0.1771 | 0.3542 |
| H3 | 0.9336 | 0.9336 |

## Golf and processing order (32 statements, llm groups, rule c)

| domain | generated | golf_only | golf_then_generalize | generalize_only | generalize_then_golf |
|---|---|---|---|---|---|
| ineq | 3523 | 2308 | 2267 | 3394 | 2398 |
| nt | 3021 | 1860 | 1843 | 2815 | 1947 |
| sums | 3769 | 2765 | 2735 | 3523 | 2829 |

- **exploratory: total compression, golf→generalize vs generalize→golf**: 33.76 vs 30.60; mean difference +3.16 pt (95% CI +1.35 to +5.28), median +2.11; sets +/−: 12/3 of 15; Wilcoxon p = 0.00537; by domain: nt +3.39, sums +2.65, ineq +3.45
- **exploratory: gain from generalization, without golf vs after golf**: 5.56 vs 1.22; mean difference +4.35 pt (95% CI +2.83 to +5.90), median +4.35; sets +/−: 14/1 of 15; Wilcoxon p = 0.000854; by domain: nt +5.69, sums +5.44, ineq +1.91
- **exploratory: total compression, generalize→golf vs golf only**: 30.60 vs 32.90; mean difference -2.31 pt (95% CI -4.23 to -0.59), median -2.01; sets +/−: 3/12 of 15; Wilcoxon p = 0.0256; by domain: nt -2.75, sums -1.81, ineq -2.37

