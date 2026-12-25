# What each rule promises, and what it brings

Written by `scripts/race --gains`, 2026-12-25. For 40 programs, each of the rules that the optimizer used was left out in turn (`heather build --without=RULE`). The numbers are cycles for one round of the innermost loop, and positive if the rule helps. A bold one is more than the noise.

| Column | What it is |
| --- | --- |
| the line | what `--report` promises for the uses of this rule, added up |
| the round | what the model says of the whole round: its cost without the rule, less that with it. The model is a price for each operation now. Another one only has to give this number |
| measured | the same difference by the clock, with data in the first cache, and the middle of four places for the code |
| ± | how much of that can be where the code lies: a quarter of the way from its best place to its worst, for both programs together |
| instructions | how many instructions fewer a round has with the rule |

| Program | Without the rule | the line | the round | measured | ± | instructions |
| --- | --- | --: | --: | --: | --: | --: |
| lower_bound | `Standard::div_power` | 24 | 26 | **17.18** | 0.42 | 4.47 |
| utf8_valid | `Standard::sub_is_zero` | 0 | 0 | **2.91** | 0.46 | 3.58 |
| utf8_valid | `Standard::below_differs` | 0 | 0 | **2.72** | 0.37 | 1.79 |
| automaton | `Standard::mul_power` | 0 | 2 | **1.71** | 0.15 | -0.00 |
| sieve | `Standard::below_the_rest` | 0 | 1 | **0.57** | 0.17 | 4.87 |
| matmul | `Standard::mul_power` | 0 | 0 | 0.56 | 0.45 | -0.00 |
| utf8_valid | `Standard::one_at_most` | 0 | 0 | 0.54 | 0.55 | 3.58 |
| quicksort | `Standard::above_zero` | 0 | 0 | 0.43 | 0.78 | 0.00 |
| kruskal | `Standard::add_sub_known` | 0 | 0 | 0.40 | 1.19 | 0.00 |
| base64 | `Standard::and_low` | 0 | 2 | 0.32 | 0.19 | 2.00 |
| sha256_block | `Standard::mixed` | 0 | 0 | 0.25 | 0.14 | 2.00 |
| sha256_block | `Standard::and_shared` | 0 | 0 | 0.25 | 0.12 | 2.00 |
| count_words | `Standard::mul_power` | 0 | 2 | 0.21 | 0.75 | -0.01 |
| add_big | `Standard::choose_one` | 0 | 4 | 0.19 | 0.13 | 1.01 |
| queens | `Standard::add_zero` | 0 | 0 | 0.18 | 0.26 | 0.00 |
| sha256_block | `Stored` | 0 | 0 | 0.17 | 0.25 | 0.03 |
| levenshtein | `Standard::choose_zero` | 0 | 1 | 0.12 | 0.05 | 1.00 |
| insertion_sort | `Standard::sub_known` | 0 | 2 | 0.09 | 0.14 | 2.01 |
| lz4 | `Standard::and_false` | 0 | 0 | 0.04 | 0.52 | 0.00 |
| interpreter | `Standard::above_zero` | 0 | 0 | 0.03 | 0.52 | 0.00 |
| merge | `Standard::and_true` | 0 | 0 | 0.02 | 0.27 | 0.00 |
| sum_in_lanes | `Standard::add_zero` | 0 | 0 | 0.02 | 0.03 | 0.03 |
| find_word | `Standard::below_differs` | 0 | 0 | 0.01 | 0.03 | 2.51 |
| checksum | `Standard::add_zero` | 0 | 0 | 0.00 | 0.03 | 0.06 |
| reverse | `Standard::div_power` | 0 | 0 | 0.00 | 0.03 | 0.02 |
| base64 | `Standard::mul_power` | 0 | 2 | 0.00 | 0.21 | -1.01 |
| dot_in_lanes | `Standard::add_zero` | 0 | 0 | -0.00 | 0.04 | 0.03 |
| insertion_sort | `Standard::above_zero` | 0 | 0 | -0.01 | 0.15 | 0.00 |
| heapsort | `Standard::above_zero` | 0 | 0 | -0.03 | 0.91 | -0.08 |
| parse_decimal | `Standard::above_zero` | 0 | 0 | -0.03 | 0.74 | 0.00 |
| count_words | `Standard::and_false` | 0 | 0 | -0.10 | 0.77 | 0.00 |
| json_scan | `Standard::or_false` | 0 | 4 | -0.11 | 0.97 | 4.05 |
| kruskal | `Standard::mul_power` | 0 | 2 | -0.29 | 0.96 | -1.22 |
| lz4 | `Standard::above_zero` | 0 | 0 | -0.29 | 0.60 | 0.00 |
| parse_decimal | `Standard::below_differs` | 0 | 0 | -0.32 | 0.64 | 0.09 |
| kruskal | `Standard::sub_known` | 0 | 0 | -0.41 | 1.08 | 0.30 |
| heapsort | `Standard::one_at_most` | 0 | 0 | -0.47 | 0.80 | -0.00 |
| heapsort | `Standard::add_sub_known` | 0 | 0 | -0.57 | 0.83 | 0.00 |
| heapsort | `Standard::sub_known` | 0 | 0 | -0.75 | 1.37 | 0.31 |
| kruskal | `Standard::at_most_the_rest` | 0 | 0 | -0.77 | 0.82 | -0.00 |
| kruskal | `Standard::one_at_most` | 0 | 0 | -0.98 | 0.81 | -0.00 |
| kruskal | `Standard::above_zero` | 0 | 0 | -0.98 | 0.96 | -0.46 |
| kruskal | `Standard::add_add` | 0 | 0 | -1.06 | 0.66 | -0.57 |
| heapsort | `Standard::mul_power` | 0 | 2 | -1.30 | 0.98 | -1.22 |
| heapsort | `Standard::at_most_the_rest` | 0 | 0 | -1.51 | 1.10 | -0.00 |
| heapsort | `Standard::add_add` | 0 | 0 | **-1.85** | 0.82 | -0.57 |

In 92 of 138 cases the code is the same without the rule.
