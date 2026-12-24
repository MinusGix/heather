# What each rule promises, and what it brings

Written by `scripts/race --gains`, 2026-12-24. For 28 programs, each of the rules that the optimizer used was left out in turn (`heather build --without=RULE`). The numbers are cycles for one round of the innermost loop, and positive if the rule helps. A bold one is more than the noise.

| Column | What it is |
| --- | --- |
| the line | what `--report` promises for the uses of this rule, added up |
| the round | what the model says of the whole round: its cost without the rule, less that with it. The model is a price for each operation now. Another one only has to give this number |
| measured | the same difference by the clock, with data in the first cache |
| ± | how sure that is: how far the best of the odd rounds is from the best of the even ones, for both programs together |
| instructions | how many instructions fewer a round has with the rule |

| Program | Without the rule | the line | the round | measured | ± | instructions |
| --- | --- | --: | --: | --: | --: | --: |
| lower_bound | `Standard::div_power` | 24 | 26 | **16.33** | 0.39 | 8.10 |
| utf8_valid | `Standard::sub_is_zero` | 0 | 0 | **2.78** | 0.38 | 3.58 |
| utf8_valid | `Standard::below_differs` | 0 | 0 | **2.40** | 0.14 | 1.79 |
| sieve | `Standard::below_the_rest` | 0 | 1 | **0.86** | 0.11 | 6.31 |
| utf8_valid | `Standard::one_at_most` | 0 | 0 | **0.81** | 0.11 | 4.47 |
| base64 | `Standard::and_low` | 5 | 2 | 0.62 | 0.49 | 2.00 |
| insertion_sort | `Standard::above_zero` | 0 | 0 | 0.35 | 0.22 | 1.01 |
| base64 | `Standard::mul_power` | 2 | 2 | 0.34 | 0.50 | -1.01 |
| heapsort | `Standard::sub_known` | 0 | 2 | 0.30 | 0.66 | 0.25 |
| add_big | `Standard::choose_one` | 4 | 4 | 0.26 | 0.32 | 3.00 |
| sha256_block | `Stored` | 0 | 0 | 0.17 | 0.12 | 0.03 |
| kruskal | `Standard::above_zero` | 0 | 0 | 0.12 | 0.08 | 0.56 |
| sha256_block | `Standard::and_shared` | 0 | 0 | 0.06 | 0.14 | 2.00 |
| parse_decimal | `Standard::above_zero` | 0 | 0 | 0.03 | 0.06 | 0.09 |
| heapsort | `Standard::mul_power` | 2 | 2 | 0.00 | 0.29 | -1.00 |
| reverse | `Standard::div_power` | 0 | 0 | -0.02 | 0.04 | 0.02 |
| insertion_sort | `Standard::sub_known` | 0 | 2 | -0.04 | 0.67 | 2.01 |
| matmul | `Standard::mul_power` | 0 | 0 | -0.05 | 0.09 | -0.00 |
| parse_decimal | `Standard::below_differs` | 0 | 0 | -0.19 | 0.11 | 0.09 |
| sha256_block | `Standard::mixed` | 0 | 0 | -0.43 | 0.66 | 2.00 |
| kruskal | `Standard::sub_known` | 0 | 2 | **-0.46** | 0.08 | 0.25 |
| levenshtein | `Standard::choose_zero` | 0 | 1 | -0.62 | 0.55 | 3.00 |
| kruskal | `Standard::mul_power` | 2 | 2 | -0.63 | 0.55 | -1.00 |
| quicksort | `Standard::above_zero` | 0 | 0 | -0.89 | 1.18 | 0.00 |
| heapsort | `Standard::above_zero` | 0 | 0 | -0.93 | 1.93 | 0.06 |
| heapsort | `Standard::add_add` | 0 | 0 | -1.32 | 1.41 | -0.47 |
| kruskal | `Standard::add_add` | 0 | 0 | -1.41 | 0.70 | -0.47 |

In 53 of 80 cases the code is the same without the rule.
