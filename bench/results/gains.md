# What each rule promises, and what it brings

Written by `scripts/race --gains`, 2026-12-24. For 27 programs, each of the rules that the optimizer used was left out in turn (`heather build --without=RULE`). The numbers are cycles for one round of the innermost loop, and positive if the rule helps. A bold one is more than the noise.

| Column | What it is |
| --- | --- |
| the line | what `--report` promises for the uses of this rule, added up |
| the round | what the model says of the whole round: its cost without the rule, less that with it. The model is a price for each operation now. Another one only has to give this number |
| measured | the same difference by the clock, with data in the first cache |
| ± | how sure that is: how far the best of the odd rounds is from the best of the even ones, for both programs together |
| instructions | how many instructions fewer a round has with the rule |

| Program | Without the rule | the line | the round | measured | ± | instructions |
| --- | --- | --: | --: | --: | --: | --: |
| lower_bound | `Standard::div_power` | 24 | 26 | **16.96** | 0.76 | 7.59 |
| utf8_valid | `Standard::sub_is_zero` | 0 | 0 | **2.79** | 0.34 | 3.58 |
| utf8_valid | `Standard::below_differs` | 0 | 0 | **2.44** | 0.25 | 1.79 |
| kruskal | `Standard::sub_known` | 0 | 2 | 1.49 | 1.71 | 0.25 |
| kruskal | `Standard::mul_power` | 2 | 2 | 1.38 | 1.79 | -1.00 |
| utf8_valid | `Standard::one_at_most` | 0 | 0 | **0.88** | 0.27 | 4.47 |
| sha256_block | `Standard::and_shared` | 0 | 0 | 0.73 | 0.54 | 1.00 |
| parse_decimal | `Standard::below_differs` | 0 | 0 | **0.72** | 0.22 | 0.09 |
| sieve | `Standard::below_the_rest` | 0 | 1 | **0.65** | 0.14 | 6.31 |
| sha256_block | `Standard::mixed` | 0 | 0 | 0.39 | 0.51 | 0.00 |
| insertion_sort | `Standard::sub_known` | 0 | 2 | **0.37** | 0.03 | 2.01 |
| heapsort | `Standard::above_zero` | 0 | 0 | 0.34 | 0.39 | 0.06 |
| insertion_sort | `Standard::above_zero` | 0 | 0 | **0.26** | 0.07 | 1.01 |
| add_big | `Standard::choose_one` | 4 | 4 | 0.19 | 0.18 | 4.00 |
| reverse | `Standard::div_power` | 0 | 0 | 0.16 | 0.77 | 0.02 |
| kruskal | `Standard::above_zero` | 0 | 0 | 0.11 | 2.62 | 0.56 |
| levenshtein | `Standard::choose_zero` | 0 | 1 | 0.04 | 0.33 | 3.00 |
| quicksort | `Standard::above_zero` | 0 | 0 | -0.04 | 0.44 | 0.00 |
| matmul | `Standard::mul_power` | 0 | 0 | -0.07 | 0.06 | -0.00 |
| sha256_block | `Stored` | 0 | 0 | -0.07 | 1.12 | -4.00 |
| base64 | `Standard::and_low` | 5 | 2 | -0.13 | 0.26 | 2.00 |
| kruskal | `Standard::add_add` | 0 | 0 | -0.18 | 2.24 | -0.47 |
| parse_decimal | `Standard::above_zero` | 0 | 0 | -0.18 | 0.37 | 0.09 |
| heapsort | `Standard::sub_known` | 0 | 2 | -0.44 | 0.89 | 0.25 |
| base64 | `Standard::mul_power` | 2 | 2 | -0.45 | 0.29 | -1.01 |
| heapsort | `Standard::mul_power` | 2 | 2 | -1.37 | 1.51 | -1.00 |
| heapsort | `Standard::add_add` | 0 | 0 | -1.96 | 1.84 | -0.47 |

In 49 of 76 cases the code is the same without the rule.
