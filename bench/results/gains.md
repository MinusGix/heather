# What each rule promises, and what it brings

Written by `scripts/race --gains`, 2026-12-24. For 30 programs, each of the rules that the optimizer used was left out in turn (`heather build --without=RULE`). The numbers are cycles for one round of the innermost loop, and positive if the rule helps. A bold one is more than the noise.

| Column | What it is |
| --- | --- |
| the line | what `--report` promises for the uses of this rule, added up |
| the round | what the model says of the whole round: its cost without the rule, less that with it. The model is a price for each operation now. Another one only has to give this number |
| measured | the same difference by the clock, with data in the first cache |
| ± | how sure that is: how far the best of the odd rounds is from the best of the even ones, for both programs together |
| instructions | how many instructions fewer a round has with the rule |

| Program | Without the rule | the line | the round | measured | ± | instructions |
| --- | --- | --: | --: | --: | --: | --: |
| lower_bound | `Standard::div_power` | 24 | 26 | **16.17** | 0.52 | 8.10 |
| kruskal | `Standard::sub_known` | 0 | 2 | 2.49 | 2.67 | 0.25 |
| kruskal | `Standard::mul_power` | 2 | 2 | 2.33 | 2.79 | -1.00 |
| utf8_valid | `Standard::sub_is_zero` | 0 | 0 | **2.22** | 0.11 | 3.58 |
| utf8_valid | `Standard::below_differs` | 0 | 0 | **1.85** | 0.13 | 1.79 |
| sieve | `Standard::below_the_rest` | 0 | 1 | **0.69** | 0.02 | 4.87 |
| kruskal | `Standard::above_zero` | 0 | 0 | 0.65 | 4.15 | -0.31 |
| kruskal | `Standard::add_add` | 0 | 0 | 0.49 | 3.83 | -0.47 |
| insertion_sort | `Standard::sub_known` | 0 | 2 | **0.28** | 0.05 | 2.01 |
| sha256_block | `Standard::mixed` | 0 | 0 | **0.27** | 0.07 | 2.00 |
| sha256_block | `Standard::and_shared` | 0 | 0 | **0.21** | 0.04 | 2.00 |
| base64 | `Standard::and_low` | 5 | 2 | 0.09 | 0.31 | 2.00 |
| sha256_block | `Stored` | 0 | 0 | 0.08 | 0.14 | 0.03 |
| levenshtein | `Standard::choose_zero` | 0 | 1 | 0.06 | 0.32 | 1.00 |
| heapsort | `Standard::sub_known` | 0 | 2 | 0.05 | 0.21 | 0.25 |
| add_big | `Standard::choose_one` | 4 | 4 | 0.05 | 0.12 | 1.01 |
| merge | `Standard::and_true` | 0 | 0 | 0.04 | 0.04 | 0.00 |
| checksum | `Standard::add_zero` | 0 | 0 | 0.03 | 0.02 | 0.06 |
| heapsort | `Standard::mul_power` | 2 | 2 | 0.03 | 0.26 | -1.00 |
| reverse | `Standard::div_power` | 0 | 0 | 0.01 | 0.02 | 0.02 |
| matmul | `Standard::mul_power` | 0 | 0 | -0.00 | 0.01 | -0.00 |
| parse_decimal | `Standard::above_zero` | 0 | 0 | -0.01 | 0.05 | 0.00 |
| base64 | `Standard::mul_power` | 2 | 2 | -0.01 | 0.01 | -1.01 |
| heapsort | `Standard::above_zero` | 0 | 0 | -0.09 | 0.29 | 0.00 |
| utf8_valid | `Standard::one_at_most` | 0 | 0 | -0.10 | 0.30 | 3.58 |
| parse_decimal | `Standard::below_differs` | 0 | 0 | -0.16 | 0.06 | 0.09 |
| quicksort | `Standard::above_zero` | 0 | 0 | -0.23 | 0.40 | 0.00 |
| insertion_sort | `Standard::above_zero` | 0 | 0 | -0.25 | 0.30 | 0.00 |
| heapsort | `Standard::add_add` | 0 | 0 | **-0.61** | 0.18 | -0.47 |

In 57 of 86 cases the code is the same without the rule.
