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
| lower_bound | `Standard::div_power` | 24 | 26 | **16.36** | 0.40 | 8.10 |
| quicksort | `Standard::at_most_self` | 0 | 4 | **2.94** | 0.45 | 5.24 |
| utf8_valid | `Standard::sub_is_zero` | 0 | 0 | **2.09** | 0.12 | 3.58 |
| utf8_valid | `Standard::below_differs` | 0 | 0 | **1.83** | 0.08 | 1.79 |
| insertion_sort | `Standard::sub_known` | 0 | 2 | 0.83 | 0.40 | 2.01 |
| insertion_sort | `Standard::at_most_self` | 0 | 2 | 0.79 | 0.41 | 2.01 |
| add_big | `Standard::choose_one` | 0 | 4 | 0.59 | 0.64 | 1.01 |
| hash_probe | `Standard::and_true` | 0 | -1 | 0.58 | 0.64 | 0.00 |
| sieve | `Standard::below_the_rest` | 0 | 1 | **0.54** | 0.19 | 4.87 |
| insertion_sort | `Standard::above_zero` | 0 | 0 | 0.43 | 0.48 | 0.00 |
| kruskal | `Standard::sub_known` | 0 | 2 | 0.20 | 0.83 | 0.25 |
| checksum | `Standard::add_zero` | 0 | 0 | **0.18** | 0.06 | 0.06 |
| sha256_block | `Stored` | 0 | 0 | **0.16** | 0.01 | 0.03 |
| sha256_block | `Standard::and_shared` | 0 | 0 | **0.12** | 0.03 | 2.00 |
| quicksort | `Standard::above_zero` | 0 | 0 | 0.07 | 0.25 | 0.00 |
| heapsort | `Standard::at_most_self` | 0 | 2 | 0.06 | 0.22 | 0.25 |
| levenshtein | `Standard::choose_zero` | 0 | 1 | 0.04 | 0.05 | 1.00 |
| utf8_valid | `Standard::one_at_most` | 0 | 0 | 0.03 | 0.08 | 3.58 |
| reverse | `Standard::div_power` | 0 | 0 | 0.02 | 0.03 | 0.02 |
| base64 | `Standard::mul_power` | 0 | 2 | -0.02 | 0.06 | -1.01 |
| matmul | `Standard::mul_power` | 0 | 0 | -0.02 | 0.01 | -0.00 |
| sha256_block | `Standard::mixed` | 0 | 0 | -0.06 | 0.27 | 2.00 |
| heapsort | `Standard::above_zero` | 0 | 0 | -0.07 | 0.12 | 0.00 |
| parse_decimal | `Standard::above_zero` | 0 | 0 | -0.15 | 0.17 | 0.00 |
| parse_decimal | `Standard::below_differs` | 0 | 0 | -0.20 | 0.08 | 0.09 |
| merge | `Standard::and_true` | 0 | 0 | -0.21 | 0.23 | 0.00 |
| kruskal | `Standard::at_most_self` | 0 | 2 | -0.38 | 1.49 | 0.25 |
| base64 | `Standard::and_low` | 0 | 2 | -0.54 | 0.97 | 2.00 |
| kruskal | `Standard::above_zero` | 0 | 0 | -0.55 | 1.36 | -0.31 |
| kruskal | `Standard::add_add` | 0 | 0 | -0.56 | 0.95 | -0.47 |
| lower_bound | `Standard::at_most_self` | 0 | 2 | **-0.59** | 0.22 | 2.10 |
| heapsort | `Standard::mul_power` | 0 | 2 | -0.88 | 0.95 | -1.00 |
| heapsort | `Standard::sub_known` | 0 | 2 | -1.40 | 1.52 | 0.25 |
| heapsort | `Standard::add_add` | 0 | 0 | -2.68 | 2.03 | -0.47 |

In 101 of 136 cases the code is the same without the rule.
Without it, these don't compile: kruskal (`Standard::mul_power`).
