# Each full run

| date | commit | processor | programs that compile | Heather ÷ gcc -O2, in the middle | instructions for one item, where they changed |
|---|---|---|--:|--:|---|
| 2026-12-24 01:45 UTC | d344c2d67 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.02 | the first run |
| 2026-12-24 01:54 UTC | 493f883f5 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.08 | nothing |
| 2026-12-24 01:58 UTC | 3f2aa1b62 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.01 | nothing |
| 2026-12-24 02:13 UTC | c6a199d86 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 3.99 | nothing |
| 2026-12-24 03:29 UTC | aaa56536a | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 21 of 23 | 2.15 | sum 18.04 to 9.02; dot 24.04 to 12.02; prefix_sums compiles now; find_byte 36.00 to 12.00; count_bits 56.04 to 28.02; fnv1a 22.04 to 11.02; sha256_block compiles now; lower_bound 980.16 to 291.81; hash_probe 97.44 to 51.72; parse_decimal 1222.62 to 432.81; utf8_valid 150.12 to 36.64; bubble_pass 17.90 to 11.93; insertion_sort compiles now; quicksort compiles now; merge compiles now; sieve compiles now; matmul 34.31 to 23.70; add_big compiles now |
