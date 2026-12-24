# Each full run

| date | commit | processor | programs that compile | Heather ÷ gcc -O2, in the middle | instructions for one item, where they changed |
|---|---|---|--:|--:|---|
| 2026-12-24 01:45 UTC | d344c2d67 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.02 | the first run |
| 2026-12-24 01:54 UTC | 493f883f5 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.08 | nothing |
| 2026-12-24 01:58 UTC | 3f2aa1b62 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.01 | nothing |
| 2026-12-24 02:13 UTC | c6a199d86 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 3.99 | nothing |
| 2026-12-24 04:50 UTC | 23cbfd8b1 | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 14 of 23 | 4.09 | **dot 24.04 to 24.08**; **copy_bytes 8.02 to 8.22**; **reverse 6.55 to 6.57**; **find_byte 36.00 to 36.02**; **crc32 14.03 to 14.06**; **lower_bound 980.16 to 987.16**; **hash_probe 97.44 to 104.44**; **parse_decimal 1222.62 to 1229.62**; **utf8_valid 150.12 to 150.13**; **bubble_pass 17.90 to 17.95**; **matmul 34.31 to 35.00** |
| 2026-12-24 05:18 UTC | d72afa70e with changes | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 15 of 23 | 1.89 | sum 18.04 to 7.02; dot 24.08 to 10.07; prefix_sums compiles now; copy_bytes 8.22 to 6.19; reverse 6.57 to 5.06; find_byte 36.02 to 7.03; count_bits 56.04 to 26.02; fnv1a 22.04 to 9.02; crc32 14.06 to 11.06; lower_bound 987.16 to 156.91; hash_probe 104.44 to 40.81; parse_decimal 1229.62 to 605.08; utf8_valid 150.13 to 38.25; bubble_pass 17.95 to 11.97; matmul 35.00 to 17.36 |
| 2026-12-24 05:50 UTC | 9588fd5bc | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 16 of 23 | 1.75 | crc32 11.06 to 11.03; base64 compiles now; matmul 17.36 to 13.36 |
| 2026-12-24 06:38 UTC | 74d79f5b5 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 24 of 24 | 1.59 | sha256_block compiles now; parse_decimal 605.08 to 309.52; utf8_valid 38.25 to 30.36; **base64 14.79 to 14.88**; insertion_sort compiles now; quicksort compiles now; heapsort compiles now; merge compiles now; sieve compiles now; levenshtein compiles now; add_big compiles now |
| 2026-12-24 07:06 UTC | 74d79f5b5 with changes | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 24 of 24 | 1.58 | nothing |
