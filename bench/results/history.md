# Each full run

| date | commit | processor | programs that compile | Heather ÷ gcc -O2, in the middle | instructions for one item, where they changed |
|---|---|---|--:|--:|---|
| 2026-12-24 01:45 UTC | d344c2d67 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.02 | the first run |
| 2026-12-24 01:54 UTC | 493f883f5 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.08 | nothing |
| 2026-12-24 01:58 UTC | 3f2aa1b62 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.01 | nothing |
| 2026-12-24 02:13 UTC | c6a199d86 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 3.99 | nothing |
| 2026-12-24 03:38 UTC | ce01dc36a | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 14 of 23 | 1.79 | sum 18.04 to 7.02; dot 24.04 to 10.07; prefix_sums compiles now; copy_bytes 8.02 to 6.18; reverse 6.55 to 5.06; find_byte 36.00 to 7.03; count_bits 56.04 to 26.02; fnv1a 22.04 to 9.02; crc32 14.03 to 11.06; lower_bound 980.16 to 156.91; hash_probe 97.44 to 40.81; parse_decimal 1222.62 to 842.88; **utf8_valid is refused now**; bubble_pass 17.90 to 11.97; matmul 34.31 to 17.36 |
| 2026-12-24 04:25 UTC | ce01dc36a with changes | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 15 of 23 | 1.87 | parse_decimal 842.88 to 605.08; utf8_valid compiles now |
| 2026-12-24 04:33 UTC | 0d0b992e7 | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 15 of 23 | 1.87 | nothing |
