# Each full run

| date | commit | processor | programs that compile | Heather ÷ gcc -O2, in the middle | instructions for one item, where they changed |
|---|---|---|--:|--:|---|
| 2026-12-24 01:45 UTC | d344c2d67 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.02 | the first run |
| 2026-12-24 01:54 UTC | 493f883f5 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.08 | nothing |
| 2026-12-24 01:58 UTC | 3f2aa1b62 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 4.01 | nothing |
| 2026-12-24 02:13 UTC | c6a199d86 | Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors | 14 of 23 | 3.99 | nothing |
| 2026-12-24 04:50 UTC | 23cbfd8b1 | Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors | 14 of 23 | 4.09 | **dot 24.04 to 24.08**; **copy_bytes 8.02 to 8.22**; **reverse 6.55 to 6.57**; **find_byte 36.00 to 36.02**; **crc32 14.03 to 14.06**; **lower_bound 980.16 to 987.16**; **hash_probe 97.44 to 104.44**; **parse_decimal 1222.62 to 1229.62**; **utf8_valid 150.12 to 150.13**; **bubble_pass 17.90 to 17.95**; **matmul 34.31 to 35.00** |
