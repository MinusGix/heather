# The model next to the processor

Written by `scripts/clock --write`. [What this is](README.md).

Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors. The times are from the race of 2026-12-24 17:54 UTC.

The numbers are cycles for one item, with data that fits in the first cache. **real** is the race, **replay** the model in
[clock.rs](clock.rs), and **small** the function in [processor.hthr](../../lib/std/cost/processor.hthr). That one only sees the loop with
the most rounds, and has no number where less than half of the instructions are in it.

| program | Heather: real | replay | small | gcc -O2: real | replay | small | rustc -O: real | replay |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| [sum](../results/sum.md) | 1.02 | 1.01 | 1.00 | 1.02 | 1.01 | 1.00 | 0.38 | 0.34 |
| [checksum](../results/checksum.md) | 0.15 | 0.14 | 0.13 | 1.02 | 1.01 | 1.00 | 0.18 | 0.14 |
| [checksum_by_hand](../results/checksum_by_hand.md) | 0.15 | 0.13 | 0.11 | 1.02 | 1.01 | 1.00 | 0.18 | 0.14 |
| [xor_into](../results/xor_into.md) | 0.06 | 0.05 | 0.05 | 1.13 | 1.00 | 0.83 | 0.06 | 0.06 |
| [dot](../results/dot.md) | 1.03 | 1.01 | 1.00 | 1.02 | 1.01 | 1.00 | 0.73 | 0.69 |
| [prefix_sums](../results/prefix_sums.md) | 1.02 | 1.01 | 1.00 | 1.01 | 1.01 | 1.00 | 1.02 | 1.00 |
| [copy_bytes](../results/copy_bytes.md) | 0.67 | 0.67 | 0.66 | 0.02 | 0.02 |  | 0.02 | 0.02 |
| [copy](../results/copy.md) | 0.02 | 0.02 |  | 0.02 | 0.02 |  | 0.02 | 0.02 |
| [reverse](../results/reverse.md) | 1.01 | 1.00 | 0.58 | 1.01 | 1.00 | 0.58 | 1.01 | 1.00 |
| [find_byte](../results/find_byte.md) | 1.01 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 | 0.98 | 1.00 |
| [find_in_lanes](../results/find_in_lanes.md) | 0.06 | 0.05 | 0.04 | 1.01 | 1.00 | 1.00 | 1.01 | 1.00 |
| [count_bits](../results/count_bits.md) | 3.87 | 3.85 | 3.83 | 4.58 | 5.02 | 4.83 | 2.14 | 2.01 |
| [fnv1a](../results/fnv1a.md) | 4.00 | 4.00 | 4.00 | 4.00 | 4.00 | 4.00 | 4.00 | 4.00 |
| [crc32](../results/crc32.md) | 8.01 | 8.00 | 8.00 | 8.02 | 8.00 | 8.00 | 8.01 | 8.00 |
| [sha256_block](../results/sha256_block.md) | 13.25 | 11.67 | 8.00 | 11.43 | 9.90 | 7.22 | 12.71 | 10.50 |
| [lower_bound](../results/lower_bound.md) | 213.58 | 207.98 | 217.22 | 228.78 | 214.54 | 218.40 | 207.60 | 193.91 |
| [hash_probe](../results/hash_probe.md) | 48.75 | 49.98 | 35.06 | 44.28 | 44.98 |  | 45.26 | 46.11 |
| [parse_decimal](../results/parse_decimal.md) | 47.43 | 43.53 | 38.19 | 33.38 | 35.73 | 38.17 | 24.25 | 35.57 |
| [utf8_valid](../results/utf8_valid.md) | 1.80 | 2.30 | 0.88 | 2.05 | 1.80 | 0.80 | 1.86 | 1.78 |
| [base64](../results/base64.md) | 2.07 | 2.11 | 2.11 | 1.96 | 2.00 | 2.00 | 1.33 | 1.45 |
| [bubble_pass](../results/bubble_pass.md) | 1.65 | 1.76 | 1.66 | 1.29 | 1.24 | 1.16 | 5.03 | 5.03 |
| [insertion_sort](../results/insertion_sort.md) | 47.47 | 50.05 | 39.77 | 43.16 | 48.05 | 41.36 | 49.12 | 48.91 |
| [quicksort](../results/quicksort.md) | 180.22 | 178.79 | 152.74 | 144.71 | 155.67 | 135.50 | 143.09 | 147.52 |
| [heapsort](../results/heapsort.md) | 221.74 | 204.82 | 225.79 | 219.15 | 205.19 | 178.59 | 194.99 | 173.41 |
| [kruskal](../results/kruskal.md) | 250.61 | 238.56 | 181.16 | 234.79 | 229.12 | 156.51 | 211.23 | 195.12 |
| [merge](../results/merge.md) | 2.85 | 3.51 | 1.48 | 2.20 | 3.40 | 1.58 | 3.06 | 4.51 |
| [sieve](../results/sieve.md) | 1.34 | 1.45 | 0.92 | 1.82 | 1.84 | 1.75 | 1.86 | 1.84 |
| [matmul](../results/matmul.md) | 1.40 | 1.65 | 1.33 | 0.80 | 0.75 | 0.62 | 0.69 | 0.68 |
| [levenshtein](../results/levenshtein.md) | 4.65 | 4.47 | 5.00 | 6.58 | 6.45 | 7.00 | 3.51 | 3.05 |
| [add_big](../results/add_big.md) | 4.10 | 4.04 | 4.00 | 4.09 | 4.01 | 4.00 | 3.59 | 3.51 |

**The replay:** 90 versions, off by a factor of 1.08 in the middle, and 66 by less than a tenth.
Two that differ by more than a tenth are in the right order:
- two versions of a program: 50 of 52
- two programs of ours: 413 of 414

**The small model:** 56 versions, off by a factor of 1.18 in the middle, and 32 by less than a tenth.
Two that differ by more than a tenth are in the right order:
- two versions of a program: 12 of 14
- two programs of ours: 369 of 385

## Short loops

Each shows one property of the processor. [snippets.txt](snippets.txt) has their instructions. A last column stands where the two differ by more than a tenth.

| | model | processor | |
|---|--:|--:|--:|
| **chains** | | | |
| add r,r | 1.00 | 1.00 | |
| add r,1 | 0.20 | 0.17 | 1.19x |
| add r32,1 | 1.00 | 1.00 | |
| mov, add | 1.00 | 1.00 | |
| lea [b+d] | 0.17 | 0.17 | |
| lea [b+i] | 1.00 | 1.00 | |
| lea [b+i*4] | 2.00 | 2.00 | |
| movzx r32,r8 | 1.00 | 0.99 | |
| shl r,3 | 1.00 | 1.00 | |
| shl r,cl | 1.02 | 1.03 | |
| imul r,r | 3.00 | 2.98 | |
| mul, high half | 4.00 | 3.98 | |
| div r64 | 15.00 | 15.00 | |
| div r32 | 12.00 | 12.01 | |
| popcnt | 3.00 | 2.97 | |
| bswap r64 | 2.00 | 1.94 | |
| adc r,r | 1.00 | 0.97 | |
| cmp, setb, movzx | 3.00 | 3.00 | |
| cmp, setbe, movzx | 4.00 | 4.00 | |
| cmp, cmovb | 2.00 | 1.98 | |
| cmp, cmovbe | 3.00 | 3.00 | |
| two choices | 7.00 | 6.99 | |
| paddd | 1.00 | 1.00 | |
| pmuludq | 5.00 | 5.00 | |
| psadbw | 3.00 | 3.00 | |
| movq there and back | 4.00 | 3.85 | |
| **floods** | | | |
| nop | 0.17 | 0.17 | |
| 6 mov r,imm | 1.23 | 1.24 | |
| 6 mov, add | 1.23 | 1.26 | |
| 6 mov, shl | 3.07 | 3.08 | |
| 6 add r,r | 1.23 | 1.47 | 0.83x |
| 6 lea [b+i*4] | 2.05 | 2.06 | |
| 6 imul | 6.00 | 6.01 | |
| 6 setb | 3.07 | 3.08 | |
| 6 cmp, jump not taken | 3.07 | 3.08 | |
| 6 loads | 2.00 | 1.95 | |
| 6 loads, add | 2.02 | 1.92 | |
| 6 stores, one line | 3.00 | 3.01 | |
| 6 stores, six lines | 5.99 | 5.93 | |
| 6 paddd | 2.00 | 2.01 | |
| 6 pshufd | 3.00 | 3.01 | |
| **memory** | | | |
| load, and it says where to load | 5.00 | 5.00 | |
| store, load the same | 0.50 | 0.50 | |
| store, load the same, imul | 3.00 | 3.00 | |
| store, load the same, add | 6.00 | 1.99 | 3.02x |
| store, load the same with an index | 5.00 | 5.00 | |
| two stores of 4, load 8 | 19.00 | 18.73 | |
| add [m],r | 6.00 | 7.12 | 0.84x |
| adc [m],r | 6.00 | 6.94 | 0.87x |
| push, pop | 5.00 | 5.00 | |
| **small loops** | | | |
| one jump | 1.05 | 1.11 | |
| copy a byte | 1.05 | 1.10 | |
| **jumps** | | | |
| half of 64 | 2.99 | 3.16 | |
| half of 2048 | 3.04 | 3.69 | 0.82x |
| half of 8192 | 6.35 | 5.25 | 1.21x |
| half of 32768 | 13.05 | 13.48 | |
| a quarter of 2048 | 2.44 | 2.76 | 0.88x |
| a quarter of 32768 | 7.62 | 7.71 | |
| a tenth of 2048 | 1.93 | 2.36 | 0.82x |
| a tenth of 32768 | 2.74 | 3.62 | 0.76x |

60 loops, off by a factor of 1.06 in the middle, and 50 by less than a tenth.
