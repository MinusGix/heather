# The model next to the processor

Written by `scripts/clock --write`. [What this is](README.md).

Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors. The times are from the race of 2026-12-24 22:33 UTC.

The numbers are cycles for one item, with data that fits in the first cache. **real** is the race, **replay** the model in
[clock.rs](clock.rs), and **small** the function in [processor.hthr](../../lib/std/cost/processor.hthr). That one only sees the loop with
the most rounds, and has no number where less than half of the instructions are in it.

| program | Heather: real | replay | small | gcc -O2: real | replay | small | rustc -O: real | replay |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| [sum](../results/sum.md) | 0.99 | 1.01 | 1.00 | 0.99 | 1.01 | 1.00 | 0.38 | 0.34 |
| [checksum](../results/checksum.md) | 0.13 | 0.12 | 0.10 | 1.01 | 1.01 | 1.00 | 0.16 | 0.14 |
| [checksum_by_hand](../results/checksum_by_hand.md) | 0.13 | 0.12 | 0.10 | 0.98 | 1.01 | 1.00 | 0.18 | 0.14 |
| [sum_in_lanes](../results/sum_in_lanes.md) | 0.37 | 0.38 | 0.29 | 1.02 | 1.01 | 1.00 | 0.37 | 0.34 |
| [xor_into](../results/xor_into.md) | 0.05 | 0.05 | 0.05 | 1.13 | 1.00 | 0.83 | 0.06 | 0.06 |
| [dot](../results/dot.md) | 1.02 | 1.01 | 1.00 | 0.98 | 1.01 | 1.00 | 0.73 | 0.69 |
| [prefix_sums](../results/prefix_sums.md) | 1.02 | 1.01 | 1.00 | 1.02 | 1.01 | 1.00 | 0.99 | 1.00 |
| [copy_bytes](../results/copy_bytes.md) | 0.68 | 0.67 | 0.66 | 0.02 | 0.02 |  | 0.02 | 0.02 |
| [copy](../results/copy.md) | 0.02 | 0.02 |  | 0.02 | 0.02 |  | 0.02 | 0.02 |
| [reverse](../results/reverse.md) | 0.99 | 1.00 | 0.58 | 0.99 | 1.00 | 0.58 | 1.00 | 1.00 |
| [find_byte](../results/find_byte.md) | 0.99 | 1.00 | 1.00 | 0.97 | 1.00 | 1.00 | 1.01 | 1.00 |
| [find_in_lanes](../results/find_in_lanes.md) | 0.05 | 0.05 | 0.04 | 0.99 | 1.00 | 1.00 | 1.00 | 1.00 |
| [count_bits](../results/count_bits.md) | 4.03 | 3.85 | 3.83 | 4.68 | 5.02 | 4.83 | 2.23 | 2.01 |
| [fnv1a](../results/fnv1a.md) | 3.99 | 4.00 | 4.00 | 3.91 | 4.00 | 4.00 | 3.98 | 4.00 |
| [crc32](../results/crc32.md) | 7.91 | 8.00 | 8.00 | 7.92 | 8.00 | 8.00 | 7.92 | 8.00 |
| [sha256_block](../results/sha256_block.md) | 13.28 | 11.67 | 8.00 | 11.38 | 9.90 | 7.22 | 12.52 | 10.50 |
| [lower_bound](../results/lower_bound.md) | 210.14 | 207.95 | 217.22 | 216.64 | 215.00 | 218.40 | 209.18 | 193.91 |
| [hash_probe](../results/hash_probe.md) | 50.42 | 49.84 | 35.06 | 44.16 | 44.98 |  | 45.15 | 46.13 |
| [parse_decimal](../results/parse_decimal.md) | 45.15 | 43.53 | 38.19 | 32.85 | 35.66 | 38.17 | 24.39 | 35.58 |
| [utf8_valid](../results/utf8_valid.md) | 1.70 | 2.28 | 0.88 | 1.49 | 1.80 | 0.80 | 1.39 | 1.76 |
| [base64](../results/base64.md) | 2.05 | 2.11 | 2.11 | 2.00 | 2.00 | 2.00 | 1.31 | 1.45 |
| [bubble_pass](../results/bubble_pass.md) | 1.70 | 1.76 | 1.66 | 1.28 | 1.24 | 1.16 | 5.03 | 5.03 |
| [insertion_sort](../results/insertion_sort.md) | 47.53 | 50.05 | 39.77 | 43.78 | 48.06 | 41.36 | 50.24 | 48.94 |
| [quicksort](../results/quicksort.md) | 150.51 | 167.91 | 135.50 | 147.72 | 155.67 | 135.50 | 145.41 | 147.48 |
| [heapsort](../results/heapsort.md) | 219.99 | 204.70 | 225.79 | 216.80 | 205.01 | 178.59 | 197.01 | 173.42 |
| [kruskal](../results/kruskal.md) | 243.29 | 238.63 | 181.16 | 230.23 | 229.17 | 156.51 | 206.61 | 195.12 |
| [merge](../results/merge.md) | 2.55 | 3.62 | 1.48 | 2.72 | 3.45 | 1.58 | 2.75 | 4.44 |
| [sieve](../results/sieve.md) | 1.41 | 1.45 | 0.92 | 1.82 | 1.84 | 1.75 | 1.85 | 1.84 |
| [matmul](../results/matmul.md) | 1.72 | 1.65 | 1.33 | 0.82 | 0.75 | 0.62 | 0.69 | 0.68 |
| [levenshtein](../results/levenshtein.md) | 4.64 | 4.47 | 5.00 | 6.50 | 6.45 | 7.00 | 3.19 | 3.07 |
| [add_big](../results/add_big.md) | 4.10 | 4.04 | 4.00 | 4.07 | 4.01 | 4.00 | 3.55 | 3.51 |
| [queens](../results/queens.md) | 9.18 | 12.06 | 7.65 | 7.25 | 12.48 | 7.65 | 8.10 | 10.78 |
| [radix_sort](../results/radix_sort.md) | 16.72 | 15.97 | 9.32 | 17.05 | 15.14 | 9.32 | 12.64 | 12.18 |
| [interpreter](../results/interpreter.md) | 7.41 | 8.56 | 4.00 | 7.18 | 8.31 | 4.00 | 6.71 | 6.89 |
| [count_words](../results/count_words.md) | 4.60 | 5.12 | 3.83 | 5.10 | 5.04 | 3.00 | 2.99 | 3.33 |
| [automaton](../results/automaton.md) | 7.24 | 8.00 | 7.00 | 7.01 | 7.00 | 7.00 | 8.91 | 9.00 |
| [lz4](../results/lz4.md) | 3.06 | 3.54 |  | 1.83 | 2.68 |  | 3.48 | 3.65 |
| [json_scan](../results/json_scan.md) | 4.59 | 8.78 |  | 2.91 | 6.03 |  | 3.05 | 4.58 |

**The replay:** 114 versions, off by a factor of 1.10 in the middle, and 75 by less than a tenth.
Two that differ by more than a tenth are in the right order:
- two versions of a program: 63 of 66
- two programs of ours: 670 of 676

**The small model:** 68 versions, off by a factor of 1.21 in the middle, and 36 by less than a tenth.
Two that differ by more than a tenth are in the right order:
- two versions of a program: 14 of 15
- two programs of ours: 549 of 570

## Short loops

Each shows one property of the processor. [snippets.txt](snippets.txt) has their instructions. A last column stands where the two differ by more than a tenth.

| | model | processor | |
|---|--:|--:|--:|
| **chains** | | | |
| add r,r | 1.00 | 1.00 | |
| add r,1 | 0.20 | 0.17 | 1.19x |
| add r32,1 | 1.00 | 1.00 | |
| mov, add | 1.00 | 0.95 | |
| lea [b+d] | 0.17 | 0.17 | |
| lea [b+i] | 1.00 | 1.00 | |
| lea [b+i*4] | 2.00 | 2.00 | |
| movzx r32,r8 | 1.00 | 0.99 | |
| shl r,3 | 1.00 | 1.00 | |
| shl r,cl | 1.02 | 1.03 | |
| imul r,r | 3.00 | 2.99 | |
| mul, high half | 4.00 | 3.99 | |
| div r64 | 15.00 | 15.00 | |
| div r32 | 12.00 | 12.00 | |
| popcnt | 3.00 | 2.99 | |
| bswap r64 | 2.00 | 1.99 | |
| adc r,r | 1.00 | 1.00 | |
| cmp, setb, movzx | 3.00 | 3.00 | |
| cmp, setbe, movzx | 4.00 | 3.97 | |
| cmp, cmovb | 2.00 | 2.00 | |
| cmp, cmovbe | 3.00 | 3.00 | |
| two choices | 7.00 | 7.00 | |
| paddd | 1.00 | 1.00 | |
| pmuludq | 5.00 | 4.97 | |
| psadbw | 3.00 | 3.00 | |
| movq there and back | 4.00 | 3.98 | |
| **floods** | | | |
| nop | 0.17 | 0.17 | |
| 6 mov r,imm | 1.23 | 1.24 | |
| 6 mov, add | 1.23 | 1.15 | |
| 6 mov, shl | 3.07 | 3.08 | |
| 6 add r,r | 1.23 | 1.47 | 0.83x |
| 6 lea [b+i*4] | 2.05 | 2.06 | |
| 6 imul | 6.00 | 6.00 | |
| 6 setb | 3.07 | 3.07 | |
| 6 cmp, jump not taken | 3.07 | 3.26 | |
| 6 loads | 2.00 | 2.00 | |
| 6 loads, add | 2.02 | 1.92 | |
| 6 stores, one line | 3.00 | 2.88 | |
| 6 stores, six lines | 5.99 | 6.02 | |
| 6 paddd | 2.00 | 2.00 | |
| 6 pshufd | 3.00 | 3.00 | |
| **memory** | | | |
| load, and it says where to load | 5.00 | 5.00 | |
| store, load the same | 0.50 | 0.50 | |
| store, load the same, imul | 3.00 | 3.00 | |
| store, load the same, add | 6.00 | 2.91 | 2.06x |
| store, load the same with an index | 5.00 | 5.00 | |
| two stores of 4, load 8 | 19.00 | 18.95 | |
| add [m],r | 6.00 | 6.68 | 0.90x |
| adc [m],r | 6.00 | 6.91 | 0.87x |
| push, pop | 5.00 | 4.99 | |
| **small loops** | | | |
| one jump | 1.05 | 1.11 | |
| copy a byte | 1.05 | 1.06 | |
| **jumps** | | | |
| half of 64 | 2.99 | 2.99 | |
| half of 2048 | 3.04 | 3.64 | 0.84x |
| half of 8192 | 6.35 | 6.87 | |
| half of 32768 | 13.05 | 13.65 | |
| a quarter of 2048 | 2.44 | 2.74 | 0.89x |
| a quarter of 32768 | 7.62 | 7.64 | |
| a tenth of 2048 | 1.93 | 2.33 | 0.83x |
| a tenth of 32768 | 2.74 | 3.33 | 0.82x |

60 loops, off by a factor of 1.04 in the middle, and 51 by less than a tenth.
