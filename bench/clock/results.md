# The model next to the processor

Written by `scripts/clock --write`. [What this is](README.md).

Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors. The times are from the race of 2026-12-25 01:23 UTC.

The numbers are cycles for one item, with data that fits in the first cache. **real** is the race, **replay** the model in
[clock.rs](clock.rs), and **small** the function in [processor.hthr](../../lib/std/cost/processor.hthr). That one only sees the loop with
the most rounds, and has no number where less than half of the instructions are in it.

| program | Heather: real | replay | small | gcc -O2: real | replay | small | rustc -O: real | replay |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| [sum](../results/sum.md) | 1.02 | 1.01 | 1.00 | 1.02 | 1.01 | 1.00 | 0.38 | 0.34 |
| [checksum](../results/checksum.md) | 0.13 | 0.12 | 0.10 | 1.02 | 1.01 | 1.00 | 0.17 | 0.14 |
| [checksum_by_hand](../results/checksum_by_hand.md) | 0.13 | 0.12 | 0.10 | 1.02 | 1.01 | 1.00 | 0.18 | 0.14 |
| [sum_in_lanes](../results/sum_in_lanes.md) | 0.38 | 0.38 | 0.29 | 1.02 | 1.01 | 1.00 | 0.38 | 0.34 |
| [xor_into](../results/xor_into.md) | 0.05 | 0.05 | 0.05 | 1.14 | 1.00 | 0.83 | 0.06 | 0.06 |
| [dot_in_lanes](../results/dot_in_lanes.md) | 0.73 | 0.73 | 0.54 | 1.03 | 1.01 | 1.00 | 0.73 | 0.69 |
| [dot](../results/dot.md) | 1.03 | 1.01 | 1.00 | 1.03 | 1.01 | 1.00 | 0.74 | 0.69 |
| [prefix_sums](../results/prefix_sums.md) | 1.02 | 1.01 | 1.00 | 1.02 | 1.01 | 1.00 | 1.02 | 1.00 |
| [copy_bytes](../results/copy_bytes.md) | 0.70 | 0.67 | 0.66 | 0.02 | 0.02 |  | 0.02 | 0.02 |
| [copy](../results/copy.md) | 0.02 | 0.02 |  | 0.02 | 0.02 |  | 0.02 | 0.02 |
| [reverse](../results/reverse.md) | 1.01 | 1.00 | 0.58 | 1.01 | 1.00 | 0.58 | 1.01 | 1.00 |
| [find_byte](../results/find_byte.md) | 1.01 | 1.00 | 1.00 | 1.01 | 1.00 | 1.00 | 1.00 | 1.00 |
| [find_in_lanes](../results/find_in_lanes.md) | 0.05 | 0.05 | 0.04 | 1.01 | 1.00 | 1.00 | 1.01 | 1.00 |
| [find_word](../results/find_word.md) | 0.16 | 0.14 | 0.10 | 0.44 | 0.34 | 0.25 | 5.52 | 4.00 |
| [count_bits](../results/count_bits.md) | 4.05 | 3.85 | 3.83 | 4.70 | 5.02 | 4.83 | 2.24 | 2.01 |
| [fnv1a](../results/fnv1a.md) | 4.00 | 4.00 | 4.00 | 4.01 | 4.00 | 4.00 | 4.00 | 4.00 |
| [crc32](../results/crc32.md) | 8.01 | 8.00 | 8.00 | 8.02 | 8.00 | 8.00 | 8.03 | 8.00 |
| [sha256_block](../results/sha256_block.md) | 13.43 | 11.67 | 8.00 | 11.46 | 9.90 | 7.22 | 12.59 | 10.50 |
| [lower_bound](../results/lower_bound.md) | 210.55 | 207.95 | 217.22 | 218.84 | 215.00 | 218.40 | 209.65 | 193.91 |
| [hash_probe](../results/hash_probe.md) | 47.97 | 48.66 | 35.06 | 44.54 | 44.98 |  | 46.02 | 46.13 |
| [parse_decimal](../results/parse_decimal.md) | 47.52 | 43.53 | 38.19 | 33.14 | 35.66 | 38.17 | 25.24 | 35.58 |
| [utf8_valid](../results/utf8_valid.md) | 1.73 | 2.28 | 0.88 | 1.51 | 1.80 | 0.80 | 1.41 | 1.76 |
| [base64](../results/base64.md) | 2.07 | 2.11 | 2.11 | 2.01 | 2.00 | 2.00 | 1.34 | 1.45 |
| [bubble_pass](../results/bubble_pass.md) | 1.71 | 1.76 | 1.66 | 1.30 | 1.24 | 1.16 | 5.00 | 5.03 |
| [insertion_sort](../results/insertion_sort.md) | 47.83 | 50.08 | 41.36 | 46.03 | 48.06 | 41.36 | 51.18 | 48.94 |
| [quicksort](../results/quicksort.md) | 146.72 | 165.16 |  | 153.24 | 155.67 | 135.50 | 145.89 | 147.48 |
| [heapsort](../results/heapsort.md) | 220.53 | 199.54 | 169.30 | 219.81 | 205.01 | 178.59 | 201.78 | 173.42 |
| [kruskal](../results/kruskal.md) | 244.70 | 232.51 | 133.10 | 232.26 | 229.17 | 156.51 | 209.75 | 195.12 |
| [merge](../results/merge.md) | 2.59 | 3.62 | 1.48 | 2.83 | 3.45 | 1.58 | 2.92 | 4.44 |
| [sieve](../results/sieve.md) | 1.80 | 1.85 | 1.75 | 1.82 | 1.84 | 1.75 | 1.86 | 1.84 |
| [matmul](../results/matmul.md) | 1.73 | 1.65 | 1.33 | 0.80 | 0.75 | 0.62 | 0.68 | 0.68 |
| [levenshtein](../results/levenshtein.md) | 4.65 | 4.47 | 5.00 | 6.58 | 6.45 | 7.00 | 3.22 | 3.07 |
| [add_big](../results/add_big.md) | 4.11 | 4.04 | 4.00 | 4.09 | 4.01 | 4.00 | 3.59 | 3.51 |
| [queens](../results/queens.md) | 9.03 | 12.06 | 7.65 | 7.52 | 12.48 | 7.65 | 7.98 | 10.78 |
| [radix_sort](../results/radix_sort.md) | 17.78 | 15.97 | 9.32 | 18.27 | 15.14 | 9.32 | 13.42 | 12.18 |
| [interpreter](../results/interpreter.md) | 7.45 | 8.56 | 4.00 | 7.57 | 8.31 | 4.00 | 6.81 | 6.89 |
| [count_words](../results/count_words.md) | 4.58 | 5.12 | 3.83 | 5.07 | 5.04 | 3.00 | 3.11 | 3.33 |
| [automaton](../results/automaton.md) | 7.18 | 8.00 | 7.00 | 7.14 | 7.00 | 7.00 | 8.91 | 9.00 |
| [lz4](../results/lz4.md) | 3.12 | 3.54 |  | 1.85 | 2.68 |  | 3.61 | 3.65 |
| [json_scan](../results/json_scan.md) | 4.73 | 7.56 |  | 2.92 | 6.03 |  | 3.05 | 4.58 |

**The replay:** 120 versions, off by a factor of 1.10 in the middle, and 78 by less than a tenth.
Two that differ by more than a tenth are in the right order:
- two versions of a program: 62 of 64
- two programs of ours: 745 of 749

**The small model:** 71 versions, off by a factor of 1.23 in the middle, and 34 by less than a tenth.
Two that differ by more than a tenth are in the right order:
- two versions of a program: 15 of 16
- two programs of ours: 583 of 601

## Short loops

Each shows one property of the processor. [loops.txt](../../profiles/loops.txt) has their instructions. A last column stands where the two differ by more than a tenth.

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
| lea [b+i+8] | 1.00 | 1.00 | |
| movzx r32,r8 | 1.00 | 0.97 | |
| shl r,3 | 1.00 | 1.00 | |
| shl r,cl | 1.02 | 1.03 | |
| imul r,r | 3.00 | 3.00 | |
| mul, high half | 4.00 | 3.95 | |
| div r64 | 15.00 | 14.75 | |
| div r32 | 12.00 | 11.95 | |
| popcnt | 3.00 | 3.00 | |
| tzcnt | 3.00 | 3.00 | |
| bswap r32 | 1.00 | 0.99 | |
| bswap r64 | 2.00 | 2.00 | |
| adc r,r | 1.00 | 1.00 | |
| cmp, setb, movzx | 3.00 | 3.00 | |
| cmp, setbe, movzx | 4.00 | 4.00 | |
| cmp, cmovb | 2.00 | 2.00 | |
| cmp, cmovbe | 3.00 | 2.97 | |
| two choices | 7.00 | 7.00 | |
| paddd | 1.00 | 1.00 | |
| pslld | 1.00 | 0.99 | |
| pshufd | 1.00 | 1.00 | |
| pmuludq | 5.00 | 5.00 | |
| psadbw | 3.00 | 3.00 | |
| movq there and back | 4.00 | 3.90 | |
| **floods** | | | |
| nop | 0.17 | 0.17 | |
| 6 mov r,imm | 1.23 | 1.24 | |
| 6 mov, add | 1.23 | 1.21 | |
| 6 mov, shl | 3.07 | 3.08 | |
| 6 add r,r | 1.23 | 1.47 | 0.84x |
| 6 lea [b+i*4] | 2.05 | 2.06 | |
| 6 imul | 6.00 | 5.84 | |
| 6 setb | 3.07 | 3.06 | |
| 6 cmovb | 3.07 | 3.08 | |
| 6 cmp, jump not taken | 3.07 | 3.26 | |
| 6 loads | 2.00 | 2.01 | |
| 6 loads, add | 2.02 | 1.92 | |
| 6 stores, one line | 3.00 | 2.97 | |
| 6 stores, six lines | 5.99 | 6.01 | |
| 6 paddd | 2.00 | 2.01 | |
| 6 pslld | 3.00 | 3.01 | |
| 6 movdqa, pmuludq | 3.00 | 3.00 | |
| 3 paddd, 3 mov | 1.23 | 1.19 | |
| 6 pshufd | 3.00 | 2.99 | |
| **memory** | | | |
| load, and it says where to load | 5.00 | 5.00 | |
| load from a scaled place | 5.00 | 5.00 | |
| load 16 bytes, and back | 9.00 | 8.00 | 1.12x |
| store, load the same | 0.50 | 0.50 | |
| store, load the same, imul | 3.00 | 3.00 | |
| store, load the same, add | 6.00 | 1.94 | 3.09x |
| store, load the same with an index | 5.00 | 4.94 | |
| two stores of 4, load 8 | 19.00 | 19.00 | |
| add [m],r | 6.00 | 7.07 | 0.85x |
| adc [m],r | 6.00 | 6.51 | |
| push, pop | 5.00 | 4.93 | |
| copy 2 KB | 72.00 | 55.80 | 1.29x |
| copy 16 KB | 296.00 | 265.43 | 1.12x |
| **small loops** | | | |
| one jump | 1.05 | 1.12 | |
| copy a byte | 1.05 | 1.11 | |
| **jumps** | | | |
| half of 64 | 2.99 | 3.15 | |
| half of 2048 | 3.04 | 3.60 | 0.84x |
| half of 8192 | 6.35 | 8.61 | 0.74x |
| half of 32768 | 13.05 | 13.63 | |
| a quarter of 2048 | 2.44 | 2.70 | 0.90x |
| a quarter of 32768 | 7.62 | 7.91 | |
| a tenth of 2048 | 1.93 | 2.36 | 0.82x |
| a tenth of 32768 | 2.74 | 3.56 | 0.77x |

73 loops, off by a factor of 1.06 in the middle, and 61 by less than a tenth.
