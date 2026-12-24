# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 17:22 UTC, commit 0028481ef with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

28 of 28 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.02 | 1.02 | 0.39 | 0.38 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.16 | 1.02 | 0.15 | 0.18 | **0.2** | The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives |
| [dot](dot.md) | word | 1.03 | 1.03 | 0.52 | 0.73 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.02 | 1.02 | 1.02 | 1.02 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.0** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.01 | 1.01 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 1.00 | 0.98 | 1.00 | 1.01 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 1.01 | 1.01 | 1.01 | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.05 | 4.70 | 0.31 | 2.22 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 4.00 | 4.00 | 3.99 | 4.00 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.79 | 7.97 | 8.02 | 8.02 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.28 | 11.43 | 11.82 | 12.71 | **1.2** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 213.78 | 228.91 | 227.13 | 206.63 | **0.9** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 48.71 | 42.31 | 44.71 | 45.39 | **1.2** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 47.42 | 33.29 | 33.20 | 24.39 | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.74 | 2.04 | 1.34 | 1.88 | **0.9** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.12 | 2.01 | 2.00 | 1.34 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.71 | 1.29 | 1.29 | 5.04 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 46.43 | 43.42 | 43.04 | 49.91 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 170.39 | 144.48 | 152.76 | 143.73 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 222.22 | 224.12 | 207.58 | 195.41 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 246.41 | 234.84 | 229.49 | 210.72 | **1.0** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.74 | 2.19 | 1.93 | 2.96 | **1.3** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.41 | 1.82 | 1.82 | 1.85 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.38 | 0.79 | 0.25 | 0.69 | **1.7** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.60 | 6.58 | 6.43 | 3.47 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.10 | 4.08 | 4.09 | 3.59 | **1.0** | As fast as gcc, and the carry comes without a jump |
