# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 21:21 UTC, commit 54c0c4de3  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

30 of 30 programs compile. In the middle, their code takes 0.9 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.97 | 0.85 | 0.39 | 0.36 | **1.1** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.15 | 1.00 | 0.15 | 0.17 | **0.1** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.14 | 0.94 | 0.15 | 0.17 | **0.1** | `checksum` with its two loops written in the program |
| [xor_into](xor_into.md) | byte | 0.06 | 1.05 | 0.04 | 0.06 | **0.1** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 0.96 | 1.00 | 0.41 | 0.71 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 0.99 | 0.95 | 0.94 | 0.95 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **29.1** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.96 | 0.92 | 0.14 | 0.98 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.99 | 0.97 | 0.92 | 0.97 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.88 | 0.90 | 0.82 | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 3.97 | 4.52 | 0.27 | 2.22 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.71 | 3.66 | 3.88 | 3.87 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 6.89 | 7.25 | 7.42 | 7.03 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 14.16 | 11.16 | 11.70 | 13.14 | **1.3** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 210.54 | 209.81 | 202.78 | 206.41 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.18 | 45.12 | 42.99 | 44.96 | **1.0** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 38.88 | 32.06 | 32.10 | 24.43 | **1.2** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 2.19 | 1.31 | 1.35 | 1.45 | **1.7** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.02 | 1.96 | 1.90 | 1.30 | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.67 | 1.27 | 1.27 | 4.89 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 44.62 | 42.38 | 42.62 | 50.93 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 177.67 | 149.58 | 178.21 | 139.43 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 222.87 | 226.71 | 212.25 | 197.01 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 253.99 | 225.61 | 235.30 | 213.71 | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.76 | 3.00 | 2.06 | 3.30 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.39 | 1.73 | 1.72 | 1.74 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.37 | 0.76 | 0.31 | 0.67 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.50 | 5.94 | 6.43 | 3.15 | **0.8** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.61 | 3.89 | 3.92 | 3.35 | **0.9** | As fast as gcc, and the carry comes without a jump |
