# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 18:47 UTC, commit 47e60d4f3 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

30 of 30 programs compile. In the middle, their code takes 0.8 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.99 | 0.99 | 0.38 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 0.95 | 0.15 | 0.17 | **0.1** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 0.94 | 0.15 | 0.17 | **0.1** | `checksum` with its two loops written in the program |
| [xor_into](xor_into.md) | byte | 0.05 | 1.10 | 0.04 | 0.06 | **0.0** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 1.01 | 0.75 | 0.51 | 0.72 | **1.3** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 0.95 | 0.91 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.67 | 0.02 | 0.02 | 0.02 | **29.3** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.99 | 0.98 | 0.14 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.99 | 0.96 | 0.96 | 0.90 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.96 | 0.96 | 0.98 | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 3.40 | 4.59 | 0.28 | 2.23 | **0.7** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.90 | 3.72 | 3.56 | 3.89 | **1.1** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.81 | 7.14 | 7.29 | 7.83 | **1.1** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 12.85 | 11.17 | 11.58 | 11.88 | **1.2** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 212.49 | 204.23 | 212.71 | 205.88 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.61 | 42.21 | 42.52 | 47.51 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 37.54 | 32.43 | 32.63 | 22.49 | **1.2** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.75 | 1.33 | 1.34 | 1.24 | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.02 | 1.95 | 1.97 | 1.31 | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.68 | 1.26 | 1.26 | 4.66 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 46.64 | 42.53 | 42.20 | 50.09 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 152.96 | 148.91 | 148.67 | 138.23 | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 200.36 | 213.07 | 211.70 | 195.03 | **0.9** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 239.13 | 225.27 | 220.39 | 202.50 | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 1.93 | 3.02 | 2.08 | 2.69 | **0.6** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.39 | 1.75 | 1.72 | 1.84 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.37 | 0.77 | 0.31 | 0.67 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.52 | 6.32 | 6.56 | 3.13 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.93 | 3.97 | 3.98 | 3.52 | **1.0** | As fast as gcc, and the carry comes without a jump |
