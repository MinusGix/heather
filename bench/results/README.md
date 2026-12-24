# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 17:58 UTC, commit 43e999a7d with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

30 of 30 programs compile. In the middle, their code takes 0.8 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 1.00 | 0.38 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.15 | 0.99 | 0.14 | 0.16 | **0.2** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 0.96 | 0.15 | 0.16 | **0.1** | `checksum` with its two loops written in the program |
| [xor_into](xor_into.md) | byte | 0.05 | 1.10 | 0.04 | 0.06 | **0.0** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 0.96 | 1.00 | 0.50 | 0.72 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 0.95 | 0.95 | 0.95 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.67 | 0.02 | 0.02 | 0.02 | **29.1** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.00 | 0.98 | 0.15 | 0.97 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.98 | 0.98 | 0.84 | 0.98 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.98 | 0.97 | 0.98 | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 3.73 | 4.56 | 0.29 | 2.21 | **0.8** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.84 | 3.83 | 3.88 | 3.86 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.79 | 7.17 | 7.84 | 7.85 | **1.1** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 15.05 | 11.24 | 11.42 | 12.34 | **1.3** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 209.55 | 213.03 | 212.55 | 204.62 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.86 | 42.41 | 42.68 | 46.64 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 38.82 | 32.43 | 30.63 | 24.06 | **1.2** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.81 | 1.33 | 1.32 | 1.46 | **1.4** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.01 | 1.97 | 1.96 | 1.31 | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.67 | 1.26 | 1.27 | 4.91 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 42.26 | 44.29 | 43.13 | 50.54 | **1.0** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 154.67 | 149.52 | 149.79 | 138.10 | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 217.57 | 212.37 | 211.02 | 196.24 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 241.70 | 224.36 | 213.41 | 204.79 | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.73 | 3.02 | 2.11 | 2.76 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.38 | 1.78 | 1.77 | 1.85 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.37 | 0.77 | 0.31 | 0.66 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.53 | 6.42 | 6.43 | 3.65 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.39 | 3.98 | 3.80 | 3.47 | **0.9** | As fast as gcc, and the carry comes without a jump |
