# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 16:43 UTC, commit 5bda407bb  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

28 of 28 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 0.99 | 0.39 | 0.34 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.14 | 1.00 | 0.12 | 0.17 | **0.1** | The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives |
| [dot](dot.md) | word | 1.01 | 0.95 | 0.51 | 0.72 | **1.1** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 1.00 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **29.0** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.99 | 0.98 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.93 | 0.98 | 0.98 | 0.90 | **0.9** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.98 | 0.97 | 0.92 | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 3.93 | 4.57 | 0.28 | 2.12 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.73 | 3.85 | 3.89 | 3.92 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.82 | 7.85 | 7.46 | 7.79 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 12.73 | 10.98 | 11.64 | 12.30 | **1.2** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 208.61 | 213.04 | 212.75 | 205.90 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.40 | 43.24 | 42.10 | 45.18 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 36.84 | 32.26 | 32.23 | 23.42 | **1.1** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.80 | 1.32 | 1.32 | 1.29 | **1.4** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.01 | 1.91 | 1.97 | 1.31 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.67 | 1.26 | 1.27 | 4.92 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 45.31 | 40.28 | 41.80 | 46.98 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 176.74 | 150.23 | 149.67 | 131.67 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 217.31 | 214.48 | 213.04 | 196.28 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 229.01 | 197.46 | 223.73 | 202.83 | **1.2** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.61 | 3.01 | 2.07 | 2.69 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.31 | 1.70 | 1.76 | 1.81 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.31 | 0.77 | 0.30 | 0.67 | **1.7** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.52 | 6.40 | 6.42 | 3.13 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.99 | 3.88 | 3.98 | 3.49 | **1.0** | As fast as gcc, and the carry comes without a jump |
