# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 16:35 UTC, commit e9e690d24 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

28 of 28 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 0.99 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 1.00 | 0.14 | 0.16 | **0.1** | The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives |
| [dot](dot.md) | word | 1.01 | 1.01 | 0.52 | 0.72 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 0.97 | 0.99 | 0.91 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.7** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.90 | 0.99 | 0.14 | 0.90 | **0.9** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.92 | 0.98 | 0.94 | 0.98 | **0.9** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.98 | 0.98 | 0.98 | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 3.94 | 4.57 | 0.30 | 2.20 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.80 | 3.86 | 3.88 | 3.88 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.18 | 7.42 | 7.35 | 7.44 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 12.69 | 11.08 | 11.45 | 12.12 | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 209.47 | 212.62 | 211.87 | 205.46 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 44.92 | 43.05 | 42.70 | 46.29 | **1.0** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 38.21 | 32.19 | 32.55 | 23.67 | **1.2** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.61 | 1.33 | 1.33 | 1.29 | **1.2** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.02 | 1.96 | 1.97 | 1.26 | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.68 | 1.21 | 1.27 | 4.92 | **1.4** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 46.85 | 42.42 | 41.70 | 52.00 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 150.89 | 149.56 | 142.64 | 137.53 | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 218.24 | 205.06 | 222.35 | 196.15 | **1.1** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 243.45 | 224.70 | 220.80 | 203.52 | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.47 | 2.97 | 2.05 | 2.61 | **0.8** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.33 | 1.78 | 1.75 | 1.83 | **0.7** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.37 | 0.77 | 0.31 | 0.65 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.54 | 6.43 | 6.38 | 3.10 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.68 | 3.76 | 3.76 | 3.48 | **1.0** | As fast as gcc, and the carry comes without a jump |
