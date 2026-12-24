# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 15:57 UTC, commit a3092a424  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

27 of 27 programs compile. In the middle, their code takes 1.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.97 | 1.00 | 0.37 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.15 | 0.99 | 0.15 | 0.17 | **0.2** | The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives |
| [dot](dot.md) | word | 1.01 | 1.00 | 0.51 | 0.72 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 1.00 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **29.0** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.1** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.97 | 0.99 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.98 | 0.99 | 0.99 | 0.97 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [count_bits](count_bits.md) | word | 3.95 | 4.57 | 0.30 | 2.19 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.91 | 3.92 | 3.92 | 3.92 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.84 | 7.85 | 7.85 | 7.85 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 12.82 | 11.01 | 11.54 | 12.33 | **1.2** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 209.22 | 211.87 | 213.25 | 206.84 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.53 | 42.98 | 42.56 | 46.19 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 38.39 | 32.26 | 31.50 | 23.74 | **1.2** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.71 | 1.33 | 1.34 | 1.24 | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.08 | 1.91 | 1.94 | 1.29 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.63 | 1.25 | 1.26 | 4.93 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 45.33 | 40.34 | 41.79 | 49.33 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 163.06 | 147.20 | 148.75 | 137.69 | **1.1** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 215.44 | 212.34 | 211.96 | 195.61 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 242.21 | 222.70 | 221.81 | 203.86 | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.71 | 3.02 | 2.06 | 2.70 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.39 | 1.78 | 1.77 | 1.83 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.37 | 0.77 | 0.31 | 0.67 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.52 | 6.42 | 6.40 | 3.12 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.90 | 3.95 | 3.95 | 3.41 | **1.0** | As fast as gcc, and the carry comes without a jump |
