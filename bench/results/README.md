# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 16:25 UTC, commit f5219e863 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

27 of 27 programs compile. In the middle, their code takes 1.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.98 | 0.98 | 0.38 | 0.36 | **1.0** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 0.92 | 0.14 | 0.16 | **0.1** | The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives |
| [dot](dot.md) | word | 0.99 | 0.97 | 0.49 | 0.68 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 0.93 | 1.00 | 0.98 | 0.96 | **0.9** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **30.1** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.95 | 0.98 | 0.14 | 0.97 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.97 | 0.96 | 0.91 | 0.95 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [count_bits](count_bits.md) | word | 3.85 | 4.38 | 0.29 | 2.12 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.76 | 3.81 | 3.87 | 3.78 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.77 | 7.85 | 7.50 | 7.85 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.21 | 10.76 | 11.29 | 12.31 | **1.2** | There are more values than registers, so [six moves in a round](../../issues/native-moves-in-sha256-rounds.md) go to the stack and eight reads come back |
| [lower_bound](lower_bound.md) | search | 213.26 | 207.41 | 212.00 | 208.25 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.10 | 43.28 | 42.78 | 46.68 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 38.83 | 32.00 | 35.12 | 23.67 | **1.2** | One loop with one load, and 14 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.67 | 1.33 | 1.27 | 1.29 | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.08 | 1.96 | 1.96 | 1.26 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.67 | 1.24 | 1.26 | 4.92 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 43.91 | 41.98 | 41.25 | 49.65 | **1.0** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 160.54 | 151.68 | 149.57 | 136.00 | **1.1** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 215.91 | 215.22 | 210.12 | 182.09 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 242.99 | 224.40 | 219.45 | 203.47 | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.36 | 3.02 | 2.04 | 2.71 | **0.8** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.35 | 1.43 | 1.76 | 1.83 | **0.9** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.59 | 0.76 | 0.31 | 0.66 | **2.1** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 3.93 | 6.43 | 6.43 | 3.13 | **0.6** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.81 | 3.66 | 3.85 | 3.49 | **1.0** | As fast as gcc, and the carry comes without a jump |
