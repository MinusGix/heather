# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 14:16 UTC, commit 53cc62933  
Intel(R) Xeon(R) Processor @ 2.80GHz, family 6 model 85, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

27 of 27 programs compile. In the middle, their code takes 1.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.02 | 1.43 | 0.39 | 0.52 | **0.7** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.17 | 1.41 | 0.19 | 0.22 | **0.1** | The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives |
| [dot](dot.md) | word | 1.52 | 1.54 | 0.52 | 0.73 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.55 | 1.42 | 1.42 | 0.97 | **1.1** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.99 | 0.03 | 0.03 | 0.03 | **37.5** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.03 | 0.03 | 0.03 | **0.9** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.00 | 0.99 | 0.15 | 1.09 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.99 | 0.98 | 0.93 | 0.96 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [count_bits](count_bits.md) | word | 5.54 | 6.65 | 1.98 | 2.43 | **0.8** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.94 | 3.92 | 3.93 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 8.02 | 8.12 | 8.07 | 7.91 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 16.24 | 13.06 | 12.21 | 13.89 | **1.2** | There are more values than registers, so [six moves in a round](../../issues/native-moves-in-sha256-rounds.md) go to the stack and eight reads come back |
| [lower_bound](lower_bound.md) | search | 207.42 | 220.10 | 220.55 | 206.88 | **0.9** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 48.03 | 41.78 | 42.52 | 46.65 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 42.22 | 39.39 | 39.16 | 30.26 | **1.1** | One loop with one load, and 14 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.69 | 1.15 | 1.30 | 1.36 | **1.5** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.50 | 2.29 | 2.37 | 1.66 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 2.40 | 4.94 | 4.67 | 4.95 | **0.5** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 44.59 | 43.16 | 43.11 | 46.74 | **1.0** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 183.02 | 153.12 | 164.44 | 152.29 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 223.78 | 212.14 | 203.76 | 197.90 | **1.1** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 254.48 | 218.86 | 218.66 | 176.85 | **1.2** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.68 | 2.88 | 2.14 | 3.38 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 2.35 | 1.92 | 1.82 | 3.52 | **1.2** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.99 | 0.80 | 0.26 | 0.69 | **2.5** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.86 | 6.56 | 6.56 | 2.90 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.04 | 3.14 | 4.01 | 2.88 | **1.3** | As fast as gcc, and the carry comes without a jump |
