# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 13:05 UTC, commit 7bd18ad01  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

24 of 24 programs compile. In the middle, their code takes 1.2 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 0.99 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [dot](dot.md) | word | 1.01 | 1.00 | 0.52 | 0.71 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 1.00 | 0.92 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **28.9** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.98 | 0.99 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.91 | 0.97 | 0.96 | 0.96 | **0.9** | As fast as gcc, with two tests in a round, as the source has them |
| [count_bits](count_bits.md) | word | 4.01 | 4.54 | 0.30 | 2.20 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.87 | 3.87 | 3.78 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.73 | 7.85 | 7.76 | 7.74 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.81 | 10.89 | 11.30 | 12.27 | **1.3** | There are more values than registers, so [six moves in a round](../../issues/native-moves-in-sha256-rounds.md) go to the stack and eight reads come back |
| [lower_bound](lower_bound.md) | search | 209.57 | 207.35 | 211.88 | 204.13 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 44.96 | 41.82 | 42.75 | 46.24 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 31.58 | 30.40 | 32.58 | 23.66 | **1.0** | One loop with one load, and 14 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.71 | 1.33 | 1.32 | 1.28 | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 1.98 | 1.96 | 1.86 | 1.25 | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.61 | 1.21 | 1.20 | 4.86 | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 47.08 | 42.81 | 43.98 | 51.60 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 160.90 | 148.29 | 149.29 | 137.07 | **1.1** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 216.37 | 212.91 | 205.78 | 189.88 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [merge](merge.md) | word | 2.73 | 3.02 | 2.08 | 2.72 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.35 | 1.76 | 1.66 | 1.79 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.38 | 0.77 | 0.30 | 0.66 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.49 | 6.28 | 6.43 | 3.13 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.97 | 3.96 | 3.96 | 3.47 | **1.0** | As fast as gcc, and the carry comes without a jump |
