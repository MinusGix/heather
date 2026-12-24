# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 11:13 UTC, commit 50e2567f4  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

24 of 24 programs compile. In the middle, their code takes 1.3 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.98 | 0.96 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [dot](dot.md) | word | 1.00 | 0.99 | 0.49 | 0.70 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 0.96 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **28.8** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.98 | 0.97 | 0.14 | 0.96 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.98 | 0.95 | 0.93 | 0.97 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [count_bits](count_bits.md) | word | 4.07 | 4.41 | 0.30 | 2.18 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.80 | 3.81 | 3.85 | 3.87 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.49 | 7.54 | 7.45 | 7.67 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.78 | 11.10 | 11.54 | 12.01 | **1.2** | There are more values than registers, so [six moves in a round](../../issues/native-moves-in-sha256-rounds.md) go to the stack and eight reads come back |
| [lower_bound](lower_bound.md) | search | 198.59 | 205.98 | 210.23 | 201.47 | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 44.02 | 42.38 | 42.46 | 46.26 | **1.0** | One loop with one load, and 14 instructions for a digit, where gcc has 16 |
| [parse_decimal](parse_decimal.md) | number | 27.89 | 31.37 | 31.88 | 22.59 | **0.9** | One loop with one load, and 14 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 3.85 | 1.32 | 1.32 | 1.29 | **2.9** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.08 | 1.94 | 1.92 | 1.27 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 4.86 | 1.26 | 1.27 | 4.55 | **3.9** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 48.34 | 41.69 | 42.91 | 49.97 | **1.2** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 171.42 | 148.75 | 148.05 | 137.98 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 220.76 | 211.41 | 194.18 | 195.38 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [merge](merge.md) | word | 2.62 | 2.99 | 2.06 | 2.70 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.45 | 1.74 | 1.75 | 1.84 | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.36 | 0.77 | 0.30 | 0.66 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.49 | 6.41 | 6.43 | 3.11 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.02 | 3.91 | 3.85 | 3.43 | **1.0** | As fast as gcc, and the carry comes without a jump |
