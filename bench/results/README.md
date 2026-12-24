# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 07:06 UTC, commit 74d79f5b5 with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

24 of 24 programs compile. In the middle, their code takes 1.6 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 0.97 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, with two instructions more: a jump back, and one that clears the upper half of a word that is clear already |
| [dot](dot.md) | word | 1.49 | 0.95 | 0.51 | 0.72 | **1.6** | One loop, as with gcc |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 0.92 | 0.78 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.82 | 0.01 | 0.02 | 0.02 | **55.6** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.98 | 0.91 | 0.15 | 0.93 | **1.1** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 0.99 | 0.97 | 0.98 | 0.99 | **1.0** | As fast as gcc, with one test for each part of `i < n && …` |
| [count_bits](count_bits.md) | word | 4.11 | 4.57 | 0.28 | 2.11 | **0.9** | Each word is counted with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.68 | 3.90 | 3.54 | 3.90 | **0.9** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 6.60 | 7.80 | 7.83 | 7.30 | **0.8** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 19.52 | 11.19 | 10.63 | 12.33 | **1.7** | There are more values than registers, so seven moves in a round go to the stack and seven come back, and a rotation takes five instructions and not one |
| [lower_bound](lower_bound.md) | search | 200.35 | 214.39 | 212.24 | 207.66 | **0.9** | One loop with one load and one division by 2, which is a shift |
| [hash_probe](hash_probe.md) | lookup | 53.51 | 43.03 | 40.42 | 42.23 | **1.2** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 43.55 | 32.27 | 33.07 | 24.12 | **1.3** | One loop with one load |
| [utf8_valid](utf8_valid.md) | byte | 6.78 | 1.28 | 1.33 | 1.29 | **5.3** | One loop, but each round loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte | 2.06 | 2.15 | 1.92 | 1.30 | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 4.90 | 1.26 | 0.96 | 4.90 | **3.9** | The stores are behind an `if`, as in C, and a round has three instructions more than gcc's: two moves of the index, and a jump back |
| [insertion_sort](insertion_sort.md) | word | 56.81 | 40.51 | 42.60 | 49.99 | **1.4** | The inner loop has 12 instructions, and gcc's 8 |
| [quicksort](quicksort.md) | word | 171.56 | 150.52 | 144.51 | 137.65 | **1.1** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 227.92 | 213.00 | 200.47 | 186.07 | **1.1** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [merge](merge.md) | word | 2.71 | 2.90 | 2.08 | 2.70 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 2.21 | 1.71 | 1.66 | 1.84 | **1.3** | The step of the inner loop is tested in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap |
| [matmul](matmul.md) | product | 1.90 | 0.74 | 0.31 | 0.66 | **2.6** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.94 | 6.18 | 6.12 | 3.14 | **0.8** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 13.69 | 3.91 | 3.95 | 3.31 | **3.5** | The carry comes from two jumps that nobody can predict, and gcc and Rust find it without one |
