# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 09:24 UTC, commit 1297548e1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

24 of 24 programs compile. In the middle, their code takes 1.5 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.99 | 0.99 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [dot](dot.md) | word | 1.01 | 1.01 | 0.52 | 0.72 | **1.0** | One loop, as with gcc |
| [prefix_sums](prefix_sums.md) | word | 0.99 | 1.00 | 1.00 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.67 | 0.02 | 0.02 | 0.02 | **29.1** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.98 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 0.97 | 0.95 | 0.99 | 0.99 | **1.0** | As fast as gcc, with one test for each part of `i < n && …` |
| [count_bits](count_bits.md) | word | 4.06 | 4.59 | 0.30 | 2.20 | **0.9** | Each word is counted with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.92 | 3.91 | 3.71 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.52 | 7.85 | 7.85 | 7.85 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 18.77 | 11.23 | 11.58 | 12.33 | **1.7** | There are more values than registers, so seven moves in a round go to the stack and seven come back, and a rotation takes five instructions and not one |
| [lower_bound](lower_bound.md) | search | 199.11 | 212.31 | 212.40 | 204.83 | **0.9** | One loop with one load and one division by 2, which is a shift |
| [hash_probe](hash_probe.md) | lookup | 45.98 | 43.24 | 43.22 | 46.07 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 47.69 | 31.01 | 32.54 | 23.76 | **1.5** | One loop with one load |
| [utf8_valid](utf8_valid.md) | byte | 4.05 | 1.33 | 1.35 | 1.29 | **3.0** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.08 | 1.97 | 1.97 | 1.30 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 4.93 | 1.27 | 1.26 | 4.92 | **3.9** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: a move of the index on each way, and a jump over one of them |
| [insertion_sort](insertion_sort.md) | word | 48.56 | 43.31 | 43.36 | 51.81 | **1.1** | The inner loop has 12 instructions, and gcc's 8 |
| [quicksort](quicksort.md) | word | 171.06 | 146.34 | 148.65 | 137.57 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 220.40 | 213.70 | 211.27 | 195.17 | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [merge](merge.md) | word | 2.57 | 3.02 | 2.08 | 2.70 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 2.60 | 1.78 | 1.77 | 1.84 | **1.5** | The step of the inner loop is tested in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap |
| [matmul](matmul.md) | product | 1.99 | 0.77 | 0.31 | 0.67 | **2.6** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 7.36 | 6.42 | 6.43 | 3.13 | **1.1** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 14.22 | 3.98 | 4.01 | 3.51 | **3.6** | The carry comes from two jumps that nobody can predict, and gcc and Rust find it without one |
