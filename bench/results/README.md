# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 07:54 UTC, commit 84e85d848  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

16 of 23 programs compile. In the middle, their code takes 1.7 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 1.00 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [dot](dot.md) | word | 0.99 | 1.01 | 0.51 | 0.72 | **1.0** | One loop, as with gcc |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.00 | 1.00 | 0.99 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.66 | 0.02 | 0.02 | 0.02 | **28.8** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.99 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 0.99 | 0.96 | 0.96 | 0.98 | **1.0** | As fast as gcc, with one test for each part of `i < n && …` |
| [count_bits](count_bits.md) | word | 4.06 | 4.52 | 0.30 | 2.22 | **0.9** | Each word is counted with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.86 | 3.91 | 3.92 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.61 | 7.82 | 7.85 | 7.85 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 11.01 | 11.68 | 12.23 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 210.34 | 211.45 | 212.93 | 205.94 | **1.0** | One loop with one load and one division by 2, which is a shift |
| [hash_probe](hash_probe.md) | lookup | 45.90 | 42.24 | 42.54 | 46.33 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 90.84 | 32.28 | 32.42 | 23.69 | **2.8** | The loop is there twice: once to see how far it gets, and once for the number |
| [utf8_valid](utf8_valid.md) | byte | 8.60 | 1.33 | 1.33 | 1.29 | **6.4** | One loop, but each round loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte | 2.02 | 1.91 | 1.94 | 1.31 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 4.93 | 1.27 | 1.27 | 4.92 | **3.9** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: a move of the index on each way, and a jump over one of them |
| [insertion_sort](insertion_sort.md) | word |  | 43.27 | 43.50 | 51.26 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 147.60 | 149.27 | 137.75 |  | **refused**: The loop of `partition` gives back the buffer and a place, and the reader makes two loops |
| [merge](merge.md) | word |  | 3.01 | 2.07 | 2.66 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.78 | 1.77 | 1.84 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 1.99 | 0.77 | 0.31 | 0.67 | **2.6** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry |  | 6.34 | 6.43 | 3.15 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 4.01 | 4.00 | 3.52 |  | **refused**: The buffer and the carry come from one loop now, but C can't take the three words that come back |
