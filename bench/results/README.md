# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 05:50 UTC, commit 9588fd5bc  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

16 of 23 programs compile. In the middle, their code takes 1.8 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.01 | 1.00 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, with two instructions more: a jump back, and one that clears the upper half of a word that is clear already |
| [dot](dot.md) | word | 1.50 | 1.01 | 0.50 | 0.72 | **1.5** | One loop, as with gcc |
| [prefix_sums](prefix_sums.md) | word | 1.01 | 1.00 | 1.00 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.82 | 0.02 | 0.02 | 0.02 | **35.9** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.99 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 0.99 | 0.99 | 0.99 | 0.98 | **1.0** | As fast as gcc, with one test for each part of `i < n && …` |
| [count_bits](count_bits.md) | word | 3.89 | 4.59 | 0.30 | 2.22 | **0.8** | Each word is counted with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.92 | 3.92 | 3.92 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 6.86 | 7.76 | 7.75 | 7.84 | **0.9** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 11.23 | 11.57 | 12.18 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 206.87 | 211.40 | 212.47 | 204.74 | **1.0** | One loop with one load and one division by 2, which is a shift |
| [hash_probe](hash_probe.md) | lookup | 50.43 | 43.18 | 42.98 | 46.55 | **1.2** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 84.49 | 32.31 | 32.75 | 23.66 | **2.6** | The loop is there twice: once to see how far it gets, and once for the number |
| [utf8_valid](utf8_valid.md) | byte | 8.31 | 1.33 | 1.35 | 1.28 | **6.2** | One loop, but each round loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte | 2.08 | 1.92 | 1.97 | 1.31 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 4.75 | 1.25 | 1.25 | 4.86 | **3.8** | The stores are behind an `if`, as in C, and a round has three instructions more than gcc's: two moves of the index, and a jump back |
| [insertion_sort](insertion_sort.md) | word |  | 42.25 | 42.63 | 50.57 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 148.00 | 145.88 | 136.75 |  | **refused**: The loop of `partition` gives back the buffer and a place, and the reader makes two loops |
| [merge](merge.md) | word |  | 3.02 | 2.08 | 2.73 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.78 | 1.73 | 1.79 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 2.00 | 0.77 | 0.29 | 0.67 | **2.6** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry |  | 6.43 | 6.43 | 3.13 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 3.96 | 4.01 | 3.52 |  | **refused**: The buffer and the carry come from one loop now, but C can't take the three words that come back |
