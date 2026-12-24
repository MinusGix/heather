# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 04:33 UTC, commit 0d0b992e7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

15 of 23 programs compile. In the middle, their code takes 1.9 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.01 | 1.00 | 0.39 | 0.37 | **1.0** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 1.50 | 1.01 | 0.52 | 0.72 | **1.5** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word | 0.98 | 1.00 | 1.00 | 1.00 | **1.0** | The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 0.82 | 0.02 | 0.02 | 0.02 | **36.0** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.99 | 0.15 | 0.95 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 0.99 | 0.99 | 0.99 | 0.99 | **1.0** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 4.11 | 4.34 | 0.30 | 2.22 | **0.9** | The loop is there twice, and each counts with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.87 | 3.92 | 3.88 | 3.71 | **1.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 6.86 | 7.85 | 7.85 | 7.68 | **0.9** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 10.83 | 11.58 | 12.33 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 205.42 | 211.70 | 211.88 | 203.56 | **1.0** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 48.81 | 43.19 | 43.06 | 46.24 | **1.1** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 83.25 | 32.47 | 32.81 | 23.57 | **2.6** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 8.43 | 1.33 | 1.33 | 1.29 | **6.3** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.97 | 1.97 | 1.31 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 4.92 | 1.26 | 1.25 | 4.86 | **3.9** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word |  | 41.65 | 42.55 | 51.29 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 148.97 | 148.87 | 137.66 |  | **refused**: The loop of `partition` gives back the buffer and a place, and the compiler makes two loops |
| [merge](merge.md) | word |  | 3.01 | 2.08 | 2.77 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.69 | 1.77 | 1.84 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 3.10 | 0.77 | 0.31 | 0.67 | **4.0** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 6.43 | 6.43 | 3.13 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 4.00 | 4.01 | 3.52 |  | **refused**: The compiler needs the buffer and the carry from one loop, and makes two |
