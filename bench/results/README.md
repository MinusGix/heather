# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 05:18 UTC, commit d72afa70e with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

15 of 23 programs compile. In the middle, their code takes 1.9 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.94 | 1.00 | 0.39 | 0.37 | **0.9** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 1.50 | 0.98 | 0.52 | 0.70 | **1.5** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word | 1.01 | 1.00 | 1.00 | 1.00 | **1.0** | The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 0.82 | 0.02 | 0.02 | 0.02 | **35.9** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.99 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 0.99 | 0.96 | 0.93 | 0.99 | **1.0** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 4.11 | 4.58 | 0.30 | 2.20 | **0.9** | The loop is there twice, and each counts with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.92 | 3.92 | 3.82 | **1.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 6.86 | 7.85 | 7.85 | 7.84 | **0.9** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 11.23 | 11.57 | 12.33 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 204.21 | 207.78 | 212.64 | 205.17 | **1.0** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 51.02 | 43.15 | 42.99 | 46.23 | **1.2** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 84.43 | 32.29 | 32.20 | 23.66 | **2.6** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 8.82 | 1.33 | 1.34 | 1.29 | **6.6** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.97 | 1.97 | 1.31 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 4.92 | 1.24 | 1.25 | 4.87 | **4.0** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word |  | 43.96 | 44.12 | 50.81 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 149.09 | 149.26 | 137.93 |  | **refused**: The loop of `partition` gives back the buffer and a place, and the compiler makes two loops |
| [merge](merge.md) | word |  | 3.02 | 2.07 | 2.59 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.76 | 1.73 | 1.84 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 3.13 | 0.77 | 0.31 | 0.66 | **4.1** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 6.43 | 6.43 | 3.14 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 3.96 | 4.01 | 3.47 |  | **refused**: The compiler needs the buffer and the carry from one loop, and makes two |
