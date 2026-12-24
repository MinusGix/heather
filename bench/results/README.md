# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 04:50 UTC, commit 23cbfd8b1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

14 of 23 programs compile. In the middle, their code takes 4.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 2.82 | 0.99 | 0.39 | 0.36 | **2.9** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 3.67 | 0.96 | 0.50 | 0.68 | **3.8** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word |  | 0.95 | 0.97 | 0.96 |  | **refused**: The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 0.98 | 0.02 | 0.02 | 0.02 | **44.6** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.98 | 0.98 | 0.15 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 4.87 | 0.95 | 0.98 | 0.94 | **5.1** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 8.62 | 4.58 | 0.29 | 2.16 | **1.9** | The loop is there twice, and each counts with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 7.38 | 3.76 | 3.88 | 3.88 | **2.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 7.69 | 7.85 | 7.64 | 7.42 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 11.21 | 11.59 | 12.34 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 1330.31 | 203.87 | 238.89 | 203.28 | **6.5** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 51.06 | 45.24 | 43.03 | 45.07 | **1.1** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 212.31 | 32.57 | 32.59 | 23.21 | **6.5** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 29.23 | 1.33 | 1.32 | 1.29 | **22.0** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.95 | 1.96 | 1.35 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 4.93 | 1.26 | 1.27 | 4.87 | **3.9** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word |  | 43.38 | 43.32 | 49.94 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 149.82 | 149.74 | 138.61 |  | **refused**: The loop of `partition` gives back the buffer and a place, and the compiler makes two loops |
| [merge](merge.md) | word |  | 2.79 | 2.03 | 2.70 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.61 | 1.76 | 1.85 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 7.47 | 0.77 | 0.29 | 0.67 | **9.7** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 6.43 | 6.31 | 3.13 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 3.96 | 4.00 | 3.46 |  | **refused**: The compiler needs the buffer and the carry from one loop, and makes two |
