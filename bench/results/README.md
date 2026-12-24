# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 02:13 UTC, commit c6a199d86  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

14 of 23 programs compile. In the middle, their code takes 4.0 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 2.95 | 0.92 | 0.35 | 0.35 | **3.2** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 3.45 | 0.99 | 0.48 | 0.69 | **3.5** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word |  | 0.91 | 0.91 | 0.95 |  | **refused**: The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 1.05 | 0.02 | 0.02 | 0.02 | **46.4** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.92 | 0.88 | 0.13 | 0.86 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 4.90 | 0.99 | 0.97 | 0.90 | **5.0** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 8.09 | 4.69 | 0.27 | 2.04 | **1.7** | The loop is there twice, and each counts with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 7.14 | 3.56 | 3.66 | 3.54 | **2.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 7.08 | 7.10 | 7.12 | 7.12 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 10.92 | 10.19 | 11.44 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 1162.16 | 195.61 | 210.11 | 198.44 | **5.9** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 49.03 | 40.65 | 39.27 | 41.87 | **1.2** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 187.65 | 28.54 | 29.02 | 21.09 | **6.6** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 28.84 | 1.17 | 1.14 | 1.13 | **24.7** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.79 | 1.80 | 1.28 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 3.02 | 1.08 | 1.13 | 4.43 | **2.8** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word |  | 40.11 | 41.57 | 46.78 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 136.77 | 144.78 | 132.19 |  | **refused**: The loop of `partition` gives back the buffer and a place, and the compiler makes two loops |
| [merge](merge.md) | word |  | 2.70 | 1.99 | 2.75 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.66 | 1.57 | 3.17 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 5.86 | 0.68 | 0.23 | 0.61 | **8.6** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 5.93 | 6.02 | 2.39 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 3.82 | 3.65 | 3.20 |  | **refused**: The compiler needs the buffer and the carry from one loop, and makes two |
