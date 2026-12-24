# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

21 of 23 programs compile. In the middle, their code takes 2.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.25 | 0.94 | 0.38 | 0.35 | **1.3** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 1.86 | 1.00 | 0.46 | 0.71 | **1.9** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word | 1.14 | 0.96 | 0.96 | 1.00 | **1.2** | The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 0.96 | 0.02 | 0.02 | 0.02 | **42.5** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.99 | 0.14 | 0.99 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 1.89 | 0.98 | 0.98 | 0.84 | **1.9** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 4.47 | 4.38 | 0.25 | 2.19 | **1.0** | The loop is there twice, and each counts with masks and a multiplication |
| [fnv1a](fnv1a.md) | byte | 3.30 | 3.24 | 3.85 | 3.90 | **1.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 7.83 | 7.81 | 7.62 | 7.82 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 21.85 | 12.92 | 11.55 | 13.15 | **1.7** | Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 394.89 | 213.47 | 213.86 | 206.45 | **1.8** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 40.18 | 39.62 | 39.40 | 46.69 | **1.0** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 91.54 | 32.91 | 31.36 | 23.85 | **2.8** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 8.73 | 1.31 | 1.84 | 1.28 | **6.7** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.97 | 1.96 | 1.30 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 4.83 | 1.39 | 1.28 | 4.68 | **3.5** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word | 86.77 | 43.23 | 29.36 | 49.93 | **2.0** | A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word | 195.21 | 150.58 | 163.46 | 138.75 | **1.3** | The loop of `partition` gives back the buffer and a place, and the compiler makes two loops |
| [merge](merge.md) | word | 3.34 | 2.99 | 1.95 | 2.70 | **1.1** | The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte | 4.19 | 1.69 | 1.76 | 1.82 | **2.5** | A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 5.07 | 0.77 | 0.28 | 0.63 | **6.6** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 6.52 | 6.40 | 3.10 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word | 14.71 | 3.89 | 3.44 | 3.41 | **3.8** | The compiler needs the buffer and the carry from one loop, and makes two |
