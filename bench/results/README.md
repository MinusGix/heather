# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 01:58 UTC, commit 3f2aa1b62  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

14 of 23 programs compile. In the middle, their code takes 4.0 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 3.00 | 0.91 | 0.37 | 0.34 | **3.3** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 3.41 | 0.90 | 0.46 | 0.69 | **3.8** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word |  | 0.90 | 0.92 | 0.94 |  | **refused**: The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 1.07 | 0.02 | 0.02 | 0.02 | **49.2** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.90 | 0.87 | 0.14 | 0.92 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 4.89 | 0.88 | 0.89 | 0.94 | **5.5** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 7.82 | 4.51 | 0.30 | 2.09 | **1.7** | The compiler refuses `popcount`, so the bits are counted with masks and a multiplication, in two loops |
| [fnv1a](fnv1a.md) | byte | 7.14 | 3.57 | 3.56 | 3.49 | **2.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 7.05 | 7.14 | 7.03 | 6.91 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 10.97 | 10.41 | 11.35 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 1237.38 | 196.86 | 201.50 | 192.92 | **6.3** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 46.57 | 40.73 | 38.61 | 45.19 | **1.1** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 180.21 | 30.26 | 29.25 | 21.67 | **6.0** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 30.26 | 1.10 | 1.10 | 1.12 | **27.4** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.77 | 1.74 | 1.33 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 2.70 | 1.08 | 1.11 | 4.42 | **2.5** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word |  | 41.59 | 40.82 | 46.61 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 135.79 | 136.11 | 125.05 |  | **refused**: A function that calls itself can't be compiled here yet |
| [merge](merge.md) | word |  | 2.84 | 1.91 | 2.70 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.67 | 1.58 | 3.19 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 5.36 | 0.68 | 0.23 | 0.61 | **7.9** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 5.79 | 5.94 | 2.29 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 3.59 | 3.58 | 3.14 |  | **refused**: The compiler needs the buffer and the carry from one loop, and makes two |
