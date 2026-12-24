# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

14 of 23 programs compile. In the middle, their code takes 4.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 2.98 | 0.89 | 0.36 | 0.34 | **3.4** | The loop is there twice: once for the index and once for the total |
| [dot](dot.md) | word | 3.52 | 0.90 | 0.49 | 0.65 | **3.9** | The loop is there twice, and each round copies the index and clears two words that are clear already |
| [prefix_sums](prefix_sums.md) | word |  | 0.90 | 0.92 | 0.89 |  | **refused**: The compiler needs the buffer and the total from one loop, and makes two loops |
| [copy_bytes](copy_bytes.md) | byte | 1.03 | 0.02 | 0.02 | 0.02 | **47.1** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.94 | 0.87 | 0.14 | 0.89 | **1.1** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 4.92 | 0.85 | 0.87 | 0.89 | **5.8** | The loop is there twice, and each test is made twice: `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 8.17 | 4.43 | 0.30 | 2.01 | **1.8** | The compiler refuses `popcount`, so the bits are counted with masks and a multiplication, in two loops |
| [fnv1a](fnv1a.md) | byte | 7.14 | 3.49 | 3.57 | 3.52 | **2.0** | The loop is there twice |
| [crc32](crc32.md) | byte | 7.06 | 6.86 | 7.03 | 7.03 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte |  | 10.50 | 10.59 | 11.03 |  | **refused**: Eight values change places in each round, and each gets a loop of its own, so the function becomes too long |
| [lower_bound](lower_bound.md) | search | 1134.06 | 194.94 | 202.07 | 195.41 | **5.8** | The loop is there three times, for a function that returns one word |
| [hash_probe](hash_probe.md) | lookup | 46.06 | 39.45 | 39.19 | 42.75 | **1.2** | The loop is there twice, for the place and for the number of tries |
| [parse_decimal](parse_decimal.md) | number | 183.34 | 28.92 | 28.77 | 21.39 | **6.3** | The loop is there twice |
| [utf8_valid](utf8_valid.md) | byte | 29.05 | 1.12 | 1.15 | 1.12 | **25.9** | Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.77 | 1.88 | 1.28 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 2.90 | 1.06 | 1.08 | 4.50 | **2.7** | This is the form that stores both words in every round |
| [insertion_sort](insertion_sort.md) | word |  | 40.92 | 41.57 | 47.68 |  | **refused**: A store right after the inner loop can't be read |
| [quicksort](quicksort.md) | word |  | 145.07 | 136.34 | 129.20 |  | **refused**: A function that calls itself can't be compiled here yet |
| [merge](merge.md) | word |  | 2.77 | 1.93 | 2.81 |  | **refused**: The buffer goes from one loop to the function that copies the rest, and that can't be read |
| [sieve](sieve.md) | byte |  | 1.62 | 1.64 | 3.14 |  | **refused**: A store right after the inner loop can't be read |
| [matmul](matmul.md) | product | 5.37 | 0.69 | 0.23 | 0.63 | **7.8** | Only the inner loop compiles, and the two around it are in C |
| [levenshtein](levenshtein.md) | entry |  | 5.78 | 5.68 | 2.22 |  | **refused**: The row has one word more than the string, and a test against `Succ(len(ys))` can't be read |
| [add_big](add_big.md) | word |  | 3.66 | 3.66 | 3.40 |  | **refused**: The compiler needs the buffer and the carry from one loop, and makes two |
