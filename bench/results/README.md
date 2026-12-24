# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

22 of 23 programs compile. In the middle, their code takes 2.0 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.27 | 0.99 | 0.39 | 0.37 | **1.3** | Each round copies the index twice and clears the upper half of a word that is clear already, 9 instructions for gcc's 5 |
| [dot](dot.md) | word | 1.66 | 1.00 | 0.49 | 0.70 | **1.7** | Each round copies the index twice and clears two words that are clear already, 12 instructions for gcc's 7 |
| [prefix_sums](prefix_sums.md) | word | 1.22 | 0.94 | 0.95 | 1.00 | **1.3** | Each round copies the index twice, and has its test at the top and a jump at the bottom |
| [copy_bytes](copy_bytes.md) | byte | 0.93 | 0.02 | 0.02 | 0.02 | **42.1** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.96 | 0.99 | 0.14 | 0.98 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 1.95 | 0.98 | 0.98 | 0.96 | **2.0** | `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 4.17 | 4.19 | 0.30 | 2.22 | **1.0** | As fast as gcc, with the same masks and the same multiplication, since not every processor has `popcnt` |
| [fnv1a](fnv1a.md) | byte | 3.81 | 3.70 | 3.90 | 3.76 | **1.0** | As fast as gcc, since each byte waits for the multiplication before it |
| [crc32](crc32.md) | byte | 7.83 | 7.79 | 7.80 | 7.41 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 19.18 | 10.76 | 11.63 | 12.28 | **1.8** | There are more values than registers, so some go to the stack and back in each round, and a rotation takes five instructions and not one |
| [lower_bound](lower_bound.md) | search | 392.59 | 212.22 | 205.02 | 198.82 | **1.8** | Each round divides by 2 with `div`, which is slow and works only with two fixed registers |
| [hash_probe](hash_probe.md) | lookup | 42.64 | 46.69 | 42.58 | 46.28 | **0.9** | Three times the instructions of gcc, because the test is made with 0s and 1s, and still as fast |
| [parse_decimal](parse_decimal.md) | number | 81.31 | 31.66 | 32.43 | 23.72 | **2.6** | In each round the digit is loaded three times, and the test, which has five parts joined with `&&` and `||`, passes from one part to the next as a 0 or a 1 |
| [utf8_valid](utf8_valid.md) | byte | 7.62 | 1.30 | 1.33 | 1.17 | **5.8** | Each round loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.97 | 2.08 | 1.24 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 5.69 | 1.37 | 1.26 | 4.90 | **4.1** | gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay |
| [insertion_sort](insertion_sort.md) | word | 84.64 | 42.47 | 43.32 | 50.26 | **2.0** | The test of the inner loop has three parts and is made with 0s and 1s |
| [quicksort](quicksort.md) | word | 201.53 | 148.71 | 146.35 | 134.20 | **1.4** | The test of the loop in `partition` has three parts and is made with 0s and 1s, and a register goes to the stack and back in each round |
| [merge](merge.md) | word | 3.73 | 3.01 | 2.01 | 2.69 | **1.2** | The test is made with 0s and 1s, and a register goes to the stack and back in each round |
| [sieve](sieve.md) | byte | 4.25 | 1.65 | 1.73 | 1.81 | **2.6** | The test of the inner loop is made with 0s and 1s, and the 1 that it stores is put into a register in each round |
| [matmul](matmul.md) | product | 4.22 | 0.78 | 0.28 | 0.62 | **5.4** | Each round multiplies by 32 twice to find its places, and three registers go to the stack and back |
| [levenshtein](levenshtein.md) | entry | 5.55 | 6.37 | 6.42 | 3.15 | **0.9** | Faster than gcc -O2, although two registers go to the stack and back in each round |
| [add_big](add_big.md) | word | 14.87 | 3.68 | 3.94 | 2.21 | **4.0** | The carry comes from two jumps that nobody can predict, and gcc and Rust find it without one |
