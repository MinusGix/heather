# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 03:54 UTC, commit 5882ac112  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

22 of 23 programs compile. In the middle, their code takes 2.1 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.37 | 1.00 | 0.36 | 0.34 | **1.4** | Each round copies the index twice and clears the upper half of a word that is clear already, 9 instructions for gcc's 5 |
| [dot](dot.md) | word | 1.90 | 0.93 | 0.42 | 0.71 | **2.0** | Each round copies the index twice and clears two words that are clear already, 12 instructions for gcc's 7 |
| [prefix_sums](prefix_sums.md) | word | 1.10 | 0.90 | 0.88 | 0.84 | **1.2** | Each round copies the index twice, and has its test at the top and a jump at the bottom |
| [copy_bytes](copy_bytes.md) | byte | 0.90 | 0.02 | 0.02 | 0.02 | **39.6** | One byte goes over in each round, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.99 | 0.14 | 0.96 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round |
| [find_byte](find_byte.md) | byte | 1.96 | 0.91 | 0.96 | 0.80 | **2.1** | `i < n && …` becomes a 0 or a 1, and then a second test asks which |
| [count_bits](count_bits.md) | word | 3.89 | 4.50 | 0.27 | 2.22 | **0.9** | As fast as gcc, with the same masks and the same multiplication, since not every processor has `popcnt` |
| [fnv1a](fnv1a.md) | byte | 3.84 | 3.81 | 3.44 | 3.73 | **1.0** | As fast as gcc, since each byte waits for the multiplication before it |
| [crc32](crc32.md) | byte | 7.54 | 7.56 | 7.64 | 7.78 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 19.65 | 11.23 | 11.61 | 11.75 | **1.7** | There are more values than registers, so some go to the stack and back in each round, and a rotation takes five instructions and not one |
| [lower_bound](lower_bound.md) | search | 392.95 | 212.59 | 211.58 | 190.73 | **1.8** | Each round divides by 2 with `div`, which is slow and works only with two fixed registers |
| [hash_probe](hash_probe.md) | lookup | 41.09 | 43.16 | 42.99 | 46.41 | **1.0** | Three times the instructions of gcc, because the test is made with 0s and 1s, and still as fast |
| [parse_decimal](parse_decimal.md) | number | 79.37 | 32.16 | 32.57 | 23.87 | **2.5** | In each round the digit is loaded three times, and the test, which has five parts joined with `&&` and `||`, passes from one part to the next as a 0 or a 1 |
| [utf8_valid](utf8_valid.md) | byte | 8.13 | 1.33 | 1.32 | 1.25 | **6.1** | Each round loads four bytes, with a test for each, before it asks whether the first is a letter by itself |
| [base64](base64.md) | byte |  | 1.97 | 1.96 | 1.35 |  | **refused**: The table of letters is refused |
| [bubble_pass](bubble_pass.md) | word | 5.62 | 1.26 | 1.07 | 4.93 | **4.5** | gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay |
| [insertion_sort](insertion_sort.md) | word | 80.67 | 43.07 | 40.81 | 48.18 | **1.9** | The test of the inner loop has three parts and is made with 0s and 1s |
| [quicksort](quicksort.md) | word | 190.17 | 150.64 | 149.34 | 138.98 | **1.3** | The test of the loop in `partition` has three parts and is made with 0s and 1s, and a register goes to the stack and back in each round |
| [merge](merge.md) | word | 3.46 | 2.95 | 2.05 | 3.07 | **1.2** | The test is made with 0s and 1s, and a register goes to the stack and back in each round |
| [sieve](sieve.md) | byte | 4.22 | 1.78 | 1.67 | 1.83 | **2.4** | The test of the inner loop is made with 0s and 1s, and the 1 that it stores is put into a register in each round |
| [matmul](matmul.md) | product | 4.25 | 0.63 | 0.30 | 0.67 | **6.7** | Each round multiplies by 32 twice to find its places, and three registers go to the stack and back |
| [levenshtein](levenshtein.md) | entry | 5.98 | 6.42 | 6.08 | 3.11 | **0.9** | Faster than gcc -O2, although two registers go to the stack and back in each round |
| [add_big](add_big.md) | word | 13.80 | 3.66 | 3.88 | 3.51 | **3.8** | The carry comes from two jumps that nobody can predict, and gcc and Rust find it without one |
