# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 20:32 UTC, commit 72f2826f6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

37 of 38 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.1 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.88 and 1.38.
A few programs move the average a lot: 8 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.02 | 1.02 | 0.40 | 0.37 | **1.0** | **2.5** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 1.02 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 1.02 | 0.15 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.38 | 1.02 | 0.40 | 0.38 | **0.4** | **0.9** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.13 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 1.03 | 1.03 | 0.52 | 0.73 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.02 | 1.02 | 1.02 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.67 | 0.02 | 0.02 | 0.02 | **28.8** | **28.8** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.01 | 1.01 | 0.15 | 1.01 | **1.0** | **6.7** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 1.00 | 1.00 | 1.01 | 1.00 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.98 | 1.00 | 1.01 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.04 | 4.66 | 0.31 | 2.23 | **0.9** | **13.2** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.96 | 4.00 | 4.00 | 3.99 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.95 | 8.02 | 7.93 | 8.01 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.21 | 11.32 | 11.83 | 12.53 | **1.2** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 209.71 | 219.57 | 216.26 | 207.85 | **1.0** | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 49.95 | 44.30 | 43.86 | 45.94 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 44.97 | 33.09 | 33.06 | 24.62 | **1.4** | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.69 | 1.49 | 1.31 | 1.38 | **1.1** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.06 | 2.01 | 2.01 | 1.30 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.71 | 1.29 | 1.30 | 5.03 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 47.18 | 44.10 | 43.00 | 49.86 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 156.53 | 146.39 | 152.88 | 145.71 | **1.1** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 218.85 | 219.42 | 216.08 | 199.75 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 247.11 | 231.53 | 227.24 | 207.21 | **1.1** | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.58 | 2.79 | 1.98 | 2.76 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.42 | 1.82 | 1.80 | 1.81 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.72 | 0.79 | 0.23 | 0.69 | **2.2** | **7.4** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.63 | 6.58 | 6.42 | 3.19 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.06 | 4.06 | 4.08 | 3.58 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 13.17 | 7.50 | 4.49 | 7.98 | **1.8** | **2.9** | One queen after the other is tried with a call, where gcc has a loop |
| [radix_sort](radix_sort.md) | word | 21.87 | 17.04 | 13.87 | 12.15 | **1.3** | **1.6** | The count of the shift isn't kept in `rcx`, the only register that a shift takes it from |
| [interpreter](interpreter.md) | instruction | 9.73 | 7.16 | 7.19 | 6.73 | **1.4** | **1.4** | Ten tests one after the other, where gcc jumps through a table |
| [count_words](count_words.md) | word | 4.50 | 5.01 | 5.09 | 2.97 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.22 | 6.97 | 7.13 | 8.83 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.75 | 1.78 | 1.86 | 3.48 | **2.1** | **2.0** | In the first cache gcc is twice as fast |
| [json_scan](json_scan.md) | byte |  | 2.89 | 2.78 | 2.99 |  |  | **refused**: Eight comparisons for each byte of a number or word, to find where it ends |
