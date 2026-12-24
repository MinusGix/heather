# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

37 of 37 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.1 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.94 and 1.44.
A few programs move the average a lot: 8 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.02 | 1.02 | 0.40 | 0.38 | **1.0** | **2.6** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.16 | 1.02 | 0.15 | 0.17 | **0.2** | **1.0** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.15 | 1.02 | 0.15 | 0.17 | **0.1** | **1.0** | `checksum` with its two loops written in the program |
| [xor_into](xor_into.md) | byte | 0.06 | 1.11 | 0.04 | 0.06 | **0.1** | **1.5** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 1.03 | 1.03 | 0.52 | 0.73 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.02 | 1.02 | 1.01 | 1.02 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.0** | **29.1** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.01 | 1.01 | 0.15 | 1.00 | **1.0** | **6.7** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.99 | 1.01 | 1.00 | 1.00 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.06 | 1.01 | 1.01 | 1.01 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.02 | 4.69 | 0.31 | 2.21 | **0.9** | **13.1** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 4.00 | 4.00 | 4.00 | 4.00 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 8.01 | 8.02 | 8.02 | 8.01 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.26 | 11.45 | 11.82 | 12.54 | **1.2** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 211.74 | 219.39 | 218.94 | 208.81 | **1.0** | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 50.11 | 44.26 | 44.18 | 45.82 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 44.81 | 33.23 | 33.14 | 24.86 | **1.3** | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.74 | 1.48 | 1.34 | 1.38 | **1.2** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.06 | 2.01 | 2.01 | 1.29 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.71 | 1.29 | 1.29 | 5.03 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 47.62 | 44.09 | 44.10 | 50.84 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 177.29 | 146.49 | 152.71 | 145.22 | **1.2** | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 221.83 | 220.20 | 213.91 | 199.06 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 248.05 | 230.72 | 225.73 | 209.49 | **1.1** | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.81 | 2.78 | 2.03 | 2.76 | **1.0** | **1.4** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.42 | 1.82 | 1.81 | 1.86 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.72 | 0.79 | 0.23 | 0.69 | **2.2** | **7.4** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.65 | 6.48 | 6.54 | 3.21 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.11 | 4.04 | 4.09 | 3.58 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 13.34 | 7.50 | 4.49 | 7.74 | **1.8** | **3.0** | One queen after the other is tried with a call, where gcc has a loop |
| [radix_sort](radix_sort.md) | word | 22.22 | 17.23 | 13.90 | 12.23 | **1.3** | **1.6** | The count of the shift isn't kept in `rcx`, the only register that a shift takes it from |
| [interpreter](interpreter.md) | instruction | 9.64 | 7.16 | 7.17 | 6.75 | **1.3** | **1.3** | Ten tests one after the other, where gcc jumps through a table |
| [count_words](count_words.md) | word | 4.52 | 5.05 | 5.06 | 2.93 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.27 | 7.13 | 7.14 | 8.91 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.77 | 1.79 | 1.85 | 3.53 | **2.1** | **2.0** | In the first cache gcc is twice as fast |
| [json_scan](json_scan.md) | byte | 6.42 | 2.91 | 2.79 | 3.04 | **2.2** | **2.3** | Eight comparisons for each byte of a number or word, to find where it ends |
