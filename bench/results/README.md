# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

38 of 38 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.1 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.89 and 1.38.
A few programs move the average a lot: 8 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 1.01 | 0.39 | 0.37 | **1.0** | **2.6** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 1.02 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 1.00 | 0.15 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.37 | 1.00 | 0.40 | 0.37 | **0.4** | **0.9** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.11 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 1.02 | 1.02 | 0.52 | 0.73 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 0.99 | 0.97 | 1.00 | 1.02 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.5** | **29.8** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.00 | 1.00 | 0.15 | 1.00 | **1.0** | **6.7** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.99 | 1.01 | 1.00 | 1.01 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.98 | 0.97 | 0.99 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.01 | 4.65 | 0.30 | 2.17 | **0.9** | **13.5** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.99 | 3.80 | 3.90 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.98 | 7.68 | 7.87 | 7.84 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.23 | 11.47 | 11.83 | 12.56 | **1.2** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 208.58 | 218.39 | 219.96 | 204.67 | **1.0** | **0.9** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 49.67 | 43.84 | 44.22 | 45.24 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 44.84 | 33.20 | 32.91 | 24.91 | **1.4** | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.71 | 1.51 | 1.33 | 1.41 | **1.1** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.06 | 2.01 | 2.01 | 1.29 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.71 | 1.30 | 1.29 | 5.03 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 48.13 | 43.39 | 44.05 | 51.32 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 151.25 | 147.70 | 152.29 | 141.71 | **1.0** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 214.80 | 214.67 | 209.45 | 199.72 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 247.39 | 230.17 | 221.75 | 210.02 | **1.1** | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.53 | 2.67 | 1.99 | 2.79 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.42 | 1.82 | 1.80 | 1.83 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.78 | 0.82 | 0.23 | 0.66 | **2.2** | **7.7** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.61 | 6.57 | 6.57 | 3.25 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.99 | 3.91 | 3.97 | 3.55 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 13.34 | 7.48 | 4.50 | 7.98 | **1.8** | **3.0** | One queen after the other is tried with a call, where gcc has a loop |
| [radix_sort](radix_sort.md) | word | 22.26 | 17.80 | 14.67 | 12.61 | **1.3** | **1.5** | The count of the shift isn't kept in `rcx`, the only register that a shift takes it from |
| [interpreter](interpreter.md) | instruction | 7.53 | 7.16 | 7.18 | 6.71 | **1.1** | **1.0** | Ten tests one after the other, where gcc jumps through a table |
| [count_words](count_words.md) | word | 4.69 | 5.02 | 5.00 | 3.02 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.20 | 7.10 | 7.14 | 8.66 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.68 | 1.71 | 1.84 | 3.38 | **2.1** | **2.0** | In the first cache gcc is twice as fast |
| [json_scan](json_scan.md) | byte | 4.58 | 2.90 | 2.73 | 3.01 | **1.6** | **1.7** | Eight comparisons for each byte of a number or word, to find where it ends |
