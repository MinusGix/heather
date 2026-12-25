# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 23:34 UTC, commit 227e91c1b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

39 of 39 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.1 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.86 and 1.35.
A few programs move the average a lot: 7 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.01 | 1.00 | 0.39 | 0.38 | **1.0** | **2.6** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 0.99 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 1.02 | 0.15 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.38 | 1.01 | 0.40 | 0.38 | **0.4** | **0.9** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.13 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot_in_lanes](dot_in_lanes.md) | word | 0.73 | 1.01 | 0.52 | 0.73 | **0.7** | **1.4** | `dot` with the library's loop over two lists, eight words in a round, and a line of proof |
| [dot](dot.md) | word | 1.03 | 1.02 | 0.52 | 0.73 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.02 | 1.02 | 1.02 | 1.02 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.0** | **29.0** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.00 | 1.01 | 0.15 | 1.00 | **1.0** | **6.6** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 1.01 | 1.01 | 1.01 | 1.01 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 1.00 | 1.00 | 1.01 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.01 | 4.70 | 0.31 | 2.20 | **0.9** | **13.1** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 4.00 | 3.98 | 3.93 | 3.95 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.99 | 8.02 | 7.97 | 8.02 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.32 | 11.38 | 11.82 | 12.57 | **1.2** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 209.51 | 216.27 | 214.64 | 209.16 | **1.0** | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 49.44 | 43.88 | 43.40 | 45.68 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 45.14 | 33.10 | 33.01 | 24.69 | **1.4** | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.68 | 1.48 | 1.33 | 1.41 | **1.1** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.04 | 2.01 | 1.99 | 1.32 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.70 | 1.29 | 1.29 | 5.03 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 46.93 | 44.09 | 44.59 | 51.36 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 151.14 | 146.89 | 152.13 | 143.48 | **1.0** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 219.44 | 219.54 | 215.54 | 195.80 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 239.14 | 230.83 | 227.04 | 209.03 | **1.0** | **1.1** | As fast as gcc within the noise, with 77 instructions more for a road |
| [merge](merge.md) | word | 2.55 | 2.82 | 2.02 | 2.76 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.41 | 1.82 | 1.79 | 1.84 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.71 | 0.79 | 0.23 | 0.69 | **2.2** | **7.4** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.65 | 6.58 | 6.57 | 3.22 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.11 | 4.08 | 4.09 | 3.59 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 9.18 | 7.49 | 4.37 | 7.97 | **1.2** | **2.1** | The second call is a loop with a sum in our code, as in gcc's |
| [radix_sort](radix_sort.md) | word | 16.02 | 17.05 | 13.97 | 12.34 | **0.9** | **1.1** | Faster than gcc -O2 with more instructions |
| [interpreter](interpreter.md) | instruction | 7.47 | 7.19 | 7.16 | 6.63 | **1.0** | **1.0** | The compiler makes a tree of the ten tests, so there are at most four of them ([how](../../docs/native/compiler-design.md#one-word-against-many-numbers)) |
| [count_words](count_words.md) | word | 4.71 | 5.11 | 5.07 | 2.92 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.30 | 7.11 | 6.95 | 8.91 | **1.0** | **1.1** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.06 | 1.76 | 1.84 | 3.57 | **1.7** | **1.7** | In the first cache gcc is 1.6 times as fast |
| [json_scan](json_scan.md) | byte | 4.64 | 2.85 | 2.76 | 3.04 | **1.6** | **1.7** | One comparison and then four, without a jump, for each byte of a number or word, to find where it ends |
