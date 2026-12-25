# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-25 01:19 UTC, commit e3b4e6463  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

40 of 40 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.0 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.84 and 1.30.
A few programs move the average a lot: 8 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.96 | 1.02 | 0.40 | 0.37 | **0.9** | **2.4** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 1.01 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 0.99 | 0.15 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.36 | 0.98 | 0.39 | 0.37 | **0.4** | **0.9** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.13 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot_in_lanes](dot_in_lanes.md) | word | 0.71 | 1.02 | 0.50 | 0.73 | **0.7** | **1.4** | `dot` with the library's loop over two lists, eight words in a round, and a line of proof |
| [dot](dot.md) | word | 1.03 | 1.00 | 0.52 | 0.73 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 0.99 | 1.00 | 0.99 | 1.01 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.4** | **29.5** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.00 | 0.99 | 0.15 | 1.01 | **1.0** | **6.9** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.95 | 1.00 | 0.99 | 1.00 | **0.9** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 1.00 | 1.00 | 0.99 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [find_word](find_word.md) | byte | 0.17 | 0.43 | 0.44 | 5.45 | **0.4** | **0.4** | The first place of a word in a text, with a theorem that it is the first one |
| [count_bits](count_bits.md) | word | 4.01 | 4.63 | 0.30 | 2.24 | **0.9** | **13.3** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.86 | 3.86 | 3.96 | 3.89 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.90 | 7.91 | 7.92 | 7.89 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.29 | 12.04 | 11.75 | 12.47 | **1.1** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 208.41 | 216.65 | 219.06 | 215.88 | **1.0** | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 50.27 | 44.49 | 44.37 | 45.79 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 45.07 | 32.86 | 34.27 | 25.27 | **1.4** | **1.3** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.72 | 1.50 | 1.37 | 1.60 | **1.1** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.06 | 2.01 | 2.01 | 1.31 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.70 | 1.29 | 1.29 | 4.93 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 47.96 | 44.62 | 43.95 | 49.90 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 151.66 | 146.94 | 152.73 | 143.74 | **1.0** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 221.28 | 217.71 | 215.84 | 199.24 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 238.24 | 229.79 | 225.43 | 209.64 | **1.0** | **1.1** | As fast as gcc within the noise, with 86 instructions more for a road |
| [merge](merge.md) | word | 2.56 | 2.82 | 1.99 | 2.79 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.41 | 1.79 | 1.77 | 1.81 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.78 | 0.82 | 0.23 | 0.68 | **2.2** | **7.6** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.57 | 6.41 | 5.92 | 3.20 | **0.7** | **0.8** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 3.95 | 3.93 | 3.87 | 3.54 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 9.16 | 7.41 | 4.37 | 8.03 | **1.2** | **2.1** | The second call is a loop with a sum in our code, as in gcc's |
| [radix_sort](radix_sort.md) | word | 16.33 | 16.83 | 14.99 | 13.28 | **1.0** | **1.1** | Faster than gcc -O2 with more instructions |
| [interpreter](interpreter.md) | instruction | 7.52 | 7.13 | 7.26 | 6.80 | **1.1** | **1.0** | The compiler makes a tree of the ten tests, so there are at most four of them ([how](../../docs/native/compiler-design.md#one-word-against-many-numbers)) |
| [count_words](count_words.md) | word | 4.53 | 5.32 | 5.09 | 2.94 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.15 | 6.99 | 7.04 | 8.83 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.02 | 1.82 | 1.91 | 3.48 | **1.7** | **1.6** | In the first cache gcc is 1.6 times as fast |
| [json_scan](json_scan.md) | byte | 4.58 | 2.91 | 2.79 | 3.06 | **1.6** | **1.6** | One comparison and then four, without a jump, for each byte of a number or word, to find where it ends |
