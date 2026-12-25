# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-25 02:33 UTC, commit ffca562f7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

40 of 40 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.1 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.84 and 1.30.
A few programs move the average a lot: 8 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.01 | 1.02 | 0.40 | 0.37 | **1.0** | **2.5** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 1.00 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 1.00 | 0.15 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.38 | 0.99 | 0.39 | 0.37 | **0.4** | **1.0** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.11 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot_in_lanes](dot_in_lanes.md) | word | 0.73 | 1.02 | 0.53 | 0.73 | **0.7** | **1.4** | `dot` with the library's loop over two lists, eight words in a round, and a line of proof |
| [dot](dot.md) | word | 1.03 | 1.02 | 0.52 | 0.73 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 1.02 | 1.01 | 1.02 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **30.0** | **29.8** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.01 | 1.01 | 0.15 | 1.01 | **1.0** | **6.8** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.98 | 1.01 | 1.01 | 1.00 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.97 | 0.99 | 1.01 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [find_word](find_word.md) | byte | 0.16 | 0.44 | 0.44 | 5.47 | **0.4** | **0.4** | The first place of a word in a text, with a theorem that it is the first one |
| [count_bits](count_bits.md) | word | 4.02 | 4.70 | 0.30 | 2.22 | **0.9** | **13.2** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.95 | 3.89 | 3.97 | 3.96 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.97 | 8.02 | 8.00 | 7.96 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.29 | 11.56 | 11.83 | 12.57 | **1.1** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 210.44 | 219.56 | 218.40 | 209.29 | **1.0** | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 47.79 | 44.29 | 44.17 | 45.74 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 44.92 | 32.94 | 33.07 | 25.08 | **1.4** | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.71 | 1.50 | 1.34 | 1.40 | **1.1** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.04 | 2.01 | 2.01 | 1.34 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.70 | 1.29 | 1.29 | 5.01 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 47.25 | 43.21 | 43.74 | 50.73 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 151.09 | 148.41 | 152.74 | 147.39 | **1.0** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 217.69 | 219.13 | 213.46 | 197.94 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 244.42 | 232.15 | 226.04 | 208.29 | **1.1** | **1.1** | As fast as gcc within the noise, with 86 instructions more for a road |
| [merge](merge.md) | word | 2.56 | 2.82 | 2.02 | 2.77 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.41 | 1.82 | 1.81 | 1.85 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.75 | 0.80 | 0.23 | 0.68 | **2.2** | **7.5** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.63 | 6.58 | 6.58 | 3.21 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.06 | 4.09 | 4.01 | 3.59 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 9.01 | 7.50 | 4.47 | 7.81 | **1.2** | **2.0** | The second call is a loop with a sum in our code, as in gcc's |
| [radix_sort](radix_sort.md) | word | 16.13 | 17.28 | 14.34 | 12.11 | **0.9** | **1.1** | Faster than gcc -O2 with more instructions |
| [interpreter](interpreter.md) | instruction | 7.74 | 7.18 | 7.19 | 6.76 | **1.1** | **1.1** | The compiler makes a tree of the ten tests, so there are at most four of them ([how](../../docs/native/compiler-design.md#one-word-against-many-numbers)) |
| [count_words](count_words.md) | word | 4.59 | 5.10 | 5.17 | 2.94 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.23 | 7.06 | 7.00 | 8.88 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.05 | 1.83 | 1.86 | 3.47 | **1.7** | **1.6** | In the first cache gcc is 1.6 times as fast |
| [json_scan](json_scan.md) | byte | 4.70 | 2.88 | 2.78 | 2.93 | **1.6** | **1.7** | One comparison and then four, without a jump, for each byte of a number or word, to find where it ends |
