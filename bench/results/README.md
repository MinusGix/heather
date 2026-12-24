# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 22:50 UTC, commit ccc7f31ea  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

38 of 38 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.1 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.87 and 1.35.
A few programs move the average a lot: 7 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 0.98 | 1.00 | 0.39 | 0.37 | **1.0** | **2.5** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 1.01 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 0.99 | 0.15 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.38 | 1.02 | 0.40 | 0.38 | **0.4** | **0.9** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.12 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 1.02 | 1.02 | 0.51 | 0.72 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.02 | 1.00 | 1.02 | 1.02 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.0** | **29.2** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 0.99 | 1.01 | 0.15 | 1.00 | **1.0** | **6.7** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.98 | 0.97 | 0.94 | 0.98 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 0.95 | 0.98 | 0.99 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.02 | 4.59 | 0.30 | 2.21 | **0.9** | **13.4** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 4.00 | 3.90 | 3.95 | 3.89 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.83 | 7.68 | 8.01 | 8.02 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.29 | 11.44 | 11.79 | 12.52 | **1.2** | **1.1** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 208.56 | 218.73 | 219.03 | 206.84 | **1.0** | **1.0** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 49.99 | 44.29 | 44.62 | 46.06 | **1.1** | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 44.85 | 32.76 | 33.05 | 24.94 | **1.4** | **1.4** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.71 | 1.48 | 1.35 | 1.41 | **1.2** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.05 | 2.01 | 2.01 | 1.33 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.70 | 1.30 | 1.30 | 5.00 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 47.60 | 44.10 | 43.42 | 50.13 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 150.33 | 147.10 | 152.98 | 141.99 | **1.0** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 218.39 | 216.33 | 207.94 | 196.54 | **1.0** | **1.1** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 239.70 | 230.84 | 223.42 | 199.40 | **1.0** | **1.1** | As fast as gcc within the noise, with 77 instructions more for a road |
| [merge](merge.md) | word | 2.53 | 2.78 | 1.95 | 2.76 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.41 | 1.80 | 1.77 | 1.85 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.77 | 0.80 | 0.23 | 0.68 | **2.2** | **7.6** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.64 | 6.58 | 6.48 | 3.21 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.03 | 4.07 | 4.05 | 3.51 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 9.15 | 7.47 | 4.38 | 7.62 | **1.2** | **2.1** | The second call is a loop with a sum in our code, as in gcc's |
| [radix_sort](radix_sort.md) | word | 15.84 | 17.27 | 15.04 | 12.66 | **0.9** | **1.1** | Faster than gcc -O2 with more instructions |
| [interpreter](interpreter.md) | instruction | 7.47 | 7.23 | 7.21 | 6.68 | **1.0** | **1.0** | The compiler makes a tree of the ten tests, so there are at most four of them ([how](../../docs/native/compiler-design.md#one-word-against-many-numbers)) |
| [count_words](count_words.md) | word | 4.62 | 5.06 | 5.15 | 3.05 | **0.9** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.22 | 6.96 | 7.02 | 8.93 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 2.99 | 1.81 | 1.84 | 3.61 | **1.6** | **1.6** | In the first cache gcc is 1.6 times as fast |
| [json_scan](json_scan.md) | byte | 4.46 | 2.85 | 2.73 | 3.02 | **1.6** | **1.6** | One comparison and then four, without a jump, for each byte of a number or word, to find where it ends |
