# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

38 of 38 programs compile. In the middle, their code takes 1.0 times as long as that of `gcc -O2`, and
1.0 times as long as that of `gcc -O3 -march=native`, which uses vectors. On average it is 0.89 and 1.38.
A few programs move the average a lot: 7 are at least twice as fast or slow as `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | ÷ gcc -O3 native | why |
|---|---|--:|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.01 | 1.02 | 0.38 | 0.37 | **1.0** | **2.7** | The same loop as gcc's, instruction for instruction |
| [checksum](checksum.md) | word | 0.13 | 0.99 | 0.15 | 0.17 | **0.1** | **0.9** | The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers |
| [checksum_by_hand](checksum_by_hand.md) | word | 0.13 | 0.97 | 0.14 | 0.17 | **0.1** | **0.9** | No |
| [sum_in_lanes](sum_in_lanes.md) | word | 0.37 | 1.02 | 0.38 | 0.37 | **0.4** | **1.0** | `sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof |
| [xor_into](xor_into.md) | byte | 0.05 | 1.12 | 0.04 | 0.06 | **0.0** | **1.4** | 64 bytes in a round, with the library's loop for writing |
| [dot](dot.md) | word | 1.03 | 0.99 | 0.52 | 0.72 | **1.0** | **2.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 1.00 | 0.98 | 0.98 | 0.97 | **1.0** | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.68 | 0.02 | 0.02 | 0.02 | **29.2** | **29.3** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [copy](copy.md) | byte | 0.02 | 0.02 | 0.02 | 0.02 | **1.0** | **1.0** | One `rep movsb`, as in the C library, which gcc and rustc call |
| [reverse](reverse.md) | word | 1.01 | 0.97 | 0.14 | 1.01 | **1.0** | **7.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 1.00 | 0.98 | 0.99 | 0.97 | **1.0** | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [find_in_lanes](find_in_lanes.md) | byte | 0.05 | 1.01 | 0.99 | 1.01 | **0.1** | **0.1** | `find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop |
| [count_bits](count_bits.md) | word | 4.03 | 4.67 | 0.30 | 2.19 | **0.9** | **13.3** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.82 | 3.88 | 3.91 | 3.87 | **1.0** | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.78 | 7.72 | 7.93 | 7.69 | **1.0** | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 13.53 | 11.31 | 11.71 | 12.50 | **1.2** | **1.2** | All words of a round are in registers, and the six that wait for the end are saved once before it |
| [lower_bound](lower_bound.md) | search | 206.79 | 218.24 | 218.50 | 207.98 | **0.9** | **0.9** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 50.50 | 43.74 | 43.22 | 46.10 | **1.2** | **1.2** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 43.85 | 33.32 | 33.11 | 24.83 | **1.3** | **1.3** | One loop with one load, and 13 instructions for a digit, where gcc has 16 |
| [utf8_valid](utf8_valid.md) | byte | 1.71 | 1.45 | 1.34 | 1.41 | **1.2** | **1.3** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.05 | 2.00 | 2.01 | 1.34 | **1.0** | **1.0** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 1.71 | 1.29 | 1.29 | 5.03 | **1.3** | **1.3** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 45.72 | 40.13 | 43.42 | 49.52 | **1.1** | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 152.02 | 142.61 | 152.38 | 142.70 | **1.1** | **1.0** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 215.44 | 218.89 | 213.56 | 196.45 | **1.0** | **1.0** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [kruskal](kruskal.md) | road | 238.64 | 232.44 | 223.84 | 211.50 | **1.0** | **1.1** | As fast as gcc within the noise, with 140 instructions more for a road |
| [merge](merge.md) | word | 2.56 | 2.76 | 2.00 | 2.72 | **0.9** | **1.3** | About as fast as gcc -O2, with nearly the same instructions |
| [sieve](sieve.md) | byte | 1.38 | 1.77 | 1.77 | 1.84 | **0.8** | **0.8** | The inner loop is as short as gcc's, but for the number to store, which goes [through a register](../../issues/native-store-a-constant.md) in each round |
| [matmul](matmul.md) | product | 1.75 | 0.79 | 0.23 | 0.66 | **2.2** | **7.7** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.64 | 6.53 | 6.52 | 3.13 | **0.7** | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.08 | 4.01 | 3.94 | 3.47 | **1.0** | **1.0** | As fast as gcc, and the carry comes without a jump |
| [queens](queens.md) | queen | 13.52 | 7.47 | 4.49 | 7.92 | **1.8** | **3.0** | One queen after the other is tried with a call, where gcc has a loop |
| [radix_sort](radix_sort.md) | word | 22.90 | 17.15 | 14.31 | 12.33 | **1.3** | **1.6** | The count of the shift isn't kept in `rcx`, the only register that a shift takes it from |
| [interpreter](interpreter.md) | instruction | 7.29 | 7.07 | 7.06 | 6.48 | **1.0** | **1.0** | The compiler makes a tree of the ten tests, so there are at most four of them ([how](../../docs/native/compiler-design.md#one-word-against-many-numbers)) |
| [count_words](count_words.md) | word | 4.92 | 4.96 | 5.26 | 2.93 | **1.0** | **0.9** | As fast as gcc, with half as many instructions more |
| [automaton](automaton.md) | byte | 7.29 | 7.08 | 7.09 | 8.87 | **1.0** | **1.0** | As fast as all others, since each load needs the one before: about seven cycles a byte, however the rest is written |
| [lz4](lz4.md) | byte | 3.06 | 1.88 | 1.85 | 3.33 | **1.6** | **1.7** | In the first cache gcc is twice as fast |
| [json_scan](json_scan.md) | byte | 4.48 | 2.91 | 2.76 | 3.05 | **1.5** | **1.6** | One comparison and then four, without a jump, for each byte of a number or word, to find where it ends |
