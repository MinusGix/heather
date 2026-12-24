# Heather's compiler next to C and Rust

Written by `scripts/race`. [How to read it](../README.md), and [what would help most](../what-would-help.md).

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

24 of 24 programs compile. In the middle, their code takes 1.4 times as long as that of `gcc -O2`.

The numbers are cycles for one item, with data that fits in the first cache. A page for each program has the larger sizes and the machine code.

| program | an item is a | Heather | gcc -O2 | gcc -O3 native | rustc -O | Heather ÷ gcc -O2 | why |
|---|---|--:|--:|--:|--:|--:|---|
| [sum](sum.md) | word | 1.00 | 1.00 | 0.39 | 0.37 | **1.0** | The same loop as gcc's, instruction for instruction |
| [dot](dot.md) | word | 1.01 | 0.99 | 0.52 | 0.72 | **1.0** | The same loop as gcc's, instruction for instruction |
| [prefix_sums](prefix_sums.md) | word | 0.98 | 1.00 | 1.00 | 1.00 | **1.0** | As fast as gcc -O2, with one loop for the buffer and the total |
| [copy_bytes](copy_bytes.md) | byte | 0.67 | 0.02 | 0.02 | 0.02 | **29.1** | Five instructions copy one byte, and gcc sees that the loop is `memcpy` |
| [reverse](reverse.md) | word | 0.99 | 0.95 | 0.15 | 0.95 | **1.0** | As fast as gcc -O2, although the place on the right is computed anew in each round, and gcc steps two pointers |
| [find_byte](find_byte.md) | byte | 0.97 | 0.99 | 0.98 | 0.99 | **1.0** | As fast as gcc, with two tests in a round, as the source has them |
| [count_bits](count_bits.md) | word | 4.08 | 4.58 | 0.30 | 2.22 | **0.9** | Each word is counted with masks and a multiplication, in place |
| [fnv1a](fnv1a.md) | byte | 3.92 | 3.92 | 3.92 | 3.92 | **1.0** | Each byte waits for the multiplication before it, so there is nothing to win but the loop |
| [crc32](crc32.md) | byte | 7.84 | 7.85 | 7.85 | 7.84 | **1.0** | As fast as gcc, since each byte waits for the load before it |
| [sha256_block](sha256_block.md) | byte | 18.66 | 11.16 | 11.58 | 12.33 | **1.7** | There are more values than registers, so seven moves in a round go to the stack and nine reads come back, and a rotation takes five instructions and not one |
| [lower_bound](lower_bound.md) | search | 199.24 | 212.51 | 212.10 | 205.36 | **0.9** | The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round |
| [hash_probe](hash_probe.md) | lookup | 46.05 | 42.68 | 43.18 | 46.16 | **1.1** | One loop with one load |
| [parse_decimal](parse_decimal.md) | number | 47.47 | 32.72 | 32.49 | 23.68 | **1.5** | One loop with one load |
| [utf8_valid](utf8_valid.md) | byte | 3.81 | 1.33 | 1.35 | 1.22 | **2.9** | One loop that asks first whether a byte is a letter by itself, as gcc does |
| [base64](base64.md) | byte | 2.08 | 1.97 | 1.96 | 1.30 | **1.1** | Nearly as fast as gcc |
| [bubble_pass](bubble_pass.md) | word | 4.93 | 1.26 | 1.27 | 4.72 | **3.9** | The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move |
| [insertion_sort](insertion_sort.md) | word | 45.76 | 43.10 | 43.45 | 51.19 | **1.1** | The inner loop has 8 instructions, as many as gcc's, and the test `j <= i` of the source, which is only there for the proof, is gone |
| [quicksort](quicksort.md) | word | 170.83 | 147.08 | 141.46 | 134.43 | **1.2** | One loop for the buffer and the place |
| [heapsort](heapsort.md) | word | 217.87 | 205.72 | 199.99 | 185.88 | **1.1** | The test `2 * i + 1 < m` is made in three parts, 10 instructions, so that nothing in it can wrap: `2 * i` fits, 2 <= m, and `2 * i <= m - 2` |
| [merge](merge.md) | word | 2.70 | 3.02 | 2.09 | 2.78 | **0.9** | Faster than gcc -O2 here, with nearly the same instructions |
| [sieve](sieve.md) | byte | 2.60 | 1.78 | 1.65 | 1.81 | **1.5** | The step of the inner loop is tested in two parts, `n - i` and then `p < n - i`, since `i + p` could wrap |
| [matmul](matmul.md) | product | 1.38 | 0.77 | 0.31 | 0.67 | **1.8** | All three loops are ours |
| [levenshtein](levenshtein.md) | entry | 4.31 | 6.42 | 6.27 | 3.11 | **0.7** | Faster than gcc -O2, with one loop and no saves in it |
| [add_big](add_big.md) | word | 4.00 | 3.98 | 3.79 | 3.43 | **1.0** | As fast as gcc, and the carry comes without a jump |
