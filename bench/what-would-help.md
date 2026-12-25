# What would help most

The first part is about searching text, and new. [The second](#seven-programs-like-real-ones) is about seven larger programs, and [the third](#the-first-23-programs) about the first 23. Both are mostly done.

## Searching, beside ripgrep

Written on 2026-12-25, for [the grep in Heather](../issues/grep-in-heather.md), which is to take at most twice as long as `rg`. [The race for searching](search/README.md) puts our proved searches into a small frame in C that reads and prints.

**For a word we are there.** `find_word` takes 0.6 to 1.1 times as long as `rg`, whether the word is frequent, rare or not there. **For patterns, it depends on what the search does before it walks the table.** Milliseconds for 78 MB of Heather's own files, [all numbers here](search/results.md):

| Looked for | rg | grep | ours, the table alone | ours, the best that was tried |
| --- | --: | --: | --: | --: |
| `theorem` | 26 | 62 | | 27 |
| `ferret`, which isn't there | 21 | 75 | | 20 |
| `\btheorem\b` | 28 | 63 | 172 | 43, a word first |
| `[0-9]+\.[0-9]+` | 53 | 70 | 172 | 87, a loop for the start |
| `[A-Z][0-9][A-Z]` | 154 | 103 | 163 | 95, a loop for the start |

In this order:

| | Change | For | What it brings |
| --- | --- | --- | --- |
| 1 | **A word that every match has, and the table only for its line.** [Section 4 of the design](../docs/library/text-search-design.md#4-faster-than-the-table), steps 1 and 3. All parts are there, and the theorem that joins them isn't | the library's search | `\btheorem\b` 172 to 43 ms. Most patterns that people type have such a word |
| 2 | [**Around the word, and not the whole line**](../issues/search-looks-around-the-word-and-not-at-the-line.md) | the same | `[0-9]+\.[0-9]+` from 4.9 to 1.2 cycles a byte, so about 45 ms in place of 122 |
| 3 | [**A loop for the start of the table**](../issues/search-table-with-a-loop-for-its-start.md), if few bytes lead away from it | the same, one `if` | `[A-Z][0-9][A-Z]` 163 to 95 ms, and `rg` needs 154. In `\btheorem\b` it would cost a half more |
| 4 | [**Lines that are longer than the page**](../issues/a-line-that-is-longer-than-the-page.md) | the program around it | No time, but without it `hgrep` ends with an error on Heather's own files: 86 lines have more than 4 KB |
| 5 | [**Files 64 KB at a time**](../issues/files-are-read-a-page-at-a-time.md) | the library's files | 22 to 18 ms for a search, and 37 to 29 for `cat` |

**Where the rest goes.** Of the 20 ms for `ferret`, 14 are for reading the file, 5 for the search and 1 for starting. `rg` maps the file into its memory and waits for the same bytes in its search, so there is nothing to win.

**What isn't worth it now:**

- *AVX2 for `find_word`.* What `rg` uses has it, and in our frame that saves 0 to 5 ms of 20 to 27.
- *Vector registers for the start of a line.* 1.7 of 27 ms, and that is with a line in 30 that is printed.
- *Mapping the file.* No difference that shows.

After these five, more threads are the next thing that helps, one file for each.

## Seven programs like real ones

Written on 2026-12-24. Most of the race is one loop. These have several, with tests that depend on the data and calls: [`queens`](programs/queens/queens.hthr),
[`radix_sort`](programs/radix_sort/radix_sort.hthr), [`interpreter`](programs/interpreter/interpreter.hthr), [`count_words`](programs/count_words/count_words.hthr) (a hash table),
[`automaton`](programs/automaton/automaton.hthr) (a regular expression), [`lz4`](programs/lz4/lz4.hthr) and [`json_scan`](programs/json_scan/json_scan.hthr).
All seven compile and give C's answers. When they were written, two were as fast as `gcc -O2`, and four of the others lacked one thing each. **All four changes are done**, on the same day:

| | Change | For | Before, in cycles for an item in the first cache | By hand | Now | gcc -O2 |
| --- | --- | --- | --: | --: | --: | --: |
| 1, done | [**Tests of one word as a tree**](../issues/optimizer-tests-on-one-word-as-a-tree.md), and not one after the other | `interpreter` | 9.7 | 7.8 | 7.4 | 7.2 |
| | | `json_scan` | 6.4 | 5.0 | 4.6 | 2.9 |
| 2, done | [**The count of a shift stays in `rcx`**](../issues/native-shift-count-stays-in-rcx.md) | `radix_sort` | 21.9 | 16.1 | 16.7 | 17.1 |
| 3, done | [**A function that calls itself last jumps to its start**](../issues/optimizer-last-call-is-a-jump.md) | `queens` | 13.2 | 9.3 | 9.2 | 7.3 |
| 4, done | [**The compiler chooses what is a routine**](../issues/optimizer-chooses-what-is-a-routine.md) | `lz4` | 3.7 | | 3.1 | 1.8 |

For 4, proofs take fewer steps now ([why](../issues/optimizer-looks-ahead-into-every-loop.md)), so `lz4` needs no routine any more, and is faster without one. Where one is needed, `heather build` chooses it, and no program of the race has a word about machine code. That also saves `kruskal` a tenth of its instructions.

### What was refused

This is where I had to write something else than I wanted to. The last column says how much it matters.

| What I wanted to write | In | What Heather says | What I wrote instead | |
| --- | --- | --- | --- | --- |
| A loop over the free places, with a call of the function itself inside | `queens` | [the equation `place_eq` can't be proved](../issues/loop-around-a-call-of-the-function-itself.md) | the loop as a second call | every search is like this, and it costs time |
| One loop that reads a part, tests it, and goes on or gives up | `lz4` | [nothing shows that this loop ends: fuel](../issues/loop-ends-through-three-ifs.md), after 75 s | a function for one part, and a test that `i` has moved | every decoder is like this |
| A loop with two tests, `at < n && 0 < left` | `interpreter` | [elaboration exceeded its limit (fuel)](../issues/loop-with-two-tests-and-many-arms.md), after 45 s | `decreases left.toNat()` | easy, if one knows it |
| Small functions, and no word about machine code. This works now | `json_scan`, `radix_sort`, `lz4` | [the proof takes more than 100 million steps](../issues/optimizer-chooses-what-is-a-routine.md) | two lines that make a routine of a function | which function is a guess |
| A buffer and a number as the result | `lz4` | [its result takes 4 words, and C can receive two](../issues/native-results-of-three-words.md) | only the buffer | C needs the length |
| `match what { 0 => …, 1 => …, _ => … }` on a byte | `interpreter` | [numeric pattern requires Nat](../issues/decimals-suffixes-and-word-patterns.md) | `if what == 0 { … } else if …` | more to write |
| `let all = (1 << n) - 1;` | `queens` | [`<<` has no meaning on `Nat`](../issues/shift-of-a-number-in-a-let.md) | `let all: u32 = …` | the message leads the wrong way |
| `table[find(table, key)]` | `count_words` | nothing here shows that this position is in range | a theorem of one line, that what `find` returns is at most `mask` | fine as it is |

**Ownership** was in the way only once: a buffer can't be returned to C with something else. All buffers here are changed in place, and none of the seven copies one.

### What is left

- `lz4` takes 1.7 times as long as with gcc in the first cache, until [a loop that copies](../issues/optimizer-loop-that-copies.md) is one copy. With larger data it is as fast.
- `json_scan` takes 1.6 times as long there, and 1.2 with larger data. I haven't looked yet where the rest goes.
- `queens` takes 1.3 times as long, for the moves around its first call.

Nothing has to be written strangely any more to be fast. Before change 1, the tests in `interpreter` and `json_scan` had to be a tree in the source.

## The first 23 programs

Written on 2026-12-24 for commit a1a8ee2d9, with an Intel Xeon (family 6, model 207). The [last run](results/README.md) may be newer.

**Changes 1 and 2 are done.** The reader reads everything once, a store after a loop, and sums in tests. So 22 of 23 programs compiled and took about 2 times as long as with `gcc -O2`, in the middle. Before that it was 14 programs and 4 times.
With the changes 4 to 7, 9 and 10 made by hand it was 1.1 to 1.2 times for the 17 programs that compiled with change 1. So nothing in the design stands in the way of code as good as gcc's without vectors.

**Since 2026-12-24 much of this is done.** The optimizer has the shift and the rotation of 6, and all of 7. It writes the copies of 1 only once, unless they are two loops of their own (`parse_decimal`). Tables (8) are in, and of 9 only the clearing is left. Choices without a jump (10) are in too. [The last run](results/README.md) shows what each program lacks now.
With the reader and the optimizer together, 24 of 24 programs compile and take 1.3 times as long as with `gcc -O2`, in the middle. The list below is as it was measured before that.

The order is by how much all 23 programs gain together. "1.3 times" means 1.3 times as fast. A range is for the three sizes.

| | Change | For | What it brings |
| --- | --- | --- | --- |
| 1, done | **Read a loop once, not once for each value** | reader | `lower_bound` 2.3 to 3.4 times, `utf8_valid` 3.6 to 4.1, `find_byte` 2.3 to 3.2, `parse_decimal` 2.2 to 3.0, `sum` 2.5, `fnv1a` 2.0, `count_bits` 1.9 to 2.2, `dot` 1.9, `matmul` 1.6, `hash_probe` 1.1 to 1.2. And `prefix_sums`, `sha256_block`, `add_big`, and the first forms of `bubble_pass` and `matmul` compile |
| 2, done | **Read a store that comes right after a loop**, and tests like `i + 2 < len(xs)` | reader | `insertion_sort`, `quicksort`, `sieve`, `merge`, `add_big` and `levenshtein` compile. `base64` compiles since machine code allows [the length of a buffer that has changed](../issues/native-length-of-changed-buffer.md) |
| 3 | **Vectors** | optimizer, processor's view | `reverse` 2.3 to 6.5 times, `matmul` 6.5, `count_bits` 1.8 to 4.4, `sum` 2.6, `dot` 1.5 to 2.3, all on top of the changes below. The most work of all |
| 4 | **A loop that copies is `rep movsb`** | optimizer or library | `copy_bytes` 55 times with 16 KB, 18 with 512 KB, 7 with 16 MB |
| 5, half | **Step a place or a pointer, and don't compute it from the counter** | optimizer; for `bubble_pass` [machine code](../issues/native-stored-word-read-next-round.md) | `matmul` 1.4 times, done. `bubble_pass` 1.9 to 2.8 times, with two `lea` in a round and no pointer |
| 6, but for `popcnt` | **One instruction instead of several**: a shift for `/ 2`, `ror`, and `popcnt` for [newer processors](../issues/native-processor-levels.md) | optimizer, machine code | `count_bits` 2.9 to 3.6 times, `lower_bound` 1.3 to 1.5, `sha256_block` 1.2 |
| 7, done | **Test first, compute later**: `a && b` as two jumps, and a value only in the arm that uses it | optimizer | `utf8_valid` 1.4 to 2.3 times, `parse_decimal` 1.7 to 2.0, `find_byte` 1.2 to 1.9. No gain in `lower_bound` and `hash_probe` |
| 8 | **Tables of constants** | machine code, object files | `crc32` and `base64` compile as written, and SHA-256 needn't borrow its constants. [Issue](../issues/native-tables-and-bit-counts.md) |
| 9 | **Step the index last, in its own register**, and don't clear what is clear | optimizer, machine code | `dot` 1.7 to 1.9 times, `prefix_sums` 1.4, `sum` 1.2 to 1.3, `copy_bytes` 1.2 |
| 10, done | **Choose between two words without a jump**, if nobody can predict it | optimizer | `add_big` 3.6 times, `levenshtein` 1.6. `merge` would be up to four times slower, so it keeps its jump, and `lower_bound` up to four times faster, but [only the programmer knows that](../docs/native/compiler-design.md#a-choice-in-place-of-a-jump) |

Close behind: [saving registers before a loop, not in it](../issues/native-registers-saved-in-loops.md), for machine code. SHA-256 gains 1.1 to 1.2 times and `matmul` 1.1.

**The cheapest are 6 and 9.** A shift for `/ 2` is one rule. For 3, a program that is [written with `Lanes`](../docs/native/vectors-in-the-source.md) has vectors now, as [`checksum`](programs/checksum/checksum.hthr) shows. What is left is that the compiler finds them in a plain loop.

### One example: `lower_bound`

A search in 4,096 sorted words. The number is cycles for one search.

| | cycles | instructions |
| --- | --: | --: |
| today: three copies of the loop | 1,190 | 980 |
| one loop (1) | 350 | 292 |
| and a shift for `/ 2` (6) | 232 | 212 |
| and two jumps for `lo < hi && hi <= n` (7) | 205 | 155 |
| `gcc -O2` | 200 | 101 |

This is the part that a shift replaces. It takes 12 cycles in each of the ten rounds. Six of the moves are there because `div` works only with `rax` and `rdx`:

```
mov r9,0x2
mov r10,rax
mov r11,rdx
mov rax,r8
mov rdx,0x0          shr r8,0x1
div r9
mov r8,rax
mov rax,r10
mov rdx,r11
```

### What surprised us

- **An index in the address can cost four cycles.** One pass of bubble sort stores a word and loads it again in the next round. With `[p + 4]` and `[p]` this processor hands the word over at
  once. With `[start + i * 4 + 4]` it waits: 4.9 cycles for a word and not 1.4, with the same number of instructions. Two `lea` in each round that compute the addresses first are nearly as good as a pointer (1.8). Rust writes it with an index too, and is as slow as we are.
- **Fewer instructions aren't always faster.** Three jumps in place of three 0s and 1s save a third of the instructions of `hash_probe`, and it gets no faster, since nobody can predict them.
- **Where each byte waits for the one before, plain code is good enough.** `crc32` is as fast as gcc's today, and `fnv1a` will be with change 1. All the rest fits in between.
- **Checking can be slower than anything here.** A merge with three loops took 31 s to check, and 1.4 s with the last two in [a function of their own](../issues/omega-cost-after-earlier-loops.md).

### How the numbers were made

Change 1 is the code of the reader's branch before change 2. Changes 4 to 7, 9 and 10 were made by hand in that code, one at a time, in [what-if](what-if). Change 3 is the distance from our
best code by hand to `gcc -O3 -march=native`. All gave the right answers. They were measured together, in a run of their own, so the cycles here can differ by some percent from the
[last full run](results/README.md). This compares them again:

```bash
scripts/race --with one-loop=bench/what-if/reader --with shift=bench/what-if/shift --with all=bench/what-if/all lower_bound
```
