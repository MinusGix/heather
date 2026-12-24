# What would help most

The first part is about seven larger programs, and new. [The second](#the-first-23-programs) is about the first 23, and mostly done.

## Seven programs like real ones

Written on 2026-12-24. Most of the race is one loop. These have several, with tests that depend on the data and calls: [`queens`](programs/queens/queens.hthr),
[`radix_sort`](programs/radix_sort/radix_sort.hthr), [`interpreter`](programs/interpreter/interpreter.hthr), [`count_words`](programs/count_words/count_words.hthr) (a hash table),
[`automaton`](programs/automaton/automaton.hthr) (a regular expression), [`lz4`](programs/lz4/lz4.hthr) and [`json_scan`](programs/json_scan/json_scan.hthr).
All seven compiled at fdc6c4a4b and gave C's answers. `json_scan` was refused for a while, since [every proof took more steps](../issues/optimizer-looks-ahead-into-every-loop.md) and it was the closest to the limit. It has one routine more now. Two are as fast as `gcc -O2`, and five are slower. For four of those one change explains most of it:

| | Change | For | What it brings, in cycles for an item in the first cache |
| --- | --- | --- | --- |
| 1 | [**Tests of one word as a tree**](../issues/optimizer-tests-on-one-word-as-a-tree.md), and not one after the other | optimizer | `interpreter` 10.3 to 7.8, `json_scan` 6.5 to 5.0 |
| 2 | [**The count of a shift stays in `rcx`**](../issues/native-shift-count-stays-in-rcx.md) | plan of the registers | `radix_sort` 22.3 to 16.1, and gcc takes 17.2 |
| 3 | [**A function that calls itself last jumps to its start**](../issues/optimizer-last-call-is-a-jump.md) | optimizer | `queens` 12.8 to 9.3 |
| 4 | [**The compiler chooses what is a routine**](../issues/optimizer-chooses-what-is-a-routine.md) | optimizer | `lz4` 5.8 to 3.6. In the race it's chosen by hand |

### What was refused

This is where I had to write something else than I wanted to. The last column says how much it matters.

| What I wanted to write | In | What Heather says | What I wrote instead | |
| --- | --- | --- | --- | --- |
| A loop over the free places, with a call of the function itself inside | `queens` | [the equation `place_eq` can't be proved](../issues/loop-around-a-call-of-the-function-itself.md) | the loop as a second call | every search is like this, and it costs time |
| One loop that reads a part, tests it, and goes on or gives up | `lz4` | [nothing shows that this loop ends: fuel](../issues/loop-ends-through-three-ifs.md), after 75 s | a function for one part, and a test that `i` has moved | every decoder is like this |
| A loop with two tests, `at < n && 0 < left` | `interpreter` | [elaboration exceeded its limit (fuel)](../issues/loop-with-two-tests-and-many-arms.md), after 45 s | `decreases left.toNat()` | easy, if one knows it |
| Small functions, and no word about machine code | `lz4`, `json_scan`, `radix_sort` | [the proof takes more than 100 million steps](../issues/optimizer-chooses-what-is-a-routine.md) | two lines that make a routine of a function | which function is a guess |
| A buffer and a number as the result | `lz4` | [its result takes 4 words, and C can receive two](../issues/native-results-of-three-words.md) | only the buffer | C needs the length |
| `match what { 0 => …, 1 => …, _ => … }` on a byte | `interpreter` | [numeric pattern requires Nat](../issues/decimals-suffixes-and-word-patterns.md) | `if what == 0 { … } else if …` | more to write |
| `let all = (1 << n) - 1;` | `queens` | [`<<` has no meaning on `Nat`](../issues/shift-of-a-number-in-a-let.md) | `let all: u32 = …` | the message leads the wrong way |
| `table[find(table, key)]` | `count_words` | nothing here shows that this position is in range | a theorem of one line, that what `find` returns is at most `mask` | fine as it is |

**Ownership** was in the way only once: a buffer can't be returned to C with something else. All buffers here are changed in place, and none of the seven copies one.

### What is fast only when it's written strangely

Two of the seven: the tests as a tree in `interpreter`, and `if b <= 32 { … } else { … }` around four comparisons in `json_scan`. Nobody should have to write either.
With changes 1 to 3, `radix_sort` is faster than `gcc -O2`, `interpreter` takes 1.1 times as long, `queens` 1.2 and `json_scan` 1.4. `lz4` stays at twice as long in the first cache, until [a loop that copies](../issues/optimizer-loop-that-copies.md) is one copy.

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
