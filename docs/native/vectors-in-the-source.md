# Vectors in the source

Status: **a program with `Lanes` gets the vector registers. That the compiler finds them in a plain loop is proposed. 2026-12-24, please object.**
[`checksum`](../../bench/programs/checksum/checksum.hthr) adds up a list 16 words in a round. It is one line with the library's loop, and so is the proof that this is the plain loop. [`find_in_lanes`](../../bench/programs/find_in_lanes/find_in_lanes.hthr) looks for a byte, and [`xor_into`](../../bench/programs/xor_into/xor_into.hthr) writes. [The race](../../bench/README.md) has their times next to C.
[`lib/std/data/lanes.hthr`](../../lib/std/data/lanes.hthr) has the loops, each beside the plain one, and
[an example](../../examples/compiler-sketch/lanes.hthr) has what must be refused. Of [the second row of registers](#the-second-row-of-registers), [all five steps are built](#which-files-change). The times on this page come from C that I wrote by hand, [`lanes.c`](../../examples/compiler-sketch/lanes.c), unless it says otherwise.

## In short

- **A program stays a loop over single bytes.** The compiler does 32 of them at a time where it can. Its output has a line for each loop, and if one stays slow, the line says why.
- **Underneath is an ordinary type.** `Lanes<u8, 32>` is 32 bytes side by side, and an operation on them is the ordinary function on each. One can also write with it directly.
- **One theorem joins the two, for every width.** It is proved: for sums, for searches and for loops that write.
- **The program means the same everywhere.** 32 bytes are two registers on every x86-64 processor and on ARM, and one with AVX2.
- **The default processor gets most of the speed.** 4,096 bytes take 178 to 220 ticks with two registers, 148 to 217 with AVX2, and 4,842 one at a time.

## One program

```heather
fn sum(xs: List<u8>) → u8 {
    let mut total = 0;
    for x in xs { total := total + x; }
    total
}
```

This is all that the user writes. The library has the same loop with `n` totals side by side, and a theorem:

```heather
fn Bytes::sum_by(n: Nat, xs: List<u8>) → u8 { 0 + Lanes::fold_list(n, BitVec::word_add(8), 0, λ x => x, xs) }

theorem Bytes::sum_by_same(n: Nat, xs: List<u8>): Bytes::sum_by(n, xs) = Bytes::sum(xs)
```

`Lanes::fold_list` works for any operation and any `f` that is applied to the items first. This is the theorem that lets the compiler take it for a loop:

```heather
theorem Lanes::fold_list_same<A, B>(n: Nat, op: B → B → B, inst laws: CommMonoid<B>(op), f: A → B, xs: List<A>, start: B):
    op(start, Lanes::fold_list(n, op, laws.laws.monoid.unit, f, xs)) = Loop::run(Loop::each(λ x total => op(total, f(x))), (xs, start))
```

On the right is what `for x in xs { total := op(total, f(x)); }` stands for. `CommMonoid` is the library's class of operations that may be grouped and ordered as one likes.
Heather finds the instance for `+`, so `sum` needs no word about it.

`memchr` works the same way. `Lanes::first` tests `n` values, goes on if none passes, and then looks one by one. `Lanes::first_same` says that it finds the same place, for every `n` and every test. It needs no law, only that the `n` values are there.

So does a loop that writes, `out[i] := xs[i] + ys[i]`, with `Lanes::write_same`. It may also look at what was in the place, as `out[i] := out[i] ⊕ key` does.

**All three rest on one idea.** `value(i)` is what the plain loop has at place `i`, and `block(i)` holds the `n` values from there on. `Gives(n, m, value, block)` says that they agree.
There is one rule for each operation, and they fit together like the program: `Gives::each(λ x => x == c, Gives::load(n, len(xs), xs))` is all of the proof about `xs[i] == c`. One, two or more lists make no difference.

**The compiler's equation** is in [`lanes/word.hthr`](../../lib/std/data/lanes/word.hthr). It has the plain loop on the left. On the right is a loop that counts with a `u64`, since no register holds a `Nat`:

```heather
theorem Loop::each_in_lanes<A, B>(n: Nat, some: 0 < n, { op: B → B → B }, inst laws: CommMonoid<B>(op), { f: A → B }, xs: List<A>, start: B, fits: len(xs) < pow(2, 64)):
    Loop::run(Loop::each(λ x total => op(total, f(x))), (xs, start)) = Lanes::each_by(n, some, op, laws.laws.monoid.unit, f, xs, start, fits)
```

Whoever uses it leaves out `op` and `f`. Heather finds both in the loop, and then the laws of `op`:

| The new total | `op` | What is added |
| --- | --- | --- |
| `total + x.resize(64)` | `+` | `x.resize(64)` |
| `total + x.popcount()` | `+` | `x.popcount()` |
| `total + k * x`, where `k` is a parameter | `+` | `k * x` |
| `h ⊕ x`, `found \| (x & mask)`, `BitVec::umax(most, x)` | `⊕`, `\|`, `umax` | `x`, `x & mask`, `x` |
| `mixed(h, x)` | `mixed` | ``error: there is no instance of `CommMonoid<u64>(mixed)` `` |

`Loop::count_in_lanes` is the same for `for i in m`, as in `Words::dot`. What it adds is any `value(i)`, and nobody has to say what `n` of them look like: a block is `Lanes::of(n, λ j => value(i + j))`.
Four equations take it apart. `of_both` and `of_each` turn an operation on values into one on lanes, `of_all` is for a value that doesn't change, and `of_load` reads neighbours in a list at once. `of_lanes` is for a lane of what is there already.
`Loop::each_in_groups` adds up neighbours first.

Two more are for loops that write, in [`lanes/write.hthr`](../../lib/std/data/lanes/write.hthr). `Loop::write_in_lanes` is for `out[i] := xs[i] + ys[i]`, and finds the sum itself. `Loop::change_in_lanes` is for `out[i] := out[i] ⊕ key`. There one has to say what happens to the value, `λ i h x => x ⊕ key`. They need no law, since every place is written once.

A search is the third kind, in [`lanes/first.hthr`](../../lib/std/data/lanes/first.hthr). On the left of `Loop::search_in_lanes` is `while i < m && xs[i] != c { i := i + 1; }` with a word `i`, for any test after the `&&`. On the right is *the same loop, started later*: `Lanes::skip` goes over the blocks in which it doesn't stop.
So there's no new loop for the last places, and it needs no law. Heather finds the test itself, also for `(xs[i] == 32 || xs[i] == 9)` and for `xs[i] == ys[i]`.

**Several things in one loop** need no equation of their own, and neither does a loop that stops at a test. [`lanes/rounds.hthr`](../../lib/std/data/lanes/rounds.hthr) has the one theorem under all of these equations:

> A round is right if it does what the plain body does `n` times in a row.

That is `Rounds(n, m, one, round, finish)`. `one` is the plain body. `round` works on what the registers hold, and `finish` says what that stands for: for `n` totals, what they add up to. A body, `n` places at a time, is then a value of three parts that fit together:

| Part | The plain body | Needs |
| --- | --- | --- |
| `Widened::add(gives, 0)` | `total := total + value(i)`, or another operation | the laws of the operation |
| `Widened::write(gives, out)`, `Widened::change(…)` | `out[i] := value(i)`, and with a look at `out[i]` | nothing |
| `Widened::both(p, q)` | one after the other in one round | that neither looks at the other |

So a loop with two totals, `total := total + x; squares := squares + x * x;`, is done by

```heather
Loop::each_widened(some, xs, fits, Widened::both(Widened::add(Gives::of(4, _, _), 0), Widened::add(Gives::of(4, _, _), 0)))
```

Heather finds the two bodies, the operations and what is added by looking at the loop. A loop that copies and makes a checksum is `both` of a `write` and an `add`. If the second total adds up the first, `sums := sums + total`, it is refused.

`Loop::while_widened` is for a loop that stops at a test, such as `while i < m && xs[i] != 0 { out[i] := xs[i]; i := i + 1; }`. It goes over the blocks in which the test never stops, and the rest is the loop itself, as for a search.
The test may look at the place and not at what the loop makes. Whoever uses it names the test and the body, and proves in two lines that the loop has these. They only differ in the proofs that `i` is in range.
These examples are in [`lanes.hthr`](../../lib/std/data/lanes.hthr): `Words::sums`, `Bytes::copy_sum` and `Bytes::copy_until`.

## Three ways to get there

**a. Lanes in the source.** The user writes `Bytes::sum_by(32, xs)`, or `Lanes::fold_list(32, …)` with another operation, or a loop over `Lanes` of their own.

**b. The compiler finds them.** The user writes `sum` as above. The reader has equations like `fold_list_same` already: one of them, `each_counts`, turns a loop over a list into one over its places. A loop either gets its lanes or a line in the output.

**c. A routine from its bytes.** Somebody proves the bytes of one `memchr`, as I did in [`MemchrAvx.hthr`](../../lib/x86/Thread/Programs/MemchrAvx.hthr), and the compiler calls it in place of the ordinary function.

| | a. lanes in the source | b. found by the compiler | c. from its bytes |
| --- | --- | --- | --- |
| Whoever reads `sum` sees | one line, or a loop with a second one behind it | the plain loop | the plain loop |
| `sum` | done | done | needs its own routine |
| `memchr` | done, and also "is it a space?" | done, if the loop has the known shape | done, for this one test only |
| Proved once | each operation on lanes, for each processor. The loops, for all: 1,000 lines, and 376 lines about lists below them | the same | nothing |
| Proved for each program | one line with these loops, as above. For a loop of one's own, that it equals the plain one | nothing | the whole routine for each processor. `memchr` with AVX2 is 278 lines |
| When the order counts | it is another function, and an error if one claims that it's the same | a line in the output | nobody notices: your own loop stays slow |

So **a** and **b** are one mechanism with two entrances.

## What must be refused

```heather
fn mixed(h, x: u64) → u64 { (h ⊕ x) * 1099511628211 }

fn hash(xs: List<u64>) → u64 {
    let mut h = 14695981039346656037;
    for x in xs { h := mixed(h, x); }
    h
}
```

Each round needs the one before, and `hash([1, 2])` isn't `hash([2, 1])`. That is a theorem in the example.

- **a:** Whoever claims that lanes give the same as `hash`, with `Lanes::fold_list_same(32, mixed, λ x => x, xs, start)`, gets this today: ``error: there is no instance of `CommMonoid<u64>(mixed)` ``.
- **b:** the loop is compiled one word at a time, and the output gives the same reason.
- **c:** nobody says anything.

*Adding floating point numbers is refused too.* `(1 + 2⁻²⁴) + 2⁻²⁴` is `1`, and `1 + (2⁻²⁴ + 2⁻²⁴)` is more. This is proved as `plus_in_order`. C compilers leave such a loop slow, or change the result with `-ffast-math`.
Here one can choose the other order by writing `Lanes::fold_list(32, …)`. Its result is the same on every processor.

*So is reading past the end.* This is the usual mistake in a loop by hand. `n` is at most `len(xs)`:

```text
while i + 32 <= n { let block = Lanes::load(xs, i.toNat(), 32, by omega); … }

error: omega: counterexample to i.toNat() + 32 <= len(xs) [… (i + 32).toNat() = 0 …]
```

Near the largest word, `i + 32` starts again at 0, and the test holds. In C it compiles.

## What the compiler has to know

- **One more type of value,** `n` lanes, which are words of one width or bits. A value takes as many registers as it needs, as a buffer takes two today.
- **One operation, "this on each lane",** for every operation that there is. `x + 0 = x` then holds on lanes because it holds on each.
- **Five that aren't lane by lane:** read, write, the same value in all lanes, "does none pass?" and "put them together". A sixth, "add up eight neighbours", is only for sums of bytes in 64 bits.

**Everything compiles.** Some operations have no instruction, such as a division, or a product of bytes on x86. Then a short sequence does it, and in the last resort each lane is taken out, computed and put back.
That is always possible and proved once, like the [code without a plan](compiler-design.md#every-test-that-can-still-say-no). It is slow, so it gets a line in the output as well.

**32 bytes, always.** The width doesn't depend on the processor, so there is one loop to read and to prove. If a loop has wider values, there are fewer lanes: four words of 64 bits.

## What it costs

Instructions for 32 bytes, in the loop:

| | one at a time | two registers of 128 bits | AVX2 | ARM |
| --- | --- | --- | --- | --- |
| `sum` | 128 | 7 | 4 | 8 |
| `memchr` | 160 | 14 | 9 | 12 |

Ticks for one call, the least of 10,000, on one Xeon of a cloud machine. Where there are two numbers, two versions of the same loop differed:

| | 8 bytes | 31 | 64 | 4,096 |
| --- | ---: | ---: | ---: | ---: |
| `sum`, one at a time | 14 | 30 | 67 | 4,842 |
| two registers of 128 bits | 12 | 32 | 8 | 178 to 220 |
| the same, and what is left by eights | 8 | 19 | 8 | 178 to 220 |
| one register of 256 bits (AVX2) | 13 | 33 | 8 | 148 to 217 |
| `memchr`, one at a time | 13 | 32 | 60 | 3,413 |
| two registers of 128 bits | 17 | 36 | 8 | 322 |
| one register of 256 bits (AVX2) | 14 | 33 | 10 | 217 |
| the C library | 10 | 10 | 11 | 92 |

- **All of this is gcc's or clang's code for my C,** and not ours. The ARM code was counted and never run.
- **Below 32 bytes the simple form gains nothing,** and most strings are short. What is left can go by eights: the same theorem again, with `n = 8`.

## The processor

**The first version needs no new target.** The default, x86-64-v1, has registers of 128 bits. The theorem about the bytes gets one condition: the kernel has switched these registers on (`Switches::sse`). Every 64-bit system does that before it starts a program, but the model doesn't take it for granted.
An earlier version of this page said that there would be no condition. That was wrong.

*How the condition gets there.* The optimizer's branch lets a target name what all its processors have, for `cmov`: `Target::features` is a list, and `Loaded` says that the thread may use all of it. So this step is one entry in that list, `Feature::sse2`.
What a thread may use is in `own.features`, and [`Offers`](../../lib/x86/Thread/Features.hthr) already ties `sse2` there to `Switches::sse`. No theorem gets a new parameter.
The price: every compiled program then has the condition, also one without lanes, since there is one list for the target. I'd accept that, because each 64-bit system meets it. The other way is a list for each program, made from its instructions, and that would be a parameter of `Loaded` and `Answers`.

With `--cpu x86-64-v3` the same loop gets AVX2, and the condition grows: the processor has these features. The [view of one thread](x86-vectors.md) has that already, as `Code::RightWith(features, code)`. The rest is in [the issue about levels](../../issues/native-processor-levels.md).

The compiler says which processor it assumed and what it did. The first line exists today:

```text
Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.
  sum      32 bytes at a time
  memchr   32 bytes at a time
  hash     one word at a time: there is no instance of `CommMonoid<u64>(mixed)`
```

**On ARM** 32 bytes are two registers too. Everything above the choice of instructions stays.
One thing in the source has to respect it: x86 can turn a comparison into a word with one bit for each lane, and ARM has no such instruction. So the source says "does none pass?" and never sees that word.

## SHA-256, AES and counting bits

The function in `lib/std` is the meaning, and whoever calls it writes nothing special. Somebody writes the rest, once:

| | A user writes | Somebody writes once | Today |
| --- | --- | --- | --- |
| counting bits | `x.popcount()` | nothing: it is one operation of the compiler, with a sequence for each target | 12 instructions. With x86-64-v2 it would be one, and on ARM four |
| SHA-256 | `Sha2::digest(…)` | in the compiler, that two rounds are `sha256rnds2` | the function with its state in two `Lanes<u32, 4>` and the next sixteen words in four more [is in the library](../../lib/std/crypto/sha2_lanes.hthr), with the theorem that it is the same for every message. That its two rounds and its next four words are the instructions [is proved too](../../lib/x86/Thread/ShaState.hthr), and so is [the whole loop by hand](../../lib/x86/Thread/Programs/Sha256Blocks.hthr), which the compiler should come to. It is worth [278 against 1,861 MB/s](../../issues/sha2-compress-native.md) in Rust |
| AES | `Gcm::aes_encrypt(…)` | in the compiler, that a round is `aesenc`, and that a product in GCM is six `pclmulqdq` | [AES](../../lib/std/crypto/aes.hthr) and [GCM](../../lib/std/crypto/gcm.hthr) are in the library as the standards write them, with the theorem that decrypting gives the message back. They say what the result is, and aren't meant to run. [One block of AES](../../lib/x86/Thread/Programs/AesBlock.hthr) and [the hash of GCM](../../lib/x86/Thread/Programs/GhashBlocks.hthr) are proved from their bytes |

- **These belong to no level.** Not even x86-64-v4 includes SHA or AES. They are asked for by name, as in `--cpu x86-64-v3+sha+aes`. Without them the plain function is compiled, and the output says so.
- **ARM has a pair of instructions for four rounds, and x86 has one for two.** So ARM gets a second function in the library, with the same meaning.
- **AES is the exception to "slower, with a line in the output".** The usual code without the instruction looks up a table at a place that depends on the key, and its time gives the key away. So the library has to have a version that takes the same time for every key, or the build has to stop.

## The second row of registers

*2026-12-24.* This is the design for `lib/native/machine`, with a trial for each part that I wasn't sure of. **Its first four steps are built.** The compiler's proofs know what the vector registers hold ([`row.hthr`](../../lib/native/machine/row.hthr)), it has instructions for them ([`wide.hthr`](../../lib/native/machine/wide.hthr)), its plan chooses registers for values of 128 bits, and `Lanes` in a function become such values. A program without lanes compiles to the bytes that it had before.

### One program, from the loop to its bytes

```heather
fn sum(xs: List<u32>) → u32 {
    let mut total: u32 := 0;
    for x in xs {
        total := total + x;
    }
    total
}
```

| Step | What it gives | Who does it |
| --- | --- | --- |
| 1. The loop becomes one with eight totals | `sum(xs) = Lanes::each_by(8, some, …, xs, 0, fits)`, by `Loop::each_in_lanes(8, some, xs, 0, fits)` | the reader. The library's theorem is all of the proof |
| 2. A round is three operations | read eight words, add them lane by lane, add 8 to `i` | the types and operations below |
| 3. Each value gets its registers | the totals are `XMM0` and `XMM1`, and what was read passes through `XMM2` | the plan |
| 4. Instructions | `movdqu xmm2, [rdi + 4*rcx]`, `paddd xmm0, xmm2`, and the same for `XMM1` | the choice of instructions |
| 5. The end of the loop | eight totals become four, two and one, and the others follow one by one | the choice of instructions |

[`SumLanes`](../../lib/x86/Thread/Programs/SumLanes.hthr) is these five steps by hand: 91 bytes for every x86-64 processor. `SumLanes::works` says that the routine returns with `sum(xs)` in `RAX`, and `SumLanes::on_machine` says it of the whole machine.
The compiler has to find what is written there by hand. It needs no new kind of proof for it.

### A register is two places

A state of the compiler maps a number to a word of 64 bits: 0 to 14 are the registers, and from 15 on come the slots of the stack. **A register of 128 bits becomes two places next to each other, with numbers that no slot has**, and with the low half first:

```heather
fn wide_place(x: Xmm) → Nat { pow(2, 32) + 2 * Xmm::number(x) }
```

So the state gets no second part, and a fact such as "place `p` has word `w`" is stated as it is today. That is the reason for this choice. `Mach::mk` occurs 56 times in 17 files, and three of them changed.
No slot has such a number, because `Frame.small` keeps a routine's part of the stack below 2^31 bytes.

What ties the state to the processor is `Holds`. It has one more field for the 32 new places, `row: Second(s.at, v)`. The same field is in `Called`, `Home`, `Entry` and `Arrived`, which say what holds when a routine starts and when it returns.

An instruction that writes two places isn't new either: `Ins::pair` writes registers 0 and 2.

*Three other ways,* and why not:

- **The row right above the slots,** at `15 + n`. That was my first version. But `n` is different in the callee, so a register would change its number at every call. `entered` and `resumed` describe the state after a jump by "the registers are as before", and that would no longer be true of the numbers.
- **The row from 15, and the slots above it.** About 230 lines say 15 today.
- **A second part of the state.** It would be in every theorem about a step.

### Instructions

A value is two neighbouring words of the word code too, and the number of the first one is its name. There are eight things to do with one:

| Word code | Instruction |
| --- | --- |
| `vec_two(o, x, y)`, one of the operations below | one, which writes over the register of `x` |
| `vec_shuffle(x, which)` | `pshufd` |
| `vec_from(x)`, a word with zeros above it, and `vec_to(d, x)`, the low half | `movq` |
| `vec_signs(d, x)`, the highest bit of each byte as a word | `pmovmskb` |
| `vec_load(at)`, `vec_store(at, x)` | `movdqu` |

| Operation on two values | On x86-64 |
| --- | --- |
| `two_lanes(op, lane)` | `padd`, `psub`, `pmull`, `pmin`, `pmax`, `pand`, `por`, `pxor` and the others that work lane by lane |
| `two_equal(lane)`, `two_greater(lane)` | `pcmpeq`, `pcmpgt` |
| `two_mixed(half, lane)` | `punpckl`, `punpckh` |
| `two_packed(sign, size)` | `packus`, `packss` |
| `two_distance` | `psadbw`, which also adds up bytes |
| `two_shifted(op, lane, count)` | `psll`, `psrl`, `psra` by a constant. It doesn't look at the second value |

**One theorem is behind the whole second table,** and behind `pshufd`: `two_does` says that an instruction with two registers does its function on two pairs of places, for any function. An operation more is a name, its function from the processor's rules, its instruction, and one line of proof.
The function comes straight from those rules, so nothing here says again what `paddd` does.

[`lib/native/machine/lanes`](../../lib/native/machine/lanes) has the code for each operation on lanes, with a value of `n` lanes in as many registers as it takes. `Shows` says that each register has its part of the lanes.
A theorem about the value (`…_shows`) comes with one about the code itself (`…_made`): it can run, it only reads words that are there, and it changes nothing from before.

- `for_each_fills`: a list with one instruction for each register gives each its value, and leaves the words before it and the memory alone. It is one theorem for any operation and any number of registers.
- `lane_op` chooses the instruction for one of the compiler's operations and the width of a lane, and `lane_op_right` says that it does that operation on each lane. PAND, POR and PXOR go by lanes of 64 bits and are right for every width (`bitwise_lanes`). Of the products, SSE2 only has the one of 16 bits.
- `each_code_shows`: so "this on each lane" is `count` instructions, and the result shows `Lanes::both(f, x, y)`, where `f` is the operation as the source has it.
- `shift_code_shows`: shifts by a constant, left, right and with a sign, are one instruction for each register, for 16, 32 and 64 bits.
- `load_code_shows`: `count` loads, 16 bytes apart, show `Lanes::load(xs, i, n)` for a buffer `xs` that lies in memory as the compiler says it does (`Lies`), whatever the width of its words.
- `all_code_shows`: one word in every lane takes `movd` or `movq` and one shuffle. 8 and 16 bits are doubled first, with `punpcklbw` and `punpcklwd`. One register does for the whole value.
- `together_code_shows`: `together` of a full register is `2 * log2 n` instructions, and the lowest lane is the result. Each step moves the upper half down and adds it to the lower one. It is one induction for every width of a word and every operation that `lane_op` has and that has the laws. For a value of `2 ^ t` registers, `wide_code_shows` first adds the upper half of the registers to the lower one, until one is left.
- `compare_code_shows` and `none_code_shows`: a comparison leaves all ones or all zeros in a lane (`Masks`), with one instruction for each register. For `none` the registers go on top of each other with POR, and PMOVMSKB of the result is zero exactly if no lane passes. SSE2 compares for equality and with a sign, for 8, 16 and 32 bits.

**What no single instruction does is a recipe:** a list of steps, and each step is one instruction on what the recipe is given or on what an earlier step made ([`recipe.hthr`](../../lib/native/machine/lanes/recipe.hthr)).

```heather
// Words of 64 bits are the same if both halves are.
fn equal_long → List<Step> {
    [Step::step_two(VecTwo::two_equal(Size::b32), Input::given(0), Input::given(1)),
     Step::step_turn(177, Input::from_step(0)),
     with_two(PackedOp::pand, Size::b64, Input::from_step(0), Input::from_step(1))]
}
```

- `recipe_right` is proved once for all of them: the steps run for each register, keep what was there, and leave what they say.
- **A new recipe is a list and one theorem about a single lane,** and `bv_decide` proves most of those. Products of 64 bits need some algebra, which `ring` does.
- There are recipes for `==` and `<` on 64 bits, for products of 8, 32 and 64 bits, for shifts of bytes, and for the step before lanes get shorter.

### Types and operations

*Built,* in [`value.hthr`](../../lib/native/value.hthr) and [`op.hthr`](../../lib/native/op.hthr):

```heather
// What one lane has.
inductive LaneTy { word(w: Width), bit }

inductive Ty {
    …
    // `n` words or bits side by side.
    lanes(n: Nat, k: LaneTy)
}
```

A value of this type is the library's `Lanes<A, n>`. `Op::lanes(n, o)` takes in the operations as a whole, so one more of them changes `LaneOp`, its lines in `op.hthr` and the files in `machine/lanes`, and no other file of the compiler.

| `LaneOp` | Its meaning | On x86-64 |
| --- | --- | --- |
| `each_lane(k, w)` | `k` on each lane, for `+`, `-`, `*`, `&`, `\|` and `⊕` | one instruction for each register |
| `every_lane(w)` | the same word in each lane | `movd` or `movq`, then `pshufd`. 8 and 16 bits are doubled first |
| `load_lanes(w)` | `Lanes::load(xs, i, n, …)`. It may run if `i + n <= len(xs)` | `movdqu` |
| `store_lanes(w)` | `Lanes::store`: the `n` words go to `out` from `i` on, with the same condition as `load` | `movdqu` |
| `fold_lanes(k, w)` | `Lanes::together`, for every `k` but `-` | half of the lanes on the other half, `log2 n` times. An odd number of registers goes onto the first one |
| `pair_lanes(w)` | the lanes of two values in turn, as lanes of twice the width. With zeros for the second value this is `x.resize(64)` | `punpckl` and `punpckh` |
| `compare_lanes(k, w)` | `==`, or `<` with a sign: the answer in each lane, as `n` bits | `pcmpeq`, `pcmpgt` |
| `logic_lanes(k)`, `invert_lanes` | `&&`, `\|\|`, `Bool::xor` and `!` on such answers | `pand`, `por`, `pxor` |
| `any_lane` | `Lanes::any`: does one lane pass? | `por` for the registers, `pmovmskb` and a test |
| `lane_bits(w)` | `Lanes::bits`: the answers as a word | `packss` until a lane is a byte, and `pmovmskb` for each register |
| `mask_lanes(w)` | the answers as words, all ones for a yes. `if` for each lane is made of it, `&` and `⊕` | nothing, if the answers have this width |
| `shift_lanes(k, c, w)` | each lane shifted by the same known number | `psll`, `psrl`, `psra` |
| `shorter_lanes(v, w)` | the lower bits of each lane, as `x.resize(8)` | two shifts, then `packss`. `pshufd` for 64 bits |
| `long_products` | the whole product of the lower halves, for `x.resize(64) * y.resize(64)` | `pmuludq` |
| `lane_at(i, w)` | lane `i` as a word | `pshufd` and `movq` |
| `gather_lanes(w)` | lanes from `n` words | `movq`, `punpckl` |

- **`lanes_right` is one theorem for all of them** ([`chosen.hthr`](../../lib/native/machine/lanes/chosen.hthr)): the code that is chosen can run, and gives what the operation means.
- **`Desc::lanes(r, w)` says which registers have the value,** and how wide a lane is. The registers are pairs of numbered words, so labels, loops and calls pass lanes on with the copies that they had before.
- **Bits have no fixed form.** On x86 a comparison gives lanes of all ones or all zeros, as wide as the words that were compared. `Desc` has the width for this, and the source never sees it. If two answers of different widths meet, one of them is made longer or shorter ([`recut.hthr`](../../lib/native/machine/lanes/recut.hthr)). At a label, where two ways come together, they get one width that depends only on how many there are (`answer_width`).
- **Adding up at the end** is proved by halves, in [`halves.hthr`](../../lib/std/data/lanes/halves.hthr): `Lanes::together_halved` for any operation that has the laws, and `InLanes::halved_down` for one register.
- **SSE2 has no comparison without a sign,** so the highest bit of both sides is turned over first, and there is no `<=`, so it is `<` the other way round and turned over. These are equations between functions on lanes, in [`lanes_forms.hthr`](../../lib/native/lanes_forms.hthr), and need nothing in the machine.
- **Lanes get longer a step at a time.** `x.resize(64)` on words of 8 bits is three steps, and the value takes twice as many registers after each. `x.sresize(64)` is `(x.resize(64) ⊕ m) - m`, where `m` has the bit that was the sign.
- **The optimizer** shares equal operations, moves them out of loops, and drops those that nobody needs. It knows no rules for them yet.
- **What has no operation goes one lane at a time.** `x / 7` or `x.popcount()` takes each lane out, computes it with the code for words, and puts them together again. That is slow, and the reader does it only for the part of a function that needs it.
- **`if` for each lane chooses in all lanes at once.** Both sides are computed. With `0` on one side it is a single `&`.
- **What is still refused:** a value that doesn't fill whole registers, as `Lanes<u32, 6>`, and `x.lane(i)` with an `i` that isn't known when the code is made.

**The reader** finds these operations in a function by the theorems in [`lanes_forms.hthr`](../../lib/native/lanes_forms.hthr), one for each function that the processor does with all lanes at once. The loops of the library are ordinary functions, so they compile as they are:

```heather
fn checksum(xs: List<u32>, fits: len(xs) < 2 ^ 64) → u32 { Lanes::each_by(16, by omega, λ a b => a + b, 0, λ x => x, xs, 0, fits) }

theorem checksum_is_the_loop(xs: List<u32>, fits: len(xs) < 2 ^ 64): checksum(xs, fits) = one_by_one(xs) { flip(Loop::each_in_lanes(16, by omega, xs, 0, fits)) }
```

For a sum of words of 32 bits in 64 it is `Lanes::each_by(8, by omega, λ a b => a + b, 0, λ x => x.resize(64), xs, 0, fits)`, with the same proof. Whoever needs another loop writes it:

```heather
fn checksum_by_hand(xs: List<u32>) → u32 {
    let n: u64 = BitVec::ofNat(len(xs));
    let mut totals: Lanes<u32, 16> = Lanes::all(16, 0);
    let mut i: u64 = 0;
    while i.toNat() + 16 <= n.toNat() {
        totals := Lanes::both(λ a b => a + b, totals, Lanes::load(xs, i.toNat(), 16, by omega));
        i := i + 16;
    }
    let mut total = Lanes::together(λ a b => a + b, 0, totals);
    while i < n {
        total := total + xs[i];
        i := i + 1;
    }
    total
}
```

- **Lanes can be anywhere that a word can:** in a loop, in a choice, in an `Option`, or needed again after a call. [`examples/lanes.hthr`](../../lib/native/examples/lanes.hthr) has one function for each, and a test compares them with C.
- **Not in the call itself.** A function that takes or gives lanes becomes a part of the one that uses it, and has no code of its own.
- **The refusals name the expression,** for instance `λ x y => x * y` on words of 32 bits, or `x.lane(0)`.
- **For the proof of such a loop** the library has that the sums and what is left to add up stay the same together in a round ([`Lanes::sum_next`](../../lib/std/data/lanes/sum.hthr), and `List::sum_next` for one item). They fit into `Loop::keeps`.

**The speed** is in [the race](../../bench/README.md), on the default processor. Cycles for one item while everything is in the first cache, and instructions in brackets:

| | Heather | gcc `-O2`, the plain loop | gcc `-O3` with AVX2 | rustc `-O` |
| --- | ---: | ---: | ---: | ---: |
| `checksum`, a word of 32 bits | 0.17 (0.99) | 1.40 (4.02) | 0.19 (0.61) | 0.23 (0.95) |
| `checksum_by_hand` | 0.16 (0.91) | the same | the same | the same |
| `sum_in_lanes`, 32 bits added in 64 | 0.42 (2.38) | 1.44 (5.02) | 0.39 (1.23) | 0.54 (2.32) |
| `dot_in_lanes`, a product of 64 bits | 0.76 (3.79) | 1.54 (7.03) | 0.52 (1.72) | 0.74 (3.82) |
| `xor_into`, a byte | 0.07 (0.49) | 1.60 (5.02) | 0.05 (0.24) | 0.07 (0.39) |
| `find_in_lanes`, a byte | 0.06 (0.50) | 0.99 (5.01) | | |

For `find_in_lanes`, the routine with AVX2 that I proved from its bytes takes 0.07 (0.38), and `memchr` of the C library 0.03 (0.30).
The library's loop costs one instruction more in a round than the one by hand, and no time that I can measure.

What can still get better in the code:

- Each round tests `16 <= n` again, which the first test already said ([an issue for the optimizer](../../issues/optimizer-test-that-a-round-knows.md)). In `sum_in_lanes` this is 2 of 19 instructions.
- Zero in every lane takes three instructions, where one PXOR would do, and `!` of answers takes three too.

### The plan

*Built.* [`examples/vectors.hthr`](../../lib/native/examples/vectors.hthr) has loops written in word code, with the length of what comes out. The round of the sum is five instructions:

```
1c: movdqu xmm1, [rdi+rax*4]
21: paddd  xmm0, xmm1
25: lea    rax, [rax+4]
29: cmp    rax, rsi
2c: jb     1c
```

- **A second list of free registers,** for pairs of places. A single word never goes to half a register, so the two lists don't mix. The plan knows at each point which words are halves of a value (`Later.vecs`).
- **If all 16 are in use,** the one whose value is needed last goes to two neighbouring slots. Such pairs start at every second slot, so two of them are the same or apart.
- **The number of slots** isn't known while the plan is made. The plan is made with 2^24 slots, and `lower` moves what is above them down. It leaves the row alone.
- **Nobody has to prove any of this.** A plan is a guess, and `assign` tests it with `know`. A pair is two facts of the kind that `know` had before. If a plan doesn't pass, the routine keeps its values in slots, and that is proved for every operation.
- **A value costs the plan and its test less than two words do.** With 8, 16 and 24 values at once they take 1.6, 1.5 and 1.9 times the steps that they take with as many words.

### Calls

System V keeps no vector register. So after a call nothing is known of the row, and a value that is needed later goes to its slots before.

*Here was a trap.* `stays_put(v, p)` says which places a call leaves alone, and it was true for every `p` above the arguments. The row would be among them, and the compiler would trust registers that the callee has overwritten. **So it has an upper end now, `p < pow(2, 32)`.** With it `survivors` drops the row by itself. `entered` and `resumed` take the row from the registers, as they do for 0 to 14.

Lanes can't be the argument of a routine at first, nor its result. Loops don't need that, and System V has rules of its own for it.

### Which files change

All five steps are done. `Ty::thing`, a type that takes no register, needed 476 new lines in 30 files.

| Files in `lib/native` | Today | What changes | New lines |
| --- | ---: | --- | ---: |
| `value`, `op` | 471 | one type, eleven operations and what they mean | *done:* 260 |
| `machine/lanes/`, `lanes_forms` and `lanes_words` | | the word code of each operation, that it is right, and the rules for the reader | *done:* 3,000 |
| `row`, `frame`, `called`, `called_back`, `guarded`, `finished`, `handed`, `given_right`, `alone`, `compiled`, and `executable/answer` | 3,100 | the new field, and the state after a jump, a system call and the start of a program | *done:* 221 |
| `ins`, `wide`, `words`, `know` | 1,993 | instructions on pairs: two registers, a constant (`pshufd`, shifts), read, write, to a word and back | *done:* 740 |
| `plan`, `slots` | 1,927 | the second list, pairs of slots, and what one instruction of words becomes | *done:* 520 |
| `select` | 1,068 | which instructions an operation gets | *done:* 65 |
| `shows`, `facts`, `landed` | 2,042 | what a label, a choice and an operation with lanes leave behind | *done:* 140 |
| `x86`, `target`, `frame` and four others | 984 | that the processor has SSE2 | *done:* 30 |
| the others that name every type or operation, and `optimize/` | | a line or two each | *done:* 160 |
| `machine/lanes/recipe*`, `parts`, `single`, `recut`, `held`, `shorter`, and `read/lanes.rs` | | what has no instruction of its own | *done:* 2,000 |

**In this order,** and after each step the compiler does all that it did before:

1. *Done:* the row in `Holds`, and the end of `stays_put`. No instruction uses it yet.
2. *Done:* the instructions, the plan and the slots, tested with word code by hand.
3. *Done:* the type, `each`, `all`, `load` and `together`, and the reader. A program written with `Lanes` compiles.
4. *Done:* comparisons and `any` for `memchr`, `store` for loops that write, and longer lanes for sums.
5. *Done:* "each lane on its own", so that nothing is refused, and one operation for the usual things that SSE2 has no instruction for.

**The first step** has 221 new lines, 105 of them in a file of its own, and 58 are changed or gone. The object files of all programs of [the race](../../bench/README.md) are the same as before, byte for byte. What I learned from it:

- **`entered` and `resumed` get one more case, and their arguments stay.** So the theorems that mention them stay as well. But "a slot of the frame is what lies there" now needs that there is such a slot. That is known wherever it is used.
- **Whoever calls a routine says what is in the vector registers,** as for 0 to 14 (`Arrived`). It may be anything, so this asks nothing of a caller.
- **A state that a proof makes itself** has to say what the row holds. That is so when a program starts, and after a system call. `with_row(regs, v)` takes it from the processor's state `v`.
- **`Resized` and `Back` need a line too:** that taking slots, giving them back and returning leave the vector registers alone. It is `Refl()` for each instruction.
- **`omega` never comes back on `pow(2, 32) + x`** when the x86 model is imported. This is [an issue](../../issues/omega-large-power-with-x86-imported.md). The facts are stated for any number `w` instead.

**The second step** has about 1,300 new lines, where I had guessed 1,000. What I learned from it:

- **The names of constructors are visible in all of `Native`.** `from_word` was taken, so they begin with `wide_`, `vec_` and `two_`. The same happened again in the third step: `LaneOp::each` stopped a proof in another file that calls a hypothesis `each`. It is `each_lane` now.
- **A frame says now that the thread may use what the target offers** (`Frame.offers`). A routine's proof needs it for each vector instruction, and the start of a program and each call hand it on.
- **`sse2` belongs to the target** (`Target::features`). So the theorem about a compiled program asks that the system has switched SSE on, also for a program without vectors. System V passes floating-point numbers in these registers, so it is on wherever such a program can run.
- **A list of copies can hold both kinds.** A copy that has a vector register on either side takes both halves, and any other takes one word. So labels, loops and calls needed nothing new.

**The fourth step** has about 1,500 new lines. What I learned from it:

- **Most new functions on lanes need no operation.** `<`, `<=`, `~x`, `x.resize(64)` and `x.sresize(64)` are equations in the reader's files, proved for one lane by `bv_decide` or by a few lines, and for all lanes by one lemma (`Lanes::apart::alike_two`). An operation costs a proof about registers and a line in eight files, and an equation costs neither.
- **A map that changes nothing** had to be said: `Lanes::each(λ x => x, v)` is `v`.
- **Half of the loop is the end of it.** `together` was right only for 1, 2, 4 or 8 registers, and 24 lanes of 64 bits are 12. It is one theorem for every number now.

**The fifth step** has about 3,300 new lines, where I had guessed 250 for the slow way alone. What I learned from it:

- **The slow way was a sixth of it.** Two operations, a lane as a word and lanes from words, make every function compile. The rest is what people write all the time: shifts, `if`, comparisons of 64 bits, shorter words. One lane at a time these took two to three times as many instructions.
- **`bv_decide` is quick with one lane and hopeless with a register.** 128 bits with a product or a shift don't come back. So every fact about a register is brought down to one lane first, by `in_each_part`, and there each proof takes a moment.
- **PACK cuts off what doesn't fit,** so that 300 becomes 127 in a byte and not 44. Two shifts before it fill the upper half with copies of the highest bit that stays. Then everything fits, and one recipe serves all widths.
- **A name for what comes first.** `x.resize(64) * y.resize(64)` is a product of any two words too, and that takes eight instructions. The reader looks first for a function whose last step is another one that it knows.

## Recommendation

**Lanes as an ordinary type, and the compiler finds them in plain loops through the library's theorems.** No new kind of `fn`: this replaces the `simd fn` of the [vision](../compilation-vision.md). In this order:

1. *Done:* the type, its operations and the loops in the library, with several things in one loop, SHA-256, AES and GCM.
2. The operations in the compiler, for the default processor, with `sum` and `memchr` written as in **a**. *Done:* [the five steps](#which-files-change). Loops that write work too.
3. The equations in the reader, for sums, searches and loops that write, and the lines in the output.
4. Newer processors, then the instructions for SHA-256 and AES.

A routine from its bytes (**c**) stays for what no loop over lanes says, such as `copy` with `rep movsb` ([question 170](../questions.md)). When all this comes is [question 171](../questions.md).

## Who has to look at what

**Machine code.** [The second row](#the-second-row-of-registers): is a register of 128 bits as two places right for you, and is there a file in the table that I got wrong?

**Reader.** `Lanes::fold_list_same` is an equation like yours, with one thing that yours don't have. Your conditions are widths, words that hold a number, buffers that fit, and tests. This one is an instance.
*Can a rule ask for an instance? And if there is none, can you keep that sentence for the output and read the loop as it stands?*

**Answer of the reader (2026-12-24): yes, both. I tried it, and two things about the equation have to change first.**

*The experiment.* An equation with two totals side by side, since that needs no lanes, and today's compiler can say what comes out. It isn't on any branch, and the equation was an axiom there:

```heather
two_is(body: u64 → u64 → u64, inst laws: CommMonoid<u64>(λ t x => body(x, t)), xs: List<u64>, start: u64, fits: …):
    Loop::run(Loop::each(body), (xs, start)) == by_two(λ t x => body(x, t), laws.laws.monoid.unit, xs, start, fits)
```

| The body of the loop | What the reader says and does |
| --- | --- |
| `total := total + x` | finds the instance. One loop with two totals, and the unit is the constant 0 |
| `h := mixed(h, x)` | ``there is no instance of `CommMonoid<u64>(|x, y| mixed(x, y))` ``. The next equation reads the loop, one word at a time |
| `h := h ⊕ x` | the same sentence. It's true, but only because nobody has written this instance |
| `total := total + k * x`, where `k` is a parameter | no instance can be closed, since `k` is only known when the program runs. One word at a time |

It takes about 20 lines: an instance is one more kind of condition, and the search for it is the one that the source uses. If it finds nothing, the equation doesn't apply, and the next one is tried.
So an equation with an instance has to be tried before one without, or `each_counts` would take every loop.

*What has to change in the equation:*

1. **The operation and what is added have to be apart.** `each_by` covers `total + x`, but none of the loops in the race that I'd want it for. `sum` adds 32-bit words to a 64-bit total, `dot` adds products, and `count_bits` adds `x.popcount()`.
   So it should be about `λ x t => op(t, f(x))`, with the instance for `op` alone. Then `f` can also use a parameter, as in `k * x`. My rules compare names and arguments, and can't look for `op` and `f` under a `λ` yet. The elaborator can, so I would use its way.
   The same is needed for `Loop::count`, which is what `for i in n` stands for, as in `dot`.
2. **The new loop has to count with a word.** `fold_by` counts with a `Nat`, and no register holds one. With `i: u64`, the test `i.toNat() + 32 <= len(xs)` is read now, and nothing in it can wrap. That `i + 32` doesn't wrap either follows from `fits`: a buffer has fewer than 2^64 items. The reader gives this proof to an equation that asks for it, as above.

*And three things to know:*

- **The file with the equation has to import the instances for words.** Without `std::data::bitvec::ring` there is none even for `+`, and `sum` would be slow because of a missing import. If the file with the equation has the import, whoever uses it needs none. The instances for `⊕`, `|` and `&` [are missing](../../issues/bitvec-commutative-monoids.md) in `lib/std`.
- **The sentence needs a way to the output.** Today the reader can stop with an error or say nothing. For a function that `heather build` exports, the line can be printed right there. A `Native(f)` in a library comes from the cache and isn't read again, so its lines have to be stored with the module.
- **`if x > t { x } else { t }` is the largest one, but not by its name.** The instance is about `word_umin` and the like, so such a loop has to use the function, or needs an equation of its own.

A `while` such as in `memchr` is the harder half. Its test, its step and its state are one expression, and an equation has to match all three. I would begin with `for`.

**Both changes are made (2026-12-24)**, in [`lanes/word.hthr`](../../lib/std/data/lanes/word.hthr). [The section about one program](#one-program) shows them. For the reader:

- `Loop::each_in_lanes` and `Loop::count_in_lanes` have `op` and what is added apart, and count with a `u64`. The file imports the instances, and `⊕`, `|`, `&` and the larger of two have theirs now.
- **Look for `op` before you look for its laws.** The elaborator didn't. With `op` left out, the search took the first instance for `u64`, which is `+`, and `h ⊕ x` ended in a bare `type mismatch`. It works now for the nine loops in [`lanes.hthr`](../../crates/k1-cli/tests/lanes.hthr), and `mixed` gets the sentence with its name.
- In `Loop::count_in_lanes` a block is a rule for each lane, `Lanes::of(32, λ j => value(i + j))`. `Lanes::of_both`, `of_each`, `of_all` and `of_load` turn it into operations, from the outside in. They have the same shape as your forms for words.

*All equations, for the reader.* The plain loop is on the left of each. `n` is how many go at once, and `fits` says that the list or the count is below 2^64. The [tests](../../crates/k1-cli/tests/lanes.hthr) use each one as below, with a loop that somebody would write.

| Loop in the source | Used as | Needs a law |
| --- | --- | --- |
| `for x in xs { total := op(total, f(x)); }` | `Loop::each_in_lanes(n, some, xs, start, fits)` | `CommMonoid(op)` |
| `for i in m { total := op(total, value(i)); }` | `Loop::count_in_lanes(n, m, some, start, fits)` | `CommMonoid(op)` |
| the first one, with `g` neighbours added up in each round | `Loop::each_in_groups(n, g, some, xs, start, fits)` | `CommMonoid(op)` |
| `for i in m { out[i] := value(i); }` | `Loop::write_in_lanes(n, m, some, out, fits)` | no |
| `for i in m { out[i] := value(i, out[i]); }` | `Loop::change_in_lanes(n, m, some, out, value, fits)`. `value` has to be given | no |
| `while i < m && test(i) { i := i + 1; }`, with a word `i` | `Loop::search_in_lanes(n, some, start, fits)` | no |

`some` is `0 < n`, and for groups `0 < n * g`. The first five are in [`word`](../../lib/std/data/lanes/word.hthr), and the last in [`first`](../../lib/std/data/lanes/first.hthr).

*A loop with several of these in it* is `Loop::each_widened(some, xs, fits, body)` or `Loop::count_widened(some, fits, body)`. The body is made of the parts [above](#one-program): `add` for a total, `write` or `change` for a buffer, and `both` for two of them. All bodies in the table are one such part, so these two would be enough for the first five rows.
A block on the right is `Lanes::of(n, λ j => …)`, except for the first and the third, which read the list. `of_both`, `of_each`, `of_all`, `of_load`, `of_load_at` and `of_lanes` take it apart.

**Second answer of the reader (2026-12-24): a form can ask for an instance now. And if the parts of a loop are instances too, two equations are enough for four of the six rows above, and for several such things in one loop, with nothing to write down.** These are the rows for totals over a list, totals over a count, `out[i] := value(i)`, and `out[i] := value(i, out[i])`.

*In the reader.* It is built, and [totals.hthr](../../lib/native/totals.hthr) uses it: `foldr(xs, op, s)` becomes a loop if `op` has the laws. If nothing else can read an expression, the refusal says which instance would have helped ([the design](compiler-design.md#7-reading-a-function), at "A form can ask for laws").

*The parts as instances.* Today whoever uses `Loop::count_widened` writes `Widened::both(Widened::write(…), Widened::add(…))`. The reader would have to find that. But a search that puts rules together is there already, the one for instances. Take a copy with a checksum:

```heather
for i in m {
    out[i] := xs[i];
    check := check ⊕ xs[i];
}
```

| Asked for | Found by | Which asks for |
| --- | --- | --- |
| `Round(16, m, λ i s h => (s.fst with xs[i] at i, s.snd ⊕ xs[i]), (out, 0))` | `round_both` | the two below |
| `Round(16, m, λ i out h => out with xs[i] at i, out)` | `round_change` | `There(16, m, λ i out h => xs[i])`, which is about a value that may look at `out[i]`. This one doesn't, so `Block` is enough |
| `Round(16, m, λ i check h => check ⊕ xs[i], 0)` | `round_add` with `op := ⊕` | `CommMonoid<u8>(⊕)`, and the same `Block` |
| `Block(16, m, λ i h => xs[i])` | `block_load` | nothing |

`Round` holds a `Widened`, and `Block` holds a block with its `Gives`. That is all they are, and each instance is one of your theorems. It takes 100 lines, which are in [parts.hthr](../../lib/std/data/lanes/parts.hthr) now, with [tests](../../crates/k1-cli/tests/rounds.hthr).
It finds a plain sum, `total + x.resize(64)`, `total + x.popcount()`, `total + k * x`, `found | (x & mask)`, `total + xs[i] * ys[i]`, two totals in one loop, the copy above, `out[i] := 0`, and `out[i] := out[i] + k * xs[i]`. And it says of the others which part it missed:

```text
error: there is no instance of `Lanes::Round<u64>(4, len(xs), |n, x, h| mixed(x, xs[n]), 0)`
```

For this the search had to learn one thing. In `Block(n, m, λ i h => ?f(?x(i, h)))` for `λ i h => xs[i].resize(64)`, nothing said what `?f` is. Now `?f` takes what it can't see, which is all that depends on `i`. So it is `λ a. a.resize(64)`.

*Loops that look at what they write over.* In `out[i] := out[i] ⊕ key` the new value is a function of `out`, which changes in each round. Four places can only be done at once if it looks at `out[i]` and at no other place. That is a class too:

```heather
class There<A, B>(n, m: Nat, value: (i: Nat) → Buffer(A, m) → i < m → B) {
    now: (i: Nat) → i < m → A → B,
    same: ∀ i: Nat, ∀ out: Buffer(A, m), ∀ h: i < m, now(i, h, out[i]) = value(i, out, h),
    …
}
```

Its instances are `out[i]` itself, a `Block`, and an operation on one or two such values. So `out[i] ⊕ key` is found from the outside in, and your `Widened::change` gets its `value` from `now`. Nobody writes it down. A loop that looks elsewhere is refused:

```text
error: there is no instance of `Lanes::Round<Buffer<u64>(m)>(4, m, |n, x, h| Buffer::set(m, x, n, x[m - 1 - n], h), out)`
```

*What it doesn't find:* neighbours added up first, `Loop::each_in_groups`. I haven't tried it. It has the same loop on its left as a plain total, so something else has to choose between the two.

**All of this is built (2026-12-24).** `Round`, `Block` and `There` are in the library, and so is the class that says how many lanes: `Lanes::Count<S> { count: Nat, some: 0 < count }`, with 32 for `u8`, 8 for `u32` and 4 for `u64`. That is two registers. The smallest counts if a loop changes several things. A faster processor would be another instance.

A loop over a list needs no equation of its own, since it is read as one over its places before that. There is one for loops that count with a number and one for `for i in n` with a word `n`. Both are in [vectors.hthr](../../lib/native/vectors.hthr), and a file has them with `import native::vectors;`.

| Loop, with that import | Today |
| --- | --- |
| `for x in xs { total := total + x; }` | two registers with 4 totals each, then the rest |
| `for i in m.toNat() { out[i] := out[i] ⊕ key; }` | the same with loads and stores |
| the copy with its checksum, above | 32 bytes in a round |
| `total := total + k * x` for 32 bits, `total := total + x.resize(64)` | one by one. The parts are found, but the compiler has no such operation on lanes. The report says so |
| all of these with `for i in n`, where `n` is a `u64` | the same |
| `total := c[i] + (total + a[i] * b[i])` for 16 bits | the same: it adds `a[i] * b[i] + c[i]` |
| `h := (h ⊕ x) * 16777619` | one by one, and it can't be otherwise |

[The design](compiler-design.md#7-reading-a-function) follows the second one through the reader. What is missing in the fourth row is [an issue](../../issues/native-plain-loops-in-lanes.md).

A search is an equation of its own, `Loop::search_in_lanes`, and a `while` that also writes has to wait: its test and its body are one expression.

**Optimizer.** The equation is used when the loop is read, before you see it. A loop that becomes a plain sum only by your work is missed, for instance when a check goes away or a routine is placed inside. The same theorem could be yours, about `Code`, with one round there for 32 here.
I would begin with the reader, and see in the output which loops are missed.
*Does your theorem about loops allow 32 rounds for one, or does each round need its partner?*

**Answer of the optimizer (2026-12-24): 32 rounds for one are fine, and that much is built. But `sum` still doesn't fit, because of its 32 totals.**

*What fits.* One new round may stand for any number of old ones. `memchr` needs no more: if a block of 32 has the byte, the new loop stops before the block, and the old loop finds the place. Reading 32 bytes before the old program does is fine too, since `i + 32 <= n` allows it.

*What doesn't.* The theorem wants each value of the new loop to be computed from the old ones. A counter times 4 is. The 32 totals aren't: from `total = 10` nobody can say which lane has how much. It has to go the other way:

```text
today:  new = f(old)     i4 = i * 4
sums:   old = f(new)     total = t0 + t1 + … + t31
```

The induction below it (`repeat_ends`) takes any relation, so this would be a second form of the theorem next to the first, and not a new proof from the start. No rule changes.

*Where the step comes from.* The proof for one round has to come from your `each_by`, with its instance. The graph can't find it: it would have to regroup a sum of 32 parts, and there are too many ways to do that.

*What I would do.* The reader first, as you say. Mine would be a pass of its own, after the others. It looks for a value that only goes into its own next one (`total := total + e`), and the graph has the list of users for that.

*One thing for the design of lanes.* If "this on each lane" is an operation that contains an ordinary one, a `rule theorem` about words holds on lanes by one proof for all rules, as long as its conditions are about constants. Then nobody states `x + 0 = x` twice.

**Second answer of the optimizer (2026-12-24): 32 bytes in a round, short lists cost a comparison, and who does what.**

*How many.* [`Lanes::Count<A>`](../../lib/std/data/lanes/count.hthr) says it, a class as the reader proposed, with a number for each type: 32 for `u8`, 16 for `u16`, 8 for `u32`, 4 for `u64`. `A` is what the lanes hold, so a sum of `u32` in a `u64` takes 4. An equation asks for `inst c: Lanes::Count<B>` and says `c.count` and `c.some`.
That is two registers. It was measured on `Lanes::each_by` with `+`, as compiled by us: cycles for one call, with data in the first cache, where each length is called again and again. "mixed" is a random length up to that number each time.

| Items | `u32`: plain | 4 | **8** | 16 | 32 | `u8`: plain | 16 | **32** | 64 |
| --- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 0 | 2 | 5 | 5 | 6 | 7 | 2 | 6 | 6 | 7 |
| 4 | 5 | 6 | 8 | 8 | 10 | 5 | 8 | 9 | 9 |
| 8 | 8 | 7 | 7 | 24 | 17 | 8 | 18 | 17 | 19 |
| 16 | 22 | 8 | 8 | 8 | 32 | 20 | 7 | 26 | 31 |
| 31 | 34 | 28 | 21 | 38 | 41 | 35 | 32 | 41 | 67 |
| 100 | 105 | 78 | 31 | 24 | 20 | 105 | 25 | 12 | 78 |
| 1,000 | 969 | 263 | 164 | 160 | 111 | 969 | 110 | 51 | 115 |
| 4,000 | 3,957 | 1,006 | 630 | 455 | 403 | 3,957 | 259 | 161 | 224 |
| mixed, up to 8 | 24 | 26 | 24 | 24 | 27 | 20 | 28 | 25 | 26 |
| mixed, up to 64 | 58 | 51 | 41 | 49 | 56 | 58 | 44 | 55 | 69 |
| mixed, up to 256 | 130 | 89 | 59 | 70 | 66 | 130 | 63 | 67 | 95 |

- *With words,* 8 lanes lose at most 3 cycles where the list is shorter than a block, and nothing from there on.
- *With bytes,* 32 lanes lose 5 cycles for mixed lengths up to 16, and up to 13 for a length that is always the same and just below the block. From 64 on they win. 16 lanes would be the better choice for short texts and half as fast for long ones.
- *What costs on short lists* is probably a jump that is guessed wrong, where the lengths differ, and surely the plain loop at the end, which takes up to a block's items one by one. So a smaller block after the large one helps more than another number here. A plain loop has one now ([below](#one-smaller-block)).

*Not measured:* `u16` and `u64`, loops that write, and how these numbers of lanes compare outside of the first cache. [The race](../../bench/results/checksum.md) has 16 lanes of `u32` there: twice as fast as the plain loop with 16 MB.

#### One smaller block

*Built (25 December 2026)* for the loops that `native::vectors` finds: after the blocks of 32 bytes comes one of 16, if there are so many more, and then the rest one by one. And a list without a large block doesn't put its total into lanes any more. Cycles for a call, before and after:

| Items | `u8` | `u16` | `u32`, without a smaller block |
| --- | --: | --: | --: |
| 0 | 4 → 3 | 4 → 3 | 4 → 3 |
| 8 | 11 → 11 | 11 → 5 | 4 → 4 |
| 15 | 18 → 18 | 19 → 8 | 12 → 10 |
| 16 | 21 → 5 | 5 → 5 | 5 → 5 |
| 31 | 24 → 18 | 18 → 12 | 13 → 13 |
| 48 | 20 → 8 | 6 → 7 | 10 → 11 |
| 1,000 | 44 → 44 | 69 → 57 | 104 → 96 |
| mixed, up to 16 | 23 → 21 | 20 → 17 | 21 → 19 |
| mixed, up to 32 | 29 → 26 | 23 → 24 | 27 → 24 |
| mixed, up to 256 | 44 → 40 | 35 → 36 | 37 → 36 |

`Lanes::Count` has the second number, `then`: 16 for `u8`, 8 for `u16`, and 0 for the others. With four words of `u32` it was slower for mixed lengths, by 2 to 7 cycles, since that is one more jump to guess. The theorem is `Loop::count_widened_twice`: the one about blocks holds from any place on, so it is used again for the smaller one, and nothing had to be proved about any operation.
Whoever writes `Lanes::each_by(32, …)` gets just that, without a smaller block.

*What the optimizer does with such a loop.* `Lanes::each_by` compiles to the same code now as a loop over lanes written by hand. The library's loop asks in each round whether a block fits, `16 <= len(xs) && i <= len(xs) - 16`. That is one comparison before the loop, and a list below it goes straight to the plain rest.
`heather build --report` says `the loop takes 16 words in a round`.

*The border:*

| Who | What |
| --- | --- |
| The reader | It finds the operation in a loop, looks for its laws, takes `Lanes::Count` for the number, and reads the right side of the equation. If the operation has no laws, or no instruction does it with all lanes, the plain loop stays, and that is no error |
| The optimizer | The numbers in `Lanes::Count`, the tests around the loop, and the line in the report |
| Both | *Why a loop stays plain.* Only the reader knows it: the missing instance, or the operation that no instruction does. If it writes that down beside the code (a list of the place and a sentence), the report prints it |

*What I need for the race's `sum`:* `x.resize(64)` on lanes. The machine code has no operation for it yet, so `Lanes::each_by` over `u32` with a `u64` total is refused today: "no instruction does this with all lanes at once". The processor has one (`punpckldq` with zeros). This is for the machine code session.

**Minus.** Question 290: if a loop stays slow, is a line in the output enough, or should one be able to say in the source that this mustn't happen? *Recommended: the line is enough.* Whoever needs lanes writes `Lanes::fold_list(32, …)`, which always has them. So the language gets no new word.

## What I am least sure of

1. **How many loops have these shapes.** Of the 23 programs of [the race](../../bench/README.md) I count four: `sum`, `dot`, `count_bits` and `find_byte`. `reverse` and `matmul` would gain as much or more, and need lanes in another order, or two loops swapped. If no equation has the shape of a loop, the output can only say that, and not what is missing.
2. **Finding `op` and `f` in a loop.** The library covers sums that are wider than what they add. The race's `sum` adds 32-bit words to a 64-bit total: `f` is `λ x => x.resize(64)`, and four totals read 16 bytes in a round.
   With single bytes it would be four as well, or 16 with the instruction that adds up eight neighbours. That is `Lanes::fold_list_groups` in the library, and [the instruction does the same](../../lib/x86/Thread/ByteTotals.hthr). But the reader has to see that `total + x.resize(64)` is `+` and this `f`, and which of the two forms is faster.
3. **Places as words.** The example counts in `Nat`, which no register holds. For `for` the reader has a theorem that puts a word there. A `while` as in `memchr` needs one like it.
4. **Strings that end with a zero.** `strlen` in C reads 32 bytes past the end, and relies on where pages begin. Our theorem lets a routine read only what it was given. So this stays one byte at a time.
