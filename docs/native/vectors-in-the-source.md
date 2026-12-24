# Vectors in the source

Status: **the library is there, the compiler is proposed, 2026-12-24, please object.** Nothing in `lib/native` has changed.
[`lib/std/data/lanes.hthr`](../../lib/std/data/lanes.hthr) has the loops, each beside the plain one, and
[an example](../../examples/compiler-sketch/lanes.hthr) has what must be refused. The times come from C that I wrote by hand, [`lanes.c`](../../examples/compiler-sketch/lanes.c), since our compiler makes no vector code yet.

## In short

- **A program stays a loop over single bytes.** The compiler does 32 of them at a time where it can. Its output has a line for each loop, and if one stays slow, the line says why.
- **Underneath is an ordinary type.** `Lanes(32, u8)` is 32 bytes side by side, and an operation on them is the ordinary function on each. One can also write with it directly.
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

## Three ways to get there

**a. Lanes in the source.** The user writes `Bytes::sum_by(32, xs)`, or `Lanes::fold_list(32, …)` with another operation, or a loop over `Lanes` of their own.

**b. The compiler finds them.** The user writes `sum` as above. The reader has equations like `fold_list_same` already: one of them, `each_counts`, turns a loop over a list into one over its places. A loop either gets its lanes or a line in the output.

**c. A routine from its bytes.** Somebody proves the bytes of one `memchr`, as I did in [`MemchrAvx.hthr`](../../lib/x86/Thread/Programs/MemchrAvx.hthr), and the compiler calls it in place of the ordinary function.

| | a. lanes in the source | b. found by the compiler | c. from its bytes |
| --- | --- | --- | --- |
| Whoever reads `sum` sees | one line, or a loop with a second one behind it | the plain loop | the plain loop |
| `sum` | done | done | needs its own routine |
| `memchr` | done, and also "is it a space?" | done, if the loop has the known shape | done, for this one test only |
| Proved once | each operation on lanes, for each processor. The three loops, for all: 315 lines, and 376 lines about lists below them | the same | nothing |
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

- **A type of value,** `n` lanes of one width. It takes as many registers as it needs, as a buffer takes two today.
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

**The first version needs no new target.** The default, x86-64-v1, has registers of 128 bits. So `compiled_right` stays as it is, without a condition.

With `--cpu x86-64-v3` the same loop gets AVX2, and the theorem gets one: the processor has these features. The [view of one thread](x86-vectors.md) has that already, as `Code::RightWith(features, code)`. The rest is in [the issue about levels](../../issues/native-processor-levels.md).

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
| SHA-256 | `Sha2::digest(…)` | in the compiler, that two rounds are `sha256rnds2` | the function with its state in two `Lanes(4, u32)`, two rounds at a time, [is in the library](../../lib/std/crypto/sha2_lanes.hthr), with the theorem that it is the same for every message. That its two rounds are the instruction [is proved too](../../lib/x86/Thread/ShaRounds.hthr). It is worth [278 against 1,861 MB/s](../../issues/sha2-compress-native.md) in Rust |
| AES | `Gcm::aes_encrypt(…)` | in the compiler, that a round is `aesenc`, and that a product in GCM is six `pclmulqdq` | [AES](../../lib/std/crypto/aes.hthr) and [GCM](../../lib/std/crypto/gcm.hthr) are in the library as the standards write them, with the theorem that decrypting gives the message back. They say what the result is, and aren't meant to run. [One block of AES](../../lib/x86/Thread/Programs/AesBlock.hthr) and [the hash of GCM](../../lib/x86/Thread/Programs/GhashBlocks.hthr) are proved from their bytes |

- **These belong to no level.** Not even x86-64-v4 includes SHA or AES. They are asked for by name, as in `--cpu x86-64-v3+sha+aes`. Without them the plain function is compiled, and the output says so.
- **ARM has a pair of instructions for four rounds, and x86 has one for two.** So ARM gets a second function in the library, with the same meaning.
- **AES is the exception to "slower, with a line in the output".** The usual code without the instruction looks up a table at a place that depends on the key, and its time gives the key away. So the library has to have a version that takes the same time for every key, or the build has to stop.

## Recommendation

**Lanes as an ordinary type, and the compiler finds them in plain loops through the library's theorems.** No new kind of `fn`: this replaces the `simd fn` of the [vision](../compilation-vision.md). In this order:

1. *Done:* the type, its operations and the three loops in the library, SHA-256, AES and GCM.
2. The operations in the compiler, for the default processor, with `sum` and `memchr` written as in **a**.
3. The equations in the reader, for sums, searches and loops that write, and the lines in the output.
4. Newer processors, then the instructions for SHA-256 and AES.

A routine from its bytes (**c**) stays for what no loop over lanes says, such as `copy` with `rep movsb` ([question 170](../questions.md)). When all this comes is [question 171](../questions.md).

## Who has to look at what

**Machine code.** A second row of 16 registers, which no call keeps, and 32 bytes for each value of lanes in the frame. The proofs about each instruction exist in the view. Two registers for one value leave room for eight values in a loop.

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

**Minus.** Question 290: if a loop stays slow, is a line in the output enough, or should one be able to say in the source that this mustn't happen? *Recommended: the line is enough.* Whoever needs lanes writes `Lanes::fold_list(32, …)`, which always has them. So the language gets no new word.

## What I am least sure of

1. **How many loops have these shapes.** Of the 23 programs of [the race](../../bench/README.md) I count four: `sum`, `dot`, `count_bits` and `find_byte`. `reverse` and `matmul` would gain as much or more, and need lanes in another order, or two loops swapped. If no equation has the shape of a loop, the output can only say that, and not what is missing.
2. **Finding `op` and `f` in a loop.** The library covers sums that are wider than what they add. The race's `sum` adds 32-bit words to a 64-bit total: `f` is `λ x => x.resize(64)`, and four totals read 16 bytes in a round.
   With single bytes it would be four as well, or 16 with the instruction that adds up eight neighbours. That is `Lanes::fold_list_groups` in the library, and [the instruction does the same](../../lib/x86/Thread/ByteTotals.hthr). But the reader has to see that `total + x.resize(64)` is `+` and this `f`, and which of the two forms is faster.
3. **Places as words.** The example counts in `Nat`, which no register holds. For `for` the reader has a theorem that puts a word there. A `while` as in `memchr` needs one like it.
4. **Strings that end with a zero.** `strlen` in C reads 32 bytes past the end, and relies on where pages begin. Our theorem lets a routine read only what it was given. So this stays one byte at a time.
