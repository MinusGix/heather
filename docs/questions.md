# Questions for Minus

What waits for a decision, and what is worth reading for it.

Answer by number, in any order: "63 yes, 65 delete them, 111 comments: …". The first part is what holds up work. Everything in the second part
goes on with the recommendation, since it can be undone later. Look there only for what bothers you.

## Holds up work

### Answered on 25 December

252: `Index(xs)` is [in the library](library/index-design.md), for lists. `ys[i]` is refused if `i` belongs to another list, and `i.follow()` is the same place there.

168: `fn main::failed() → u8 { 2 }` beside `main` says which status an error has. "I do think it'd also work as just an enum with repr of u8 if we supported that": [an issue](../issues/enum-as-a-word.md) keeps that.

432: `out: &mut impl Write`, as in Rust. "Makes it much nicer."

433: `test gcd(1071, 462) = 21;` for what tests a definition. No name, and no other file sees it. "We may want to allow more complex tests than just refl": it can have variables, `let`s and a proof of its own in `{ … }`.

434: [the layout](library/layout-design.md) of a file is decided by `heather fmt` and not by who wrote it, "as most code is read". Yes to 1, 5, 6 and 8, for 2 one parameter on a line, with `x, y: ℕ` as one, and for 7 the parts after the first one step further in. 3 and 4 were left to us: `{` stays behind the head if what follows the `)` is one line, and has its own line otherwise. And whatever follows a block has a line of its own.
"Many of the long calls are due to questionable design, lack of automation, and so on", so look for what makes a line long.

435: what is declared without `()` is a value and used without it, `fn origin → Point` as `origin`. What is declared with it is called with it, `start()`.

306 to 308, [the model of the processor](native/processor-model-design.md): a usual profile for each architecture, and one of the machine that somebody has, measured there. That is about the costs, and has nothing to do with which instructions may be used. Guesses are to be measured on representative data, without fitting them to one case. How sure the model must be depends on how exact it is.

### Answered on 24 December

165: `.` and `[^a]` are whole characters, and `\d`, `\w` and `\b` know ASCII for now. [Unicode for all of them](../issues/unicode-in-patterns.md) comes later, "in due time though! Important." The parser library takes [its new shape](../lib/std/parse/core.hthr). 164: [a type around `Regex`](library/text-search-design.md#2-what-a-pattern-means), with the meaning of the third way, in which a pattern goes from one place to another. One type for everything can't make the table, since it can't compare its letters.

204: Heather writes no function that counts, for now. With [an elaborator in Heather](library/counting-design.md#what-connects-a-program-with-its-function) a text is a value, and "this text compares at most so often" is a theorem about it, which is neater.

431: a `λ` may take a pattern that always fits, `λ ⟨u, v⟩ => …`. "Though sometimes that much tearing apart is a sign of weirdness" ([what to do then](library/program-and-proof-style.md#5-what-a-finished-file-reads-like)).

430: `apply f; rest` may leave a value open as well as a proof, in programs and in proofs, so `apply Some; n + 1` is `Some(n + 1)`. A value is left only if nothing else determines it, and `e?` and `return` leave the whole function.

429: no word for what a loop keeps. Heather [finds it](../issues/what-a-loop-keeps-is-found.md) where a proof needs it, and a trial found 18 of 21. 32: ℕ kept in a `u64` [waits](native/numbers-in-words.md) until a real program asks for it. An index that is known to be inside is a type, `Index(xs)` ([sketch](../examples/compiler-sketch/place.hthr)). 104: yes, the fast kernel may remember calls, tested as with 100.

428: a function says in its signature what it tests, [`<A: Order + Decidable(<)>`](../examples/compiler-sketch/asks_for_a_test.hthr), with one notion for every relation. The nightly check of the kernels runs every night. 203: programs are [written for every kind of number](library/cost-design.md#one-program-for-every-kind-of-number) where it helps, and not everywhere. 158 and 159, [errors in programs](language/outside-world-design.md): `cat: no space left` and status 1 if `main` returns an error, and half a line before an error isn't given to the loop. 194 to 199, [what a program costs](library/cost-design.md#several-cost-models): the guard and the complexity of a method are two things, and the rest goes on as recommended. 104: the fast kernel may remember what a call computes by the variables that it mentions. It has no word for ownership, so nothing changes there. 421 to 427: [proofs that follow the program](tactics/proofs-that-follow-the-program-design.md#10-questions) are built as designed. 103: the small kernel may see that two whole terms are written the same, "though make sure to test it well". 157: forgetting to close a file is [an error](../issues/defer-and-results-that-nobody-looks-at.md), and `defer` goes on as recommended. 155: errors are a `Result` everywhere, also from `write` and `print`, and nothing panics. 156: [format strings](../issues/format-strings.md), `f"cat: {name}: {why}\n"`, with any expression in the braces. 415: what follows `i < n` always knows it, after `∀`, `∃`, `∑` and `∏` ([the `∃`](../issues/bounded-forall.md), [the sum](../issues/sum-body-knows-its-range.md)). 416: a pair has the type [`A × B`](../issues/product-type-sign.md), and `Pair<A, B>` goes away. 99 is a yes, and more: a session may change what its work needs outside its area. 190 (running time) and 404 (one type for a matrix) are answered: see [several cost models](library/cost-design.md#several-cost-models) and
[one type for a matrix](library/matrices-design.md#one-type-kept-as-it-is-in-memory). With them goes 234: a vector is a type of its own.

### New: a loop with a number in the source

#### 169. May the kernels see that a call is its own body, without computing it?

This program can't be compiled:

```heather
fn main(out: &mut impl Write) → Result<Unit, Error> { out.write(f"{sum_to(3000)}\n") }
```

`sum_to(5)` works, and so does a number that comes from the arguments. With 3000 in the source, the kernel works out the whole sum while it checks the proof, and gives up. It is what somebody tries first, such as "the primes below 500".

The proof has to say once that `f(x)` is the body of `f`. Two *calls* are compared by what they are given, which is quick. A call and a body are both worked out to the end.

- (a) A kernel first unfolds the call, and looks whether it is letter for letter the other side. *Recommended.* It can only say "yes" earlier, and only for terms that are the same after unfolding a definition, which every kernel does anyway. A "no" changes nothing. It is about ten lines in `k1-arena`, and the small kernel and Lean need it only if they are to check such programs too. I haven't tried it, since it is a kernel.
- (b) No change. Then such programs are refused, and the message should say why: "write the number as an argument".

With (a) the reader still has to say its equation for any number, which is my part. [The issue](../issues/constant-in-main-is-computed-by-the-kernel.md) has the details.

### 252. Does `Index(xs)` go into the library, and is `ys[i]` refused for another list?

`Index(xs)` is a number that is known to be inside `xs`. `find` can give one, and `xs[i]` then needs no test. [The trial](library/index-design.md) has three programs, and all of it checks. When the list changes, `i.follow()` is the same place in the new one:

```heather
let now := xs.insert(xs.first_gap(), 0);
now[i]                                      // still inside, but another item. Checks today
let j: Index(now) := i.follow();
now[j]                                      // the same item as xs[i]
```

- (a) Into the library, for lists first, and `now[i]` is refused. That needs one line in the elaborator. *Recommended:* without it the type promises more than it keeps.
- (b) Into the library as it is.
- (c) It stays a sketch.

For maps, `Key(m)` would be a second name for the same type: a key that is in `m`. *Recommended.*

#### 123. Is there one vector or two? (116 again, with what is new)

You agreed on 23 December that the room of a `Vec` can't be seen (116 a). Since then there is [`RoomVec`](../lib/std/memory/vec/room.hthr): a program that uses it [is compiled](native/program-memory.md#a-program-that-says-nothing-about-memory) and gets its memory by itself, and `v.room` can be seen. A `Vec` can't be compiled yet. So do we make the compiler take a `RoomVec` where the program says `Vec`, or does `RoomVec` become the only `Vec`?

```heather
fn grown → RoomVec<u64> {
    let mut v := RoomVec::new<u64>();       // room 0, and 4 after the first push
    v.push(1);
    v.push(2);
    v
}

fn asked_first → RoomVec<u64> {
    let mut v := RoomVec::with_room<u64>(2);        // room 2, all the time
    v.push(1);
    v.push(2);
    v
}
```

- (a) Two, as in 116. A program and its proofs say `Vec`, and the compiler proves that the one with room computes the same. *Recommended:* then `grown = asked_first` holds, as one expects of two vectors with the same items, and `push` always adds an item. Whoever wants to say something about room writes `RoomVec`. The price: the replacing has to be built. The law for it [is there](native/push-to-memory.md#3-the-law), and the part that writes the proof for a program isn't.
- (b) One. Nothing is replaced, and it works today. But `grown = asked_first` is *false*, so theorems have to speak of `v.items()`. And "`push` adds an item" needs a proof that there are fewer than 2⁶⁴ − 1 items. Both are checked.

Until you decide, a program that is to be compiled writes `RoomVec`.

### Needs some thought, and holds up little

#### 111. May `attempt` change what it is lent?

`h.attempt(λ => …)` is agreed: run a piece, and if there is no memory, get `None`. The piece only reads what is outside. The new form may change it:

```heather
h.attempt_change(&mut shop, λ shop => shop.add(r))
```

The compiler refuses the piece if it asks for memory after its first change. So after a `None`, nothing has changed.

- (a) Only `attempt`. An import into five tables then needs an extra type that carries the room for each table.
- (d) Both. *Recommended.*

Read: [the import, written three ways](native/memory-design.md#a-sixth-program-an-import-that-touches-five-tables).
Waits: nothing before the compiler's part of the memory work.

#### 107. May a `while` count in ℕ, now that `v.len()` is in ℕ? (32 again, with what is new)

You said on 24 December that numbers in ℕ [wait](native/numbers-in-words.md) until a real program asks for them. This is one: it sorts a `Vec` while it reads.

```heather
for x in xs {
    all.push(x);
    let mut j := all.len() - 1;
    while 0 < j && j < all.len() decreasing j {
        …                                     // changes all[j] and all[j - 1], if they are the wrong way round
        j := j - 1;
    }
}
```

`all.len()` is in ℕ, so `j` is, too, and the compiler refuses the program: "a loop changes this number, … and nothing says how large it gets. Take a word for it". With `let mut j: u64 := BitVec::ofNat(all.len() - 1)` it goes, and then each place is written `all[j.toNat()]`.

*Recommended:* yes, with the rules of [that page](native/numbers-in-words.md#the-rules-if-we-want-it). A number may be in ℕ if each round keeps it below 2^64, given what is in memory and what the loop has tested. Here `j - 1` is below `j`. `omega` finds such a reason or it doesn't, and then the program is refused as today. So nothing gets slower in silence, and a sum such as `total := total + x.toNat()` stays refused.

*Decided against:* `v.len()` as a `u64` in the source. Then `Vec` would need a proof at each `push` that there are fewer than 2^64 items.

*It holds up* only programs that walk through a `Vec` with a `while`. `for i in v.len()` is compiled today.

#### 93. Traits on references

`fn sum<A: Add>(xs: List<A>)`, called with `A` as `&mut u64`, where `add` writes through its argument. `sum` doesn't know that it changes anything.

- (a) Refuse a trait on a reference if one of its methods writes. *Recommended for the start.*
- (b) Every generic function carries along what may be changed.

You said that this needs thought. Nothing will be built that depends on it. [The question in the design](language/ownership-k1-design.md#12-the-order-of-work-and-the-questions).

#### 67. What does a program without an end mean?

- (a) A tree of results, `CoTree<B>(E)`. You agreed to it on 31 October.
- (b) `Run<S>`, which shows the state after each step. It comes from the design for files and the terminal.

They answer different questions. *Recommended:* `Run` for a `while` that needn't end, such as a server, and `CoTree` for a `partial fn` that calls itself and returns a value.
Read: [programs that may never end](language/outside-world-design.md#9-programs-that-may-never-end).

#### 150. Is a server a loop that ends?

A server's loop is `for request in &mut input { … }`, an ordinary function, although nobody knows when the requests end. This is honest because the theorem about `main` speaks of the first `n` system calls,
for every `n`. After a year, a server has made some number of calls. Take the input that gives the answers of that year and then ends: `main` makes the same calls with it.
So what is proved about the calls of `main`, for every input that ends, holds at every moment of a run without an end.

- (a) This way. `Run` (question 67) is only for a `while` that waits for nothing, and there `yes | head` needs a word about an output that fails some day. *Recommended.* The library is written like this, and all seven programs are ordinary functions.
- (b) `Run` for every program that may not end. Then a loop over a terminal has another type than a loop over a file, and so has everything that calls it.

Read: [programs that may never end](language/outside-world-design.md#9-programs-that-may-never-end), at "Perhaps `Run` isn't needed", and [the statement about `main`](language/outside-world-design.md#7-what-we-assume-about-linux).
Waits: the theorem about `main`, on the side of the compiler. The processor's side is proved and fits both answers: it speaks of the calls so far, also for [`yes`](../lib/x86/Thread/Programs/Yes.hthr), which never ends.

## Goes on as recommended

Each table has a few words on what it is about. A yes takes the recommendation.

### Trust: the two kernels

A *fast kernel* checks everything that you write. A *small kernel* is written to be easy to read, and checks the library a second time. A third checker, written in Lean, has a proof that it follows the rules.

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **101** | May the small kernel have one shortcut? To compare `f(a, b)` with `f(a, c)`, it would compare `b` with `c` first, and only unfold `f` if they differ. We agreed that it gets no shortcuts, so that it stays easy to trust. It is about 40 lines, and a yes from it is always the ordinary rule for calls. With it, 231 proofs of `lib/std` are too slow for the small kernel, and without it 424 | **No, it stays without** (24 December, after a count). A checker written in Lean, proved to follow the rules, has such shortcuts, and there they cost no trust, since its proof covers them. Of the 20,498 declarations of `std`, 54 are left that neither of the two finishes, down from 404. The Lean checker works out known numbers and words in one step, each with a proof | The two commits with the shortcut are dropped, and nothing changes in the small kernel |
| **102** | May the fast kernel take over what another part of the same run has just checked? Each module has a kernel of its own, and it checks all imports again. [Taking them over](../issues/kernel-takes-over-what-it-checked.md) would save 6% of the time for all of `lib/x86`, and next to nothing when you edit one file. It is trusted code | Not now. The gain is small for something that has to be right, and the design stays in the issue | Nothing is built before your answer |
| **122** | May the fast kernel compare a *field of a call* before it computes the call? Today `fn main(out: &mut Output) → … { write_number(&mut out, sum_to(3000)) }` [can't be compiled](../issues/constant-in-main-is-computed-by-the-kernel.md): the kernel computes the whole sum while it checks the proof about the program. Two *calls* it compares by their arguments first, and only if they differ it computes them. For `f(x).fst`, and for a `match` on `f(x)`, it doesn't | Yes, with the tests of 100 and 104. A yes from it is the same rule as for calls, and nothing else becomes true. My first try of 20 lines wasn't enough yet, so somebody has to look at it properly. A number from an input or the arguments is no problem | Programs that compute for long with a number in their source |
| **240** | Should `heather verify` check a whole project again with the small kernel, without a cache? | Yes | |
| **285** | When a solver is compiled one day, does its answer count as a proof? You want this kept open: a compiled *check* with a proof is what large theorems from outside need | Decide when a real file is too large for the kernel. Such a theorem would say that it rests on a run ([more](metaprogramming/tactics-in-heather-design.md#compiled-answers-question-285)) | Nothing |
| **64** | Export proofs to Lean soon? | Yes, and Lean before Rocq | |
| **63** | Does the old theory of the K0 kernel come back? It was 1,773 theorems | No. Prove those facts for K1's own rules | |

### Compiled code

`heather build` turns functions into machine code, with a proof about the bytes. The *optimizer* is the part that makes them fast. [Why](native/compiler-design.md#19-open-questions), and [what would help most](../bench/what-would-help.md).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **105** | A block of memory is changed in place. If a program changes a value and keeps the one from before, `let old := a; a[0] := 5; (a, old)`, the compiler [takes a second block](native/compiler-design.md#7-reading-a-function), so that both are there. If `old` is only read, it is read before the change, and one block is enough. Is that right, or should the source have to say that it wants two, such as `a.copy()`? | A second block, until [ownership](../issues/ownership-checker-spike.md) checks the source. It would ask for the copy at that place, and the compiler then does what is written | |
| **480** | A check could ask for a copy where a program keeps a value whose memory it has changed: `let old := a; a[0] := 5; (a, old)`. [Tried on 2139 functions](language/ownership-in-the-source.md): in the benchmarks, `last_first`, `hgrep` and `hlex` nothing would have to change. Is it an error, or a note of `heather build`? | An error, but only for functions that are compiled. A proof may use a value as often as it likes. First the library needs an operation that takes an item out of a list. Until then `heather owned FILE` only prints | |
| **481** | `xs.get(i)` gives a part of `xs`. May that be a view into `xs`, without a word in the signature, if the items are lists themselves? The view ends when `xs` is changed, and using it after that is refused. | Yes. I had recommended the opposite in [§6](language/ownership-k1-design.md#a-plain-parameter-whichever-fits). 55 functions of the library need it, among them the hash table | |
| **482** | After `let mut out := Buffer::mk(to, …)` and writing into `out`, may one still ask for `to.len()`? | Yes. It is a number that is known, and two benchmarks do it | |
| **106** | A plain loop such as `for i in m { out[i] := out[i] ⊕ key; }` changes eight places in a round if the file has `import native::vectors;`. Should every program get that without the import? Such a loop becomes up to three: large steps, one smaller step, and the rest one by one | **Yes, now.** What wasn't found before is found since 25 December: an `if` in the loop, bytes in a wider total, the largest item. [Measured](../issues/native-plain-loops-in-lanes.md#log): 1.5 to 10 times as fast from 200 items on, and up to a third slower for 15 items. The one bad case is the smallest of 40 bytes, 1.9 times as slow, and it can be fixed. The answer is always the same, and a loop that can't be read this way stays as it is. What it costs is code, and half a second for each such loop when it is compiled. Whoever wants small code would then say so | |
| **171** | When do vectors come? They bring 1.5 to 6.5 times in `sum`, `dot`, `reverse`, `count_bits` and `matmul`, and are the most work of all | After the changes without vectors, which bring us from 4 times `gcc -O2` to 1.1 or 1.2 times | |
| **290** | The compiler will do a loop over bytes 32 at a time where it can prove that this is the same. Where it can't, as in a hash, the output has a line: `hash: one word at a time: there is no instance of CommMonoid<u64>(mixed)`. Is that enough, or should one be able to say in the source that a loop must be fast? | The line is enough. Whoever needs it writes `Lanes::fold_list(32, …)`, which always goes 32 at a time. So the language gets no new word | |
| **302** | A `rule theorem` is a theorem that the optimizer may use: `x - (x & y) == x & (x ⊕ y)`. If a file has such rules, does everybody who imports it get them? Then an import can change which code is made, and never what it returns | Yes. The other way is a list in `heather.toml`, which people would forget | |

### How much work a program does

A theorem can say how long a compiled program takes at most, such as `17 * n * n + 10 * n + 1` operations for insertion sort. For loops that count up, Heather finds the number by itself. The number belongs to the compiled code, so it changes with the compiler.
[The reasons for each](library/cost-design.md#a-guard-and-the-complexity-of-a-method), with an example and what a textbook does.

| | Question | Recommended | Waits |
| --- | --- | --- | --- |

### Libraries for C, and running programs

A file can be built so that C calls its functions. C knows nothing of our proofs, so the code tests at the border what a theorem needs. [Why, 25 to 31](native/compiler-design.md#questions-about-object-files), and [27 and 28](native/representations-design.md#questions-for-minus).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **25** | Where are the library's checked modules kept? The first `heather build` checks the compiler's proofs, 41 seconds. With a cache in each project, each new project would wait that long | The library's in one place for all projects, a project's own in its `target/cache` | |
| **26** | `heather run` checks the proof about the bytes before it starts them, as `heather build` does. Is that worth its time? A run takes about 1.6 seconds | Yes. You want to refuse whatever isn't sure (answer 23) | |
| **27** | A library can say how a type is kept in words, such as `Option<Handle>` as one pointer where `None` is null. Does a type have one such way, or can each function choose? | One for a type | The first such type |
| **28** | Who may say it for a type that isn't theirs? Two libraries could both do it for `Option<Handle>` | Only the module that declares one of the types in it, here `Handle` | The first such type |
| **29** | C calls `memcpy(to, 4, from, 4, 9)`. The code tests `n <= len(to)` first. What happens when that fails? | The program stops there, with "Illegal instruction". Nothing was changed, and nobody can overlook it. An error result would have no room in `memcpy`, and C can forget to look | |
| **30** | `parse.hthr` has an axiom that `digits` doesn't use. May `digits` be built? | Not for now: a file with an axiom, or one that imports it, is refused. Later the kernel could say which axioms a proof uses | |
| **31** | A struct has two proofs inside, and code can decide only one of them: `struct Known { value: u64, small: value < 10, xs: List<u8>, all: xs == [1, 2] }`. Is `small` tested when C passes one? | No: half of the proofs don't make a `Known`, so the theorem couldn't say what the test is good for. The output names `all` as the field that is in the way | |

### What a proof says about the processor

`lib/x86` says what each instruction does. MXCSR is the register with the settings and warnings for floating point. [160 and 161](native/x86-vectors.md#floating-point-and-mxcsr), [162](native/x86-instructions.md#string-instructions).
ARM comes later, with its view proved as on x86 ([the design](native/arm-design.md)).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **160** | Floating point sets flags in MXCSR, such as "the result was rounded". Do they stay out of what a proof can say about machine code? `a * b + c` on doubles is proved, and `fetestexcept(FE_INEXACT)` after it can't be | Yes. Every vector register would otherwise depend on the order of the instructions before it. A program that reads the flags can bring them back | |
| **161** | May a program change how floating point rounds? An audio loop that treats tiny numbers as zero starts with LDMXCSR and has to put the old value back | When the first program needs it. Then the settings get a place of their own in the view, and a function has to restore them, as it does RBX | |
| **162** | We assume that an instruction isn't interrupted forever. Does a `rep movsb` that stopped halfway count as done? A copy of 1 GB is interrupted a thousand times | No, only when it finishes. The copy fits, since we only assume that the interruptions end at some point. To count halves would be a weaker assumption, but a harder one to read | |
| **271** | May `lib/arm64` be under BSD 3-Clause? It would be a rewriting of Sequent's model, arm64-hol. The licence says nothing about patents | Yes. The models under Apache-2.0 lack division, and have no recorded answers of a processor | Step 2 of ARM |
| **272** | May a test be started by hand on GitHub's ARM machines? They cost nothing for a public repository | Yes. It is the only real ARM processor that we can reach | |

### Files, the terminal and `main`

A program gets the things outside of it as arguments, and changes them through `&mut`. [The design](language/outside-world-design.md).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **151** | Going through an input reads `for line in &mut input { … }`, as in Rust. Afterwards `input` is what is left. Is that the spelling? | Yes. `for line in input` stays for a list, which doesn't change | |
| **152** | Does `main` get its things by the names of its parameters? `fn main(args: List<Text>, input: &mut R, out: &mut W, errors: &mut E) → u8`. The names would be `args`, `input`, `out`, `errors`, `disk`, `clock` and `terminal`, in any order, and the answer is the exit status | Yes. A type can't say which it is, since `out` and `errors` are both `Write`. A name that isn't one of these is an error | Step 7 of [the outside world](language/outside-world-design.md#12-what-to-build) |
| **153** | Who closes a file: the file itself, or the disk that it came from? `disk.close(file)` gives it back to the disk. With `file.close()`, whose answer is `Unit`, nothing in the program's meaning says that it was closed: a theorem couldn't ask for it, and a compiler could leave it out | The disk, as `remove` and `rename` do already. It is built so | |
| **154** | What is the `terminal` that a `main` gets? A program that asks "How old are you?" writes the question and reads the answer. That can be the input and the output, taken as one thing, or `/dev/tty`, the window that the program runs in. With the first, `echo 41 \| ask > note` works, and the question lands in `note`. With the second, `ask` still asks the person | The input and the output. Tests and scripts can then use such a program. `/dev/tty` can come later for passwords, as a file that one opens | The machine side of `terminal`, not the library |

### Memory

A program can run out of memory, and Heather says so in its theorems. [The design](native/memory-design.md#16-questions-for-minus).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **120** | When does a hash table shrink? `HashMap` has room for 3, 6, 12, 24, … entries, and today it moves back as soon as the smaller table is enough. Then the same entries always give the same table, whatever was done before. The price: adding and removing one entry again and again, just at a border, moves all of them each time | As it is. A program that can't afford a move takes `Table`, which has a fixed size. When the memory is nearly full, `remove` can be refused, since moving needs room too | |
| **121** | A server has a fixed room of 1 MiB, and its hash table asks for 80 KiB. Is the room one piece of memory, or a number of pages? In one piece there can be holes: 20 pages are free, and no 20 in a row | A number of pages. For a large block, Linux moves free pages to addresses side by side, so there are no holes. The heap is [written this way](../lib/std/memory/README.md#the-heap) for now, and it can be undone | Step 7 of the memory design |

### Mathematics

[181 and 182](../issues/divides-and-congruence-notation.md), [183](../issues/division-mod-a-prime.md), [matrices](library/matrices-design.md).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **235** | A matrix with `m + n` rows where `n + m` are expected: may one write `↑A`? `omega` proves that the sizes are equal, and nothing about the entries changes | Yes. It is the same rule as for `↑n`: the step is always written, and its target is found | |
| **236** | A basis of a space is a list of vectors, `Basis<ℚ, Quadratic>([1, x, x²])`, and the dimension is a relation: "there is a basis with `n` vectors", with the theorem that there is at most one such `n`. Is that how you want to read it? The [trial](library/matrices/4-spaces.hthr) has it, with the polynomials of degree below 3 | Yes. A function `ℕ → V` would be easier for some proofs, but one would have to say each time how many of its values count | |
| **181** | What is `Divides(d, n)`: `n % d = 0`, or `∃ k, n = d * k`? | The first, as now. It can be evaluated, and `Divides::factor(h)` gives the `k` | |
| **182** | May one write `a ≡ b (mod n)` for `a % n = b % n`? (`d ∣ n` is agreed) | Yes | |
| **183** | Numbers mod a prime are a field without an order, where `x⁻¹` needs `¬(x ≈ 0)`. Real numbers can't have that one, since nothing decides whether a real number is zero. Is `Field` the name for the first kind, next to `OrderedField`? | Yes, and `lib/std/algebra/field.hthr` is the place for both | |
| **231** | May one write `x ^ r` for a real exponent `r`? Today it is `power(x, r)`, and `x ^ n` takes a natural number | Yes, where the type of `r` is known. A number like the `2` in `x ^ 2` stays natural | |
| **232** | Is `π` a name for `pi`? | Yes, like `ℕ` for `Nat`, and `heather fmt` writes it | |
| **417** | Do goals print `ℕ` or `Nat`? | `ℕ`, as `heather fmt` writes it in files | |
| **418** | Is `2 * A` for a square matrix each entry times 2, and not the matrix 2 of the ring? Both give the same | Each entry times 2 | |
| **245** | Number theory and costs are done, and finite sets are close. Which mathematics comes next? Polynomials and matrices, probability, or something else | Polynomials and matrices. Much builds on them: codes, linear programs, fast multiplication | Matrices have begun, in a new folder that can go again. What comes after them waits |

### Fast arithmetic for cryptography

A number mod `2^255 - 19` is too long for one word, so a program keeps it in five words, its *limbs*. [The design](native/field-arithmetic-design.md#questions).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **184** | Fast arithmetic mod `2^255 - 19`: are all limbs of a number the same size? | Yes, five of 51 bits. Ten of 26 and 25 bits in turn can come with vectors | The second multiplication |
| **185** | Does a program hold such a number as a record of five words, or as a list with a proof of its length? | A record in programs, the list inside the proofs | The first compiled version |
| **186** | Does it get a declaration of its own, `field def Fe25519 = 2^255 - 19 limbs 5 x 51;`? | No. A value `Layout { … }`, and a function that makes the program from it | |

### The language and its data structures

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **241** | May a theorem be used above the place where it is written? You decided yes on 13 December, for the old toolchain | Inside one file, for theorems. Circles between files later, if packages need them | |
| **251** | In a pattern with braces, how does a field get another name? `P { a := x }` is written like `C(a := x)` and a call. `P { a: x }` would be like making one, `P { a: 3 }`. `P { a, .. }` works either way | `:=`, as it is now. The colon says a type nearly everywhere else | |
| **250** | Do all maps get one class, so that a program can be written for any of them? It would have `get`, `insert`, `remove` and `to_map`, and the laws that say what they do | Yes, but after the tries. Until then every map has the same names and the same statements as `FinMap`, which [`TreeMap`](../lib/std/data/tree/tree_map.hthr) shows | |
| **202** | Should Dijkstra's and Kruskal's algorithms get the graphs of `lib/std/graph`? Each had its own type | Yes. [Both have them](../lib/std/graph/README.md) since 2026-12-24, and it can go back | |
| **205** | Heather finds what a loop keeps, as in 429. May it also try `i <= max(from, n)`? In `let mut i := from; while i < n { i := i + 1; }` a round doesn't keep `i <= n`, since `from` can be larger. So `xs[i - 1]` after the loop needed a test `i <= n` that is always true | Yes. [It does](tactics/proofs-that-follow-the-program-design.md#11-what-a-loop-keeps-found-by-heather) since 2026-12-25, only where the plain bounds aren't enough, and it can go back: commits `cfe87fd09` and `3707fa119` | |
| **66** | May a file say that something must be refused? `failing "only when both sides compute" { theorem wrong: 1 = 2 { Refl() } }` | Yes, after a check reports every error | |
| **69** | May four small syntax ideas be closed? They are `x \|> f`, `Result<T, enum EOF \| Unexpected(Char)>`, `type WellFormed(d: D) = …` and `instance Default<Nat> ⟨0⟩` | Yes | |
| **419** | `f(a = b)` gives the parameter `a` a value. A proposition as an argument is `f((a = b))`. Is that fine? | Yes. The message says so when one forgets it | |
| **420** | Does `let { a, b } := x` come back? It takes the fields `a` and `b` out of `x`. The parser knows more forms that are [refused today](../issues/unread-syntax-to-restore.md) | This one yes. The others go from the parser, unless somebody misses them | |
| **136** | May `f<` always mean a generic, and `a < b` need its spaces? Today `a<b` can be both, and the parser looks up to 1,024 tokens ahead to find out ([the parser in Heather](library/parser-in-heather-plan.md#a-question-for-minus)). `List <Nat>` is refused already, and `heather fmt` writes `a < b` | Yes. No file that I know has to change | The parser in Heather can begin without it |

### Tools and tests

[130 to 133](infrastructure/editor-design.md) are about the editor and `heather check`.

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **130** | Where does the editor keep checked modules of files in no project, such as those of `lib/`? Today they go away with the editor, so the first file of `lib/native` is slow each time | The same place as in 25 | |
| **131** | May `heather check` go on after an error, as the editor does, and report every error? | Yes. It does since 2026-12-24, and it can go back | |
| **132** | Zed has no panel for extensions. How does it show the goal? | When you hover, and a real panel in VS Code | |
| **133** | What does completion write for a name that isn't imported yet: `import std::data::list;` or `import std::data::list::{List};`? | The first, as most of `lib/` does | |
| **242** | Should `scripts/test --changed` run only the crates that depend on a change? | Yes, and the full run stays the last check | |
| **244** | Do the areas "language" and "infrastructure" get milestones? | Yes, two: *every error is reported and names what is missing*, and *after a change to one proof the answer comes in about a second* | |
| **68** | Are interaction trees still a focus? | No: "steady", and mathematics in third place | |
| **65** | What happens to the old examples and showcases? None of the 33 programs in `docs/showcase` checks | Delete what nobody brings back, keep a list of what each one showed, and test the rest | |

[60 to 69](infrastructure/issue-review-2026-12.md#questions-for-minus), [240](infrastructure/projects-and-packaging-design.md#6-decisions-for-minus), [241](../issues/declarations-in-any-order.md), [242](../issues/testing-architecture.md) and
[244](../issues/enabling-area-directions.md) have their reasons there.

## Worth reading

In this order. The parts named are enough to object to the design.

1. **[Ownership](language/ownership-k1-design.md)**: §1, §2, the programs in §3, and §6. It has your answers now, and the compiler is built on it next.
2. **[Memory](native/memory-design.md)**: §1, §2, and in §11 the program with five tables. You have agreed to its questions, except 111.
3. **[What to bring back first](infrastructure/issue-review-2026-12.md#what-to-bring-back-first)**: fifteen things that the change of kernels lost, in order. Is the order right?
4. **[Tactics written in Heather](metaprogramming/tactics-in-heather-design.md)**: §10 is new: your answers, and what follows from "goals are return types".
5. **[A small elaborator that does a lot](elaborator/small-elaborator-design.md)**: §1, §2 and §6. It has been a proposal since 22 December.

Files that show the style of new library code. The others will be written like them:

- [gcd.hthr](../lib/std/number/gcd.hthr) and [chinese.hthr](../lib/std/number/chinese.hthr): number theory, and
  [its README](../lib/std/number/README.md) with an example of each part
- [derivative.hthr](../lib/std/analysis/calculus/derivative.hthr): calculus with `f * g` and `hf.add(hg)`
- [exp.hthr](../lib/std/analysis/functions/exp.hthr) and [sin_cos.hthr](../lib/std/analysis/functions/sin_cos.hthr): functions on the reals, and
  [their README](../lib/std/analysis/functions/README.md) with an example of each part
- [vec.hthr](../lib/std/memory/vec.hthr): the list that grows, as programs will use it
- [merge_sort.hthr](../lib/std/cost/merge_sort.hthr) and [growth.hthr](../lib/std/cost/growth.hthr): how much work a program does
- [write.hthr](../lib/std/world/write.hthr): writing, buffers and failures, and
  [hgrep.hthr](../examples/world/hgrep.hthr), a program down to Linux. Its last theorem says what each exit status promises
- [multiset.hthr](../lib/std/finite/multiset.hthr): finite things
- [matrix.hthr](../lib/std/linear/matrix.hthr): matrices, and [its README](../lib/std/linear/README.md). Questions 234 and 235 are about how they are written
- [solve.hthr](../lib/std/linear/solve.hthr): `A.solve(b)` finds an `x` with `A * x ≈ b`, or the reason that there is none
- [4-spaces.hthr](library/matrices/4-spaces.hthr): spaces, bases, the dimension, and that a linear map is a matrix. Question 236 is about it
- [determinant.hthr](../lib/std/linear/determinant.hthr): the determinant, `(A * B).det() ≈ A.det() * B.det()`, and that `A` has an inverse exactly if `A.det()` isn't 0
- [shortest.hthr](../lib/std/graph/shortest.hthr): Dijkstra's algorithm on any graph
- [Hello.hthr](../lib/x86/Thread/Programs/Hello.hthr): a whole program for Linux, from `out.send(b"Hello!\n")` to its bytes

## For later

Nothing waits for these.

- [Linked views](../issues/linked-views.md): one claim, seen simply or in detail, with a proof that the views agree.
- Proof certificates that travel with a binary and are cheap to check.
- No outside linker.
- Checking properties of outside C code.

## How to keep this file

For everybody who works on Heather:

- A question for Minus goes here, as soon as it can't be settled by trying it. Give it a number that nobody uses, an example, the choices and your recommendation.
  If it has a longer text, link it.
- Write it for somebody who hasn't thought about the subject for a month. Say first what the thing is and what one would write without the change. Explain each word that isn't in the [proof guide](proof-guide.md).
- What holds up work goes into the first part, and the rest into a table of the second part.
- Say what waits for it. If nothing does, go on with your recommendation.
- When it is answered, write the answer into the design or the issue, and delete the question here. This file only has what is open.
- "Worth reading" stays short: five documents, with the parts that matter.
