# Questions for Minus

What waits for a decision, and what is worth reading for it.

Answer by number, in any order: "63 yes, 65 delete them, 111 comments: …". The first part is what holds up work. Everything in the second part
goes on with the recommendation, since it can be undone later. Look there only for what bothers you.

## Holds up work

### 103. May the small kernel see that two terms are written the same?

The small kernel is the short one that one has to trust. To check a proof, it often compares a term with itself, written the same on both sides. Today it mostly evaluates both sides, and for half of the proofs that it doesn't finish, that is where the steps go:

```heather
theorem t(p: Page, h: 512 <= p.room): 512 <= p.room { h }      // this shape: the same text twice, and both sides are opened down to the numbers
```

- **What changes:** before it opens two terms, it looks whether they are written the same. It does that already for the arguments of a call, up to 32 parts. Now it would do it for whole terms, up to 4,096 parts. The file gets 6 lines shorter, 2,138 in place of 2,144.
- **What it brings:** of the proofs of `std`, 611 are left unfinished and not 1,158. Checking `std` with it takes less than half of the time.
- **What one has to trust:** "a term is equal to itself, and the kernel sees that from the text." If this one function is wrong, the kernel can accept something false. This isn't the shortcut of 101, which guesses that two calls are equal if their arguments are.
- **What was tried against it:** 600,000 damaged proofs, where the kernel with the change never contradicted the one without it. And 21 mistakes put into the function on purpose, all noticed by the new tests. Only 3 of them were noticed by the tests from before.

- (a) Yes, merge it. *Recommended.*
- (b) No. The Lean checker covers these proofs some day.

Waits: nothing breaks without it. 547 proofs of `std` rest on the fast kernel alone until then. The branch is `claude/small-kernel-same`.

### Answered on 24 December

155: errors are a `Result` everywhere, also from `write` and `print`, and nothing panics. 156: [format strings](../issues/format-strings.md), `f"cat: {name}: {why}\n"`, with any expression in the braces. 415: what follows `i < n` always knows it, after `∀`, `∃`, `∑` and `∏` ([the `∃`](../issues/bounded-forall.md), [the sum](../issues/sum-body-knows-its-range.md)). 416: a pair has the type [`A × B`](../issues/product-type-sign.md), and `Pair<A, B>` goes away. 99 is a yes, and more: a session may change what its work needs outside its area. 190 (running time) and 404 (one type for a matrix) are answered: see [several cost models](library/cost-design.md#several-cost-models) and
[one type for a matrix](library/matrices-design.md#one-type-kept-as-it-is-in-memory). With them goes 234: a vector is a type of its own.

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
| **101** | May the small kernel have one shortcut? To compare `f(a, b)` with `f(a, c)`, it would compare `b` with `c` first, and only unfold `f` if they differ. We agreed that it gets no shortcuts, so that it stays easy to trust. It is about 40 lines, and a yes from it is always the ordinary rule for calls. With it, 231 proofs of `lib/std` are too slow for the small kernel, and without it 424 | **No, it stays without** (24 December, after a count). A checker written in Lean, proved to follow the rules, has such shortcuts, and there they cost no trust, since its proof covers them. Of the 20,498 declarations of `std`, 84 are left that neither of the two finishes, down from 404. 68 of these compute with words, and that comes next in the Lean checker | The two commits with the shortcut are dropped, and nothing changes in the small kernel |
| **102** | May the fast kernel take over what another part of the same run has just checked? Each module has a kernel of its own, and it checks all imports again. [Taking them over](../issues/kernel-takes-over-what-it-checked.md) would save 6% of the time for all of `lib/x86`, and next to nothing when you edit one file. It is trusted code | Not now. The gain is small for something that has to be right, and the design stays in the issue | Nothing is built before your answer |
| **240** | Should `heather verify` check a whole project again with the small kernel, without a cache? | Yes | |
| **285** | When a solver is compiled one day, does its answer count as a proof? You want this kept open: a compiled *check* with a proof is what large theorems from outside need | Decide when a real file is too large for the kernel. Such a theorem would say that it rests on a run ([more](metaprogramming/tactics-in-heather-design.md#compiled-answers-question-285)) | Nothing |
| **64** | Export proofs to Lean soon? | Yes, and Lean before Rocq | |
| **63** | Does the old theory of the K0 kernel come back? It was 1,773 theorems | No. Prove those facts for K1's own rules | |

### Compiled code

`heather build` turns functions into machine code, with a proof about the bytes. The *optimizer* is the part that makes them fast. [Why](native/compiler-design.md#19-open-questions), and [what would help most](../bench/what-would-help.md).

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **171** | When do vectors come? They bring 1.5 to 6.5 times in `sum`, `dot`, `reverse`, `count_bits` and `matmul`, and are the most work of all | After the changes without vectors, which bring us from 4 times `gcc -O2` to 1.1 or 1.2 times | |
| **290** | The compiler will do a loop over bytes 32 at a time where it can prove that this is the same. Where it can't, as in a hash, the output has a line: `hash: one word at a time: there is no instance of CommMonoid<u64>(mixed)`. Is that enough, or should one be able to say in the source that a loop must be fast? | The line is enough. Whoever needs it writes `Lanes::fold_list(32, …)`, which always goes 32 at a time. So the language gets no new word | |
| **302** | A `rule theorem` is a theorem that the optimizer may use: `x - (x & y) == x & (x ⊕ y)`. If a file has such rules, does everybody who imports it get them? Then an import can change which code is made, and never what it returns | Yes. The other way is a list in `heather.toml`, which people would forget | |

### How much work a program does

A theorem can say how long a compiled program takes at most, such as `(13 * n + 8) * n + 1` operations for insertion sort. For loops that count up, Heather finds the number by itself. The number belongs to the compiled code, so it changes with the compiler.
[The reasons for each](library/cost-design.md#a-guard-and-the-complexity-of-a-method), with an example and what a textbook does.

| | Question | Recommended | Waits |
| --- | --- | --- | --- |
| **194** | You wondered whether two things should be separate: a guard against a program that got slow, and how much work a method needs in principle. Are they? | Yes. The guard is about compiled code, and mostly inferred. The method is counted by lending it what is counted, such as the comparison, and no compiler is in that. Both are built. New is [a third kind](../lib/std/cost/methods.hthr), about every method: nobody finds a place in a sorted list with fewer questions than binary search | |
| **195** | On numbers of 64 bits every program that ends is O(1), and [Heather proves it](../lib/std/cost/native/examples.hthr) for insertion sort. What does one claim then? | The number itself, never only how it grows | |
| **196** | What does an addition in ℕ cost, where numbers can have a million digits? | No price. When ℕ is compiled, `+` is a loop over words and has its own theorem | |
| **197** | What do `n` words of new memory cost: 1, or `n`? | `1 + n`, since somebody clears them | Nothing, until programs that ask for memory are compiled |
| **198** | Is a division as dear as an addition? | Yes, in the abstract model. Who cares about divisions counts them with prices of their own, which is one line. The model of the processor has the real price | |
| **199** | What does a call cost? | 1, and the time of what is called | |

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
| **157** | What happens to a file that nobody closes? Today nothing notices. [Two rules](../issues/defer-and-results-that-nobody-looks-at.md): what has to be given back can't be dropped, which is an error that names the way out. And `defer disk.close(file);` runs at every way out, also when `?` leaves early | Both. In Rust the file closes by itself, but then the call isn't in the source, and what goes wrong in it is lost. For plain memory "by itself" stays right, since nobody outside can see it | |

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
| **66** | May a file say that something must be refused? `failing "only when both sides compute" { theorem wrong: 1 = 2 { Refl() } }` | Yes, after a check reports every error | |
| **69** | May four small syntax ideas be closed? They are `x \|> f`, `Result<T, enum EOF \| Unexpected(Char)>`, `type WellFormed(d: D) = …` and `instance Default<Nat> ⟨0⟩` | Yes | |
| **419** | `f(a = b)` gives the parameter `a` a value. A proposition as an argument is `f((a = b))`. Is that fine? | Yes. The message says so when one forgets it | |
| **420** | Does `let { a, b } := x` come back? It takes the fields `a` and `b` out of `x`. The parser knows more forms that are [refused today](../issues/unread-syntax-to-restore.md) | This one yes. The others go from the parser, unless somebody misses them | |
| **421** | [Proofs that follow the program](tactics/proofs-that-follow-the-program-design.md): is `follow f;` a step that opens `f` up to its first loop, and does nothing else? | Yes. The loops are for theorems | the proofs about programs |
| **422** | May one name, `Loop::keeps`, do for all kinds of loops? | Yes, as soon as `apply` finds the loop in the goal | |
| **423** | Does the state of a loop get the names of the source, `now.out` for `now.snd.fst`? | Yes, with the pair of today underneath | |
| **424** | May a proof say "the next test in the goal", `if less: _ { … } else { … }`? | Yes | |
| **425** | Does `ground` leave a function closed if it is given a theorem about it? | Yes, after a run over the library | |
| **426** | Is `while … keeps` in a program only for what the program needs to run? | Yes, as a rule of style. What a theorem says belongs beside the program | |
| **427** | Do we want `ghost` values, which a program carries only for its proof? | Not now | |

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
  [grep.hthr](../examples/world/grep.hthr), a program down to Linux
- [multiset.hthr](../lib/std/finite/multiset.hthr): finite things
- [matrix.hthr](../lib/std/linear/matrix.hthr): matrices, and [its README](../lib/std/linear/README.md). Questions 234 and 235 are about how they are written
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
