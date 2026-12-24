# Questions for Minus

What waits for a decision, and what is worth reading for it.

Answer by number, in any order: "63 yes, 65 delete them, 111 comments: …". The first part is what holds up work. Everything in the second part
goes on with the recommendation, since it can be undone later. Look there only for what bothers you.

## Holds up work

### 170. A library function for copying bytes

Programs copy bytes with a loop today:

```heather
for i in n { out[i] := from[i]; }          // one byte in each round
out.copy_from(from, n);                    // the proposal: a function of the library
```

The processor has an instruction that copies a whole piece of memory, `rep movsb`. It is 7 to 55 times as fast as our loop, depending on the size ([measured](../bench/what-would-help.md)). The function would become this instruction.
A program also gets easier to prove: the loop in [copy_bytes.hthr](../bench/programs/copy_bytes/copy_bytes.hthr) needs a proof of 20 lines, and the function brings its theorem along. That the instruction
copies is [proved from its bytes](../lib/x86/Thread/Programs/RepMovs.hthr) already.

The compiler should also find such loops by itself, and that is [an issue of its own](../issues/optimizer-loop-that-copies.md). It comes second, because a loop that looks a little different would lose the speed.

- (a) The function now, and loops later. *Recommended.*
- (b) Only loops.

Waits: `copy_bytes`, and 163 has to come first.

### 163. The direction flag

`rep movsb` can copy upwards or downwards. A switch in the processor says which, the direction flag. If it stood the wrong way, `copy` would write to the memory *before* its target.

Every C compiler on Linux follows one rule here: the flag says "upwards" at each call and at each return. Our theorems about functions don't mention it yet. So a compiled function can't know how the flag stands when it is called.

- (a) The rule goes into what every function is promised and has to keep, next to the rules for the stack and for the registers that a function gives back. No compiled code gets longer. *Recommended.*
- (b) `copy` sets the flag itself with one more instruction, `cld`. Then nothing is promised.

Waits: 170. It touches the statement about every program in `lib/x86`, so it is a change of its own.

### 190 to 193. How to say how much work a program does

This is about computational complexity: "merge sort needs at most `n * ⌈log₂ n⌉` comparisons". One can't just write `cost(f) <= …`, because two functions that return the same are *equal* in Heather, also if one of them does twice the work:

```heather
fn once(x: ℕ, slow: ℕ → ℕ) → ℕ { let y = slow(x); y + y }
fn twice(x: ℕ, slow: ℕ → ℕ) → ℕ { slow(x) + slow(x) }        // once = twice, so cost(once) = cost(twice)
```

So the function gets the comparison from outside, and may change it. A program passes an ordinary one. A proof passes one that counts:

```heather
let mut counting = Counting { does: less, calls: 0 };
let sorted = merge_sort(&mut counting, xs);
// the theorem: counting.calls <= len(xs) * len(xs).log2_up()
```

It is built and proved for [merge sort](../lib/std/cost/merge_sort.hthr), binary search and the list that grows. The [design](library/cost-design.md) compares it with four other ways.

- **190.** Is this the way for the rest of the library? *Recommended: yes.*
- **191.** Does everybody else get a plain `sort(xs)` that passes an ordinary comparison? *Recommended: yes,* for the few functions where the number of calls matters.
- **192.** To prove something about a function that calls itself, one follows each way through its body. That rule is written by hand today, 30 lines for `merge`. Should Heather make it? *Recommended: yes.* It helps every proof about such a function, not only those about cost.
- **193.** Is `⌈log₂ n⌉` written like that, or `n.log2_up()` as now? *Recommended:* as now, until `⌊x⌋` and `⌈x⌉` exist for the real numbers.

Waits: more programs with a cost, such as hash tables and Dijkstra's algorithm.

### 400 to 407. How library code is written

You read [matrix.hthr](../lib/std/linear/matrix.hthr) on 24 December, and said what looks wonky. Most of it is the same in many files, so each question here is about one spelling for all of `lib/std`. "Today" is
what the library has now. [The whole list](library/surface-plan.md#minuss-reading-of-matrixhthr-2026-12-24) has counts, and [this file](library/matrices/5-after.hthr) is matrix.hthr with the recommended answers to 400 to 404. It isn't checked yet.

Waits: the repair of `lib/std/linear`, and then of the files under "Worth reading". Nothing in `lib/` is rewritten before you answer.

#### 407. Saying that a test comes out true

Two things look alike. A *proposition* is something that one proves, such as `a < b`. A *test* computes `true` or `false`, such as `g.edge(a, b)`: is there an edge from `a` to `b` in the graph `g`?
A theorem speaks about propositions, so a test needs `= true` behind it. You asked why it isn't `s.Has(a)`. The rule of 16 August only says that a relation in a statement is a proposition. It doesn't say how to write that for a test.

```heather
// today
theorem ends(g: Graph<V>, { a, b: V }, h: g.edge(a, b) = true): g.nodes.has(a) = true ∧ g.nodes.has(b) = true
theorem all_iff(s: FinSet<A>, p: A → Bool): s.all(p) = true ↔ (∀ a: A, s.has(a) = true → p(a) = true)

// (a) a test, where a proposition is expected, says that it is true
theorem ends(g: Graph<V>, { a, b: V }, h: g.edge(a, b)): a ∈ g.nodes ∧ b ∈ g.nodes
theorem all_iff(s: FinSet<A>, p: A → Bool): s.all(p) ↔ (∀ a ∈ s, p(a))

// (b) each test gets a proposition beside it, with a capital letter
theorem ends(g: Graph<V>, { a, b: V }, h: g.Edge(a, b)): a ∈ g.nodes ∧ b ∈ g.nodes
theorem all_iff(s: FinSet<A>, p: A → Bool): s.All(p) ↔ (∀ a ∈ s, p(a) = true)
```

- (a) *Recommended.* `if g.edge(a, b) { … }` reads a test like this already, and Lean does it in statements too. `g.edge(a, b)` is then short for `g.edge(a, b) = true`, so no proof changes. Where a proposition exists, one writes that: `a <= b`, `a ∈ s`, and `∧` instead of `&&`. Sets need no `s.Has(a)`, because `s.has(a)` says it.
- (b) Two names for each test, and a proof that they agree. `p(a)` keeps its `= true`, since `p` can be any function.
- (c) `= true` stays.

The library has `= true` 1,970 times, and about 840 of them are such tests. [The issue](../issues/bool-as-proposition.md) sorts the rest.

#### 400. Where a type says its size

You decided `Matrix<K, m, n>`: first what is in it, then the sizes, all in `<…>`. Three other types have a size, and each writes it in its own way:

```heather
Buffer<A>(n)       Buffer<A, n>       // a list with room for at most `n` items
Lanes(4, u32)      Lanes<u32, 4>      // four numbers side by side, which the processor adds at once
Vector<A>(n)       Vector<A, n>       // a list of exactly `n` items
// today           (a)
```

- (a) All like `Matrix`. Round brackets are then for a type that only has a number, `BitVec(8)`, and for one that says something, `Distance(g, s, a, d)`: "the way from `s` to `a` in `g` has length `d`". *Recommended.*
- (b) Only `Matrix` and its vectors.

There are two types named `Buffer`, and [the older one](../lib/std/data/list/buffer.hthr) writes `Buffer(A, n)`. It would follow too.

#### 401. Is there a `()` after a proof?

You decided that a call has its `()`: `xs.len()`, `it.next()`. A field has none: `pair.fst`. The third kind is a theorem that takes a proof and gives another. Below, `hg` says that `q` is the derivative of `g`, and `hg.neg` then says that `-q` is the derivative of `-g`.

```heather
theorem sub(…, hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, f - g, p - q) { hf.add(hg.neg) }      // (a), and today
theorem sub(…, hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, f - g, p - q) { hf.add(hg.neg()) }    // (b)
```

You chose `hg.neg` on 23 December. Does that still hold, now that a call has its `()`?

- (a) Yes. Nothing runs in a proof, so there is nothing to call. The checker refuses `xs.len` and `hg.neg()`, and says how to write them. *Recommended.*
- (b) No. Then there is one rule: only fields go without `()`.

#### 402. A function without parameters

`Vec::new` is the empty list that can grow. It takes nothing, so `()` would hold nothing. The library has both: 221 such functions are declared without `()`, and 496 with.

```heather
let mut v := Vec::new;       // (a)
let mut v := Vec::new();     // (b)
```

- (a) Without. It is the same value each time, like `π` or `Matrix::identity`. I would also call it `Vec::empty`, as in `TreeMap::empty`, since `new` sounds as if something happens. *Recommended.*
- (b) With, as in Rust.

#### 403. Which functions go behind the dot?

You want `row.len()` and not `len(row)`. The same question comes up for every function on lists. This is from `merge_sort.hthr`, the length of the first half:

```heather
len(take(xs, len(xs) / 2))        // today: read it from the inside out
xs.take(xs.len() / 2).len()       // (a): read it from left to right
```

- (a) Behind the dot goes what is about one thing: `xs.len()`, `xs.map(f)`, `rows.width()`. In front stays what treats two things alike, `gcd(a, b)`, `max(a, b)`, `dot(x, y)`, and what makes something new, `range(n)`, `Matrix::of(rows)`. *Recommended.*
- (b) Everything goes behind the dot, `a.gcd(b)` too.

#### 404. An item that may not be there

`rows[i]` is item `i` of the list, and it needs a proof that the list is that long. You wrote it for `Matrix::of`, which makes a matrix from lists of numbers. But a matrix there is a function that answers for *every* `i` and `j`, also outside, where it says 0. So there is no proof.

```heather
or_pad(nth(or_pad(nth(rows, i), Nil), j), 0)        // today
rows.get(i).unwrap_or([]).get(j).unwrap_or(0)       // (a)
rows.get_or(i, []).get_or(j, 0)                     // (b)
```

`get` gives `Some(row)`, or `None` if the list is too short, and `unwrap_or` says what to take for `None`.

- (a) The two steps. `Vec`, `Buffer` and the maps have a `get` like this. `nth` and `or_pad` go. *Recommended.*
- (b) One function for both steps. It is shorter, and one name more.

#### 405. "For all `i` below `n`"

A sum says it in a short form, `∑ i < n, f(i)`. A statement can't:

```heather
∀ i, j: ℕ, ∀ row: i < m, ∀ column: j < n, A[i, j] ≈ B[i, j]       // today: all entries are the same
∀ i < m, ∀ j < n, A[i, j] ≈ B[i, j]                                // (a)
```

- (a) Yes, also with `<=`, and `∃ i < n, …` for "there is an `i` below `n`". To the checker it is the same statement, so no proof changes. *Recommended.* [The issue](../issues/bounded-forall.md).
- (b) No.

#### 406. Turning an equation around

Take `h: a = b` and `g: b = c`. Turning `h` around gives `b = a`. Joining the two gives `a = c`. The library has several names for each:

```heather
sym(_, _, h)    flip(h)    data_sym(…)       h.symm            // b = a
trans(_, _, _, h, g)       chain(h, g)       h.trans(g)        // a = c
// today                                     (a)
```

- (a) `h.symm` and `h.trans(g)`. For `=` the checker has to learn it, which is a small change. With three or more steps one writes a `calc`. *Recommended.* If 401 is (b), it is `h.symm()`.
- (b) `flip(h)` and `chain(h, g)`, which work today. The other names go.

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
| **101** | May the small kernel have one shortcut? To compare `f(a, b)` with `f(a, c)`, it would compare `b` with `c` first, and only unfold `f` if they differ. We agreed that it gets no shortcuts, so that it stays easy to trust. It is about 40 lines, and a yes from it is always the ordinary rule for calls. With it, 231 proofs of `lib/std` are too slow for the small kernel, and without it 424 | **Wait** (changed on 24 December). A checker written in Lean, proved to follow the rules, now accepts 18,604 of the 19,378 declarations of `std`. A shortcut *there* costs no trust, since its proof covers it. So the small kernel may not need one. We are counting which proofs neither of the two finishes | The last commit of the kernel review |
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
| **152** | Does `main` get its things by the names of its parameters? `fn main(args: List<Text>, input: &mut R, out: &mut W, errors: &mut E) → u8`. The names would be `args`, `input`, `out`, `errors`, `disk` and `clock`, in any order, and the answer is the exit status | Yes. A type can't say which it is, since `out` and `errors` are both `Write`. A name that isn't one of these is an error | Step 7 of [the outside world](language/outside-world-design.md#12-what-to-build) |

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
| **234** | Is a vector a matrix with one column? | Yes. Then `(A * B) * x ≈ A * (B * x)` is the theorem about three matrices, and `A * X ≈ B` solves for many right sides at once | Step 2 |
| **235** | A matrix with `m + n` rows where `n + m` are expected: may one write `↑A`? `omega` proves that the sizes are equal, and nothing about the entries changes | Yes. It is the same rule as for `↑n`: the step is always written, and its target is found | |
| **181** | What is `Divides(d, n)`: `n % d = 0`, or `∃ k, n = d * k`? | The first, as now. It can be evaluated, and `Divides::factor(h)` gives the `k` | |
| **182** | May one write `a ≡ b (mod n)` for `a % n = b % n`? (`d ∣ n` is agreed) | Yes | |
| **183** | Numbers mod a prime are a field without an order, where `x⁻¹` needs `¬(x ≈ 0)`. Real numbers can't have that one, since nothing decides whether a real number is zero. Is `Field` the name for the first kind, next to `OrderedField`? | Yes, and `lib/std/algebra/field.hthr` is the place for both | |
| **231** | May one write `x ^ r` for a real exponent `r`? Today it is `power(x, r)`, and `x ^ n` takes a natural number | Yes, where the type of `r` is known. A number like the `2` in `x ^ 2` stays natural | |
| **232** | Is `π` a name for `pi`? | Yes, like `ℕ` for `Nat`, and `heather fmt` writes it | |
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
| **202** | Should Dijkstra's and Kruskal's algorithms get the graphs of `lib/std/graph`? Today each has its own type, and [two files](../lib/std/graph/README.md#what-should-be-replaced-later) say what their results mean | Yes, by the thread that has maps and trees, which owns `lib/std/data/graph` | |
| **66** | May a file say that something must be refused? `failing "only when both sides compute" { theorem wrong: 1 = 2 { Refl() } }` | Yes, after a check reports every error | |
| **69** | May four small syntax ideas be closed? They are `x \|> f`, `Result<T, enum EOF \| Unexpected(Char)>`, `type WellFormed(d: D) = …` and `instance Default<Nat> ⟨0⟩` | Yes | |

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
