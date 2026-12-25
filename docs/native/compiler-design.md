# The native compiler

This is the main reference for Heather's compiler to x86-64. Part 1 is the whole
design in short. Part 2 has a section for each piece. Part 3 has the order of work
and the open questions.

Each section in Part 2 is marked:

- **Agreed**: Minus has decided it.
- **Proposed**: a recommendation that is still to be discussed.
- **Open**: needs a decision or an experiment first.

Status on 2026-12-23: the machine model and `bv_decide` are done. The path from a Heather function
to bytes exists, with one theorem over all of it (§10 lists what is still refused).
`sum`, `memchr`, `memcmp`, `memcpy`, `lower_bound` and tests of division run as machine code. The optimizer isn't started.

---

# Part 1: the design in short

## 1. What we want

You write an ordinary Heather function and prove things about it. You ask for
machine code. You get a file whose exact bytes are proved to do what the function
says, on Rattle's model of an x86-64 processor.

The code should be fast enough that nobody has to choose between the proved version
and the fast one. When the compiler misses something, you can teach it, by proving a
theorem.

## 2. The path

There is **one path**. Every program takes all of it.

```
  a Heather function
        │   reading it: tied to the function by proof (§7)
        ▼
  the intermediate language (§6)  ◀──┐
        │                            │ optimizations (§9)
        │                            │ each result carries its proof
        ├────────────────────────────┘
        │   choosing registers, stack slots and instructions (§10)
        ▼
  x86-64 instructions (§11)
        │   Rattle's encoder
        ▼
  the bytes in the file (§12)
```

The previous compiler had two front ends and two intermediate languages, and one of
each stayed long after it should have gone. We don't start a second one here. A new
kind of program extends this path, or it waits. Small languages for one purpose, such as
regular expressions, end in this one (§15).

## 3. The ideas that carry it

**One language.** The source is ordinary Heather, not a separate dialect for programs.
`owned` adds a check and gives the compiler facts. It doesn't change what a function
means or which compiler it goes through.

**The compiler is a Heather function, proved correct once.** No person writes a proof
for each program, and no part of the compiler is trusted because it is written in Rust.

**Every result carries its proof.** A pass doesn't return a new program. It returns a
new program *together with* a proof that it does what the old one did. The next stage never
has to ask whether to believe it. There are two ways to get that proof, and one type for both:

| | Proved algorithm | Tested suggestion |
| --- | --- | --- |
| How | prove once that the algorithm is always right | anything suggests a result, and a proved test accepts or refuses it |
| Test on each program | none | yes |
| Can it fail? | no, that is part of what is proved | yes, and then the old program is kept |
| Good for | what we ship | solvers, experiments, expensive searches |

A test at run time is one more kind of proof. We want most methods simply proved.

**An optimization is a theorem.** Someone who knows a type's algebra states an equation,
proves it, and marks it. The compiler then uses it everywhere, including in other
people's programs.

**Values, not addresses.** A buffer is a value in the intermediate language, and so is the
outside world. Addresses appear where the program meets the machine, or inside a data
representation that someone designed to use them.

**Representation is separate from proof.** A `Nat` can be a machine word, or many. A tree can
be packed into tagged pointers. The proofs about the function don't change.

## 4. What a user can rely on

For a function `f` that is exported to C, the final theorem should say:

> Load these exact bytes. Call this symbol by the System V rules, with arguments that
> meet the stated conditions. Then **every** run of the machine model reaches the
> return address. The result is `f` of the arguments, memory has changed only where
> the contract says, and the registers a caller expects to keep are kept.

"Every" matters. Rattle's machine is a relation: several outcomes may be allowed at
one step, for example for a flag that the manuals leave undefined. The previous
theorem said that a good run *exists*, which would be too weak here.

A function that needs memory without a known limit, such as one on large `Nat`s, gets one more
outcome: it may stop because memory ran out. That is visible in its theorem (§5).

What still has to be trusted is [listed in one place](../trust-base.md): the kernel,
the machine model, the statement itself, and whatever loads the file. The compiler,
its optimizer, the solver and GCC aren't on that list.

---

# Part 2: the pieces

## 5. The source, and numbers

**Agreed:** ordinary functions, one front end, and the four ways to use numbers below.

**Which functions compile.** Any function whose types have a machine representation and
whose recursion the compiler can turn into loops or calls. Proofs and types are erased.
A function outside that is refused, and the message names the first expression at fault.

**Asking for code (agreed for the first version).** Nothing in the source changes, and
`heather build file.hthr --export f` works for any function. A library also wants to
publish code that others call. I lean towards a value `Compiled(f)` that a library can export
like any other definition, and no new kind of `fn`.

**Numbers.** `Nat` has no largest value, and no register holds every number. There are four
ways to write a program, and the compiler never silently wraps in any of them:

| You write | You get |
| --- | --- |
| `u64` and the like. **Most code should.** | machine words |
| `Nat`, with a proof that the values fit | machine words. Theorems about `Nat` apply without translation |
| any type that behaves like a number | words or `Nat`, chosen by the caller, with one proof for all |
| `Nat`, with no limit | our own large numbers, which may run out of memory |

*The second and fourth are one mechanism.* A value has a representation: a layout, and a
relation between what is stored and what it means. The compiler starts from the general one for
`Nat` and uses a word wherever a range fact allows it (§9). So a proof that a value fits is
not special syntax. It is a fact that the optimizer finds, like any other.

*The first* works. With `import std::word;` this is a program, and [`by read`](#7-reading-a-function) makes code for it with no proof
about the code:

```heather
fn memchr(xs: List<u8>, c: u8, n: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = 0;
    while i < n && xs[i] != c { i := i + 1; }
    i
}
```

`x + y` is `BitVec::add(x, y)` and wraps as that is defined. A number that doesn't fit its width is refused. That `xs[i]` is in
range and that the loop ends are found by `omega`, which gets facts about words from theorems (`register omega`).
The operators come from small classes ([operators.hthr](../../lib/std/num/operators.hthr)), one or a few operators each. The term that is left is what the
instance says, so neither the reader nor a proof meets the class. A user's own type can have the same operators, numbers, `xs[i]` and `for`.

*The third* has two halves. The operator classes are the first: a program over any type that has them. The second is
one proof for all of them. [`Natural<N>`](../../lib/std/num/natural.hthr) is that: a type that maps into `Nat`, with the
operators, and laws that say what they do to the number. `+` on words takes no proof that the result fits, and wraps. The law says so: the
sum is the remainder by the limit of the type, and `Nat` has the limit 0, where the remainder is the number itself. [Binary search](../library/cost-design.md#one-program-for-every-kind-of-number)
is the first program over it, and gives the same machine code at `u64` as the one written for `u64`.

*Large numbers* keep a small value in the word itself, with a one-bit tag, and only otherwise
point to memory. They need multiplication and division that change method with size. Their rules
are ordinary rule theorems: `(a + b) + c` in one pass, `a * b % m` without the full product, a
sum into a buffer that is about to be dropped.

**What a function arrives as.** The compiler reads the elaborated function and never the source, so there is only [one meaning](../elaborator/small-elaborator-design.md#2-can-the-elaborator-be-wrong).
This is how the elaborator hands over ordinary code:

- `while` and `for` in `f` are the library's one loop
  ([`Loop`](../../lib/std/core/loop.hthr)), named `f::loop`, with the equation `f::loop_eq`.
  A loop inside a loop is a `Loop` in the other one's step.
- `for i in w` over a word counts with a word ([`Loop::count_by`](../../lib/std/core/range.hthr)), so the code has the counter in a register.
- Recursion with `decreases` keeps its own form, even if it is really a loop. As a `Loop`
  it would cost the kernel over twice as much per step, and it would prove no more by `Refl()`.
  Its equation `f_eq` is enough to show that it equals a loop: `Loop::repeat_unique` for a
  body that is one `if`, `Loop::unique` for any other. So the reader needs one theorem for
  both ([loops.hthr](../../examples/first-steps/loops.hthr) has such a proof).
- `owned fn` and `runtime fn` are refused until ownership is checked.

Two problems are left: [a `match` arm doesn't know how its test came out](../../issues/match-arm-equation-k1.md), as an `if` in a function with a measure now does, and
[constructors hide functions of the same name](../../issues/constructors-shadow-functions.md).

Reading real functions (§7) added more. They are about the source, not about code:

- [A block of many `let`s](../../issues/let-chain-cost-k1.md) costs the elaborator far more than its length, and 200 don't check.
- [A recursive call inside a function argument](../../issues/decreases-call-inside-function-argument.md) has no equation.

## 6. The intermediate language

**Agreed** in its main lines: typed, scoped, buffers as values, labels. **Built** in
[`lib/native`](../../lib/native/entry.hthr), with everything below proved for all code.

**Six forms of code.**

```heather
inductive Code: List<List<Ty>> → List<Ty> → Sort {
    jump(…),      // leave to a label, with values
    set(…),       // name the result of one operation, then go on
    branch(…),    // two ways on
    block(…),     // run the first part, and come back here when it jumps to the new label
    repeat(…),    // a loop: a jump to its own label is the next round
    call(…)       // run a routine by name, and leave to a label for each way it returns
}
```

A type `Code(outs, ts)` lists the ways out and the values in scope. Code that reads a missing value,
reads a flag as a word, or jumps to a label with the wrong values can't be written down. So no pass has
to prove that it didn't create any.

**Labels settle several questions at once.** The first sketch had only "answer" and "go round again".
That was too little: two `if`s in a row had to copy everything after them. With labels:

- An `if` comes back together through a block.
- Returning is a jump. So is `break`, `continue`, and leaving three loops at once. None of them is a
  special case in any proof.
- Loops nest (below).

They are the *join points* of [GHC's Core](https://www.microsoft.com/en-us/research/publication/compiling-without-continuations/),
and close to WebAssembly's structured control. They keep the program a tree, which is what makes proofs by
induction short.

**Loops inside loops: the comparison.** The two options were an inner loop as its own routine placed inside
its caller, or loops that nest.

| | Own routine | Nested |
| --- | --- | --- |
| Reads the outer loop's values | only those passed in | directly |
| Moving work outwards | changes the inner routine's interface | moves one line |
| Leaving both loops | return a code, test it, leave again | one jump |
| Registers for both together | needs a special case | falls out |
| Proving a loop on its own | easy | easy: outer values are just in scope |
| The same loop used twice | shared | copied, unless made a routine |

**Nesting wins**, and routines stay for what they are good at: sharing, recursion and separate compilation.
Placing a routine inside its caller is then a `block` around its moved code.

**Operations are names.** An operation is only a name with the types it takes and gives. Its arguments are
one list of places, the same for all. The first version gave each operation its own variables, and then every
structural proof needed a case per operation. Now none does: adding an instruction means saying what it
computes and when it is allowed, and no pass changes.

**Meaning.** `Goes(code, values, exit)` is defined by recursion on the code, and says that the code, started with
these values, leaves in this way. For everything except loops it computes away. A loop is a chain of rounds. Two
things follow:

- An operation that isn't always allowed, such as a load, has to be allowed *as part of the
  meaning*. Proving what a program computes also proves that every access is in bounds.
- Code has exactly one outcome (`one_way`, proved for all code).

**How it is to work with.** Minus's worry was that a typed and scoped language becomes too intricate in proofs.
The sketch is the test:

| Proved for all code | Main proof | Helped by |
| --- | --- | --- |
| It has one outcome | 12 lines | 3 lemmas about loops and choices |
| Moved to another scope, it does the same | 12 lines | the same 3, and lemmas about places |
| Rewritten with any kind of knowledge (§9), it does the same | 18 lines | the two above |
| Work moved out of a loop, it does the same | 8 lines | the ones above |

The proofs are short, but not yet pleasant: some lines are over 500 characters, because arguments that could be worked
out are spelled out. That is the elaborator and missing tactics, not the language. So the typed form stays, with a tactic for
"move this through that" and better inference on the list. The one place where types cost something real was comparing two
typed operations for equality. It took about 200 lines, once.

**Elegant and fast (agreed).** Work on a program should grow like the program, in the kernel too.

*Places are numbers.* A place is a number, counted from the outside in, with a proof of its type. It never changes when
something new comes into scope. The sketch counted a place in steps from the inside, and the kernel then did
quadratic work: 400 operations ran out of steps.

*Values are in a table.* [`Table`](../../lib/native/table.hthr) is a list of trees whose sizes double, so adding takes a constant number
of steps and looking up takes as many as the size has digits. The values in scope are one, and what a pass knows about
them is another. Folding constants takes 4,000 kernel steps for each operation, the same for a hundred operations and for 10,000.

*Two things were needed for that.* The proofs in a scope are squashed, so comparing two scopes never opens them. And the kernel
compared two written-out structs by evaluating each of their fields. It now compares the fields as they are written.
That made a proof about 100 operations go from 94 million steps to 1.6 million, and helps every user of structs.

**Routines.** A program is a function from a routine's name and types to its code. A call says which routine it wants, and
never holds its code. Running has a call depth, and `Returns(p)` says that some depth is enough. A routine returns in one way.
`by_measure` proves recursion: if each call with a smaller measure is right, all are.

**Memory** stays a value: an operation takes a list of bytes and gives a list of bytes.

**Code that cares about addresses (agreed in outline).** Most code is ignorant of addresses on purpose. Some isn't: tagged pointers
as in V8, small strings, an allocator. I propose the same language with one type fewer hidden:

- In ordinary code, a buffer or a tree is a value of its own type.
- Below that, there is one value, `memory`, and addresses are words. It is the *same* language, with the same
  passes and the same theorems. Only the types in use differ.
- A **representation** connects the two for one type. It says what it means for some words and some memory to
  *represent* a value, gives code for each operation, and proves that code right.

A clever packing is then written once, as a representation, by whoever designs it. Its users see an ordinary
type. Minus's example is the pattern to aim for: a plain record with two fields, a small value and a pointer.

- **Everywhere** it can be stored as two words. That representation needs no conditions.
- **Where addresses leave bits free**, it can be one word, with the value in the free bits. This representation asks for a
  fact: every address we are given is below 2^47.
- The compiler picks the second when it has the fact, and the first otherwise. The program and its proofs are the same.

The fact comes from the platform's description (§11), or from a test when memory is handed out. Either way it shows in the
final theorem of exactly those programs that use it.

**Style.** Types start with a capital and constructors with a small letter. `jump` and `branch` read as the
operations they are.

## 7. Reading a function

**Built.** `by read` proves `Native(f)`, for an ordinary function `f`:

```heather
fn mix(a, b: BitVec(64)) → BitVec(64) { BitVec::bxor(BitVec::add(a, b), b) }

fn mix::native → Native(mix) { by read }
```

`Native(f)` holds a routine, how arguments and results are passed, the code, what the code needs of the program it is in, and a proof
that the routine returns what `f` returns, for all arguments. The
[examples](../../lib/native/examples) are `sum`, `memchr`, `memcmp`, `memcpy`, CRC-32 with its table, insertion sort, and
functions that call each other. None has a proof about code written by hand.

**It can't produce wrong code and find out later (agreed).** "The compiler generated bad code, so it failed" is a miserable
message even when nothing unsound happened. So the reader never makes code first and looks for a proof
second. What it has at every point is code together with the proof that it computes the source expression, and one theorem
for each form of control joins them:

| Source | Theorem |
| --- | --- |
| the end: a result, the next round, a value for what follows | `read_jump` |
| one operation | `read_set`, with the theorem that is the form for that operation |
| a test | `read_if` |
| something that is computed first and then used | `read_block` |
| a `match` on a choice that other code makes | `read_split`: each constructor is a label |
| a loop | `read_loop` |
| a call | `read_call`, with the callee's theorem and not its code |
| a function that calls itself | induction on the number that goes down |

**The reader is a tactic in Rust that applies these theorems.** It has to look inside a function's definition,
which a Heather function can't do. A reader in Heather would work on a description of the source. Something would have to make
that description and prove that it means the source, and that is the reader's own problem again. The tactic isn't
trusted: a mistake in it gives a proof that the kernel refuses.

**Everything is read once.** This is the reader's one rule about what runs, and it is the same for loops, calls, matches and changes of a type:

> Before something would have to run, look whether the same expression has already run. If it has, use its values.
> If it hasn't, run it, hold *all* that it gives back, and note the expression.

Why is that needed at all? The elaborator has no `let`. It writes the value of a `let` out at each use, and a struct is taken apart by asking for one
field after the other. So the source below has its loop once, and the term that the reader gets has it four times:

```heather
fn fill_first(xs: List<u8>, n: u64, room: n.toNat() <= len(xs), v: u8) → Pair<u8, Buffer(u8, n.toNat())> {
    let mut to = Buffer::mk(xs, room);
    for i in n { to[i] := v; }
    if 0 < n { (to[0], to) } else { (v, to) }
}
```

| The reader is at | What has to run there | What it does | Noted after it |
| --- | --- | --- | --- |
| the loop, where `to` gets its value | the loop. Nothing is noted for it | makes the loop, as a block that hands over the buffer. The proof in the `Buffer` has no register | the loop is the buffer in `v3` |
| `0 < n` | | a comparison, and the branch | |
| `to[0]`, that is `at(items(the loop), 0, …)` | the loop | **finds it**: `items` of it is `v3`. One load | |
| `to`, as part of the result | the loop | **finds it** | |
| `to` in the other arm | the loop | **finds it** | |

```text
block L { … repeat … store8 … L(buffer) } L(v3):
v5 = below64 0 n
if v5 { v7 = load8 v3 0 ; return0(v7, v3) } else { return0(v, v3) }
```

*What counts as the same expression?* Equal terms, compared as they are written before anything in them is opened, with the variables standing for the same values.
Heather's functions have no effects, so equal terms are equal values, wherever they are. **That is also why a store in between does no harm:** the changed buffer is another term,
and what was read from the old one keeps its own. A second copy of a loop would be wrong for buffers and not only slow, because it would start from a buffer that the first has changed.
A new value is known until the end of the arm or the round of the loop that it is made in, which is where its register is known too.

*Everything that a value needs is there when it is needed.* The last thing in a function doesn't have to be held, so `f(x)` at the end stays a call that returns, and a match goes straight to
its arms. Anywhere else a value goes into registers, one for each part that is there at run time.

*What we decided against:*

- **A case for each form**, such as "a loop with two results". That is how it began, and each new form (a `Buffer`, a call in a loop, a store in one arm) was read twice again.
- **A later pass that joins equal loops.** It would have to prove that two loops do the same, which the reader knows without a proof. And with stores in them the code is already wrong.
- **A `let` in the language's terms.** That would be the cleanest source for this, but it changes the kernel.
- **Leaving it to the caller to name things.** Then whether code is good, or compiles at all, depends on how the source is written.

[once.hthr](../../lib/native/examples/once.hthr) and [choices.hthr](../../lib/native/examples/choices.hthr) have theorems about how many loops, calls, branches and stores there are in the code.

**A choice is held as a number and its fields.** `Option<u64>` that a loop changes, or that is matched on twice, has to be somewhere:

```heather
let mut last: Option<u64> = None;
for i in n { if xs[i] == 0 { last := Some(i); } }
```

It is a bit that says whether it is `Some`, and a register for the `u64`, which holds 0 for `None`. With more than two constructors the bit is a byte, and constructors share registers of the same type,
so that `square(u64)` and `box(u64, u64)` need two and not three. A match on it asks for the constructor and goes to that arm with the fields.
That is the same `read_split` as for a match on a loop or a call, so nothing else had to learn about choices. *We decided against* holding every choice this way. When the only thing that is done with one is a match, right where it
is made, each constructor is a label and there is no number to make and test. And against always waiting for the match: a buffer can change before that
(`found_before` in the examples).

**What keeps it linear.** The kernel's comparison of structs (§6). Every value, scope and proof that the reader makes is a closed function of its context, and the kernel
infers the type of a closed term once. And no proof goes deeper with each operation. Functions of more than about 55 operations were refused before, because the values in scope were a chain, and to use
the first one a proof went through all the later ones. A balanced tree of scopes has a depth of 9 for 500 values. 500 operations in a row are read, and 500 `let`s.
Beyond that the elaborator's own limit of 4,000 levels is reached, and the message says so. `heather build` stops earlier, at about 100 operations in one function: the kernel runs the *compiler* for its proof, and that takes about a million steps for each.

**What it reads.** What is there at run time is words of 8, 16, 32 or 64 bits, `Bool`, lists of such words, and
structs and choices of these, inside each other. They can be parameters, results, fields, or what a loop changes. Proofs, types, and a `Nat` that is only there for the proofs can be anywhere, and aren't passed.

- *Results:* if the result is a choice between constructors, such as `Option`, each constructor is a way for the routine to return.
- *Control:* tests, matches on structs and on choices, arms that get a proof of how the test came out, arms that nothing reaches, the library's `Loop`, loops inside
  each other with exits from several at once, and `decreases`. The test that `if` and `while` make (`Decide`) is one of these.
- *Calls:* a function is read in place. One with `register native` is called, and [`heather build` decides](#which-functions-are-routines) where nobody has.
- *Operations:* the theorems in [forms.hthr](../../lib/native/forms.hthr). A `Nat` that a word holds can be compared and used as an index:
  `at(xs, BitVec::toNat(i), h)` is a load.

**A library adds a form by proving a theorem**, and `register native name;`. There are three kinds:

- `Computes(o, xs, e)`: the operation `o` computes `e`.
- `BitVec::toNat(x) == n`: the word `x` holds the number `n`.
- `e == e2`: read `e2` in place of `e`. This is how a library says how its own combinator is to be read. Division, which has an answer for zero
  that no processor gives, is an example. `for` is another: `counts_by_word` turns a count to a number that a word holds into
  one with a word, and `each_counts` turns a loop over a list into one over its places. Rust knows neither.

**A form can ask for laws.** Here the source says by recursion what the bytes add up to. The last one comes first, so with a list of a million, a million calls would wait for each other:

```heather
fn checksum(xs: List<u8>) → u8 { foldr(xs, λ x t => x ⊕ t, 0) }
```

If the operation may be grouped and ordered as one likes, a loop from the first byte gives the same. That is one theorem for every type and operation ([totals.hthr](../../lib/native/totals.hthr)), and `laws` is an instance:

```heather
theorem foldr_loops<A>(op: A → A → A, inst laws: CommMonoid<A>(op), xs: List<A>, s: A): foldr(xs, op, s) == Loop::run(Loop::each(λ a s => op(s, a)), (xs, s))
```

The reader takes `op` from the source and looks for `CommMonoid<u8>(λ x t => x ⊕ t)`, the way the source itself would find it. If there is one, it reads the right side. Otherwise it goes on with the next form.
If no form is left, the refusal says what would have helped:

```text
error: `read` can't make code for `xs`: this takes a buffer or word apart one piece at a time. Use a loop over its places (in `foldr`, used by `hash`).
`Native::foldr_loops` could read `foldr(xs, mixed, 7)`, but there is no instance of `CommMonoid<u64>(mixed)`
```

The operation can also depend on an argument, such as `x & y` or `x | y` after a test ([examples](../../lib/native/examples/totals.hthr)). A form that asks for an instance comes before one that doesn't, since it's there for better code.

**A plain loop can get the vector registers this way.** With `import native::vectors;` in the file, this changes eight places in a round, and then the rest one by one:

```heather
for i in m.toNat() { out[i] := out[i] ⊕ key; }
```

There is one equation for all loops that count with a number, and one for those that count with a word, `for i in m` ([vectors.hthr](../../lib/native/vectors.hthr)). Both ask for two instances:

| The equation asks for | Found | Says |
| --- | --- | --- |
| `Lanes::Count<Buffer(u32, m)>` | `count_buffer`, `Lanes::Count::of_u32` | 8 places in a round |
| `Lanes::Round(8, m, λ i out h => …)` | `round_change`, and for `out[i] ⊕ key` a `There`: it looks at `out[i]` and at no other place | how a round does its 8 places, with the proof that this is the same |

The right side is what the second one has found, and the reader reads that as if it stood in the source. [parts.hthr](../../lib/std/data/lanes/parts.hthr) has the instances: a total, a buffer, both together, and what goes into them.

**If the right side can't be read, the reader takes the step back** and reads the loop as it stands. With other forms this can't happen, since their right side always has code. Here it can: `total + x / 3` has a `Round`, but no instruction divides four words at once. `heather build --report=thirds` tells it:

```text
  stays one by one
    `Native::count_in_lanes` could read `Loop::run(Loop::count(…), (0, 0))`, but what it gives can't be read. `read` can't make code for `BitVec::udiv<32>`: no instruction does this with all lanes at once. …
```

For a loop like `h := (h ⊕ x) * 16777619` it names the instance that is missing. Lanes are only for speed, so the reader refuses nothing with the import that it reads without it.
If two instances fit, any will do, since each is a proof. So the search takes the first one, and one in your own file comes before those of the library. A search that takes too many steps counts as "none", and the same line says so.

Lanes that somebody *wrote* are never refused for this. There the reader takes each lane out, divides it, and puts it back. For a loop that is plain in the source, that would be eight
divisions in a round, where one by one a multiplication is enough. So here an operation without an instruction counts as a refusal.

*Decided against:* instances only for what the processor can do. Then the library would have the list of instructions a second time, and each new instruction would have to be written down in both places.

**An `if` in the loop is a value, too.** No register jumps, so both arms are worked out for all lanes, and each lane takes the one that its test says:

```heather
for i in m {
    if 97 <= text[i] && text[i] <= 122 { text[i] := text[i] - 32; }
}
```

| In the source | As a value for each place | In the registers |
| --- | --- | --- |
| `if c { text[i] := x; }` | `text[i] := if c { x } else { text[i] }` | 32 answers, which are bytes of ones or zeros, and `mask & (new ⊕ old) ⊕ old` |
| `if c { total := total + x; }` | `total := total + (if c { x } else { 0 })` | `mask & x`, and one addition. What stands for 0 is the unit of the `+` |
| `if most < x { most := x; }` | `most := max(most, x)`, a total with `max` | a comparison, and a choice between the two sides. At the end the lanes are put together one after the other, once |

Each row is one theorem and one instance (`round_change_if`, `round_add_if`, `round_most`). `upper`, the loop above, is 8 times as fast as without lanes for 200 bytes and 10 times for 4,000, since there is nothing left for the processor to guess.

**A total that is wider than what it adds.** The type of the total says how many places a round does, and that is four for a `u64`. For `total + x.resize(64)` with words of 32 bits, that is one register of words. Four bytes fill no register, so there the reader takes its step back, and the next equation tries 16 places (`Lanes::More`). They need eight registers for the totals, and adding up bytes is still twice as fast as one by one.

The [examples](../../lib/native/examples/plain_loops.hthr) have theorems about which loops become two. [What isn't found yet](../../issues/native-plain-loops-in-lanes.md).

**What the source proves is said in the code.** A proof has no register, so nothing of it was left for the optimizer. But often it is the reason why shorter code is right. Here is a function that adds two bytes, and
looks at the length of a buffer:

```heather
fn low_sum(xs: List<u64>, n, x: u64, small: x < 256, room: n.toNat() <= len(xs), some: 0 < n) → u64 {
    if h: 0 < len(xs) { xs[0] + (x & 255) } else { 0 }
}
```

| The reader is at | What it does |
| --- | --- |
| `small: x < 256` | reads `Native::proved(small)`, as if the source had it: a comparison, and `known` of the bit. `known` is an operation that computes nothing. Its condition is that the bit is `true`, which `small` proves |
| `room: n <= len(xs)` | tries the same, and finds that this needs a length that the code hasn't asked for. So it takes the attempt back, and `room` waits |
| `some: 0 < n` | `known(0 < n)` |
| `0 < len(xs)` | asks for the length. Now `room` can be said: `known(n <= len(xs))`. Then the comparison and the branch |
| `x & 255` | an operation. The optimizer knows `x < 256` from the first row and leaves `x` |

The rule: **every proof that comes into scope and can be tested is said once, as soon as the code has computed everything in it but the tests.** It comes into scope as a parameter, as a `have`, as a
field of a struct, of an arm or of what a loop changes, and also as what a function that is read in place asks for. `known` is no instruction, and a comparison that only `known` uses is dropped with it.
So a fact that nobody needs leaves nothing in the machine code.

The test is looked for by the type of the proof alone, in the order that the tests at the start of an exported function use. So an import with other ways to decide something changes nothing.
What the proof is about stays closed: in `have low := small(out);`, `out` can be the result of a loop, and a search that begins to compute it wouldn't come to an end.

*Why facts wait:* almost every function on buffers has a hypothesis such as `room`, so that its accesses are allowed. If the code never asks how long the buffer is, no test can depend on the answer.
Said right away, `room` alone made the compiler take 13% more steps for a function with one loop, for nothing. The same holds for a sum that is only in a hypothesis: `known(a + b < 511)` helps where the code adds `a` and `b`, and it is said there.

*What isn't said:*

- `∀ y, y < x → y < 256`, or a bound `x.toNat() < m` for a number `m` that no word holds. No operation can ask it. That is no reason to refuse the function, since it is right without it.
- `P ∨ Q`. Nothing follows from it for `P` or for `Q`. Every test in the library carries a proof of `P ∨ ¬P`, and that would be written into every loop.
- What a test on the way has given already. After `if lo < hi && hi <= n`, neither `lo < hi` nor `hi <= n` is said again. That holds for `x != 0` too, which is decided as `¬(x = 0) || false`.
- What is so anyway: `x == x`, and a test that comes out as a constant, such as `len(xs) < 2^64`. That isn't only for tidiness. The theorem for a test with a sum has such a proof for each word,
  and with those in the test of a loop, the optimizer didn't make a jump for each part of it. `checksum` in the race took a third more instructions.

*What we decided against:* leaving it to the source, with `if Native::proved(h) { … } else { … }`. That worked, but whether code is good would depend on whether someone thought of it. Saying every fact right away, see above.
And looking only at the function's own hypotheses and not at those of functions that are read in place. That would save the reader half of its time and the compiler less than 1% of its steps, mostly, but whether
a helper has a name shouldn't matter for the code.

[proved.hthr](../../lib/native/examples/proved.hthr) has seven functions about this, with theorems on how many facts are said, and [optimized.hthr](../../lib/native/examples/optimized.hthr) says what is left of them.

**A test with a sum in it.** `i.toNat() + 2 < len(xs)` is about numbers, and no word may be large enough for `i + 2`. If the code added first, a large `i` would wrap around
and pass the test. So the reader never adds. It takes away, and tests before that:

```text
i.toNat() + 2 < len(xs)
  Succ(i.toNat() + 2) <= len(xs)      what `<` means
  the words [i], and 3  against  the words [len(xs)], and 0
  3 <= len(xs)  &&  i <= len(xs) - 3
```

This goes on for any number of terms on both sides: the first on the left is taken from the first on the right, and what is left of the larger one is compared with the next. Constants are put together first, so
`i < len(xs) + 1` is one comparison, `i <= len(xs)`. One theorem covers all of these, `Sum::compares` in [sums.hthr](../../lib/native/sums.hthr). In it `total(s)` stands for a sum, and the
reader finds the `s` whose total is what the source says. *We decided against* a theorem for each form, such as `i + k < n`, since the next program has `i + j + k`,
and against asking for a proof that the sum fits, which the source would have to give in each loop. `==` is read as `<=` in both directions, so it takes two tests.
`len(xs) - 1`, which is 0 for an empty list, is a word of its own: a test, and then a subtraction.

The code for these tests has no branch. It works out `len(xs) - 3` even if there are fewer than three, which gives a large number that nothing uses, since the `&&` is `false` then.
A step that always runs can be moved. So in a loop, the optimizer takes `len(xs) - 3` out of it, and makes a jump of each part of the `&&` where a branch is on it. The first version had a branch here,
`if 3 <= len(xs) { i <= len(xs) - 3 } else { false }`, and nothing could be moved past it. There is also no block around such a test: when a rule says `e == e2`, and `e2` is a single operation in the end,
the reader writes this operation down as one that computes `e`. `heapsort` and the form of `base64` with a given buffer have such tests in their loops.

**A test with a constant times an index.** A heap looks at the places `2 * i + 1` and `2 * i + 2`, so its loop goes on while `2 * i + 1 < n`. Here the product may not fit
in a word either, so the code makes it only if it fits:

```text
2 * i.toNat() + 1 < len(xs)
  2 taken times [i], and 2  against  the words [len(xs)], and 0
  i <= 0x7fff_ffff_ffff_ffff                      whether 2 * i fits. If it doesn't, the answer is no
    && 2 <= len(xs)  &&  2 * i <= len(xs) - 2     the test for sums, with the word 2 * i in it
```

Why is the answer no when the product doesn't fit? It's then at least 2^64, and on the other side is only one word. The same holds the other way round, with `yes`. With several words on the
other side, as in `i + 3 < 4 * len(xs)`, that isn't true: `i + 3` can be 2^64 too. Then the code cuts each word into its upper and its lower 32 bits. With factors of less than 2^32 together,
the sum of the lower halves fits in a word, and so does that of the upper ones. It compares the upper sums, and the lower ones only if those are the same, as one compares two-digit numbers.
[`Sum::compares`](../../lib/native/sums.hthr) is one theorem for all of these, and the halves are in [halves.hthr](../../lib/native/halves.hthr). A sum without a product gets the same code as before.
*We decided against* dividing, `i <= (len(xs) - 2) / 2`, since that works only for one product, and against always using halves, since a test like the one above would take 20 instructions and not 8.
A product of two words, `i * width + j < n`, is refused with that reason. It would need the upper half of a multiplication ([issue](../../issues/native-reader-product-of-two-words.md)).

**A place with a sum in it.** In `t := t + xs[i + 1]`, no word holds `i + 1` either, but here the code may add. The source has a proof `h` that `i + 1` is a place in `xs`, and a buffer
that is held is shorter than 2^64. So the reader goes on in these steps, and each one is a theorem in [forms.hthr](../../lib/native/forms.hthr):

```text
xs[i + 1]
  xs[toNat(ofNat(i + 1))]             i + 1 fits in 64 bits: by `h`, and since `xs` is held (`at_sum`)
  a load at the word ofNat(i + 1)     now a word holds the place
  ofNat(i) + ofNat(1)                 the word for a sum is the sum of the words, also if it wraps (`word_for_sum`)
```

The same goes for writing, for `take` and `drop`, for lanes, and for products. There it doesn't matter whether a factor is a constant, so `xs[i * width + j]` is read. The place costs no test.
`BitVec::ofNat(i + 1)` alone needs only the last step, and no proof. *We decided against* looking for a proof that each sum fits, wherever one is found: only at a place is there one for certain.
Where a sum has to fit and nothing says so, as in `for i in m.toNat() + 1`, it is refused with that reason.

**A match on a list asks for its length and reads places.** Nothing takes a list apart when the program runs. The arguments of a program aren't even in one piece: the stack has an
address for each. But a length and places are there, and a match needs no more:

```heather
match args {
    [word, name] => search(word, name),
    _ => usage(),
}
```

| The elaborator has made of it | The reader reads |
| --- | --- |
| a match on `args`, with an arm for `[]` and one for `[word, ..r]` | `if 1 <= args.len()`. Then `word` is `args[0]`, and `r` is `args.drop(1)` |
| in the second arm, a match on `r` | `if 2 <= args.len()`. Then `name` is `args[1]`, and what is left is `args.drop(2)` |
| in there, a match on that | `if 3 <= args.len()`. Then it's `usage()`, and else `search(word, name)` |

The equations are [`match_first` and `match_from`](../../lib/native/forms.hthr). They hold for every list, so a buffer has them too, and `[45, x] => …` works on bytes. If an arm uses `r` as a list, `r.len()` is
`args.len() - 1` and `r[i]` is `args[1 + i]`; for a buffer it is a part of the same buffer. What a pattern binds and nobody uses has no code: in `[_, name]` nobody looks for the end of the first text.
*Decided against:* one test `args.len() == 2` in place of three. It would be shorter here, but patterns such as `[45, ..rest]` test the items in between, and those need the steps anyway.
The [examples](../../lib/native/examples/patterns.hthr) have one of each.

**An arm that stands in several places is compiled once.** In the program above, three answers lead to `_`: no arguments, one, or more than two. Heather's matches ask one question at
a time, so the elaborator writes `usage()` in three places. The reader finds the copies, and reads this instead:

```text
block {
    match args {
        [word, name] => Some(search(word, name)),
        _ => None,
    }
} rest: usage()
```

`Some(r)` isn't a value in the code. It says that `r` goes where the result of the whole match goes. `None` is a jump to the label `rest`, with nothing to hand over. So the code is what one would write by hand: three tests, and a jump
to one place from each. The proof is one equation, `match args { … } == or_shared(match args { … }, usage())`. Both sides are the same match with other arms, and in each arm it is `Refl()`. That such code computes `or_shared` is
[`read_shared`](../../lib/native/read.hthr), once for all programs.

It doesn't matter who made the copies. `if x < w { if y < h { a } else { n } } else { n }` has one `n` as well. The examples are in [patterns.hthr](../../lib/native/examples/patterns.hthr). There a theorem counts the loops in the code: an arm with a loop stands
in four places, and the code has one loop. With four copies, that function took 301 bytes and 13.0 million steps of the kernel, and now 118 bytes and 5.2 million.

- An arm that is just handed over, such as `0` or a variable, isn't shared. A jump can hand it over by itself.
- An arm that uses what its pattern binds belongs to one place, and has no copies.
- An arm can need a test that came before it, such as `i < xs.len()` for `xs[i]`. Behind the label, that isn't known. If it can't be read there, it is read in each place, as before.

*We decided against* having the elaborator write such an arm once, as a `let` around the match. A `let` is computed before the match, and this arm can write to a file. We also decided against leaving it to the optimizer. It does join equal
ends of the code, but only after the reader has read each copy, and the kernel has checked each. With patterns in patterns, there can be many.

**A block of one's own.** `Slots<u64, n>` in the source is `n` places in memory. The first three rows are all that there is for one, and they come with `import native::slots;` ([slots.hthr](../../lib/native/slots.hthr)):

| Source | Code |
| --- | --- |
| `Slots::new<u64, n>()` | `take_block` |
| `s[i] := x` | `write_block` |
| `s.get(i, h)`, with a proof `h` that this place is written | `read_block` |
| `s` in a struct, an `Option`, an argument, a result, or what a loop changes | one register, as for a buffer |

A write changes the block where it is. A program is about values and knows nothing of this. It may even go on with the old value:

```heather
fn before(x: u64) → u64 {
    let mut a := Slots::new<u64, 2>();
    a[0] := x;
    let old := a;
    a[0] := 5;
    a.get(0, by ground()) + old.get(0, by ground())
}
```

"Everything is read once" isn't enough here. The block of `old` ran once, and then it was changed. So there is a second rule, for blocks:

> Whoever changes a block, or gets it for good, uses it up. **What only reads it comes before that.** If two of them want to change it, its expression is read again, and that makes another block.

| The reader is at | What it does |
| --- | --- |
| the sum, and first `a.get(0, _)` | takes a block, writes `x`, writes 5. The second write uses up the block that `old` is, and the reader keeps that in mind |
| `old.get(0, _)` | sees that its block is used up, and that this only wants to read it. So it looks for where to go: the smallest expression around both, here the sum. It takes back all that was read since the start of the sum, and notes: first `old.get(0, _)` |
| the sum again | reads `old.get(0, _)` first, and then the sum as it stands. Now `old.get(0, _)` is known, and nothing runs twice |

```text
v3 = take_block 2 ; v4 = write_block v3 0 x      `old`
v5 = read_block v4 0
v7 = write_block v4 0 5                          `a`
v8 = read_block v7 0
v9 = add v8 v5
```

What goes first is the smallest expression with a value for registers that has a meaning in that place. That can be a call, or a whole loop that adds up the old block. If the test of an `if` uses the changed block and an arm the old one, it goes before the `if`.

Two blocks remain where both values are changed or kept, as in `(a, old)`. Then the program has two of them, too. If the block came from outside, as a parameter, or from before a loop that would change it in each round, then no expression makes it again, and the function is refused.
The [examples](../../lib/native/examples/own_blocks.hthr) have theorems about how many blocks each function takes, writes and reads. [own_vector.hthr](../../lib/native/examples/own_vector.hthr) is a vector on such a block that grows by itself. The one of the library, [`RoomVec`](../../lib/std/memory/vec/room.hthr), is read the same way ([squares_in_room.hthr](../../lib/native/examples/squares_in_room.hthr)). Where the memory comes from is on [another page](program-memory.md#a-program-that-says-nothing-about-memory).

*What we decided against:*

- **A number in `Slots::new` that tells two blocks apart.** Then two `let`s with `Slots::new()` wouldn't be equal, and each theorem about them would have to talk about the number. As it is, the reader finds the second one when it is needed.
- **Another block whenever a value from before a change is used.** That is right too, and it was built first. But `before` took two blocks, and with the sum the other way around only one. With a block that is a parameter, one of the two had code and the other was refused. That must not depend on the order of a sum.
- **The order of the `let`s in the source.** Terms don't have one: a `let` for a value is written out where it is used. It would also be too strict, since a read after a change can always go before it if it is of the old value.

**A number in a struct is a word, if the struct says how large it is.** The vector of the library counts in ℕ, since a `push` always adds an item, and no word can say that ([why](push-to-memory.md#what-a-length-is)):

```heather
struct RawVec<A> {
    room: ℕ,
    places: Slots<A, room>,
    used: ℕ,
    fits: used <= room,
    …
}
```

No register holds a number. But the proofs in the struct say how large these two are, and `omega` reads them, once for each type:

| It asks `omega` | From | So in the code |
| --- | --- | --- |
| is `room` the length of another part? | the proof in `Slots`: there are `room` places | `room` is no register. Whoever needs it asks how large the block is (`size_of_block`) |
| is `used < 2^64`, if every buffer and block here fits in memory? | `fits`, and what it found for `room` | `used` is the word `ofNat(used)`, and that word means `used` |

A vector is two registers, then. After that a number like `v.used` is read as `xs.len()` is: there is a word, and a proof of what it holds. So `v.used < v.room` is a comparison, `v[i]` a load, and `v.put(x, free)` gives a vector whose length is
`used + 1`. That is an addition, and nobody has to show that it doesn't wrap: the new struct has its own proof of `used + 1 <= room`.

It isn't about vectors. A text with a place in it, `struct Reading { text: List<u8>, at_: ℕ, inside: at_ <= text.len() }`, is a buffer and a word. If a struct says nothing about one of its numbers, the reader refuses to read that field and says so. The
[examples](../../lib/native/examples/raw_vec.hthr) have both, and theorems about their registers.

*We decided against* having the reader find a bound for a number in ℕ anywhere, such as a `let mut` in a loop. [That waits](numbers-in-words.md) until a program needs it. In a struct the reason is written down, where the type is.

**A function that asks for memory computes `f`, or it asks for more than a word can count.** `push` takes a larger block when the vector is full:

```heather
self := self.grow(self.room + (self.room + 4), …).put(x, …);
```

In the source this always works, since a number can be as large as it likes. In the code there are two words for the number of places, and 2^64 places are too many for them. There the code can't go on. No computer comes to that point, but a theorem about
the code has to say what is true there. So there is a second kind of native code, [`Asking(f)`](../../lib/native/asking.hthr):

```heather
fn push::native → Native::Asking(push) { by read }
```

| | `Native(f)` | `Asking(f)` |
| --- | --- | --- |
| What the routine does | it returns what `f` gives | it returns what `f` gives, **or it comes to a `take` of more than a word can count** |
| Where it goes | everywhere | into the [step that puts the memory in](push-to-memory.md). For that step both are one thing: the program has run out of memory |

What the reader does with `push(v, x)`, in the arm where the vector is full:

| The reader is at | Code | What it knows |
| --- | --- | --- |
| `room + 4` | `s = room + 4`, and the largest word if that wraps | `s` is this number, or it is the largest word |
| `room + (room + 4)` | two words, `room` and `s`. If one of them is the largest word, both are | together they are this number, or more than a word can count |
| the new block | `take_block` with these two | **here the code may stop.** If it goes on, the block has as many places as in the source, and fewer than 2^64 |
| the loop that moves the items, and the rest | as in any other function | as in any other function |

[read_or.hthr](../../lib/native/read_or.hthr) has the theorems. They are those of read.hthr once more, for code that may stop: if a part may stop, so may the whole, and if it goes on, everything is as before. For a loop this is an induction over its rounds, and for a
call it is what the routine says itself. No other program pays for this. `Native(f)` says what it always said, and a function with such a `take` is refused there, with a hint to `Asking`.

**If the function prints as well,** what it had printed when it stops is a beginning of what it prints in the source. `Asking(f)` says that too ([an example](../../lib/native/examples/asks_and_prints.hthr)). Take this program with 100 numbers, on a machine where the third `push` can't go on:

```heather
fn note(n: u64, out: &mut Output) {
    let mut all := RawVec::new<u64>();
    for i in n {
        all.push(i);
        let _ := out.send(b".");
    }
}
```

By then it has printed `..`, and in the source it prints 100 dots. That the two are a beginning of the 100 is no accident: all that anybody can do with an output is to ask it for one thing more (`Thing::ask`), so the rest of a function only adds. The reader proves this for each function, wherever code may stop:

| The reader is at | What was printed at that point | What it proves of the rest of the source |
| --- | --- | --- |
| `all.push(i)`, in round `i` | `out`, as it is at the start of the round | after this round there is one dot more: `out` is a beginning of `out.send(b".")` |
| the loop | what the round that stops had printed | from any state on, the rounds that are left only add. This is an induction in the source, `Loop::rule` |
| the end | | nothing follows the loop, so the two together are the claim for `note` |

This is a walk through *the source*, and no code is read for it ([later.rs](../../crates/elab-v2-arena/src/tactics/read/later.rs)). It can't be, since it is about a list with more than 2^64 items, which no word counts. It has few cases:

- A `match` has both arms. So has an `if`.
- A loop keeps it from round to round.
- A function that calls itself, such as the one that sends a long text piece by piece, is equal to a loop by a `register native` theorem, and that one is used.
- For what a call inside gives, such as `write_number(&mut out, x)`, it is proved once. Then it is known wherever this call stands, and nobody opens it again. So the proof is as long as the program, and not longer.

Code that can't stop keeps its old theorems, and one step in the proof says that the claim holds for it. So the dots in the loop cost what they cost in a function without a vector.

*It is refused* if the rest doesn't only add, such as `let x := b; b := a; x` with two outputs after a `push`, and if a function that calls itself has all three: it prints, it asks for memory, and it isn't a loop.

**A choice with a vector in it,** such as `Result<RawVec<u64>, Error>`, is taken apart where it is made, as every choice. If that can't be done, since a loop gives it back, it is held in registers: which constructor it is, the block and its two words, and the error. For an error there is an empty block in that place.

*We decided against:*

- **A test before each `take`.** If it fails, there is nothing that the code could do but stop, and the theorem would have to say the same.
- **Numbers without an end in the compiler's language,** which only the step with the memory turns into words. Then `Native(f)` could stay as it is. But a buffer has a length in a word, and so a program that prints all items of a vector couldn't be written there.
- **A `push` that does nothing on a vector with 2^64 - 1 items.** `RoomVec` does that. It isn't what a `Vec` does, so whoever compares the two needs a proof about the length.

**What it refuses.** The message is at the expression in the source, also if that is in a loop or in another function of the file. There is a [test](../../crates/k1-cli/tests/native_read.rs) for each of these:

| Expression | Reason |
| --- | --- |
| A result that no register or buffer holds, such as a `Nat`, a function or a 24-bit word | the code would leave it out, and the theorem would say nothing about it |
| A match on a `Nat`, or a `Nat` as an index without a word for it | no word holds it |
| A function that takes a list apart one item at a time and calls itself for the rest, or that builds one that way | it is a buffer. Use a loop over its places |
| A match on a type with values of its own type in it, such as a tree | there is no form for it in registers. That needs memory, and so ownership (§13) |
| A match on a disjunction | it is a proof. Test a word or a `Bool` |
| A call of a function that is a parameter | the code to call isn't known |
| A recursion on a large constant, such as `repeat(1000000)` | the code would have more than 4,000 steps in a row |
| A call of a function that calls itself | read it on its own first, which `heather build` does |
| Two changes to one block from outside, such as `(a, b)` with `a[1] := x` and `b[2] := x` on the parameter `s`. Also reading the old one with a proof that only an arm has | the block is changed where it is, and nothing says how to make another one |

The first row was a real mistake in the reader, found by the test. Such a function was *accepted*, with a true theorem that
said nothing about the missing part. "No wrong code" is only as good as what the theorem says, so the reader now checks
that the theorem covers the whole result.

**How it grows**, in milliseconds for the reader and the kernel together, on top of the function itself:

| Size | Operations in a row | Tests in a row | Calls of a small function |
| ---: | ---: | ---: | ---: |
| 25 | 94 | 123 | 78 |
| 50 | 58 | 146 | 94 |
| 100 | 120 | 271 | 179 |

(2026-12-22, the least CPU time of six runs on a machine doing other work, so single numbers are off by up to a third.) The kernel's own count
of steps is steadier. Before recursion was added, it was 15,000 to 16,000 for each operation and 39,000 to 41,000 for each test, at all three sizes. At 100 tests, checking the
source function costs more than reading it.

```text
range.hthr:10:25: error: `read` can't make code for `n`: no word holds this number, and there is no form for it. Compute with words, and use `toNat` for what is said about them (in `width`, used by `both`)
        let y: u64 = if by == 2 { 1 } else { 2 };
                        ^^
```

Terms don't say where they were written, and keeping that for every term would cost all checks something. So after a refusal, the function is elaborated once more, and the reader looks for the expression that becomes the refused term
([blame.rs](../../crates/elab-v2-arena/src/blame.rs)).

**How often, in real code?** Reading each of the 3,675 functions of `lib/std` that have no type parameters ([survey.rs](../../crates/k1-bench/examples/survey.rs)) says what is missing most. Before choices could be held, they were
the most common reason that isn't about specifications, with 401 functions. Now nearly all that is refused is there for proofs: results in `Nat`, lists taken apart one by one, matches on numbers, and trees.

**What it doesn't do yet:**

- A match whose arms are given something else that depends on what is matched on
  ([issue](../../issues/native-reader-dependent-arms.md)). 12 functions of `lib/std` do that, all for proofs.
- Two functions that call each other. Nobody has tried it.
- Leave two loops at once with a value from the inner one, unless the source names the `Loop`s
  ([shapes.hthr](../../lib/native/examples/shapes.hthr)). `while` and `for` can't say it.

**What turned out differently.** We expected one theorem for each form of control, and `Refl()` for the rest. The forms for plain
operations are indeed proved by `Refl()`. But the reader names the form instead of leaving the kernel to find out what the operation
computes. Two forms of control were missing from the design: a `match` on a choice that other code makes, and arms
that nothing reaches. The language's meaning stayed as it was.

## 8. Results that carry their proofs

**Agreed.** A stage returns its result, and one theorem about the stage says what is true of every result. For the optimizer:

```heather
// However a routine leaves with these values, its new code leaves in the same way.
theorem improved_goes(…, c: Code(outs, …)): Goes(D, outs, _, c)(start(vs, v), x) → Goes(D, outs, _, improved(…)(c))(start(vs, v), x)
```

The same shape everywhere else:

| Stage | It returns | with a proof that |
| --- | --- | --- |
| Optimization | code | it leaves as the old code did |
| Representation | code on memory | its memory represents the old values |
| Placing a routine in its caller | code | it does what the call did |
| Registers | a place for each value | values needed together have different places |
| Stack frame | offsets | they don't overlap and fit the frame |
| Instruction choice | instructions | they compute the operation, and which registers they change |
| Order of instructions | an order | nothing moved past something it depends on |
| Branch sizes | short or long for each | every target is in reach |
| Constant data | bytes and where they are | reading there gives the constants |
| Encoding | bytes | they decode to the instructions |

**A proof saves the test, not the computation.** To say that a file holds these particular
bytes, someone has to work out what the compiler returns. So there are two separate costs:

| | Kernel runs it | Something else runs it, the kernel tests the result |
| --- | --- | --- |
| Proved algorithm | no test needed | allowed, if testing is cheaper than running |
| Heather search without a proof | allowed, and then tests as well | allowed |
| Outside program, such as a solver | not possible | the only way |

A proof also means that the stage **can't fail**, which a test alone never gives. Once the compiler is
compiled, running it natively removes most of the cost as well (§12).

**Succeeding is part of the claim.** Every program in the supported set gets code. "Supported" has to be
something a user can see in the program. It can't mean "the compiler didn't refuse".
[The earlier note](proving-the-compiler-design.md) argues this well.

**Putting functions together.** `Native(f)` says what it `needs`: a `Linked` for each function that it calls. A program that is written
out finds each routine by computing, so linking is checked by `Refl()`:

```heather
theorem twice_runs: Native::Runs(twice::native, both_of) { … Native::link(…, Refl(), …) … }
```

No theorem about a caller looks into the code of what it calls. A program with one routine missing can't be linked.

## 9. Optimizations

**Agreed:** optimizations are theorems, anyone can add them, and we go to e-graphs directly. **Built** in
[`lib/native/optimize`](../../lib/native/optimize/walk.hthr): the graph, rules from theorems, facts, and the walk over a program that uses them.
[`compile_native`](../../lib/native/compile.hthr) runs it on every routine, and there is no way around it. Its theorem says that *the bytes* return what
*the source* says, so it covers the optimizer. Of the loop optimizations, moving work out, stepping along a line (strength reduction), splitting on a test and writing out a few known rounds are built. `heather build --report` says what the optimizer did and which facts would have helped.

```heather
// The machine code of a program. `rules` are what the optimizer may use.
compile_native(target, usual_rules, [part(sum::native)])      // the rules of the library
compile_native(target, by rules, [part(sum::native)])         // all rules that are in scope
```

`heather build` takes the second: every `rule theorem` in the files that a program imports.

In a file, each routine is compiled by itself (§12), and so it is improved by itself. `made` runs the optimizer once for a routine, and tests the bytes that come out. How much stack a function needs depends on what it calls, and what those call. This is worked out from the code *before* the optimizer.
So `made` also tests that the new code [calls only what the old code called](../../lib/native/optimize/calls.hthr). Then it needs no more stack, which is a theorem.

### Rules

```heather
rule theorem clear_bits(x, y: BitVec(64)): x - (x & y) == x & (x ⊕ y) { by bv_decide }
```

This is a theorem about values, in the user's own file. With `rule` in front, it is also an optimization. When it is declared, both sides are read into operations, by the
same reader that reads programs. Nobody writes rules about the intermediate language. More examples are in [rules.hthr](../../lib/native/examples/rules.hthr), and
[the library's own rules](../../lib/native/optimize/standard.hthr) are written in the same way.

This declares four things: the theorem, `clear_bits::sides` with the two sides and the conditions as expressions, the theorem `clear_bits::right` about these, and `clear_bits::rules`, which is what the compiler uses. The proof is apart since a
program that uses a rule should load the sides alone. When it was a part of the rule, each question to the compiler gave the proofs of all rules to the kernel again, and `heather run` took 5 seconds and not 3.

| A rule can say | How | When it is used |
| --- | --- | --- |
| a condition | `h: x < 256` | the optimizer *knows* it at that point, from a range or a test on the way |
| that something is a constant | `kc: Constant(c)` | the value is known. What the right side computes from constants alone is computed by the compiler |
| all widths at once | `{ n: Nat }` or `w: Width` | it becomes one rule for each of 8, 16, 32 and 64 bits |

So a division by a power of two is a theorem with three conditions, and `/ 2` gives a shift:

```heather
rule theorem div_power(w: Width, x, c: BitVec(bits(w)), kc: Constant(c), p: popcount(c) == 1, …): x / c == x >> ctz(c)
```

**A wrong rule is refused where it is stated**, since it isn't a theorem. A theorem that can't be a rule is refused there too, with the reason:

- the left side isn't an operation on something, so it would fit everywhere
- the left side doesn't mention one of the variables, so nobody could say what it stands for
- a side has an `if`, a `match`, a loop, a call or an operation on a buffer
- a variable isn't a word or a bit, or a condition isn't a test that a program could make
- no width fulfills the conditions

### Rules on whole functions

*A design, not built.* A small trial of the reader's part worked (below).

```rust
rule theorem contains_sorted_is(xs: List<u32>, n: u64, c: u32, fits: n.toNat() <= len(xs), s: Sorted(xs)):
    contains(xs, n, c, fits) = contains_sorted(xs, n, c, fits)
```

Whoever writes `contains(xs, n, c, fits)` where a proof of `Sorted(xs)` is known gets the binary search. Without one, the list is gone through. The function in the source stays the same, and so does what it returns. It is the same for [a matrix that is known to be diagonal](../../issues/matrices-with-a-known-shape.md).

**Most of it is there.** The reader has equations `e == e2`: "read `e2` in place of `e`", a theorem with `register native` ([section 7](#7-reading-a-function)). It tries them before it opens the function `e`, which is the only moment when one can still see that a loop is a search. What is missing is a condition that is a proposition. Today the reader refuses
a function if such a rule could fit and nobody says what `s` is, with a proof in scope as well as without.

**Who does what:**

| Who | What |
| --- | --- |
| **`rule theorem`** | One word for both kinds. If the left side is an operation on words, it goes to the optimizer as today. If it is a call of a function, it is an equation for the reader. A theorem that is neither is refused where it stands, as today |
| **The reader** | At a call it looks at the rules for this function, before opening it. It puts in what the call gives, and asks for each condition that is left. If one isn't found, the rule doesn't apply, and that isn't an error. It writes down each rule that it used, and each that lacked a condition, for the report |
| **The search for a proof** | First what is in scope: hypotheses, and what a test on the way says. Then instances, so that `IsDiagonal::mul` gives a proof for `A * B`. For comparisons of numbers `omega`, with a limit. No general search |
| **The optimizer** | Nothing. It gets the code of the right side, and works on it as on any other |
| **The report** | "did": the rule, with its place. "would help": the rule and the condition in the source's words. Such a line comes first, before all that saves some cycles in a round: it changes how the time grows with the size |

**The trial.** `Kind::Plain` in the reader's `forms.rs` is a parameter that the call gives. If it doesn't, the trial looks through the context for something of that type, and otherwise leaves the rule out. With `Sorted(xs)` among the parameters, `known` was read as the binary search, and `unknown` beside it as the walk, each with its proof.
[known_sorted.hthr](../../examples/loops-sketch/known_sorted.hthr) has both functions and the proof that the walk and the search give the same. The trial itself is this, at the end of `applies`:

```rust
for i in 0..rule.binders.len() {
    if found[i].is_some() || !matches!((&rule.binders[i].kind, &rule.does), (Kind::Plain, Does::Same { .. })) { continue }
    if rule.binders.iter().any(|b| matches!(b.kind, Kind::Holds { x, .. } if x == i)) { continue }
    let env = self.filled(&found[..i]);
    let want = self.t.term(&Src { x: rule.binders[i].ty, ..env })?;
    for k in 0..self.t.ctx.len() {
        let have = self.t.shift(self.t.ctx[self.t.ctx.len() - 1 - k], k + 1)?;
        if self.t.el.a.attempt(self.t.el.module, have, want, false).is_ok() { let h = self.t.var(k)?; found[i] = Some(self.t.src(h)); break }
    }
    if found[i].is_none() { return Ok(None) }
}
```

It is the reader's file, so its session builds it. It should also write down the rules that lacked something, since only the reader knows them: a list of the rule's name, the condition and the place, beside the code that `by read` gives.

**Two rules that fit.** *The costs can't decide this today.* Both forms of `contains` have one loop, and a round of the search costs more than one of the walk. So by the cost of a round, the slower one wins. What counts is how often the loop runs, and that needs the bounds that [the costs](../library/cost-design.md) prove, such as `log2(n)` and `n`. So for now:

1. Whoever writes the rule says with it that the right side is better when the conditions hold. The compiler believes that. It is the only thing it believes, and nothing about what the program returns depends on it.
2. If several rules fit, the one with the most conditions is taken, since it knows more. `diagonal` is better than `upper triangular` that way only if its rule asks for more, so a library can also write `rule(before = mul_triangular) theorem …`.
3. If neither decides, the last one that is declared is taken, and the report says so, with the names of both: that two rules fit equally well is for a person to settle.

When both sides have a proved bound, that comes first (question 309).

**Where it ends:** a rule isn't tried on the code that it gave itself, or `A * B * C` could be turned around forever. And a rule for a function needs `=`. For matrices this waits for [one type kept as it is in memory](../library/matrices-design.md#one-type-kept-as-it-is-in-memory).

**Where the proof gets lost:** a function with `register native` is compiled once, for all its callers, with what its own parameters say. A caller that knows more doesn't help it. The report shows that inside of the callee: "would help, if `Sorted(xs)` is known". Then one adds the parameter. The other way is a second copy of the callee for this caller, which the compiler could make later.

**The order of work:**

1. The reader: conditions that are propositions, from the context and from instances, and a rule that lacks one is left out. `Sorted` and `contains` as the example, with the proof of the equation.
2. `rule theorem` for a call on the left. Then `register native` for equations goes away, as it says the same.
3. The list of what was used and what was missing, and the report prints it.
4. The order of two rules, once there are two.

### Small pieces

**Built**, as in the sketch: nobody writes a whole pass. There are three small kinds of piece ([pieces.hthr](../../lib/native/optimize/pieces.hthr)).

| Piece | It says | It sees |
| --- | --- | --- |
| **Property** | something that can be known about *one value*: it lies in a range, it is this bit | one value |
| **Derivation** | what an operation's result is like, given its arguments. And back: what the arguments are like, given the result | one operation |
| **Rule** | the same value, computed in another way | an expression, and what is known about its variables |

A rule can also **compute its new side** from the constants. `x / 10` has no shift, and the factor that replaces it differs for each constant. So
[reciprocal.hthr](../../lib/native/optimize/reciprocal.hthr) has a function that proposes a factor, tests it, and gives an expression with its proof, or none. The proof uses the tests only. How the
factor was found doesn't matter, and a wrong formula there could only lose the optimization. A `rule theorem` can't say this, since all its conditions are read at once: a shift in the second can't rely
on the first. So this rule is a value of the type `Equation`, brought in with `register rule`, as any file can.

For 64 bits, [high_reciprocal.hthr](../../lib/native/optimize/high_reciprocal.hthr) does the same with the upper half of a product. A factor may need 65 bits there, so there are three forms, the cheapest first:

| | Form | Why it is right |
| --- | --- | --- |
| `x / 10` | `high(x, m) >> 3` | the factor is a word |
| `x / 14` | `high(x >> 1, m) >> 2` | half of `x` has a bit less, so a shorter factor is good enough |
| `x / 7` | `(((x - t) >> 1) + t) >> 2`, with `t = high(x, m)` | the factor is `m + 2⁶⁴`, and this sum never gets too long |

Every constant from 3 to 300 that isn't a power of two finds one of them, and the machine code is what gcc writes. *Not there yet:* if `x` is known to be small, the third form is never needed, but the search
doesn't look at ranges. And `x % c == 0` needs no quotient at all: a product with the inverse of an odd `c`, and one comparison.

None of them mentions scopes, labels, loops or the rest of the program. *New against the sketch:* a rule matches through several operations, a derivation goes in both
directions, and it can say that an operation is *allowed*. The last one is needed since a rule may only bring a shift or a division where it is known to be allowed.

The derivation back is what makes tests useful. After `if i < n { … }` the graph knows that `i < n` is true, and from it that `i` is smaller than the largest `n`, and that
`n` isn't 0. A second test for the same thing goes away, as does one that follows from the ranges.

| Optimization | What it takes |
| --- | --- |
| Constants, dead branches, tests that follow from others | the property `facts` (ranges, bits) |
| Algebra, `x * 8`, `x / 8`, `x % 8` | a rule each |
| `x / 10`, `x % 10` for words of any width | a rule that computes the factor |
| Turning a word: `(x >> k) \| (x << m)` | a rule whose condition is that `k + m` is the width. `Op::shift` turns too, and the library's `rotr` is read as that, by any count |
| Fewer steps on bits: `(e & f) ⊕ (~e & g)` as in SHA-256 | a rule each |
| Reading a place after a store to it, or beside it | a rule about `load(store(b, i, v), j)` |
| Common subexpressions, `x - x`, a load that was made before | nothing: the graph does it |
| Skipping a second null or tag test | a property (which constructor). *Not built: there are no such values yet* |

### The graph

A **class** is a value, and the graph holds all ways that it knows to compute it ([graph.hthr](../../lib/native/optimize/graph.hthr)). What it means that a graph is true is short:

> There is a table `g` with a value for each class. Whatever the graph says about a class is true of that value.

`g` exists only in proofs. The values of the program are in it, wherever they are computed, and so are values that no code computes. So a rule can add an expression to the
graph without a thought about scopes. That solved what the sketch couldn't do:

- **Rules through several operations**, since the operations in between are classes, whether they are in the code or not.
- **Joining two values that turn out equal later.** One class then speaks for both. What was computed from the other is looked at again, up to a fixed depth.
- **Choosing by cost.** Each class knows its cheapest form. The prices are [one function](../../lib/native/optimize/price.hthr) from operations to numbers, and a model of a processor
  takes its place later. What a form costs is a time: its own price, after the **latest** of its arguments, since operations that don't need each other run side by side. All work added up decides between equal times.
  *What went wrong before:* it was the sum of the arguments. `x % 10` is `x - x / 10 * 10`, which mentions `x` twice, so whatever `x` had cost counted twice, and in a row of remainders four times, and eight times. From the third
  on, a division looked cheaper than a product. *Where the time can go wrong:* it spends work to save a cycle, which is wrong in a loop that has nothing to wait for. It hasn't happened in the race.

**What has one spelling is written in one way.** `x + 1 + 2 + 3 + 4` has a form for each order of its numbers, and rules that turn each into the others find them all: with a fifth number, the kernel ran out of steps. So
a rule's *effect* decides how it is used. The compiler works it out from the two sides, by counting their operations once the constants are computed. Nobody has to say it, and it holds for a user's rules too.

| Effect of the rule | Example | What happens |
| --- | --- | --- |
| It saves an operation | `(x + 1) + 2` is `x + 3` | The new side **takes the place** of the operation, which gets no class |
| The same operations in another order, and it is about a constant | `(x + 3) + y` is `(x + y) + 3` | It takes the place if that is cheaper, as when the 3 meets a number there. The old side stays if a part of it was computed already |
| Everything else | `a & b ⊕ ~a & c` | Both forms stay in the class, and the cheaper one is picked at the end |

Two more things belong to this:

- **A known value has one form.** 8 is 8, and the rules don't see that it was also 3 + 5. They took it apart again.
- **Nothing that was known is lost.** What takes an operation's place also learns what the operation's arguments said about the result. If `p = b >> 9` is smaller than 32, `p >> 6` is 0. It becomes `b >> 15`, and that alone wouldn't show it.

The price is that a pattern has to be written as the graph has it. A rule about `(x + 1) + 2` never fits, since that is `x + 3`. A subtraction of a constant is the sum with its negative (`sub_known`), so the rules about sums are enough for both.

*Where this can go wrong:* a rule that saves an operation is always used, also where the old form would have shared a part with another value. The price guard covers the case where that part is already computed, and not the one where it comes later. No program of the race or of the examples got slower.

**One walk uses it** ([walk.hthr](../../lib/native/optimize/walk.hthr)). It goes through the old code once. What the code computes goes into the graph, and nothing is written. Something is written only
when a value is *needed*: by a jump, a test, a call, or an operation on a buffer. Then its cheapest form is written there, and what that needs before it. So dead code never appears, and a computation
that only one side of a test needs is written on that side.

*Why it is safe on every path:* a value is written where it is needed, in a way of which the graph knows that it is allowed. Values that several parts need are placed before the
parts divide. Where, a plan says, and a bad plan makes slow code, never wrong code.

**What came out differently.** We expected `Knowledge`, one interface for everything that can be known about all values in scope. With the graph it has only one user, so it is gone. Scopes were the
hard part of it, and the graph doesn't have any.

### Buffers, memory and the world stay in order

**An operation on a buffer is written by the walk where the program has it, and nowhere else.** The graph knows its result, but no way to compute it. So the graph can't bring an old buffer back to
life. It can only drop an operation: a load whose value is at hand isn't made again. The order of loads and stores is the order of the source.

*This answers the question of the ownership thread about `memory` (`place-operations.md` on its branch)*, which is used in order, and where the old one is gone after a store:

- **Loads and stores stay where they are at first.** It takes one line for each new operation, in the function `in_order`. The code after the ownership check needs nothing else from the optimizer.
- **The two laws come in as rules that never write a load or store** ([stored.hthr](../../lib/native/optimize/stored.hthr), *built* for buffers). `load(store(b, i, v), j)` is `v` if `i` is `j`, and else
  what `b` has there. A load that the program makes finds its value at hand by this, or stays as it is. No code moves over a store.
- **A store that nobody reads** is dead code, not a rule. The walk leaves it out if nothing needs the buffer after it. A store that is overwritten is found from the end of the program (next section).
- **Laws about whole buffers must not become rules**, such as "writing back what is there changes nothing", because its right side is the old buffer. `rule theorem` refuses operations on buffers for this reason.

*Missing:* a theorem which says that code that uses each buffer once still does after the optimizer. The walk keeps it, but only the test in the machine stage says so. The statement depends on how ownership is
written down for the code after the check, so it comes after that.

### What leaves nothing behind

What nothing uses is left out first, by a pass of its own ([thin.hthr](../../lib/native/optimize/thin.hthr)). It isn't only about operations:

- a value that goes through a label or around a loop, and that nobody reads. A loop index that only counts for itself goes away too
- a value that is the same at every jump to its label. It is taken from where it was before
- a loop that gives nothing
- a store that a later one overwrites before anyone reads it

**For a buffer, "used" has parts.** Going from the end of the program to its start, a load needs one index of the buffer, a store hides one from what comes after it, and `size` needs none. Both sides of a test add up.
So what is needed of a buffer is "all but these indices", or "only this one" ([looks.hthr](../../lib/native/optimize/looks.hthr)). A store to an index that nobody needs is left out, and the buffer before it takes its place.
The theorem says that the new buffer agrees with the old one where someone looks, and has the same size.

- An index is written as a value and a constant, such as `i + 1` ([lines.hthr](../../lib/native/optimize/lines.hthr)). So a load of `ys[i + 1]` between two stores to `ys[i]` doesn't keep the first one.
  If two indices could be the same and it isn't known, the store stays.
- *What turned out differently:* an index was first the number of the place that holds it. But a load's index is often computed after the store that it is compared with, and then nothing was known about it.
- **Limits:** at most eight hidden indices are remembered for each look, and sixteen looks at a time. With more, whole buffers count as needed, which is always right. This keeps the pass proportional to the program.
- **Not across labels and loops:** a buffer that goes to a label or into a loop is needed in whole. So clearing a buffer in a loop and filling it in a second one keeps both.
- **A store that clears a secret** is such a store, if the buffer is written again. One at the end stays, since the caller gets the buffer. See [the issue about erasing secrets](../../issues/native-secret-erasure.md).

**What only one arm uses goes into that arm** ([late.hthr](../../lib/native/optimize/late.hthr)). The walk does this for everything that it can compute anew. It can't for a load, since the order of loads and stores is the
program's, nor for a value that comes out of a label or a loop. So a pass before the walk moves these. `width(xs[i], byte_at(i + 1), byte_at(i + 2))` loads the second byte only where the first one isn't a letter by itself:

- **Going back** through the program, it finds for each place who wants it: one arm of the next test, or somebody at once. Two arms count as at once. A store does too, for everything that is computed before it, so no load moves over a store.
- **Going forward**, it writes the program again. A value that one arm wants waits, and is written when the arm begins. A whole block can wait too, if it does nothing but compute its values: no store, no call, and no jump out of it.
- *Why it is always right:* what waits is written before anything that uses it, whatever the first step said. So its theorem has no condition, and a bad answer of the first step only makes a value come too early.
- Moving down never makes a condition harder to meet. The program met it before the test, and a test only adds to what is known.
- **Limits:** a value that both arms want, or that one arm wants and the code behind it, stays before the test. So does a load with a store between it and the arm, even if the store is to another place. `load_before` in
  [arms.hthr](../../lib/native/examples/arms.hthr) shows that.

It costs about 1% of the steps of a small function's compilation, and changed the code of only two programs of the [race](../../bench/README.md), `utf8_valid` and `parse_decimal`. In `utf8_valid`, a letter had cost three loads and three tests
too many. Together with the next section's change to labels, a byte takes 9 instructions and not 28.

**It can't fail:** thinning is a function on any code, and its theorem has no condition. The walk is the same. No step of the optimizer tests its result and goes back to the old code, except one: writing an operation compares the
numbers of places with the scope. It is proved that this test always passes where a run comes.

### Finding facts

Minus's wish: write `h: i < n := by …` and have what is known found, including rule theorems. The optimizer and
the person proving something ask the same question, so there should be one answerer. It tries, in order:

1. what the context says: hypotheses, and tests on the way here
2. analyses, such as ranges
3. theorems marked for it, `rule theorem`s included, applied up to a limited depth
4. `omega` and `bv_decide`, with a limit on work

The optimizer has the first three. A condition of a rule is asked in this way: it holds if the graph has it as a true test, or if it follows from the ranges of what is in it. As a tactic for source proofs this isn't built.

### What the optimizer says

The report shows where the compiler succeeds and where it falters. It has three forms. `heather build --report` prints a line for each function, and three facts that would help most. This is a part of what it says about [the race](../../bench/README.md), and `scripts/race --report` prints all of it:

```text
                  a round          what saved most                                                                         left in a round
lower_bound       9 → 7            `(hi - lo) / 2` is `(hi - lo) >> 1` (line 9), and 1 smaller                             1 load, 2 tests
insertion_sort    9 → 5            `j <= i` always holds (line 10)                                                         1 load, 1 store, 2 tests
partition         12 → 8           `i <= j` always holds (line 13), and 1 smaller                                          2 loads, 2 stores, 2 tests
```

A round is the dearest way through a round of the innermost loop, counted in operations, before the optimizer and after. `--report=NAME` prints all about one function:

```text
lower_bound
  a round of the innermost loop: 9 operations at most before, and 7 after

  did
    lower_bound.hthr:9:22: `(hi - lo) / 2` is `(hi - lo) >> 1` by the rule `Native::Optimize::Standard::div_power`. That saves about 24 cycles in each round
    lower_bound.hthr:8:22: `hi <= n` always holds. That saves about 2 cycles in each round
    lower_bound.hthr:8:22: `hi <= n` holds at the start of each round

  is left in a round
    lower_bound.hthr:10:12: `xs[m]` is loaded
    lower_bound.hthr:10:12: `xs[m] < c` is tested
    `v4 < v5` is tested

  would help
    no fact that a rule asks for is missing
```

And `--report --json` prints the long form of every function for a script, and nothing else.

**What comes first.** Nobody knows how many rounds a loop makes, so a deeper loop comes first, and in the same loop the larger gain, by [the prices](../../lib/native/optimize/price.hthr) that the optimizer chooses by. *The gain is that of the use, and not of the rule:* the price of the operation less that of the rule's
new side, where whatever is computed from constants costs nothing. So `x % 10` as `x - x / 10 * 10` saves nothing, and the product in place of its division saves 20. *Where this is wrong:* a price is about one operation. It doesn't know what runs side by side, or that a load is far away. So the report says "about".

**Do the promises hold?** `scripts/race --gains` leaves out each rule in turn, `heather build --without=RULE`, and measures ([gains.md](../../bench/results/gains.md)). Of 136 pairs of a program and a rule it uses, 101 have the same code without the rule, since another rule does the same or the value isn't needed. For the other 35:

- *The prices are right about dear operations.* They promise 24 cycles for a division by 2, and 16 are saved.
- *They promised too much for cheap ones.* 2 to 5 cycles in `base64` and `add_big` don't show on the clock, since the processor does them side by side. So the report promises nothing now for what is below 5, until a model of the processor says better. The optimizer still chooses by the prices.
- *They don't see simpler tests.* Where they promise nothing, two rules about tests save about 2 cycles each in a round of `utf8_valid`, and `at_most_self`, which decides `lo <= i` in `quicksort`, saves 3.
- *One rule costs something.* [`add_add` makes `heapsort` slower](../../issues/optimizer-places-in-a-heap.md), by 0.6 cycles for a round in the quietest run. `at_most_self` seems to cost `lower_bound` as much, with two instructions fewer, so that is [where the code stands](../../issues/native-loop-placement.md) and not the rule.

The page's column for the model is one number for a round, so a better model can fill it.

**What is said, and how it knows:**

- **Each use of a rule.** The graph writes it down: the name, the operation before, the form that it got and the operations that this brought. That is a list beside the classes, and nothing that is proved is about it. The report goes the way of the optimizer once more ([through.hthr](../../lib/native/optimize/through.hthr)) and
  reads the list ([report.hthr](../../lib/native/optimize/report.hthr)). It names a use if the value is needed and its cheapest form is the one from that rule, since most rules only offer another way.
- **Tests and values that are known.** At a loop the report calls the same search as the optimizer for what holds in each round, so the two agree. Code that the plan writes at several jumps is followed from each. A test "always holds" only if the answer is the same on all ways.
- **Loops, tests in parts, choices** come from the plan.
- **Marks that changed nothing,** with the reason: a jump stays on a test with `Native::unguessable`, since an arm has a load, or costs too much.
- **What is left in the round:** loads, stores, divisions and tests ([missing.hthr](../../lib/native/optimize/missing.hthr) and [round.hthr](../../lib/native/optimize/round.hthr)).
- **What would help.** Rules that fit but for a condition that is neither known nor known to be false, and work that stays in a loop since it may not be allowed before it. And tests in a loop that a proof could answer. Of these it leaves out what a proof can't change: a test about loaded words, and the only test that ends a loop. Words shorter than 64 bits and tests for one
  value count as loaded, since places and lengths have 64 bits and are compared by their order. That is a guess: for `total < 1844674407370955161` in `parse_decimal` it is wrong.

All of it is a function on code, so examples state it ([steps](../../lib/native/examples/reported.hthr), [facts](../../lib/native/examples/missing.hthr)). Normal builds pay less than 1% more steps for the list, and nothing else.

**A rule has the name of its theorem.** `by rules` writes it into the rules, so nobody states it, and code can ask for it too. The name isn't a part of any proof.

**The place is found from the words.** The code has no positions, and giving it some would mean that every pass has to keep them. But the words of the report are an expression again. So `heather build` looks for one like it in the
function's source, where a name counts as the value that it stands for, and a changed variable or a value of a loop fits any of the report's `v5`. If two different expressions fit as well, it names no place, since a wrong one is worse than none. The body counts, and not the signature: a precondition isn't computed. `v1` is a parameter by its number, and `v7` can't be one unless it changes, so `v1 <= v7` is `lo <= i` and not `i <= j`. A value of a loop or a label also has the number of the part of the code that brings it, as in `v8_3`. So a name that one line finds is right in every other line, and `v8 == 0` is `j == 0`, though the source has `j > 0`. Where two names fit equally well, as in a sum, the line keeps `v8`. *Not solved:* the code of a function
that is read in place is looked for in the caller, so the place can be one that looks alike there.

The same comparison says what the report's `v5` is there, so a line with a place has the names of the source.

What the report doesn't have yet ([the issue](../../issues/optimizer-says-what-it-did.md)): what the machine stage did, such as moves to the stack, and that a computation moved into the arm that needs it. Rounds of a loop that are written out are looked at as one round of which nothing is known.

**What the source proves counts too.** The operation `known(b)` takes a bit. Its condition is that the bit is `true`, and on the machine it is nothing. In a program, `proved(h)` writes it:

```rust
fn low_byte(x: u64, h: x < 256) → u64 { if Native::proved(h) { x & 255 } else { 0 } }
```

Nothing is left of this but `x`: the test is `true`, and after it the graph knows `x < 256`, as in the arm of a test. `h` can be a proof of anything that can be decided on words, bits and lengths.
[proved.hthr](../../lib/native/examples/proved.hthr) has two more uses:

- `i < j` is proved, so a write at `i` leaves what was read at `j`, and it isn't loaded again.
- A divisor is proved not to be 0. So the division moves out of the loop, where it wouldn't be allowed otherwise.

*What came out more general:* every operation of the old program has a condition, and the program meets it. So the walk learns from all of them, with one theorem: after `xs[i]` it is known that `i` is below the length, and
after `x / y` that `y` isn't 0. `known` is the operation that has only a condition. For another kind of knowledge than ranges, this is one more function of its `Derivation`, `needs`.

*How facts stay.* A `known` is written before the graph learns it, since its test is only `true` from then on. The thin pass keeps it until the last round, and leaves it out of the final code, together with what only it uses.
The planner doesn't count it either.

*For the reader:* the source above has to name the fact. What is wanted is that every hypothesis counts. For each `h: P` that is in scope and can be read as a test, the reader would add
`set(Op::known, b, …)` and not use the result. The optimizer is ready for that, since a fact that nobody uses costs no code.

### Why an e-graph

An e-graph keeps all the equal forms of a value and picks the best at the end. Plain rewriting picks as it goes.

*The best evidence I found against* is [Cranelift's own report](https://www.cfallin.org/blog/2026/04/09/aegraph) from
April 2026. Its e-graph gave about 2% faster code for 7–8% more compile time. A value had 1.13 forms on
average, and keeping several forms was worth only about 0.1%. Most of the gain came from applying all rules in one
pass as values are created.

*Why ours is a different case:*

- **Their rules are written by a few experts who make sure they don't fight.** Ours come from anyone.
  With plain rewriting, one library's rule can undo another's, or hide the form a third one needs. An
  e-graph makes the order of rules matter much less, and that is worth more to us than the 2%.
- **We have more to choose between.** Conditional rules with real proofs, several representations, and
  large steps such as `fast == clear`, not only small local rules.
- **Proof costs little.** With the engine proved, no explanation has to be produced or
  replayed. Provers that do replay them [work hard to keep them small](https://arxiv.org/pdf/2209.03398).

Ours is built like Cranelift's: a value enters the graph when it is created, and rules apply then, up to a depth of 3. A second walk over the result is possible, and changed none of the examples.

**The library's [e-graph](../../lib/std/data/egraph.hthr) isn't used.** It has no statement that its equations are true, and its maps are far too slow in the kernel. What we took from it is the idea of
the cheapest form.

**What it costs.** The work grows in proportion to the program: 25, 50, 100 and 200 operations take 1.4, 2.8, 5.5 and 11 million steps of the kernel for the whole optimizer, with all rules of the library. A load costs several times as much, since it looks for its value in the stores before it, but only in so many. For the graph alone it is 0.9, 1.7, 3.5 and 6.9 million. Without rules it is a quarter of that. The
sketch, with its list, ran out of steps at 80 operations. Five things keep it straight:

- Classes are found by number in a [table](../../lib/native/table.hthr), and expressions and rules by a number made from their operation. Nothing is hashed with a random seed.
- A rule says what each argument has to look like, such as "a constant" or "made by an addition". Most rules are left out by that, before anything is matched.
- What a joined class touches again has a depth limit.
- When classes are joined, some forms say the same as others. The old one goes away when the current one arrives, and a class that uses both is looked at once. Else patterns through several operations match each copy.
- A test tells the graph something, and that tells it more. This stops where nothing is new.

*Rows of operations that rules turn into each other* grow in line as well. [A test](../../crates/k1-bench/tests/optimizer_grows_in_line.rs) counts the steps for 4, 8 and 16 operations in a row, for 20 kinds of row: sums, differences, products and shifts with numbers, numbers with variables between them,
array places, a hash, the digits of a number, and numbers that turn out to be known late. It fails if the second half of a row costs more than its share, or if the code gets longer. Whoever adds a rule that applies to its own result adds a row there.

Millions of steps for the graph alone, before and after there was one spelling. "Over" means that the kernel stopped, at some 180 million:

| | 4, before | 16, before | 4 | 16 |
| --- | --: | --: | --: | --: |
| `x + 3 + 5 + …` | 28 | over | 0.5 | 1.4 |
| `(x + 3) * 5`, again and again | over | over | 1.3 | 4.8 |
| `x \| 3 \| 5 \| …` | 4.2 | 168 | 0.5 | 1.7 |
| `x + (y + 3) + (z + 5) + …` | 85 | over | 1.9 | 8.0 |
| `(x + y) * 31 + 3`, again and again | 68 | over | 2.2 | 10 |
| `x * 10 + (y - 48)`, again and again | 0.8 | 2.4, with 56 operations left | 3.1 | 12, with 50 left |
| `x + y + z + …`, without numbers | 0.4 | 1.0 | 0.4 | 1.2 |

Of the 20 kinds, 12 ran out of steps before they got to 16. So it wasn't one pair of rules: nearly every rule about a constant did this with the rule that moves constants outward, or with itself.

*Tests inside each other* cost no more than others: rows of 4, 8, 16 and 32 tests on one value take 0.5, 1.0, 2.2 and 5.4 million steps. It was the square of their number before, and 58 million for the last one. All tests that
are known to be false are in one class, the constant `false`, and two places went through all of them again for each new one. A fact is told now only to the ways to compute the class that it is about, and not to those of the constant that this
turns out to be. And a class that is a constant already isn't looked at again, since a new fact says nothing more about it. [optimized.hthr](../../lib/native/examples/optimized.hthr) has a row of 24 tests that fails if this comes back.
`utf8_valid` of the race, with 158 operations after the optimizer, takes 37 million steps, which is still much for its size.

For small functions, the optimizer pays for itself or nearly so, because the stages after it have less to do: `memchr`, `memcmp`, `sort` and `lower_bound` compile in fewer steps than without it, and `sum` and `crc32` take up to a fifth more.

### Tests

A branch on `a && b` becomes one on `a` and then one on `b`, and the same for `a || b` and `!a`. The side that both lead to is then there twice, so this happens where it is small, which it is in the usual case: a jump out of a loop.
What tests are made of is in the graph, as with every value. [testing.hthr](../../lib/native/optimize/testing.hthr) has this, and the split of a loop, which is the same step.

**Where that side is large, it gets a label**, and both parts jump there. `if a || b { large } else { … }` is then

```
  if a → L        if b → L        …
L: large
```

This is worth it only if `b` costs something, since a jump more is one more to guess wrong. The rule, for `&&` as for `||`: **the second part gets a jump of its own if what only it needs costs at least 3**, in the prices that everything else goes by. Not counted
is what the first part needs too, what is used behind the test, and what was computed before the last jump. In `a || b || c` it is enough that one of `b` and `c` costs that much. If the test comes to its label as a value, the jump that brings it knows
the parts, and says so in the plan. Nothing new had to be proved about programs. The walk goes on as if the program had a block around the test, so the theorems about labels and about tests cover it.

In the race's `parse_decimal`, `total < K || total == K && d < 6` took 15 of 26 instructions for a digit. The second part is needed for the largest numbers only. A digit takes 14 instructions now, and gcc's 16.

*The 3 was measured*, on a loop with such a test in front of a large body. Cycles for a word, where `b` is one comparison and where it is three operations more:

| The data | cheap `b`: computed, jump | dear `b`: computed, jump |
| --- | --: | --: |
| `a` is nearly always true | 3.5, 3.5 | 3.5, 3.5 |
| both are nearly always false | 1.5, 1.2 | 1.9, 1.4 |
| `a` is random, `b` is never true | 9.0, 7.8 | 9.8, 7.8 |
| `a` is never true, `b` is random | 9.4, 8.2 | 10.2, 9.3 |
| each is true for a quarter | 9.2, 7.9 | 10.2, 8.3 |
| `a` is random, and `b` is true whenever `a` isn't | **3.6, 8.3** | **3.6, 8.5** |

So a jump mostly wins a little, and more the more `b` costs. It loses a lot in the last row, where nobody can guess `a`, though the whole test is easy to guess. For a dear `b` such data gets slower with this rule: 5 cycles for a word here. An example is "a lower case letter, or in this
table" on ordinary text. The program doesn't show it, so the programmer has to say it, with [`Native::unguessable`](#a-choice-in-place-of-a-jump) on `a`. Then both are computed. In the race, no program gets slower. With 1 in place of 3 no program of the five that test most would change either, so the race doesn't decide between the two.

### One word against many numbers

```rust
if what == 0 { … } else if what == 1 { … } … else if what == 8 { … } else { … }
```

asks up to nine times. The optimizer asks `what < 5` first, and so on in each half, so at most four times ([cases.hthr](../../lib/native/examples/cases.hthr)).

**The plan only adds questions.** `x < 5` is asked although the program never does, and *all* that follows is written for each answer. That is always right, and it is the theorem that splits a loop on a test (`split_on_ends`). In each half the graph knows how large `x` is, so every `x == 7` on the wrong side is `false` and its arm is gone. So nothing about trees had to be proved, or
about chains, and the [plan](../../lib/native/optimize/planner.hthr) may be wrong without harm.

What the plan looks at, from the inside out: which numbers a test asks a word for (`==`, `!=`, and any `&&` and `||` of these on the same word), and how large the part is that several numbers can reach, such as the last `else`. The rules:

1. **Four tests in a row, each with a jump, become a tree.** The order of the source is lost by this. It can matter, if somebody wrote the most frequent case first. The compiler doesn't know that.
2. **Six numbers or more in one test,** as in `b == 32 || b == 10 || …`, are computed without a jump. One question for each four of them comes first. It is mostly easy to guess: nearly all bytes of a text are on one side.
3. **The part that several numbers can reach may be written again up to 8 operations in all.** Between 0, 1, 2, 3 there is no room for another number, so there the last `else` is written once. In `10, 20, 30, 40` it would be written five times.
   If one test has a large side, that side gets a label, and the questions stand in front of the test.
4. **At most 15 questions**, since the kernel goes through all of it for the proof.

Cycles for a step of `interpreter` in the race, and for a byte of `json_scan`, with data in the first cache:

| | in a row | a tree by hand | the compiler's tree | `gcc -O2` |
| --- | --: | --: | --: | --: |
| `interpreter`, ten cases | 10.3 | 7.8 | 7.5 | 7.2 |
| `json_scan`, two tests for six and eight numbers | 6.5 | 5.0 | 4.6 | 2.9 |

*Not done:* a large `else` between numbers that are far apart. It needs a label that the walk puts before the whole chain. The numbers 4, 6 and 4 were chosen from these two programs, and wait for the model of a processor.

### Which functions are routines

A function that another one calls is written into it. That is the fastest, and the graph then knows what the caller knows. But the kernel runs the compiler for the proof about each routine, which takes time, and one proof may take 100 million steps. So some functions need a routine of their own, and `heather build` finds them itself ([routines.rs](../../crates/k1-cli/src/build/native/routines.rs)):

1. **One that calls itself.** It can't be written into anything.
2. **One that is too much.** If all in one takes more than 100 million steps, the function that is called in the fewest loops becomes a routine, and of several the largest. Then it is tried again.
   What Linux starts is a function around `main`, which gets the pages and the memory and says the status at the end. If that is too much, `main` itself is the first to become a routine, unless it takes `args`: a list of texts can only be read in place.
3. **One that makes the proof much smaller.** If a routine takes more than 90 million steps, the build tries the same with one function cut out, or two if the first didn't help. It stays out if the largest proof then takes at most two thirds.
   What is called in a loop is only tried if it has a loop itself. The kernel stops a trial where it has taken those two thirds.

**A generic function** gets a routine for each list of types that the program calls it with. The source of a call doesn't say them, but the elaborated term does: the build starts at the function that it compiles, whose types are all known, and goes into each function with the types that it is given there ([given.rs](../../crates/elab-v2-arena/src/given.rs)). For `cat` of any disk and any output that gives `print_file<Input<File<OpenedFile>>, StandardDisk, Output>`. Somebody can write the same by hand, as `Native(twice<Output>)`.

The third rule is about room: a proof just below the limit is too much after the next small change. (It began at 50 million steps, to save time as well. But each try is a build, and most ended in a refusal: a program with 84 million took four builds, 65 seconds after each edit in place of 24.) It never asks how fast the code is, but it has two reasons to think that a call costs little: what takes a third of the steps is large, and what has a loop runs for a while. This is what it did in the race when it was built. By now a proof takes fewer steps, so `heapsort` and `json_scan` are one routine again:

| | Largest proof, in million steps | Cycles for an item | |
| --- | --- | --- | --- |
| `json_scan` without `word_end` | 95 → 58 | 4.6 → 4.7 | cut out |
| `heapsort` without `sink` | 55 → 11 | the same | cut out |
| `lz4` without `part` | 56 → 49 | 3.1 → 3.7 | not worth it |
| `utf8_valid` without `width` | 51 → 18 | 1.7 → 8.0 | `width` has no loop, and there would be a call for each byte |

*A mistake that the test of a block found:* the search for something to cut went through all that a function reaches, again and again, and that is a lot for the routines of the heap in `lib/native`. A build with them didn't come to an end. Now it looks up each call once, and only in files that the caller imports.

What was chosen goes into a module, as if somebody had written it: `fn f::native → Native(f) { by read }` and `register native f::native` for each. (For a generic one it is `f::for_1::native`, `f::for_2::native` and so on.) So there is nothing new in any proof, and a bad choice makes slow code, or none. A file from `--proof` has these lines in it. `--report` names the routines with the reason:

```
sort is a routine of its own, since `kruskal_lists` with it would be too much for one proof
```

**The next build takes what this one has found out.** It is in the cache, in one small file for each program. It holds for the same text of all functions that the exported ones reach, without comments and spaces, and for the same compiler. So a change in a theorem or in another function keeps it. If a choice doesn't work any more, the build starts from nothing. So the file can be wrong or missing without harm.

*What it costs:* a first build tries, and each try costs about as much as the kernel's part of a build. `json_scan` takes twice as long the first time as after that. The same after each change of its code.

*Not done:* the report doesn't say what a call saves and fetches. A function of the library that calls itself has a routine if its module isn't one that the compiler is made of. For the others the lines are needed.

### Where the steps go

An experiment on 25 December 2026, about the question: would it help to try the rules with the largest gain first, and to stop when little is left? The numbers are million steps for the three programs, each as one routine:

| | `json_scan` | `lz4` | `interpreter` |
| --- | --: | --: | --: |
| Registers, layout and bytes | 38 | 34 | 24 |
| The graph and the walk, without any rule | 25 | 12 | 11 |
| The rules | 11 | 5 | 3 |
| *The whole* | 74 | 51 | 38 |
| Cycles for an item with all rules | 4.5 | 3.0 | 7.2 |
| without any | 4.7 | 2.8 | 7.4 |

**So an order among the rules wouldn't bring much here.** Without any rule at all the proof would take 7 to 11% fewer steps. In these programs the rules bring next to nothing either: what counts are the trees of tests, the tests at the end of a round and the calls that are gone, and none of that is a rule.
In others they are worth a lot ([gains](../../bench/results/gains.md)).

**A rule that doesn't fit is nearly free.** Of 340 rules 5 to 9 are used in each of these programs. To leave one of the others out saves nothing that can be measured, since the shelf only hands out those whose operation is there.

**What was dear is a rule that fits and says what is known.** `below_differs` says that `x == 7` is false if `x < 7`. In `json_scan` it was tried for hundreds of tests of which the graph knew that already, and each time it had to ask for `x < 7`. That was 16 of 95 million steps. Now a class that has only one value left tries no rules. The code is the same.

**Second, a visit looked at too much.** If something new is known about a class, the classes that are computed from it are visited. Such a class has about four forms, and each of them was worked out again, although most don't mention the class that has changed. Now a visit is told which one that is, and skips the others. The code is the same, to the byte:

| Million steps, as one routine | `json_scan` | `lz4` | `interpreter` |
| --- | --: | --: | --: |
| The optimizer, before | 36.4 | 16.9 | 14.0 |
| and after | 29.3 | 14.6 | 13.3 |
| All of the proof, after | 67.0 | 48.5 | 36.9 |

**Tried, and not worth it:**

- *A table of its own for which class speaks for another* (`Graph::root`). Half of all lookups ask that, and such a table changes seldom, so the kernel could remember the answers. But it is asked about ever different classes. 1% fewer steps, for 120 lines.
- *Another table.* A lookup in a `Table` of 600 values takes 180 to 1,000 steps, few for what is new, and up to ten subtractions. With blocks of eight in blocks of eight it is two divisions and some steps along a list, but one such step costs 37. That gives 460 to 1,000.

*What is left to look at:* [registers and bytes](../../issues/native-registers-and-bytes-cost-half-the-proof.md), which are more than half of all steps by now.

### Labels

In the intermediate language `a && b` is a block that gives back a bit, and a branch on it. The walk copies a small part behind a label to each jump that leads there. Where the jump
brings a constant, the test behind the label is then known, and two tests with a bit in between become two branches. The [plan](../../lib/native/optimize/planner.hthr) decides how much is copied:
up to 8 operations in all for the jumps after the first if there is a test to win, 16 if every jump makes the part shorter, and 2 otherwise. These are guesses, and need no proof.
To see how much is left of the part, the plan leaves out what a known value decides: in `a && b`, a known `a` costs nothing, and neither does what only `a` needed.

Where the part is too large for that, single jumps can still go past the label. The plan looks at the code behind it once more for each jump that brings a known value, and if little of it is left, that jump
gets this little as its own code. So in `while i < n && xs[i] < 10 { … }` each test that fails leaves the loop directly, however long the loop is. `leading_number` in the examples shows it.
A bit that is known is written as a constant from then on, and its test isn't computed again.

### A choice in place of a jump

A processor guesses where a jump goes, and goes on before the test is done. A wrong guess costs about 15 cycles. Where a test only decides which of two words goes on, the code can compute both and take one of them without a jump:

```rust
fn smaller(a, b: u32) → u32 { if a < b { a } else { b } }     // cmp, cmovb
fn carry(a, b: u64) → u64 { if a + b < a { 1 } else { 0 } }   // cmp, setb
```

[choose.hthr](../../lib/native/optimize/choose.hthr) does this before the walk, and [straight.hthr](../../lib/native/optimize/straight.hthr) has the proof. *Straight* code only has operations that are always allowed, and then goes to a label. It can be
written anywhere, whether the old program came there or not. If both arms of a test are straight and go to the same label, both are written, and each value that differs is chosen. The result is straight again, so tests inside tests and tests one after the
other need nothing of their own. `Op::select` chooses between two words. For bits it is made of `and`, `or` and `not`, and the rules then find, for example, that `if c { true } else { b }` is `c || b`.

**Which tests become a choice is a guess about the data**, and the compiler doesn't see the data. It goes by two things that it does see:

1. **The arms are cheap**: their operations and the values to choose cost at most 4 together. That is about what a jump costs that is guessed wrong once in four times.
2. **The chosen word doesn't steer.** A word steers if a later jump depends on it, or if it says from where a word is loaded, also in the next round of a loop. With a jump, the processor guesses the test and has the next word on its way. With a choice, the
   load waits for the test, and the next test for the load.

A load, a division and a store never move out of their arm, since they may not be allowed there.

The guess was measured on the race, with the choices that it refuses written [by hand](../../bench/what-if/steers). Cycles for an item, with data in the first cache:

| | a jump | a choice | what the compiler does |
| --- | --: | --: | --- |
| `add_big`, where the carry is random | 14.2 | 4.0 | choice. `gcc -O2` needs 4.0 |
| `levenshtein` | 7.4 | 4.5 | choice. gcc makes the same two and needs 6.4, since its `cmovbe` takes a cycle longer than our `cmovb` |
| `merge` of 4,096 words, which the processor can learn | 2.7 | 10.4 | jump, since the word steers |
| `merge` of 131,072 words, which it can't | 11.2 | 11.0 | jump |
| `lower_bound`, a random search | 193 | 50 | jump, and here that is wrong |

So 2 is right for programs that go forward, where a wrong choice costs four times the time and the best one wins nothing. In a binary search nobody can guess the test. gcc and rustc make a jump there too.

**The programmer can say so:**

```rust
if Native::unguessable(xs[m] < c) { lo := m + 1; } else { hi := m; }
```

This says something about the data, and not which instruction to use. `unguessable(P)` *is* the claim `P`, so for `if`, `omega` and every proof the program is the same, and `below_ten_is` in [guessing.hthr](../../lib/native/examples/guessing.hthr) shows it by
computation. Only the way to decide it has a mark. That becomes `Op::random`, which gives its bit back and has no code. The passes ask for it three times:

- Steering doesn't matter for such a test, since the processor would guess wrong half of the time and not have the next word on its way.
- The arms may cost 8 and not 4, since one wrong guess in two costs twice as much as one in four.
- In `a || b` with a marked `a`, `b` gets [no jump of its own](#tests), whatever it costs.

Then a rule, `random_is`, says that the operation is its argument, and the mark is gone. If an arm has a load, there is a jump in spite of the mark, since the load may only be allowed there. Nothing reports that yet.

A search in the race, with the mark on its comparison. Cycles for one search, by the number of words:

| | 4,096 | 131,072 | 4,194,304 |
| --- | --: | --: | --: |
| without the mark | 197 | 338 | 1007 |
| with it | 58 | 151 | 953 |
| `gcc -O2` | 212 | 354 | 1104 |

With the largest table the time is spent waiting for memory. The two are nearly equal there, probably since a jump that is guessed right has already asked for the next word. Fetching early could give that to the choice as well.

The race itself has no mark, since the compiler should find this out by itself one day.
The marked search tests `hi <= n` in each round, 165 instructions and not 126, because of what the next paragraph says.

*What it doesn't do:* what a test says is forgotten in arms that became a choice. In `if x < 100 { (x + y) & 255 } else { 0 }` the walk could use `x < 100`, and after the choice it can't
([issue](../../issues/optimizer-choice-forgets-the-test.md)).

*What it costs:* the pass goes through the program once, and through a loop twice, since what steers in one round comes from the round before. That is 2 to 7% more steps for the optimizer on `sum`, `crc32` and `sort`, and under 1% of a whole compile.
Rows of 8, 16, 32 and 64 choices take 0.10, 0.20, 0.41 and 0.81 million steps.

### What it does to the examples

Operations without the constants, which are mostly part of an instruction. The first number is outside the loops, the second one inside.
[optimized.hthr](../../lib/native/examples/optimized.hthr) says them as theorems, so they can't get worse unseen.

| | before | after | bytes before | after |
| --- | --- | --- | --- | --- |
| `sum` | 1 + 4 | 1 + 4 | 45 | 42 |
| `memchr` | 1 + 5 | 0 + 4 | 92 | 65 |
| `memcmp` | 5 + 5 | 0 + 7 | 124 | 90 |
| `memcpy` | 0 + 4 | 0 + 4 | 46 | 41 |
| `lower_bound` | 0 + 9 | 0 + 7 | 120 | 63 |
| `sort` | 0 + 15 | 0 + 12 | 172 | 128 |
| `crc32` | 2 + 9 | 1 + 10 | 74 | 70, both with the table |
| `fill_sum`, with `a * b + 7` in its loop | 0 + 7 | 2 + 5 | 61 | 55 |
| `table_sum`, with `y * w + x` in the inner loop | 0 + 8 | 0 + 9 | 96 | 102 |
| `scaled`, which divides `a / b` in its loop | 0 + 7, with a division | 2 + 10, the division before the loop | 102 | 113 |
| `four_products`, a loop of 4 rounds | 0 + 6 | 15 + 0 | 56 | 56 |
| `column_sum`, which adds up `xs[k * 32 + j]` | 0 + 6, with a product | 0 + 5, no product | 59 | 47 |
| `leading_number`, with `i < n && xs[i] - 48 < 10` | 0 + 10 | 0 + 8 | 99 | 83 |
| `digit`, which is `(x / 10, x % 10)` | 2, both divisions | 6, no division | 37 | 32 |

What a loop does once when it ends counts as inside where it stands there. That is why `crc32` seems to get worse: its last operation has moved to the exit.
A table of constants isn't counted here. Its place is computed once, before the loop.

The reader reads each value once now, so there is much less to clean up than there was. Before that, a loop with several results was written once for each of them, and `lower_bound` came as 36 operations.
The copies computed the same values, so the graph had them as one, and as many operations were left as now.

### Next to gcc

Time against `gcc -O2`, version 13, without vectors, on one Xeon of a cloud machine: the best of 300 runs, six times. What counts is the shape. The last digits differ from day to day.

| | instructions, ours and gcc's | time, if gcc takes 1 | before the optimizer | what is left |
| --- | --- | --- | --- | --- |
| `sum`, `memchr`, `memcmp` | 10 and 11, 14 and 14, 20 and 26 | 1 | 2.3 to 3 | |
| `table_sum` | 22 and 23 | about 1 | | |
| `memcpy` | 10 and 9 | 1.25, before the test was at the end of a round | 1.5 | |
| `lower_bound` | 20 and 19 | 1 | 5.5 | |
| `sort` | 25 and 21 | 2.5 | *refused* | gcc walks with a pointer, and this processor forwards a store faster to an address without an index |
| `scaled` | 25 and 21 | 0.12 | | gcc divides in every round. With `-O3` it splits the loop as we do |
| `four_products` | 16 and 10 | 0.75 | | gcc keeps the loop at `-O2` |

What is left is in the machine stage: which address to use, and which register a value goes to. CRC-32 is as fast as gcc's, since each byte waits for the load before it.

[The race](../../bench/results/README.md) has more programs, with the machine code of each, and `scripts/race` measures them again. In the middle our code took 4 times as long as that of `gcc -O2` before the optimizer. Now it
is less than 2, and half of the programs that compile are as fast.

### Tiny routines

*Built (2026-12-24).* A call of a tiny routine becomes the routine's code ([`placing`](../../lib/native/optimize/placing.hthr)). Tiny is: no loop, no call, and at most 12 operations, which is about what a call costs with its moves and with what is saved around it. *Example:* a function that writes squares into an owned [block](push-to-memory.md). It writes each word
by a call of `set_word`, a routine of the heap:

```text
before, 13 instructions and the 8 of set_word     after, 9

mov  rax, rbx                                     lea  rdi, [rdx + r10]
imul rax, rbx                                     cmp  rdi, rax            is it in the heap?
mov  rdi, r12       the heap, the block,          jae  …
mov  rsi, r13       the place and the word        mov  r8, r10
mov  rdx, r14                                     imul r8, r10
mov  rcx, [rsp + 8]                               mov  [rsi + 8*rdi], r8
mov  r8, rbx                                      add  r10, 1
mov  r9, rax                                      cmp  r10, rcx
call set_word                                     jb   …
mov  r13, rax       the heap comes back
mov  r14, rdx
add  rbx, 1
cmp  rbx, rbp
jb   …
```

A word takes 0.8 ticks instead of 2.5. The six registers for the loop needn't be saved either, and the size of the heap, which `set_word` works out each time, is worked out once before the loop.

It is the first step for each routine, so all others see the code and not the call. Which routines are tiny is worked out from the program itself, so nobody marks them and `heather build` doesn't have to know. *Why it is right:* `placed_runs` says for a whole program that each routine returns what it did, with calls that go no deeper. And as a tiny routine calls nothing, the stack that was
worked out for the calls is still enough. The routine itself stays in the file, since others may call it.

*Not there:* a routine that calls another one, or a larger one that is called from one place only. [An issue](../../issues/optimizer-chooses-what-is-a-routine.md) has more about that.

### A call of itself at the end

*Built (2026-12-24).* If a routine calls itself, and returns whatever that call returns, the call is the next round of a loop. So the first step of the optimizer puts a loop around the routine ([`again`](../../lib/native/optimize/again.hthr)):

```text
common(a, b) = if b != 0 { common(b, a % b) } else { a }

repeat (a, b)
    if b != 0 { again with (b, a % b) } else { return a }
```

If something is only *added* to what the call returns, the loop carries a sum ([`adding`](../../lib/native/optimize/adding.hthr)). The source stays as it is:

```text
place(…, free) = if free != 0 { here + place(…, free & (free - 1)) } else { 0 }

repeat (sum = 0, …, free)
    if free != 0 { again with (sum + here, …, free & (free - 1)) } else { return sum + 0 }
```

This works for `+`, `*`, `&`, `|` and `^`, since all of these may be regrouped, and for sums like `a + (f(x) + b)`. The routine has to return one word.

| | calls in the code | time before | after |
| --- | --- | --: | --: |
| `queens` of the race, 8 rows, for a queen | 2 → 1 | 12.8 cycles | 9.3 (gcc 7.4) |
| `fibonacci(27)`, for a call as it is written | 2 → 1 | 2.8 ticks | 1.4 |

It comes first, so everything after it sees an ordinary loop: what is the same in all rounds moves out, and the plan of the registers saves words once and not in each round.

*Why it is right.* `looped_runs` and `summed_runs` say it for a whole program: with calls that go no deeper than before, each routine returns what it did. Both walk through the code once and say where a jump to the new round can stand. For the sum there is one thing to keep. If the next round starts with the sum `s` and the arguments `v`, and the routine returns `y` for `v`, then
`s + y` is what this round's sum and its result would have come to.

*Not there:* a last call of *another* routine is still a call. A word that is made between the call and the sum, as in `f(x) * (a + b)`, stops it. Write `(a + b) * f(x)`.

### Loops

One theorem covers most: a loop may be replaced by another whose state is *related* to its own, if each
round keeps the relation and both leave together.

| Optimization | The new loop has | The relation says |
| --- | --- | --- |
| Buffer fields in registers | those fields as values | writing them back gives the buffer |
| Strength reduction | one more value `j` | `j = 4 * i` |
| Work moved out | nothing: it is computed before | it is what the round would compute |
| A check that always holds | nothing | the check, such as `i <= n` |
| Unrolling | nothing | one round here is two there |
| Vectors | wider values | each lane is one round |
| Two loops into one | both states | each is where it was |
| Recursion with a result to build | the partial result | joined with the rest, it is the answer |

**The theorem is built**, for a relation of the form "the new loop carries the old values, and more values that are computed from them". It covers strength reduction, work moved out, unrolling, and rounds that stand
before the loop. The plan says which of them happen. *What came out more general:* the theorem doesn't mention expressions. It takes whatever classes the graph can find from those of a round, as long as their values depend on the
round's values only. So the values may use what was there before the loop, and other ways to find them need no new theorem about loops.

**Moving work out is built.** The plan looks for values that don't change from round to round, and the walk computes them before the loop. It does so only where the graph knows that the operation is
allowed there. A round that didn't need the value, or a loop without rounds, then has the work done for
nothing. That costs a little and changes nothing.

**In general:** whatever a loop computes from values that don't change in it is computed once, before it. That goes for each operation that is allowed there, and for what is computed from such values in turn. The next paragraph is about a test
that has such a value in it, but not as the program wrote it.

**A test can be asked the other way round.** A loop with a step has to say that the step doesn't wrap around, as in `while j < n && step < n - j { …; j := j + step; }`. The right side of the second test is new in every round. But
the test asks the same as `j < n - step`, and there it isn't. So the plan has `n - step` computed before the loop, and two rules do the rest. If the graph knows `step <= n` and `j <= n`, they write the test this way. And if it knows `j < n - step`, then `j + step < n`
holds, so the next round's `j < n` is known too. One test is left, as in C, where a loop that wraps around is the programmer's fault. This is the inner loop of the race's `sieve`, and `mark_every` in the examples.
A rule that asks for `x <= y` is content with `x < y` now, in every rule.

**Splitting on a test is built.** Operations in Heather come with tests that C doesn't have: a division gives a constant for 0, a shift by a word tests that it is small. In a loop the answer is often the same in each
round, and the test keeps the division inside. So the walk makes the test once, before the loop, and writes the loop for each answer. Each of the two has learnt the answer, so the test is gone, and the division is
allowed before the loop. It is the same proof as for a branch, with the same code on both sides. The limit is 48 operations for all copies together. Nested loops count with their copies, so code grows by a factor
and not exponentially.

**A few known rounds are written out.** Where a loop counts from one constant to another, and all its rounds together have at most 48 operations, they stand one after the other, and the graph works out that the last test ends it.
This uses the rounds that may stand before a loop. The plan only guesses their number. A wrong guess leaves a loop behind the rounds.

**Stepping along a line is built** (strength reduction, [steps.hthr](../../lib/native/optimize/steps.hthr)). If `k` goes up by a constant in each round, so does `k * 32 + j`. The plan finds such lines and has the loop
carry them. Nothing says how they step: three rules bring constants to the outside, so the graph finds out that `(k + 1) * 32 + j` is `(k * 32 + j) + 32`, and that this is cheaper. It costs a register, so
the plan does it only for a line that saves a product or two operations, in a loop with no other loop or call in it, and while at most eleven values are kept, of
15 registers. It was eight at first, since the machine stage saved a register in each round. Now it saves them once, before the outermost loop, so the inner loop of the race's `matmul` steps along its column: 10 instructions
for a product and not 12, and 1.4 cycles and not 2.0. No other program of the race changes with it. *Later:* a test that asks the line and not the counter, `line < 1024` for `k < 32`. Then the counter can go, which by hand brings `matmul` to 1.2.

*Pointers aren't needed for this.* An address takes a start and an index for free. The one exception is a stored word that the next round reads: there an index costs four cycles, but one `lea` in the round is as good as a pointer
that the loop carries. So that is for the machine stage ([issue](../../issues/native-stored-word-read-next-round.md)).

**What holds in every round is built** ([holding.hthr](../../lib/native/optimize/holding.hthr)). `lower_bound` has `hi <= n` as a test in its loop. It holds at the start, and each round keeps it, so it is gone from the new loop.
Three steps do this:

1. The plan guesses. The candidates are the tests in the loop that compare values a round starts with, values from before the loop, and constants. The first four count.
2. The walk tries each guess, one after the other: is it known at the start? If one round is written that knows it, is it known at each jump to the next? This writes the body once and throws it away.
3. The loop is written with the guesses that passed. Each round begins by telling the graph that they are true.

*What came out better than planned:* the trial isn't proved, and needs no proof. The new loop may only be entered where the graph knows its facts. At a jump where it doesn't know them, the ordinary loop goes on, written there. So the
theorem is about any guess at all, and a bad one costs code and can't make the program wrong. There is no fixpoint, no order of facts and nothing to check about them. It is the theorem about related states,
with "and the facts hold" added to the relation. A loop without facts is the case of none.

Whether a round keeps a fact is a question about its steps, so rules answer it, for example `x + 1 <= z` if `x < z`, and `x + ((y - x) >> k) <= z` if `x < y` and `y <= z`, for the middle in a binary search. Anyone can add
such rules. [loops.hthr](../../lib/native/examples/loops.hthr) has `both_ends`, where two places come closer to each other, and `wanders`, where the guess holds at the start only and the test stays.

*What it needs to know of sums:* `partition` in `quicksort` steps `i` and `j`, and its loop tests `lo <= i && i <= j && j < hi - 1`. The first two always hold. For that, `i <= j` has to give `i + 1 <= j + 1`, where neither wraps around (rules such as `at_most_sums`). That `i` can grow follows from `i <= j` and from what bounds `j`, which comes later. So when more is known
of a word, the tests that it is in and whose answer is known say what follows for their other side ([tell.hthr](../../lib/native/optimize/tell.hthr)). Tests against constants have no such side, so a long row of them costs nothing more. `quicksort` went from 156 to 117 instructions for a word.

**A part of a test that is the same in each round** is tested once, before the loop. In `16 <= n && i <= n - 16` that is the first part.

**What the first round is certain to do** is known before the loop. Whoever comes to a loop does the operations at the start of its body, up to the first test. So each of them is allowed for the values that the loop starts with, and the graph hears that before the loop, without any code (`told_by_first` in [walk.hthr](../../lib/native/optimize/walk.hthr)). It hears it only where an operation with a condition would go before the loop, and only up to the last one of these. Each fact costs work wherever its values are used: when every loop had this, `json_scan` took [24% more steps](../../issues/optimizer-looks-ahead-into-every-loop.md) and didn't compile any more.
The library's loops with lanes need this. They ask for `len(xs)` in each round, and a length is only allowed if a word holds it. Now it is asked for once, before the loop, and what is computed from it goes there too: `len(xs) - 16`, and the test `16 <= len(xs)`, on which the loop is split. So a list that is shorter than a block costs one comparison. *Only lengths are written
before the loop by this.* A load from there would be right as well, but a store may come before it in the round.

*What it costs:* a look through the body for each candidate that is known before the loop. In this look, loops inside don't try guesses of their own, so the work grows with the depth of the loops and doesn't double with each. A guess is refuted by a jump to the next round that doesn't know it, and the look begins at the end of the body, where most of these are. For `json_scan` that took a quarter off the whole proof.

*What it doesn't find:* a fact that no test in the loop says, and two facts of which each needs the other.

The theorem also covers several rounds in one when their number isn't known. No plan asks for it yet, since a model of the processor should say when it pays.

A user can give their own relation. It is an invariant, which is what people prove about loops anyway.

### How the other passes are written

| Pass | In this design |
| --- | --- |
| Placing calls inside | a `block` around moved code (§6). *Whether* to is a guess and needs no proof |
| Specializing to a known argument | read the function again with the argument filled in. Heather already computes |
| Choosing instructions | rules whose right side is an instruction (§10) |
| `fast == clear` | a rule on whole functions |

### What a cost model can prove

A guess about speed never needs a proof to be safe. But we can prove things *relative to a model*,
without claiming that the model is the hardware:

- "Under this model, the new code never costs more."
- "It costs less, except when the loop runs fewer than four times."

`Cost(model, code, values)` is a function by recursion, like the meaning. The second kind of statement is
useful in itself: its exception is exactly the test to put in front of the fast version. Choosing the cheapest form in an
e-graph can be proved optimal for the model, with one known limit: when forms share parts, finding the
optimum is hard, and we settle for good.

**The earlier processor model comes back (agreed).** [The new one](processor-model-design.md) is built, and compared with the programs of the race. The optimizer doesn't ask it yet.

## 10. Registers, stack and instructions

**Built** in [lib/native/machine](../../lib/native/machine), for whole programs with calls and recursion, and for all operations but those in the table at the end of this
section. Where a choice is still Minus's, §19 has it.

This is the way down: from a program of the language (§6) to bytes. A program is a list of routines, which can call each other. It is one function, `compile`, and one theorem.

```heather
theorem compiled_right(target, conv, parts,
    ok: compile(target, conv, parts).ok = true,
    depth: Nat, f: Routine, vs: Vals(f.params), r: Left(f.ways),
    runs: RunsTo(program_of(parts), Succ(depth))(f, vs, r))
    : Answers(compile(target, conv, parts), room(…, depth)(f), f, vs, r)
```

If the routine `f`, called with the values `vs`, leaves by `r`, then a call of its *bytes* with `vs` comes back with `r`. `conv` gives each routine
its calling convention, which is data. `room` is how many words of stack the routines that `f` calls need, and is a number that can be computed (see [Calls](#calls)). `Answers` says it for every place where the bytes and the stack can be:
the results are in the registers that the convention names, the stack pointer and the registers that a routine keeps are as before,
and no memory has changed but this part of the stack and the buffers that `f` writes to.

For `sum` this joins up with what the reader proves, and the whole chain is one statement. The `0` is the stack for calls:

```heather
theorem sum_right(xs: List<u8>, small: len(xs) < pow(2, 64)): Answers(compile_native(Target::usual, usual_rules, [part(sum::native)]), 0, sum::native.routine, (xs, ()), Inl((sum(xs), ())))
```

### The stages, and what each gives the next

Every stage speaks about the same kind of code. A `Flow` has jumps to labels, instructions, two-way branches, blocks and loops, and
nothing else. What the instructions and tests *are* is a parameter, and so is the state that they work on:

```heather
inductive Flow<I, C> {
    go(l: Nat),
    run(i: I, rest: Flow<I, C>),
    branch(c: C, yes, no: Flow<I, C>),
    block(first, then: Flow<I, C>),
    repeat(body: Flow<I, C>)
}

// From state `s` the code leaves to label `l`, in state `t`.
Ends(m, code, s, l, t)
```

The central theorem of each stage has one form: **if the code before the stage ends at `l` in `t`, the code after it ends at `l` in a
state that agrees with `t`.** So stages compose by putting one theorem into the next, and no theorem is about a shape of code such
as "a loop with two exits".

| Stage | From, to | "Agrees" means | Theorem |
| --- | --- | --- | --- |
| Instruction choice, `select_code` | the language → code on *words*, numbered without end | each value is what its *description* says | `code_right` |
| Places, `assign`, or `in_slots` | words → registers and stack slots | the listed places hold the listed words | `assign_right`, `in_slots_right` |
| Layout, `place` | a tree → pieces in [any order](#the-order-of-the-pieces) → lines, with jumps | the processor is at an address of label `l` | `order_right`, `laid_runs` |
| Frame and return | the flow → a routine that can be called | the caller finds its registers and stack again | `whole_runs` |
| Calls | one routine → a program of routines | a call instruction does what the caller's proof assumes of it | `calls_run`, `serves_to` |
| Encoding | lines → bytes | every processor of the target reads the bytes as these instructions | `lines_decode` |

Each stage may refuse (`ok = false`), and the theorem holds whenever it doesn't. So a choice that comes from a guess needs no
proof. It is tried, and the test is an ordinary function that the kernel evaluates.

### Descriptions, not values

Instruction choice keeps a *description* of every value of the program. This is what lets it pick good instructions without a pass that
cleans up after it:

| Description | Meaning | Example |
| --- | --- | --- |
| `word(a)` | the low bits of a word, or a constant | `7`, or word 3. The upper bits may be anything |
| `narrow(a, high)` | the same, and from bit `high` on the word is clear | after `mov eax, [p]`, all of `rax` is the 32-bit word |
| `known(b)` | a bit that is known | |
| `asked(q)` | a comparison that hasn't been made | `i < n` becomes one `cmp` and one jump, at the branch |
| `held(a)` | a word that is 0 or 1 | a bit that crosses a label |
| `buffer(…)` | a pointer, a length, an *area* and a *version* | |
| `gone` | nothing is known any more | a buffer whose memory has changed |

**Buffers become memory here.** The language has buffers as values: `store` gives a *new* buffer. In memory there is
one. Each area of memory has a version, which a store increases, and a description has the version that it was made with. A read
through a description with an old version is refused. That is the only place where a program can be wrong for the machine but right as
a function, so it is the only test about memory.

### Register choice is a suggestion

`plan_flow` proposes a place for every word: it walks the code backwards to find what is needed, then forwards, with hints such as "this
word ends up in `rax`". Nothing is proved about it. `assign` walks the code with the plan, and keeps a list of what each place
holds. If the operands of an instruction aren't where the plan says, the plan is refused, and simpler code that needs none [takes its place](#every-test-that-can-still-say-no). This is less than 700 lines with its proof, for any
allocator that we may write later, also one outside Heather.

Registers and slots have numbers in one row: 0 to 14 are registers, and from 15 on slots. A register that the caller
wants back is no special case. What it holds at the start is a word like any other, and the convention says that this word must be there
again at the end.

### The order of the pieces

A `Flow` is a tree, and code is a row of bytes. Someone has to say what comes after what, and where a jump is needed. The plain way is to write the tree down from left to right. For a loop that gives two jumps in each round, one to
leave and one to go back:

```
again:  cmp  rax, rsi                          cmp  rax, rsi
        jae  done                              jae  done
        …                              again:  …
        jmp  again                             cmp  rax, rsi
done:   …                                      jb   again
                                       done:   …
```

On the right the test is at the end, as gcc does it, and a round has one jump. The test is there twice, so the first round needs no jump either.

**This is one mechanism and not a rule for loops.** `cut` takes the code apart into *pieces*. A piece is a run of instructions that ends with where it goes on: at one piece, or at one of two after a test. An order is any list
of pieces. A piece may come twice, as the test above does. Then every piece ends with as few jumps as possible: none, if it goes on at the next one in the list. And the theorem has no condition on the list at all:

```heather
theorem order_right(…, f: Flow<I, C>, order: List<Nat>, …): Laid(…, lines of f in this order, f, …)
```

A list that names no piece twice, one that names some three times, and one that forgets half of them all give right code. (What is forgotten comes last, and the first piece always comes first.) For that, a label is no longer *an* address. It is a list of
addresses, and a jump may go to each. At each of them the same code follows.

So the order can come from anywhere, as the plan for the registers does. `good_order` in [order.hthr](../../lib/native/machine/order.hthr) proposes one, and nothing is proved about it:

- In a loop, the pieces up to the first test that can leave it move to the end. If they have at most five instructions, they also stay where they were, so that nothing has to jump to the test at the start. Otherwise the loop starts with a jump.
- If these pieces have at most two instructions, they also stand at the end of each arm that goes back to the start. So a round has one jump that is taken, whichever arm it goes through. In `utf8_valid`, a letter took 3.8 cycles before and takes 1.7 now.
- Pieces in a loop from which no way leads back to its start go behind the loop. An example is the arm that has found something, and returns.
- All other pieces stay in the order in which they were written.

The first rule is only for loops that end with a plain jump back. In `do … while`, the test is at the end already.

*What it doesn't know:* which arm is taken more often. If the reader or a person could say so, it would be one more input to `good_order`.

### Clearing what is clear

The language says `(xs[i] as u64) * (ys[i] as u64)`. Making a word of 32 bits longer is an instruction, `mov esi, esi`, since the upper half may be anything after, say, an addition of bytes. But after a load it is clear, because
every processor with 64-bit mode clears the upper half when it writes the lower one. In `dot`, two of ten instructions did that for nothing.

Which operations leave which bits clear is known once and for all, from the operation alone:

```heather
fn high_after(o: WordOp) → Width          // load of a byte: w8, `add` with 32 bits: w32, `add` with 64 bits: w64

theorem clear_after(o: WordOp, s: Mach): Clear_from(high_after(o), op_value(o, s))
```

A description has this with it, `narrow(a, high)`, and `resize` from `v` to `w` bits makes no code if `high` is at most `v`. The theorem that every operation gives a right description has a second half for it, so no operation needs a case of its own
there. This isn't known across labels. A total of 32 bits that a loop hands on, and that is made longer after the loop, costs one instruction there.

### The direction flag

String instructions such as `rep movsb` go down in memory if the flag DF is set. No instruction of ours sets it, and the frame remembers what it was at the call (`down`). So each step proves: if DF was clear at the call, it still is. A caller in C counts on that, and nothing is assumed about the caller. Whoever writes a string instruction puts `cld` in front of it ([why there](x86-instructions.md#who-makes-sure-that-the-direction-flag-is-clear)).

### `sum`, through every stage

```heather
fn sum(xs: List<u8>) → u8 {
    let mut total = 0;
    for x in xs { total := total + x; }
    total
}
```

**1. From the reader.** Its proof says that this program returns `sum(xs)`. Numbers are values in the order in which they were made.

```
v1 = 0                       v0 is the buffer
v2 = size v0
repeat (v4 = 0, v5 = 0) {    v4 is the index, v5 the total
    v6 = v4 < v2
    if v6 { v9 = load v0 v4;  v8 = v4 + 1;  v10 = v5 + v9;  again (v8, v10) }
    else  { return v5 }
}
```

*Known here:* `v4 < v2` inside the first branch. The reader used it to prove that the load is inside the buffer, so the
stages below never ask again.

**2. Words.** The buffer is two words, pointer `w0` and length `w1`. `size` costs nothing: it describes `v2` as `w1`. The comparison
waits until the branch. The addition is done on 32 bits, since nobody looks at the upper ones.

```
w3, w4 := 0, 0
repeat {
    if w3 below w1 {
        w5 := byte at [w0 + w3]
        w6 := w3 + 1
        w7 := w4 + w5         (32 bits)
        w3, w4 := w6, w7
    } else { w0 := w4;  leave }
}
```

*Proved here:* the low 8 bits of `w4` are the total, `w3` is the index, and memory is unchanged. The load may read there, since the buffer
lies in area 0, and the caller gave the right to read all of it.

**3. Places.** The plan puts `w0` in `rdi` and `w1` in `rsi`, where they arrive, `w3` in `rax` and `w4` in `rcx`. The six registers that the
caller wants back are never touched, so nothing is saved.

*Tested here:* before each instruction, the places that it reads hold the right words. At the end of a round, `rax` and `rcx` hold
the *new* `w3` and `w4`, as they did at the start.

**4. Lines.** The code is cut into four pieces: the start, the test, the body and the end. Their order is start, test, body, test, end, so the test is there twice. A piece whose way goes on at the next one needs no jump.

```
        mov   eax, 0            the upper half gets clear too
        mov   ecx, 0
        cmp   rax, rsi
        jae   done
again:  movzx edx, byte [rdi + rax]
        add   rax, 1
        add   ecx, edx
        cmp   rax, rsi
        jb    again
done:   mov   rax, rcx
        ret
```

This is the whole output, 42 bytes. The loop has the five instructions that gcc gives.

*Proved here:* wherever the code is loaded in the lower half of the addresses, each jump lands where the code of its label starts. The test stands at two addresses, and both are right.

**5. Bytes.** The bytes of each line are what Rattle's encoder gives, and the encoder's theorem says that every
processor with 64-bit mode reads them back as the same instruction. Only jumps, calls and the addresses of constants are written by hand, because their length may not depend on the distance.
These are tested to be one of the encodings that the encoder allows.

The bytes have run: `sum`, `memchr`, `memcmp` and `memcpy` were each called 200,000 times from C on random input, with the
results compared to C and all kept registers compared. There was no difference.

`lower_bound` (a search in a sorted table), the in-place `sort`, five more that change buffers in loops, arms and calls, and division at every width, signed and unsigned, ran 200,000 times too, without a difference. Two routines there divide four
and seven times and use all of the results at the end, so that words have to go to the stack.

### Division, and the high half of a product

On the processor, `div` divides the number in `rdx:rax`, and puts the quotient in `rax` and the remainder in `rdx`. `mul` multiplies `rax` by a word, and puts the low half of the product in `rax` and the high half in
`rdx`. Both have one operand in `rax`, and both give two results, one in each of these registers. So they are one instruction here, `pair`, and [`Paired`](../../lib/native/machine/divide.hthr) says which one:

| | the result in `rax` | the result in `rdx` | needs |
| --- | --- | --- | --- |
| `divide(sign, wide)` | the quotient | the remainder | the divisor isn't zero, and it isn't the smallest number divided by -1 |
| `product` | the low half | the high half | nothing |

In the word code the registers are hidden: `w9 := the second result of w6 and w7`. They appear when places are assigned, and everything there is proved once for both:

- *The meaning.* `quotient_right` and `remainder_right` say that the processor gives the `udiv`, `sdiv`, `urem` and `srem` of the
  language. The upper half of the dividend is set in the same step, to zeros or to copies of the sign, and `quotient_fits` shows that the processor doesn't stop with an error. `upper_half` says that the upper
  half of the product is its quotient by 2⁶⁴, which is how the operation `high_product` is defined.
- *The places.* `assign` asks for the first operand in `rax`, and then **forgets** what was in the register that the result isn't in (`dropped`). If a word was only there and is needed later, a later test
  fails. So the plan must have moved it away before, and this needs no rule of its own.
- *Narrow words.* For a division, 8 and 16 bits are made 32 bits long first, and the low part of the result is proved right. A narrow product needs no high half: it fits in a longer word.

With `high_product`, `x / 10` on `u64` is four instructions and no division. The optimizer [finds it](#small-pieces):

```
movabs rcx, 0xcccccccccccccccd
mov    rax, rdi
mul    rcx
shr    rdx, 3
```

A program can also ask for it by name: `Native::high_half(x, y)`. When it wants both halves, as arithmetic on long numbers does, that is an `imul` and a `mul` today, although `mul` gives both. One operation
with two results would save the `imul`.

Counting on `rdx` to be free is how the plan went wrong at first: it moved a word to a register whose own word had just been copied to `rax`, which the division was about to use up.
The test refused it. That is what the test is for.

### A sum in another register

`x + 5` puts its result over `x`, so if `x` is needed again, there would be a copy first. `lea` adds a constant to one register and puts the sum in another. So a constant that is added to or taken from a whole word asks
for no particular place (`far_sum`), and which instruction it is depends on what the plan does: `add` if the place is the same, and otherwise `lea`. `emit_right` holds for both. *Not done:* a sum of two words in a third
register, and sums of 32 bits, for which `lea` clears the upper half as `add` does.

### Counting bits

The base processors have `bsf` and `bsr`, which find the lowest and the highest one of a word. They have nothing that counts ones. So each of these
operations becomes a fixed sequence of simpler ones, on the word made 64 bits long. For `x.clz()` with 32 bits:

```
w1 := x, made longer      w2 := bsr w1, or 63 if w1 is 0      w3 := w2 xor 31
```

If the highest one is bit `r`, there are `31 - r` zeros above it, and that is `r xor 31`. For the word 0 the answer has to be 32, and `63 xor 31` is 32. No jump is needed for that, because `bsr` leaves its
destination alone when the word is 0. The model has this as a fact. AMD's manual says so, and Intel's newer ones too, [according to LLVM](https://lists.llvm.org/pipermail/llvm-commits/Week-of-Mon-20250120/1549914.html), which relies on it.
We always scan 64 bits, since a scan of 32 bits that are 0 clears the upper half on some older processors and not on others. `x.ctz()` is `bsf`, with 32 over a word 0.

`x.popcount()` is the usual twelve instructions: every pair of bits becomes the number of its ones, then every half byte, then every byte, and a product adds up the eight bytes.
With `popcnt` it would be one, on a [newer target](#the-target).

*What is general here.* A sequence is data: a list of operations whose words are numbered from 0, which is the input. One theorem, `sequence_right`, says that a routine that runs it gets what the
list says, wherever its words are. So the next operation without an instruction of its own costs a list and a proof about numbers, and nothing about routines or processors. For the ones these proofs are:
`bv_decide` for each byte of the word, all 256 values of a byte by evaluation, and a sum of eight small numbers.

### Tables of constants

```heather
fn odds → List<u16> { [1, 3, 5, 7, 65535] }
fn odd(i: u64, small: i.toNat() < 5) → u16 { odds()[i] }
```

```
0:   01 00  03 00  05 00  07 00  ff ff  and 6 bytes to fill up
16:  lea   rax, [rip - 23]          the address of the table: byte 0
23:  movzx eax, word [rax + 2*rdi]
27:  ret
```

The tables of all routines of a program are one list of bytes in front of the code. Each starts at a multiple of 16, and two equal ones are there once. They come first so that
everyone knows where they are before there is any code. After the code, a routine's bytes would depend on how long all others are, and one more function in a file would change every one that uses a table.

This is what the stages know:

- **Descriptions.** A table is a buffer like any other: a pointer, a length that is a constant, and an area. **Area 0 is for the program's constants**, and the buffers of the parameters count from 1. So loads from a table, tables as arguments of
  calls and tables as results all work, and there is no theorem about any of these.
- **Nothing can write to area 0, because it is code.** The thread's rights say that no byte is both code and writable (`Rights::Sound`). So "the constants are still there" (`Stocked`) holds after every store and every call, by one short theorem, `stocked_later`.
- **The address is a third kind of step**, `address(d, k)`, next to instructions and calls. It isn't a function of the words and the memory, since it depends on where the program lies, as calls do. In bytes it is a `lea` with the distance from the next instruction.
  The place of the table and the start of the routine are known beforehand, so there is nothing to go round in circles about.
- **The bytes.** `constant_lies` says that if the bytes of a table are found among the constants, then the words read from there are the table's. `find_bytes` looks for them, `find_right` says what a found place means, and `constants_there` that every table of the program is found.

Whoever calls the function promises two things more: that the thread may *read* these bytes, not only run them, and that memory has them. With Linux's loader both hold for everything in a program's code.

A table is part of the code's section and not of one for data. That saves the object file a relocation, and costs a line of the instruction cache where the two meet.

*A table can't be changed.* `let mut ys = odds(); ys[1] := x;` wants a new buffer with these words, and there is no place for one until functions can have buffers of their own (§19, question 8). `heather build` says "it writes to a table of constants".

`crc32` over 3,000 buffers of random length gave what a loop over the bits in C gives.

### A program that is refused

```heather
fn first_replaced(xs: List<u8>, some: 0 < len(xs)) → Pair<u8, List<u8>> {
    let mut ys = xs;
    ys[0] := 1;
    (xs[0], ys)
}
```

As a function this is fine: `xs` and `ys` are two lists. In memory there is one buffer, and after the store the old first word is gone. So `xs` has an old
version, its description is `gone`, and the test fails. This is the right answer, as the bytes would have returned something wrong. Loading `xs[0]` before the
store makes it compile. Copying the buffer would as well, and a compiler shouldn't do that without being asked. Once ownership is checked (§13), the language refuses such a
program before it gets here, and names the line.

**Versions belong to ways, not to lines.** In

```heather
if ahead { a[j] := a[j - 1]; go on } else { stop }
```

the code for `stop` comes after the store in the listing, but no way leads from one to the other. So for each label, the compiler keeps the areas that may have changed *on the
way there* (`Marks`), or that no way leads there. Code after a block starts with what may have changed on the ways to it. `Lands` promises this of the label that the code gets to.

### Buffers that may be the same

```heather
fn first_of(xs, ys: List<u8>, n: u64) → u8 {
    let zs := if n == 0 { ys } else { xs };
    if h: 0 < len(zs) { zs[0] } else { 0 }
}
```

Which buffer `zs` is depends on `n`. In the bytes that is nothing special: a pointer and a length arrive in two registers, on one way from `xs` and on the other from `ys`. Only the compiler, which counts buffers to know
what a store changes, has to say something new. So **each buffer that comes to a label gets a number of its own there**, with two lists ([names.hthr](../../lib/native/machine/names.hthr)):

| At the label behind the `if` | Number | May be (`near`) | May be the same as these beside it (`twins`) |
| --- | --- | --- | --- |
| `xs` | 1 | | |
| `ys` | 2 | | |
| `zs` | 3 | 1, 2 | |

- *A store* through `zs` makes old what may be the same buffer: 1, 2 and 3. A store through `xs` makes 1 and 3 old, and `ys` stays.
- *A loop* is a label, too. In `(a, b) := (b, a)` the two buffers at the start of a round may each be either one from outside. They aren't twins, as each way there sends two different ones.
  So a store to `a` in the loop leaves `b` as it is. Merge sort, which writes from one buffer to the other and swaps them, needs this.
- *A call* gives new numbers to the buffers that come back. Which ones they may be is in the callee's summary, in the callee's numbers, and the caller puts its own in their place.
- *Recursion* starts from nothing: a routine that nobody has looked at counts as one that never returns. Each round adds the ways to return that it finds, until nothing changes.

*What is proved.* While the program runs, each number means one of the caller's buffers, and which one is a function that the proof carries and the compiler never sees. The lists only have to allow it (`names_fit`), and
that holds at every jump ([`agrees`](#every-test-that-can-still-say-no)). If two numbers aren't in each other's lists, they mean different buffers, so a store to one leaves the other. `renamed.hthr` has the theorems.

*What is lost.* The lists speak about each buffer, and not about which way was taken. After `let zs := if b { xs } else { ys }`, a store to `zs` makes `xs` old also where a second test of `b` would show that it can't be `xs`.

### Calls

```heather
fn mix(a, b: u64) → u64 { (a * b) ⊕ (a + b) }

fn twice(a, b: u64) → u64 { let c = mix(a, b); mix(c, c - a) }

theorem twice_right(a, b: u64): Answers(compile_native(Target::usual, usual_rules, [part(twice::native()), part(mix::native())]), 0, twice::native().routine, (a, (b, ())), Inl((twice(a, b), ())))
```

`mix` and `twice` lie one after the other in the bytes. The `0` is how many words of stack the calls need: `mix` is [tiny](#tiny-routines), so its code stands in `twice`. For a larger one it would be a word for the address that it returns to, and its slots.

The three languages needed nothing new for this. A call is an instruction, and what an instruction does is a relation, so it may be "whatever the callee's theorem says".

- **In words**, `w7, w8 := call f(w1, w2)`. Its meaning is an assumption `D` about routines, the same one that the reader's language has in `Goes(D, …)`. A routine that can
  return in several ways leaves the number of the way in a word more, and tests follow.
- **Buffers across a call.** Before anything else, the compiler makes a *summary* of each routine: which of its buffers it writes to, and [which ones](#buffers-that-may-be-the-same) each buffer that it gives back may be. The caller then knows
  that the buffers written to have a new version, and that all others are as before. Two buffers in one call must be different ones if either is written to. For routines that call each other, the summaries are made in rounds, until they stay the same.
  This needs no proof either: the test of each routine's code looks at its summary, too.
- **In places**, the arguments must be where the callee's convention wants them, and afterwards every place that it doesn't keep is forgotten, as division does with `rdx`. The plan moves words that are needed later to the stack before the call.
- **In lines**, `call` with a distance. The lengths of all routines are known before their distances are, since a call always has 5 bytes.

**How deep calls go decides how much stack they need.** The theorem goes by the depth. A call that is one level less deep has been proved already, and that is the meaning of the `call` instruction. For each level a routine needs
its own slots and one word for the address to return to. `room` takes the largest of what the routines that are called need:

```heather
theorem fibonacci_room(depth: Nat): room(…, depth)(fibonacci) = 3 * depth
```

That is two slots and the address to return to. `fibonacci` calls itself for `n - 1`, and `n - 2` is [the next round of a loop](#a-call-of-itself-at-the-end).

- **Without recursion**, `room` is one number for the program, and `native_answers` doesn't mention the depth. `no_recursion` is the test for it: neither the routine nor one that it gets to can come back to itself.
- **With recursion** it grows with the depth, and the depth depends on the arguments. `compiled_right` says it for each depth. Whoever starts the program must give it that much stack, or show that the depth is small. A processor
  wouldn't tell us: it only stops at a page that isn't there.

**The caller's and the callee's view of one stack.** The callee has everything below its return address, down to what it needs. For the caller this is the room under its own slots. So `Frame`
has a part `under`, which the routine never uses itself, and the callee gets a frame of its own inside it. The buffers of the callee are the caller's, with the rights that the caller has.

#### Arguments and results on the stack

C's convention has six registers for arguments, and a buffer takes two. So a function of four lists has two words more, and these go to the stack. This is what lies there during the call of a routine with `n` slots:

| Slot, as the callee counts | Slot, as the caller counts | What is there |
| --- | --- | --- |
| 0 to n − 1 | | the callee's own words |
| n | | the address to return to |
| n + 1, n + 2, … | 0, 1, … | the arguments from the seventh word on |

There is no new kind of place for them. The two frames overlap: the caller's first slots are also the callee's last ones, and `slots_meet` says that both mean the same bytes. For the caller, "argument 7 goes to slot 0" is a move as any other,
and the callee finds a word in slot n + 1 at the start as it finds one in `rdi`. It may write there, too, as in C. So the caller forgets what was in these slots, as it does for the registers that a call doesn't keep.

**The return address is a word that must be there again at the end**, in slot n, just as the old value of `rbx` must be in `rbx` again. So it needs no proof of its own that nothing has written over it. It used to: the return address was outside
the frame, and every buffer had to be apart from it. That is gone, and the theorem about one routine asks for less than before.

The convention is still data. `system_v(words, ways)` lists the places, registers or slots, and `over` is how many of the caller's slots they take. `from_inside(n, v)` is the same convention as the callee sees it. A convention for our own routines may have more
registers, or fewer.

The plan has to know where the arguments are before it has chosen how many slots it needs, and they are above those slots. So it is made for a routine with very many slots, and afterwards the places above the ones in use move down (`lowered`). That is part of the guess, and the test sees only the result.

Functions of 8 to 11 words that call each other in a loop, with arguments that go from stack to stack in another order, were compared with C for 20,000 random inputs each, compiled with and without optimization.

**Results go the same way back.** Eight or nine words of them are in registers. The others are in the caller's first slots, where its arguments were:

```heather
struct Ten { a: u64, b: u64, …, j: u64 }
fn spread(x, y: u64) → Ten { … }                      // the last two words go to slots n + 1 and n + 2
fn gather(x, y: u64) → u64 { let t := spread(x, y); t.a + 2 * t.b + … + 10 * t.j }     // and are in slots 0 and 1 here
```

`over` is the larger one of both counts. Register 0 is on the way from slot to slot, and says which way the routine returned, so no result is in it then. C has no results of this kind. It can call `gather`, and `gather` calls `spread`.
This was a reason to refuse a program until 24 December 2026.

*What it costs.* A word that lives across a call goes to the stack each time, where a register that the callee keeps would sometimes be better (`rbx`, say). In a loop the plan
[takes such a register](#words-in-a-loop), and elsewhere not yet.

`fibonacci`, `side` (several results, several ways to call itself), `add_up`, `twice` and two callers were run from C against the same functions there, 200,000 times for `twice`, with all kept registers compared. There was no difference.

#### System calls

*Built for writing, reading, and more memory (2026-12-24).* A program that writes to a file makes a system call. The first idea was an operation for it, with a case in every stage. It takes less: **a system call is a routine.**

```heather
fn send_all(out: Out, t: List<u8>) → Out   // calls the routine `write`, in a loop
```

`write` is a routine like `mix`, but its code isn't compiled. It is written by hand. One proof does for every call of this shape, some numbers, `syscall` and `ret` (`call_serves` in `machine/given_right`):

```
write:  mov  edi, 1        the output. The errors are 2
        mov  eax, 1        the number of the call
        syscall
        ret
```

What each part of the compiler knows of it is what it knows of any routine:

| | For `write` | Why nothing new is needed |
| --- | --- | --- |
| Its [convention](#calls) | the pointer comes in `rsi` and the length in `rdx`, where Linux wants them, and the answer goes back in `rax`. Every register is kept but `rax`, `rcx`, `rdi` and `r11` | a convention is an argument of the compiler, and each routine has its own |
| What it does | `write(out, t)` returns `Thing::ask(out, Request::write(1, t))`: the next answer, and the output afterwards | a routine is a relation between arguments and results, and may have several results |
| Which buffers it changes | none for `write`, and the one that it fills for `read` | that is its summary |

So each system call is one more routine with a small proof, and the compiler doesn't change with it. It costs a `call` and a `ret`, next to some hundred cycles in the kernel. An operation could be added later for that, with the same meaning.

**The output is a value that takes no register.** Its type is `Ty::thing`, and its value is a list of the answers that are still to come and a list of the calls made so far, as in
[section 14 of the outside world](../language/outside-world-design.md). What a buffer has in memory, a thing has in a part of the state that isn't on the processor: the state of the proofs has a `world` beside the bytes, and no instruction changes it.

*Old values are refused*, with what is there for buffers. Every buffer has a number, and a store gives the number a new version. Number 0 is for the constants of the program. The next few are for the things: 1 is the output, 2 the input, and so on. The
parameters of a routine come after them. So a call that writes to the output changes number 1, and what follows from that at labels, in loops and for callers isn't new.

**In the proofs, every call has an answer.** After the last answer in the list comes the same one for ever. So every way through the code has an end, and the proofs of the stages say, as before, that the thread gets there. They say it with
`Walk`: the thread gets somewhere by itself (`Eventually`) or makes a call, and goes on with the next answer. A part of a program without system calls has `asks = false`, and for it a `Walk` is an `Eventually` (`Walk::silent`). That is how the C functions
keep the statement that they have.

A real run may have no answer yet, and that is said once, at the end, for whole programs. [`Proceeds`](../../lib/x86/Thread/Proceeds.hthr) is what the theorems about runs start from, and it stops at a call without an answer. It needs there that the calls made
so far, with this one, are the first ones of those that the program makes. They are: the `Walk` goes on from there to its end, and each call only adds to the list.

For example, take `out.send_all(b"Hello!\n")` with the answers `[3]`. The meaning is a run with the calls `Hello!\n`, `lo!\n` and so on, where every answer after the first is the fixed one. The real run makes the first call, gets 3, makes the second, and is
there. Its two calls are the first two of the meaning, which is all that can be said of a run that isn't over.

**How the pieces meet.** [`given`](../../lib/native/given.hthr) is the list of these routines: a name, the types, and what the routine returns. A program calls one without having its code. So the meaning of a call has two cases: what the routine's code does if the program
has it (`Some(c)`), and otherwise what `given` says. No program gives them another meaning, since the list is fixed. The names are 1 to 5, and the other routines have digests as names, which are far larger.

`compile` puts the code of the ones that the program calls behind its own routines, and says in the layout that the program asks (`Layout.asks`). A caller of such a program has to allow it. The theorem about all calls, `serves_to`, goes by how deep they are. At the bottom it needs one thing of each routine
that is called, `CanCall`, and that comes from the compiled code or from `given_right`.

```heather
theorem sends_right(out: Thing, text: List<BitVec(8)>):   // examples/asks: `text` is sent twice
    Answers(compile_native(…, [two_sends]), …, two_sends.f, (out, (text, ())), both_sent(out, text))
```

This goes from `Thing::ask` to the bytes. The two answers and the output after the second call are in `both_sent`.

*Refused:* a function for C that makes a system call. C would get a number that doesn't depend on the arguments alone, and the statement about such functions has no place for that. An object file tests it for each routine (`calls_quiet`).

#### More memory while the program runs

*Built on 2026-12-24.* What a routine may touch as a buffer is fixed when it is called. The memory that Linux gives a program gets longer while it runs. So it is no buffer. A program is lent it, like its output: `Lent::memory`, with the value
[`Space`](../../lib/std/memory/space.hthr), which is the words that are there and what Linux still answers. It takes no register, since it always starts at the same address, 2^36.

| | What it is | Where |
| --- | --- | --- |
| **Asking** | a third system call, `LinuxCall::more`. A program may only ask for whole words right behind those that it has. For any other request the call has no meaning, so no program with a theorem can make it | [`given`](../../lib/native/given.hthr), and the proof in `machine/given_right` and `machine/grown` |
| **Using** | a routine that works on buffers gets a **second entrance**. There it takes parts of this memory for them | [`entrance`](../../lib/native/entrance.hthr), and the proof in `machine/entrance` and `machine/entrance_parts` |

*Several parts at once since 2026-12-25.* For each parameter of the routine the entrance says how it comes:

| `ComesAs` | The caller has | The routine gets |
| --- | --- | --- |
| `memory_part(w8, false)` | an address in this memory, and a number of bytes | a buffer that it only reads |
| `memory_part(w8, true)` | the same | a buffer that it changes. It comes back, and then the memory has other bytes there |
| `it_is(t)` | a word, a bit, or a buffer that lies elsewhere, such as the page of a file | the same thing |

*Example:* [`halves`](../../lib/native/examples/parts_of_memory.hthr) reads one list and writes two others. `halves_run` is a call of it on three parts of the memory.

The address is the first item's number times its width, plus the start of the memory. The caller works that out, since there it can be combined with what it did before. So the entrance itself is one jump of 5 bytes, and needs no stack.
It is the same code behind it, so a loop over such a part is as fast as over any buffer. The routine doesn't know where its buffers lie. All that it proved about buffers holds, since for as long as it runs the parts *are* buffers: the thread has the right to this memory, and to nothing else that it didn't have before
(`Walk::on_part`).

A caller has to show three things (`ThroughAs`):

- **Each part is there** (`Part_in`).
- **A part that changes overlaps no other one** (`All_apart`). Two that are only read may. Parts that lie one behind the other never do, which is one step for each and not one for each two (`apart_in_order`).
- **What comes back is at least as long as its part.** It can't be longer, and nobody has to show that: a buffer lies in its room, so the machine proof knows it (`no_longer`).

What comes back is written to its part and to nothing behind it. So each other run of items in the memory is as it was, also one of another width: a list of bytes beside a table of `u16` ([`run_elsewhere`](../../lib/native/runs_apart.hthr)).

**In the proofs,** the rights of a thread can grow (`Rights::having` in `lib/x86/Thread/More`): `World.given` has the ranges that Linux said yes to. Whatever holds with fewer rights holds with more, so nothing that was proved about code without memory changed.

**In a file** the entrances stand after the system calls and before the program's routines, so where each one is is known before there is any code. `heather build` finds them in the code of the routines (`Contents.entrances` in `lib/native/object/placed`).

*What is missing:* a call of an entrance is written by hand, ten lines each ([`growing`](../../lib/native/growing.hthr)). [The reader could write them](../../issues/reader-calls-a-part-of-the-memory.md).

#### Copying

*Built (2026-12-24, question 170)*, in [`Programs/CopyOver`](../../lib/x86/Thread/Programs/CopyOver.hthr), [`machine/copy_right`](../../lib/native/machine/copy_right.hthr) and [`copies`](../../lib/native/copies.hthr). A program that copies bytes calls the library:

```heather
fn over(to, from: List<u8>) → List<u8> { copy_over(to, from) }   // std::data::list::copied
```

`copy_over` copies as many bytes as both lists have, and leaves the rest of `to` as it was. So it needs no precondition, and no program is refused because of one. `to` is changed in its place. It becomes a call of these bytes:

```asm
mov  rax, rdi      ; the buffer comes back
cmp  rcx, rdx
cmova rcx, rdx     ; the shorter length
cld                ; only here (see "The direction flag")
rep movsb
ret
```

The compiler doesn't make this code. It is a given routine, as the system calls are, with two differences: it doesn't ask the outside world, so a function for C may call it, and its theorem speaks of memory. What a caller knows of it is what it knows of each routine: where the words go, which registers stay, and that the first buffer
changes and comes back. So the choice of registers, the test for separate buffers and the theorem about whole programs have no case for it.

| What it asks | Who gives it |
| --- | --- |
| `to` and `from` have no byte in common | the plan of the caller, or the test at the border to C |
| the thread may read and write there | `Areas`, as for every call |
| the return address isn't in `to` | the same |

`copy_over` itself has code in the compiler's language, one `Code::call` written by hand with its proof (`copy_over::native`). It is registered, so the reader calls it like any function with code, and needed no change.

An object file has the code of `copy` once, after the tables of constants and before the routines (`Contents.given`). There its place is known before any routine is compiled, and the distance in a `call` needs that.

In the race the program `copy` takes 0.02 cycles for a byte with 16 KB, as gcc's `memcpy` does. A loop that copies byte by byte takes 0.7. To find such a loop and call `copy` is the optimizer's part ([issue](../../issues/optimizer-loop-that-copies.md)). It can send a call of `Given::routine(Given::copy)`.

*Open:* `copy_over` for words that are wider than a byte, and `fill` (`rep stosb`), which would be one more given routine.

**How `read` makes these calls.** [`Output` and `Errors`](../../lib/std/world/output.hthr) are types of their own, each with a `Thing` inside. So the type says which one it is, and nothing has to be known about the number of a file when the program runs.
`read` knows two things about them: such a value has the type `Ty::thing(…)`, and it can't be made or put into a choice, since no operation gives one. It knows nothing about system calls. [`lent`](../../lib/native/lent.hthr) has the code of `Output::write`, written by hand
with its proof and registered like any other `Native`, and all else is made from it: `out.send(t)` is `Answer::of(out.write(t))`. One more system call is one more function in that file.

```heather
fn greet<F: Send>(out: &mut F) { let _ := out.send(b"Hello!\n"); }

fn main(out: &mut Output) { greet(&mut out) }       // a call of `write`
```

#### A whole program

*Built (2026-12-24)*, in [`machine/main`](../../lib/native/machine/main.hthr) and [`whole`](../../lib/native/whole.hthr). Linux doesn't call a program. It starts a thread at one address, with the stack full of arguments. So a whole program has a few instructions
of its own in front:

```
mov  edi, 0x10000000       where its memory is, if it has some
mov  esi, 4096             and how many words
call main
movzx edi, al              the exit status, or `xor edi, edi` if `main` returns none
mov  eax, 231              the number of `exit_group`
syscall
```

`Standalone` says what such a program is: its routines, which one is `main`, what memory it has (`Room`), which things of the outside it is lent, and whether it returns the exit status. `main` is an ordinary function from the things before to the things afterwards. What was in the memory at first isn't known, so the theorem
about `main` has to hold for whatever is in it (`Standalone::Does`). `ok` tests the program, also that nothing in it calls itself. So the stack that it takes is one number for all runs.

*The memory* is a row of words at a fixed address. It is a part of the file that has only a size: Linux makes it, all zeros, before the first instruction ([`room`](../../lib/native/machine/room.hthr)). It has nothing to do with the stack, so it can be up to 32 GiB, and it is where a program has its [heap](program-memory.md), if that is a fixed room.

*The proof comes in pieces.* `Compiles(code, parts)` is all that the theorem has to know of the code, and there are two ways to prove it. `native_compiles` lets the kernel make the whole program at once, which is fine for `hello`. `pieces_compile` ([`object/program`](../../lib/native/object/program.hthr)) puts it together from routines
that each have a theorem of their own, as in an [object file](#12-the-bytes-in-the-file). Only the last test looks at all of them, and it compares bytes. So a program can be as large as it likes, as long as no single routine takes more than one proof may. *Example:* the program with a [growing list](program-memory.md) has 13 routines, and one proof of it took 218 million steps, where 100 million are allowed.

`heather build main.hthr` writes such a program from its source, with this proof (`crates/k1-cli/src/build/native/program.rs`). `Standalone::Made` is the theorem about the file, and [`hello`](../../lib/native/examples/hello.hthr) shows the steps in one place. *Example:* `fn main() → u8 { 42 }` ends with 42.

The smallest program that reads is a `cat` from its input to its output, [`examples/pass`](../../lib/native/examples/pass.hthr). It is an ordinary loop, and there are two theorems about it:

```heather
fn pass<R: Read>(input: &mut R, out: &mut Output) → Result<Unit, Error> {
    for piece in &mut input {
        out.write(piece?)?;
    }
    Ok(())
}
theorem pass_right: pass_program.Does(pass_main)      // the program does what the function says
theorem pass_on_machine(…, did: started.Did(calls, u)): started.Next(World::Planned(pass_program.plan(pass_main)), calls, u)
```

The second says: Linux started the file, whatever the arguments, and the program has made the calls `calls` by now. Then the next thing that it does is what the function says for the answers that it got.

*An input has a page.* The bytes that come need a place, and `StandardInput` ([`input`](../../lib/std/world/input.hthr)) has one for 4096 of them. Each `receive` fills it anew, and the piece that it gives is the first part of it, so nothing is copied. The page is a part of the program's own memory, and that is zeros when `main` begins: the file says so, Linux does it (`Linux::Begins`), and the theorem about the start hands it on (`Filled`).
So `heather build` puts a function in front of `main` that only makes the `Input` from the page. A `cat` has 983 bytes.

*That the memory is zeros* is also what a program with a heap needs. It can run out, and where that happens may depend on what is in its room. With zeros in it, it does one thing, and that is its `main` (`Standalone::Does`). Nothing is lost by this: a program that does the same for any memory does it for zeros, and what is proved of the file is as before.

*A loop over what comes.* `for piece in &mut input { … }` is a loop over the list of all pieces that will come, and afterwards `input` is what is left. No program has that list. [`source_in_turns`](../../lib/native/forms.hthr) proves that asking for one piece at a time gives the same loop and the same input afterwards, and it is registered as a pair: `(the loop, the input afterwards) == one loop that gives both`. The reader computes both when it comes to the first.

*A loop over what comes that can be left,* with `piece?`, `break` or `return`, is another one, `Source::until` in [`source`](../../lib/std/core/source.hthr). It asks for one after the other as it stands, so the reader needs no theorem for it. What it doesn't ask for is still in `input`.

*Files by name.* A program is lent a [`StandardDisk`](../../lib/std/world/disk.hthr): what Linux will answer, and one page. `open` puts the name into the page, with a zero behind it, and an opened file takes the page along for what comes, and the answers too. `close` brings both back. So nothing has to say that two files are apart: a second `open` would need the page as it was before, and that is refused as for any buffer. The three calls behind it are in [`files`](../../lib/native/files.hthr). Each tests what Linux would be told, and answers `EINVAL` itself if that makes no sense, such as closing a file below 3 (`LinuxCall::allowed`).

*Routines that the library has* ([`routines`](../../lib/native/routines.hthr)). `Output::write` has two loops, one for a text that Linux takes in parts and one for signals. Every place that writes calls one routine for it, so a program with ten messages has these loops once.

*A `return` out of a loop* gives a choice in a choice: whether the loop goes on, and whether the function does. In a function that is lent a thing, the inner choice has that thing in it, and no register holds one. So the reader moves the match on it into the arms of the match that makes it: `match (match x { p => a, q => b }) { … }` becomes `match x { p => match a { … }, q => match b { … } }`, and each way out goes at once where it leads. The equation has one `Refl()` for each arm (`inward` in `read/choice.rs`). [Out of two loops](../../issues/native-return-out-of-two-loops.md) that isn't enough. It is the same for `disk.open(name)`, which gives a file or an error, and the disk: `(match x { p => (a, s), q => (b, t) }).fst` is `match x { p => a, q => b }`.

*A part of a buffer.* `read` says how many bytes came, and the next `write` sends that many. For that there are two operations, `prefix` (the first `n`) and `suffix` (all but the first `n`). They make no new buffer: the part has the number and the version of the whole one, so a store
into the whole one makes the part old. Both are allowed only if `n` is at most the length. So `prefix` is no instruction at all, since `n` is the new length, and `suffix` is an addition and a subtraction, with a shift before them if the items are wider than a byte ([`part_of_buffer`](../../lib/native/machine/part_of_buffer.hthr)).

In Heather these are `take(xs, n)` and `drop(xs, n)`, with a test in front unless it's known that `n` is at most the length. *Example:* the rest of a text after Linux took `n` bytes is `drop(t, n.toNat())`.

*An answer is a word.* `Answer::did(n)` has the word that Linux gave, and so has `Error`. So a program can compute with both: `Answer::failed(why) => BitVec::resize(why.number, 8)` ends it with the number of the error.

*A text to its end.* Linux may take a part of a text, and a signal can come first. `File::send_all` deals with both and calls itself after each. [`sending`](../../lib/native/sending.hthr) proves that it is two loops, one inside the other, and the reader reads those in its place. So it needs no stack.

*The arguments of a program.* `fn main(args: List<Text>, out: &mut Output)` gets them, and `for a in args { … }` goes over them. Linux has put them on the stack: how many texts there are, then the address of each, and somewhere behind that the texts, each with a zero byte after it. The first one is the name of the program.

```
RSP       +8           +16           +24
2      →  "says"    →  "a"        →  0             says a
```

- **All of this is one ordinary buffer for the program,** with the address where it begins. [`arguments(from, stack)`](../../lib/native/arguments.hthr) is a function in Heather that says which list of texts these bytes are. The reader has equations for how many there are and for number `i`, so a loop over `args` counts, and `args[i]` is a part of the buffer. There is no new type and no new operation in the compiler, and nothing is copied.
- **Linux doesn't say how long the buffer is.** So 36 bytes of machine code in front of `main` look for the end of each text and keep the furthest one ([`last_text`](../../lib/native/machine/last_text.hthr)). They go over the arguments once.
- **The theorem speaks of what the program was started with:** `started.Next(World::Planned(whole.plan(main, command.words)), …)`. `command.words` has the name of the program first, and then its arguments. `main` is given the arguments, and its name stands in the line about an error.
- **That no argument has a zero byte in it is not told to `main`.** It is so for `command.words`, and `Linux::Begins` says it ([`Marked`](../../lib/x86/Thread/Start.hthr)). It also says that all texts end below address 2 ^ 47. Whoever needs one of these for a proof about a program has it there. In `main` it would be a proof as one more parameter, for something that hardly any program uses.

*A program that may fail.* `main` can return `Result<Unit, Error>`, or `Result<u8, Error>` with a status. Then what Linux starts is `main` with one call after it:

```heather
let answer := main(&mut out);
let status := errors.status_of(name, answer);      // 0, or a line on the errors and 1
```

- **`errors` is lent for this line,** also if `main` doesn't take it.
- **The line is the name, `why.text` and a newline,** as in every other program: `cat: no space left`, or `cat: error 104`. A program without memory of its own can't put such a text together, so [`tell`](../../lib/std/world/tell.hthr) sends it in pieces, and a number digit by digit. [`writes_error`](../../lib/std/world/tells.hthr) proves that the output is given `why.text`, for any `W: Write`.
- **The name is the one that the program was called by,** `cat` or `./cat`. It is on the stack in front of the arguments. So a program that can fail looks at the stack too, also if `main` doesn't take `args`.

**What is left.** An output with a buffer, texts that are joined, and room for more than one page ([in this order](../../issues/executables-without-a-linker.md)). A program that calls itself is refused, because no number says how much stack is enough for it. And the code around a call moves words that could stay where they are ([measured](../../issues/native-moves-around-given-calls.md)).

### What isn't compiled yet

`compile` says `ok = false` for these. For everything else, a plan that doesn't pass is a mistake in the allocator, not in the
program, and [doesn't matter](#every-test-that-can-still-say-no) for whether it compiles. All routines in
[examples](../../lib/native/examples) compile.

| Missing | What it needs |
| --- | --- |
| changing a table of constants | a buffer in the frame |

#### Every test that can still say no

The aim is that a program is refused only for something that its author can see. These are all the tests, and what each needs so that it is a theorem instead:

| The test | Who sees it | What it needs |
| --- | --- | --- |
| a store to a table of constants | the author, in the source | buffers in the frame, and then a copy that the author asks for |
| the table that an operation uses is among the program's, `find_bytes` | nobody | done: `constants_there` |
| an item of an old buffer is used, or a call that changes a buffer gets two that may be the same. The length of an old buffer is fine, since it can't change | the author, in the source | ownership (§13). Then a theorem: a program that keeps to it never needs a description that is `changed` |
| there are places for all arguments and results, `fits` | nobody | done: `needs_no_plan`. Those without a register are in the caller's first slots |
| code and frames below 2 GiB, and fewer than 2³² ways to return | the author | stays, as a condition on sizes |
| every routine that is called is given to `compile`, or is a system call | the author | stays |
| the plan for the registers passes, `assign` | nobody | done: `needs_no_plan`, below |
| the moves into a label's words are in order, `sorted_out` | nobody | done: `sent_sorted` |
| what goes to a label fits what is known there: which buffers it may be, and which have changed (`names_fit`) | nobody | done: `agrees`, below |
| the summaries of the routines have settled, `settle`, and each routine agrees with its own | nobody | done: `always_fits` |
| the convention names places that may be used, `of_regs` and `has_places` | nobody | done for C's convention: `has_code`. Another convention is tested once |
| a store goes to a buffer that the callers were told of, `may_through` | nobody | done: `agrees`. `see` used to report only what changes on the ways out of a routine. Now one label more, which no code goes to, hears of every store (`seen_ever`). So `endless` compiles, which fills a buffer and then never comes back |
| the encoder knows each instruction, and takes the bytes of our jumps for right, `well_encoded` | nobody | done: `program_good`, below. `compile` tests only that the program is below 2 GiB. The same test is still in the first lines of a whole program (`main_ok`) and in object files (`outcome`, `guarded`), where it can only fail for a size, too |

So what is left is up to the author: a table of constants, an old buffer, two buffers that may be the same, a routine that isn't given, and sizes. None of these refuses any of the examples.

**The translation agrees with the look ahead.** `see` runs before `select_code` and says which buffers go to each label, and which have changed on the way. The translation relies on that at every jump. It used to
test it there. Now `agrees` proves it for all code:

```heather
theorem agrees(sums, few, may, all, c: Code(outs, ts)): (n, k, names, ds, now, ways) → …
    → (select_code(sums, few, may, all, c)(n, k, names, ds, now, ways)).ok = true
    → All_welcome(outs, ways, see(sums, c)(ds, names, k))
    → Agreed(k, select_code(sums, few, may, all, c)(n, k, names, ds, now, ways), see(sums, c)(ds, names, k))
```

In words: if each label has room for what `see` said goes there, then what the translation sends there fits, and it changes nothing on the way that `see` didn't say. It is proved by recursion on the code, and
the numbers of the buffers, their versions and the labels outside can be anything. A `Picked` has two bits for this. `ok` is for what an author can see, and it is worked out. `fits` is for the agreement. Nobody works it
out when a program is compiled.

*A loop* needs what is true in every round, so `look_around` looks again until nothing new comes out. That a certain number of looks is enough would be a proof about counting. It isn't needed: if the looks run out,
each buffer may be any of them. That is less than could be known, and it is right for every loop. `settle` does the same for the summaries of routines that call each other. Neither has happened.

`has_code` puts the pieces together. For C's convention, with the one of each system call beside it, there are two things that can keep a routine from having code: its own code (`ok`), and a frame of 2 GiB.

**Every line has bytes.** The encoder looks for a form of each instruction and can find none, for example for a constant that is too large. An index did fail here once (`xs[3000000000]`). Now the checks of an
instruction ask for what its bytes need: constants of 32 bits, and an operation on two vector registers that the processor has. `ins_there` says that this is enough, for each instruction, width and register. It holds
for registers, constants and distances that nobody knows yet, since a form is tested without looking at them. `program_good` takes this to whole programs:

- A jump, a call and the address of a constant have a distance of 32 bits, and in a program below 2 GiB no distance is longer (`from_to_near`). The bytes that we write for them are among those of the encoder.
- The layout adds nothing but such jumps, so what holds of each instruction of a flow holds of each line (`flow_good`).
- Code with a plan passes the checks because `assign` made them. Code with every word in a slot always passes them (`slots_there`).

The proof is in [`Native::Bytes`](../../lib/native/machine/program_there.hthr). `compile` used to run the encoder over the whole program for this. It now compares one number.

**A plan can never fail**, because none is needed. `in_slots` makes code without any choice: each word has a slot of its own, an instruction takes its operands to the registers 0
to 3, computes there, and puts the result back.

```
w7 := w4 + w6      mov rax, [slot 4];  mov rcx, [slot 6];  add eax, ecx;  mov [slot 7], rax
```

Moves of several words at once go through a second row of slots, so it doesn't matter which one reads what another one writes. The theorem `in_slots_right` has the same form as `assign_right`, with one
difference: there is no test of the code in it. Its proof is short because the invariant is one line, "the word `k` is in slot `k`", counted from the first slot that calls don't use for arguments.

`finish_with` takes the plan if it passes, and this code otherwise. So the registers are no reason to refuse a routine, and that is a theorem (`needs_no_plan`):

```heather
theorem needs_no_plan(p: Planned, params: List<Ty>, ways: Ways(), picked: Picked, chosen: picked.ok = true):
    (finish_with(usual_convention, p, system_v(…, ways), params, ways, picked)).ok = true
```

It holds for every `p`, so also for a plan that comes from elsewhere and is nonsense, and for any number of arguments and results.

No example needs this code: all their plans pass. *It wasn't always so.* A call with sixteen different constants had no plan that passed until 2026-12-25: each constant took a register, and the
sixteenth one took the register of another. The call had 131 instructions, and has 31 since then ([many_arguments.hthr](../../lib/native/examples/many_arguments.hthr)). A constant that a call
wants on the stack goes straight to its slot now, through one register. Nobody was told, because the program was right all the time
([a-lost-plan-is-silent](../../issues/a-lost-plan-is-silent.md)). To test this code, all of them were compiled with a plan that never passes. The same ones compile, `mix` has 157 bytes in place of
14, and `sum`, `memchr`, `memcmp`, `memcpy`, `lower_bound` and `sort` gave the right results in 200,000 calls from C.

*Why not prove that the planner is always right?* That would be a theorem about each clever thing that it does, and again after each change. This one is about code that never changes. A plan
that doesn't pass is still a mistake in the planner, but now it costs speed and not the program.

### Words in a loop

What happens in a loop happens in every round, so the plan looks at a whole loop before it chooses places for its first line. It asks two things of the code in it: how many words wait for their use at the busiest point, and
whether there is a call.

- **More words than registers.** A word that the loop never reads, and that is only needed after it, goes to a slot *before* the loop, and not in each round. One of these is what the caller has in `rbx`.
  Code that only runs when the loop is left can stand inside it, and what it reads isn't read by the loop.
- **A call in the loop.** The words that the loop reads and needs again after the call get registers that the callee keeps. What those held before goes to slots, again before the loop.
  If there are too few of them, a word that is the same in all rounds goes to a slot instead. It's stored once, and a round only reads it.
- **A division in the loop.** `div` and the long product use up `rax` and `rdx` and keep all others, so for the plan they are a call with other rules. A word that lives through one gets another register before the loop. So does one that gets its value from such a word at
  the end of a round, as `i` does from `i + 1`. *Example:* `for x in xs { s := (s * 31 + x) % m }` had 15 instructions in a round, four of them only to clear the two registers and fill them again. Now it has 11.
- **A shift by a word in the loop.** The count has to be in `rcx`, so all others stay out of it, and the count asks for it. If there are two counts, neither gets it, because one move for each shift is cheaper than three. `radix_sort` went from 142 instructions for a word to 106.

An instruction with two operands puts its result over one of them. If the first one is needed later, the result goes over the second one, for `add`, `and`, `or`, `xor` and `imul`. If both are, a sum of two whole words is one
`lea`, and only the rest is copied first. In `sha256_block` the three rules together took 84 instructions for a byte to 70, and gcc has 61.5.

In the inner loop of a matrix product, nothing is saved any more. With the change that reads each loop once, and `scripts/race` on one Xeon:

| | instructions before | after | cycles before | after |
| --- | --: | --: | --: | --: |
| `matmul_32`, for a product | 23.7 | 17.5 | 4.1 | 3.3 |
| `sha256_block`, for a byte | 117.6 | 106.9 | 19.3 | 17.9 |
| `base64`, for a byte | 18.7 | 16.7 | 2.7 | 2.5 |
| `insertion_sort` of 64 words, for a word | 474 | 443 | 89 | 86 |
| `merge`, for a word | 20.7 | 18.7 | 3.7 | 4.0 |

`merge` isn't slower because of its places. The same bytes took from 2.9 to 10.2 cycles, [depending on where they start](#where-a-routine-starts). The other programs are as they were.

All this is only in the plan, so no proof knows of it. A bad choice costs time and can't make the code wrong.

### A stored word that the next round reads

An Intel processor can hand a stored word to the load that reads it next, without the cache. It does so at once only if neither address has an index. Otherwise the load waits four cycles. One pass of bubble sort is such a loop: it stores the larger word at `i + 1`, and the next round reads it as `i`.

So the address is worked out first, for this load and this store:

```
lea  rcx, [rdi+4*rax]      in place of   mov  ecx, [rdi+4*rax]
mov  ecx, [rcx]
```

[`ahead.hthr`](../../lib/native/machine/ahead.hthr) finds these pairs before the code is chosen. It looks for a load at an index that is a parameter of the loop, and a store into the same buffer at an index that a jump back passes for that parameter. A store gives its buffer a new number, and so does a label,
so it follows the numbers back to the start of the round. In `levenshtein`, `row[j + 1] := …` and `ys[j]` look like a pair, and aren't one, since they are two buffers.

A `lea` costs an instruction. In a round of more than 20 instructions the word has arrived anyway, so nothing is changed there. `heapsort` has such a pair and stays as it was.

`choose_right` holds for both ways, whatever `ahead.hthr` says. So a wrong guess costs time and nothing else.

`bubble_pass` takes 1.67 cycles for a word and not 4.93. gcc's code takes 1.27, and rustc's 4.93. No other program of the race changes.

### What a store through a reference will need

The ownership design adds [operations on places](place-operations.md) and asks what machine code has to know of an address before a store to it is allowed. "It is one of these cells, and all of them are ours" is enough, if *cell* and *ours* say this:

- **A cell is a range of bytes**: the address and the number of bytes that the store writes. It doesn't wrap around the end of the addresses.
- **Ours means that the thread may write each of its bytes, and that none is in the routine's own frame**: not in its slots, and not in the return address. `CanWrite` is exactly this for buffers today. A cell in a frame, for a
  variable that a reference points to, will be a part of that frame which the slots leave free.

That the store then does the *right* thing needs a little more, and it depends on what `memory` is as a value. If it is bytes by address, a store is the same function in the language and on the machine, and nothing about cells is needed. This is what I would choose. If it
is a tree of things, the cells must also be apart from each other, or a store to one changes what another shows.

`memory` with its order is one area with versions, as they exist for buffers. It must be apart from the areas of buffers in the same routine that are written to. It is always apart from area 0.

### Where a routine starts

The same loop can take twice as long at another address. This is `sum` over 32 words, with 0 to 63 bytes in front of it. Its loop has 19 bytes:

| the loop lies | how many of the 64 starts | cycles for a word |
| --- | --: | --: |
| in one line of 64 bytes | 46 | 0.96 to 1.13 |
| across two | 18 | 1.79 to 2.14 |

The processor (an Intel Xeon, family 6, model 207) seems to read one line of decoded code in a cycle, so a loop in two lines takes two. I conclude that from the times, since the machine has no counters that would show it. With 1,024 words and more there is no difference any more. So it matters for loops that
start often and run for a few rounds, such as the inner one of a matrix product.

So the compiler leaves out up to 63 bytes in front of a routine, such that the fewest of its loops with up to 64 bytes lie across two lines ([`starts`](../../lib/native/machine/starts.hthr)). Nobody runs these bytes, and the code stays as it is. For the proof it is one number more
for each routine (`unused`), since all that it asks is that the routines don't overlap. The choice needs no proof. In the race, the starts that the rule prefers and all others, in cycles for an item:

| | by the rule | the others |
| --- | --: | --: |
| `matmul` | 1.34 | 2.23 |
| `utf8_valid` | 1.61 | 2.03 |
| `merge` | 2.35 | 2.86 |
| `insertion_sort` | 41.8 | 47.8 |
| each of the other 19 programs with short loops | | within 4%, which is noise |

A routine without a short loop has no gap. If its loops can't all have a good place at once, `nop`s between them would help. That isn't there.

### What blocks will need

[From `Vec` to memory](push-to-memory.md) gives the compiler one new thing, an owned block, and turns it into a buffer and words before any machine code is made. **No objection. For the first program nothing is missing here**: `take` and `give` are calls,
`write` is a store, `read` a load, and `part` is a `suffix` and a `prefix`. An owner is one word in a register, like any other. If it is given away, nobody reads that word again, so the plan needn't know what an owner is.

But the *form* of the code decides how fast it is. I looked at what the [primes](../../lib/std/memory/examples/primes/on_memory.hthr) become today, where the same was written by hand:

| | Today | What it can be |
| --- | --- | --- |
| a `push` that finds room | 21 instructions in the routine, and 18 around it for the call and to move words | 5 in place: compare, jump, `lea`, store, add |
| one item in a loop that sums a list | 8 for each round | 6 without the test, and 5 with `part` |

So, for the step that puts the heap in:

1. **`push` in place, and only `grow` as a routine.** The test and the store are shorter than the call. That is up to the library: `grow` is registered as native code, and `push` isn't.
2. **`read` and `write` as `load` and `store`, with what is known as their facts.** `Pages::word` tests `b + i < 512 * count` each time, since it knows nothing. `Has` knows it.
3. **`part` before a loop that only reads.** The address of the first item is then worked out once, and an item is `[p + 8*i]`. As the operation `suffix` with its fact this is a shift, an addition and a subtraction. With `drop`, which tests the length, it is a test and a jump more.
   In a loop that also writes, an item costs one `lea` more, because a part of a buffer is old after a store to the buffer. That is one cycle.
4. **One heap, always the same.** No `if` chooses between two, and every routine gives back the one that it got. Then its address and its length needn't be handed around at all: in a program they are numbers ([issue](../../issues/native-heap-at-a-known-place.md)). Today they and `count` take three of the six registers for arguments.
   `count` is the length again, so please don't hand it on beside the heap.
5. **"It ran out" as a second way to return** costs a comparison and a jump after each call that can run out. That is fine.

*Tried with today's compiler*, with the heap handed on by hand, and point 1 only: `for i in n { if v.len < v.room { store; … } else { v.push(…) } }`. This is the way of a round that finds room. The routine is only called for a larger block, and nothing in the round is saved or moved for that call.

```text
d00: cmp  r13b, 0             has it run out before?
     je   …
     cmp  r8, r9              len < room
     jae  …                   to the call of `push`
     lea  rcx, [r10 + r8]     the word in the heap
     cmp  rcx, r15            is it in the heap? Not needed with point 2
     jae  …
     mov  rdx, rbp
     imul rdx, rbp            i * i
     mov  [rsi + 8*rcx], rdx
     add  rbp, 1
     add  r8, 1
     cmp  rbp, r12
     jb   d00
```

500 squares were right in the memory afterwards. From 100 to 500 a push takes about 5 cycles, with three larger blocks among them. A heap of 16 pages takes about 6,000 cycles to set up, once.

**A heap that gets longer while the program runs** works ([more memory while the program runs](#more-memory-while-the-program-runs)). It is needed, since a program [asks Linux by default](program-memory.md). The proofs about machine code know of such memory already (`Areas.clear`, `Came_later`): it is a *thing* that a routine is lent, like its output. It starts at an address that is the same in every program, `Space::first`,
and Linux puts new pages behind the old ones or refuses. So it takes no register, and nobody hands on a pointer or a length. That is the best form for machine code. How code gets at it:

| | For | Costs | State |
| --- | --- | --- | --- |
| **an entrance** ([`entrance`](../../lib/native/entrance.hthr)): a routine for buffers works on parts of this memory | `take`, `give`, moving a list, a loop over a list | an address for each part and a jump, once for each call | **built.** `heather build` makes programs with it |
| **one word in place** | `v[i]`, and a `push` that finds room | `mov rax, [r + 8*i]`, with the start in `r` | **built.** [See below](#one-word-of-the-memory-from-linux) |

**Items that aren't as wide as the heap's words** [lie packed in them](push-to-memory.md#blocks-of-u8-u16-and-u32).

### Items of 1, 2 and 4 bytes in words

*Built (2026-12-25).* Reading or writing a byte of a packed block is one `mov`. *Example:* the loop in [`through_8`](../../lib/native/owning/examples/bytes_in_memory.hthr) fills a block of `u8`. A round has 12 instructions, where it had 29:

```text
before: the word is put together again            now

  shr, add, cmp, jae     is it there?              shr, add, cmp, jae     is it there?
  mov  r9, [rdi + 8*rcx]                           lea  r10, [rax + r9]   8*b + i
  and, shl, mov, shl, not, and    make a gap       mov, add               the value
  add, movzx, shl, or             fill it          mov  byte ptr [rdi + r10], r11b
  mov  [rdi + 8*r14], r9                           add, cmp, jb
  add, cmp, jb
```

Filling 4,000 bytes, with taking the block and giving it back, went from 1.95 ns a byte to 1.04.

There are two new operations for a buffer of words, and `peek` and `poke` have a width. All four count items from the start of the memory, so byte 3 of word 5 is item 43:

| Operation | Value |
| --- | --- |
| `load_item(w)`, `peek(w)` | `item_in(w, word, k)`: the word shifted down |
| `store_item(w)`, `poke(w)` | the words, with `with_item(w, word, k, x)` in place of `word` |

These are the functions with which [`packed.hthr`](../../lib/native/owning/packed.hthr) describes blocks. So no proof about blocks changed. Machine code has to show that the bytes are the same thing: [`item_bytes`](../../lib/native/machine/item_bytes.hthr) proves that a load of these bytes gives `item_in`, and that after a store of them the word is `with_item`.

*Where they come in:* [`item_places.hthr`](../../lib/native/owning/item_places.hthr) proves for both memories that `item_read` and `item_write` do the same as one of these, and registers that for the reader. Nobody writes anything for it. `write_a_byte` in [`optimized`](../../lib/native/examples/optimized.hthr) says that there is one store and no load. For it, a room of fixed size has at most 2^52 pages and not 2^53, so that the number of a byte fits in a word.

**A whole run of them is a buffer.** *Built (2026-12-25).* A routine that is written for a list of bytes works on a packed block in the memory from Linux, through its [second entrance](#more-memory-while-the-program-runs). *Example:* [`checked`](../../lib/native/examples/packed_run.hthr) goes over a `List<u8>`, 32 bytes a round in vector registers. Over 4,000 bytes of a packed block it takes 0.02 ns a byte, where a loop with `item_read` takes 0.63.

| | |
| --- | --- |
| **A part has a width** | an entrance for each width that is called. The routine behind it is the same |
| **What the routine gets** | `items_of(w, words, start, n)`, the items from number `start` on ([`item_parts`](../../lib/native/item_parts.hthr)) |
| **What it leaves** | `put_items(w, words, start, xs)`: one item written after another. So every law about one store holds for all of it |
| **On the machine** | [`item_runs`](../../lib/native/machine/item_runs.hthr): the bytes of the run are a buffer with these items, and what is left there makes these words. A word of 64 bits is an item too, so there is one proof for all widths |

*What is still missing:* the call is written by hand, ten lines each ([the reader could write it](../../issues/reader-calls-a-part-of-the-memory.md)), and the step from blocks to a heap doesn't make one yet (`part_of_block`).

**In a room of fixed size** the memory is a buffer of words itself, so nothing is called. A run of its items is an operation, `run_of(w)`: the words, from which item on, and how many. For the machine that is one `lea`, and the run is as old as the words are ([`run_of_buffer`](../../lib/native/machine/run_of_buffer.hthr)). The reader finds it as `word_items_from` ([`item_forms`](../../lib/native/item_forms.hthr)).
[`check_bytes`](../../lib/native/examples/packed_room.hthr) uses it with the same `checked`, for C, and takes 0.013 ns a byte.

It is for reading. A store through the run would leave a list of items, and nobody gets the words back from that. In the memory from Linux there is a way back, since there the routine works on the memory itself.

### One word of the memory from Linux

*Built (2026-12-25).* `v[i]` in a loop is one load, also if the list lies in memory that Linux gave while the program ran. This memory is a thing and no buffer, so there are two operations for it:

| Operation | Takes | Gives | Allowed if | Code |
| --- | --- | --- | --- | --- |
| `peek(w64)` | the memory, `start`, `i` | `words[i]` | `i < len(words)`, and `start` is `0x10_0000_0000` | `mov rax, [r + 8*i]` |
| `poke(w64)` | the memory, `start`, `i`, `x` | the memory with `x` at `i` | the same | `mov [r + 8*i], x` |

`r` has the start of this memory, `0x10_0000_0000`, which is the same in every program. *Example:* [`sum_block`](../../lib/native/examples/later_word.hthr), with `s := s + h.word(b, i)` in a loop over a block of 1,000 words:

```text
before, 1.6 ns for a word or more                now, 0.4 ns

the call of `word`, and in it                     lea    r10, [rsi + r9]       b + i
  the test, a call through the entrance:          cmp    r10, rdi              is it there?
  movabs, lea, jmp, mov, ret                      jae    …
                                                  mov    r11, [rax + 8*r10]
                                                  add    r9, 1
                                                  add    r8, r11
                                                  cmp    r9, rdx
                                                  jb     …
```

`sum_block_calls_nothing` says that there is no call left. The address is in `rax`, and `sum_block_loads_it_once` says that no round loads it.

*Why it is right.* An instruction may use only memory that the thread has, and nobody had this at the start. But the program has the word `i`, and that says that Linux has given its bytes since (`SpaceLies.came`). So the proof gives the thread this one range more, just for this instruction, as an entrance does for a whole routine (`Later` in [`ins`](../../lib/native/machine/ins.hthr),
`ins_runs_may`, and [`later_word`](../../lib/native/machine/later_word.hthr)). The test comes from the memory itself: [`Growing`](../../lib/std/memory/memory/growing.hthr) carries its length in a register and compares.

| | What was changed |
| --- | --- |
| **Reader** | nothing for `v[i]`. A form may now give back a thing, and there is one for each of the two operations ([`growing`](../../lib/native/growing.hthr)) |
| **Optimizer** | they stay in order, as loads and stores do. A `peek` isn't moved out of a loop or before a test, since only the proof knows how long the memory is. It doesn't know yet that a word that was just written is read again |
| **Ownership** | in code with blocks both are refused. The step calls `word_` and `set_word_` as before |

### Large numbers

*Built (2026-12-25).* An instruction has room for a number of 32 bits. A larger one needs a register. *Example:* `fnv1a` multiplies by `0x100_0000_01b3` for each byte:

```text
before                                 now

                                       movabs rax, 0x100000001b3
each round:                            each round:
  movzx  edx, byte ptr [rdi + rax]       movzx  r8d, byte ptr [rdi + rdx]
  add    rax, 1                          add    rdx, 1
  xor    rcx, rdx                        xor    rcx, r8
  movabs rdx, 0x100000001b3
  imul   rcx, rdx                        imul   rcx, rax
  cmp    rax, rsi                        cmp    rdx, rsi
  jb     …                               jb     …
```

So it is a word like any other (`in_instruction` in [`op`](../../lib/native/op.hthr)). The code names it in one place, and it gets its register there. The optimizer computes it before a loop, as it does with all that is the same in every round, and the plan decides whether it can keep the register. `fnv1a` takes 6 instructions for a byte now, as with gcc, and not 7. For the memory from Linux, `start` is an argument of `peek` and `poke` just so that this rule covers it.

### The target

`compile` takes a `Target`, which says on which processors the bytes have to run. There is one so far, and it is the default, `Target::usual`: **x86-64, also called
x86-64-v1**. That is what every 64-bit processor of AMD and Intel has, from the first ones in 2003 on. Rust, GCC and Clang have the same default.

| Level | Processors since about | Adds, as far as we would use it |
| --- | --- | --- |
| x86-64-v1 | 2003 | the base |
| x86-64-v2 | 2008 (Intel), 2011 (AMD) | `popcnt` for counting bits, in place of [12 instructions](#counting-bits) |
| x86-64-v3 | 2013 (Intel), 2015 (AMD) | `lzcnt` and `tzcnt` for zeros, which also give the width for zero, shifts by any register, 256-bit vectors |
| x86-64-v4 | 2017 (Intel), 2022 (AMD) | 512-bit vectors, on some processors only |

Nothing needs more than the target: `program_good` says for each line that its bytes are ones that a processor with the base and no single
feature more can read. The model has `cmov` as a feature with a name, so the target lists it (`Target::features`), though each 64-bit processor has it. `Lines` says that the bytes are these instructions on each processor with the features that the
thread may use, and whoever loads the code says that those of the target are among them (`Loaded`). A newer level is a longer list.
A command that compiles has to print `Target::assumed`, one line that names the level. The rest is in [an issue](../../issues/native-processor-levels.md).

### The processor model

Nothing here is guided by a model yet. The choices are fixed ones that are good on every processor since 2013 or so. [The model](processor-model-design.md) and [the tables from
LLVM](../../profiles/llvm) are ready to use, and there are three places for them:

1. **Between equal forms of one operation.** Each is a pair of instructions and a small proof, such as `lea`, `add` or `imul` for a multiplication by 5.
   The model names the cheaper one. Such a choice sees a few instructions, so latency and size are enough.
   One is made already: a product with 3, 5 or 9 is an address, `x + x * 4`, and any other constant of 32 bits is part of the `imul`
   ([`multiply`](../../lib/native/machine/multiply.hthr)). The tables would have made more addresses: they give `lea` one cycle, so 10 as two of them would take
   two where `imul` takes three. Measured on an Intel Xeon (family 6, model 207), an address with a scale takes two cycles, so 10 takes three, no better than
   `imul`, and 15 takes four. A model needs a cost for each form of an instruction, and a measurement before it is believed.
2. **In the hints of the plan**: a spill inside a loop costs as many times more as the loop is deep. Without a model, the plan already [keeps them out of loops](#words-in-a-loop) where it can.
3. **In the order of instructions**, where ports and dependencies matter. This is a stage of its own, on words, before places. It isn't started, and wide
   processors gain little from it.

The model is never part of a proof about the result.

### What the optimizer should send

This list was written before the optimizer, from the code that the reader gave. The optimizer follows it now, and [the race](../../bench/results/README.md) has today's times.

| Please send | Instead of | Because |
| --- | --- | --- |
| one loop that gives back all its values | one for each value | half of the time in `sum` |
| a branch in a branch for `a && b` | a block that gives back a bit, and a branch on it | a bit that crosses a label costs three instructions and a second test |
| nothing that isn't used, loops and parameters included | dead operations | this stage doesn't look for them. An unused parameter holds a register |
| the new index computed **last** in a round | first | then it takes the place of the old one. Otherwise the old one is still needed, which costs two copies in each round |
| constants at their use | one value at the start | a constant in an instruction is free. As a value that crosses a loop it holds a register. One that needs more than 31 bits is the exception: it is an instruction of its own |
| shifts for division by powers of two, and multiplication by a reciprocal for other constants, with `high_product` for `u64` | `divide` | 17 to 102 cycles in the tables, against 1 to 5 |

**What it must not undo, and needn't do:**

- *Leave comparisons next to their branches.* A comparison that is used once costs nothing extra. One that is shared by two branches is made twice, and that
  is still cheaper than keeping its answer.
- *Leave `load v (i)` with the index alone.* Base plus scaled index is one operand here. Computing the address with `add` and `shift` first makes the code longer.
- *Don't widen or mask small words.* A `u8` addition is done on 32 bits, with the rubbish above it ignored. Bits are cleared only where they are seen: when it is compared, divided, shifted
  right or made wider.
- *Keep each buffer in one line of stores.* Every store must go to the newest version. Moving a load from before a store to after it is refused here, even if the indices differ, until
  the optimizer has rewritten it to read the new buffer.
- *Don't sort operands for my sake.* `a + b` and `b + a` cost the same: the result goes over the one that isn't needed later. A comparison may have its constant on either side.
- *Leave a product with a constant as one operation.* 3, 5 and 9 become an address with 2 cycles, and the others an `imul` with 3. Shifts and sums in place of one `imul` pay only for a
  power of two, and for a constant next to one.
- *Code after a loop may stand in the branch that leaves it.* It doesn't count as code of the loop.
- *Don't choose places.* Fewer values that live at the same time is the most useful thing an optimizer can do for this stage. There are 15 registers. A word that the loop only passes on waits on the stack and costs nothing in a round, and from the 16th that a round uses, each use costs.

**Costs for the choice of a form**, until the model does it. The unit is one simple instruction. Latencies are the range over the seven
processors in the tables, and the counts are what this stage makes of the operation:

| Operation | Cost | Remarks |
| --- | --- | --- |
| add, subtract, and, or, xor, negate, invert, shift by a constant | 1 | |
| compare | 1 with the branch or choice that uses it, 3 when kept as a value | |
| `size`, `resize` to a smaller width, a constant, a bit that is known | 0 | |
| `resize` to a larger width | 0 or 1 | nothing if the bits above are [clear already](#clearing-what-is-clear): after a load, an operation on 32 bits, or a shift to the right |
| multiply | 1, with a latency of 3 or 4 | by 3, 5 or 9 it is 2 cycles, or 1 on some processors |
| `high_product` | 1 to 3, with a latency of 3 or 4 | takes `rax` and `rdx`, so often a move before it and one after |
| shift by a variable | 2 | the count must be in `rcx` |
| load | 1, with a latency of 4 or 5 | |
| store | 1 | |
| `select` | 2, with a latency of 2 | a branch that is guessed right is cheaper, a wrong guess costs 13 to 17 |
| divide | a latency of 17 to 102 | takes `rax` and `rdx`, and one or two instructions before it. 8 and 16 bits take two more |
| a value more than fit in registers | 2 for each use, times the rounds of the loop | |

**Vectors** are one more type of value, `Ty::lanes(n, k)`, with their own row of 16 registers. A program gets them by writing `Lanes<A, n>` ([what is built, and what comes next](vectors-in-the-source.md#the-second-row-of-registers)). That a plain loop gets them
is still a proposal.

## 11. The machine underneath

**Agreed:** all of [Rattle's model](rattle-x86-model-design.md), never a reduced copy, with views on top. It
[matched real processors](rattle-x86-port.md#checking-it-against-real-processors) in 13,396 cases. No difference was
found, and 134 cases are undecided.

The full model has several processors, store buffers, page tables, interrupts and guests. A
compiler proof can't mention all that at every step. So there are views, each proved from
the one below:

| View | What it says | Proved |
| --- | --- | --- |
| Full machine | Rattle's model | given |
| One thread | registers, and bytes at addresses. A load sees this thread's own latest store | once |
| A region | only the registers and bytes that a piece of code was given. The rest stays as it was | once |
| Instructions | what each instruction we emit does to a region | once per instruction form |
| Code | what blocks, loops and calls do | once |

**The region view does most of the work.** A function is proved against only what it was lent, and the theorem
holds inside any larger memory. Two functions on separate regions need no argument about each other.

**Built, in `lib/x86/Thread`:** all five views, for every run of the full machine. `memchr`, `memcpy` and `sum` are proved
from their bytes to the full machine, and so is a function that calls `sum`.

**What the one-thread theorem says.** `one_thread` in [`Theorem`](../../lib/x86/Thread/Theorem.hthr): take any run of the full
machine in which the thread is undisturbed. If the thread shows a view `v`, and its instructions lead from `v` to
`Q`, then the run gets to a moment where the thread shows a view in `Q`. No processor that runs it is stuck or
stopped on the way. So it's about every allowed run, and it says that the run gets there.

**Encoding.** We use Rattle's own encoder and decoder. That they agree
[is proved](rattle-x86-port.md#the-encoder-and-the-decoder-agree): `encode_decodes` in
`lib/x86/Proofs/Published.hthr` says that whatever the encoder gives for an instruction decodes
to it. So the compiler can work with instructions, and the kernel doesn't have to decode the
bytes that we emit.

**What it assumes:**

- *At the start* ([`Shows`](../../lib/x86/Thread/Shows.hthr)): the thread's bytes are in ordinary cached memory, different bytes
  in different places, below 2^47, and none in its page tables. It can't write its own code. No other processor has
  a store waiting for those bytes. The processor is in ordinary 64-bit user mode, with no debugger, alignment
  checks, shadow stack, indirect-branch tracking, address tags or user interrupts, and isn't in a virtual
  machine that the model knows of.
- *During the run* ([`Undisturbed`](../../lib/x86/Thread/Assumptions.hthr)):
  - No other processor or device writes the thread's memory or its page tables while it runs, except to mark an entry
    accessed or dirty.
  - After an interrupt or a page fault the kernel brings the thread back with the same view. It may be on another
    processor, in other physical memory, with other page tables.
  - The kernel doesn't interrupt the same instruction forever. A `rep movsb` may stop halfway as often as it likes, but
    has to finish at some point.
  - Processors keep running.
- *Of a system call* (`Heeds` in [`Conversation`](../../lib/x86/Thread/Conversation.hthr)), for programs that make some: if the thread is back
  from one, it shows a view that is an answer to it. It may never be back.

**How this fits a real Linux process:**

- *Pages don't have to stay mapped.* We had planned to assume that they do, which is false for ordinary processes. A page fault
  on an access that the thread is allowed counts as a visit to the kernel, so lazily mapped and swapped pages are covered.
- *Page tables that another processor changes while the thread runs aren't covered*, and Linux does that when it takes a page
  away or moves it. [The issue](../../issues/x86-thread-assumptions-on-linux.md) says what would cover it.
- *Two addresses with the same physical memory aren't covered.* Linux maps every page that was read and never written to one
  shared page of zeros, so a program that reads two such pages breaks the assumption. So does one that maps a file twice.
- *Signals, debuggers and shared memory* break the assumptions. So does code that writes code, and a shadow stack, which
  some distributions turn on.
- *No run is shown to meet the assumptions.* Nobody has proved that they don't contradict each other.

**What the back end builds on:**

| To | Use |
| --- | --- |
| show that bytes are these instructions | `Code::decoded`, which computes ([`Decoded`](../../lib/x86/Thread/Decoded.hthr)) |
| prove a piece of code without a loop | `Program::run`. It computes from the code what has to be shown: each access is allowed, and the result holds. A conditional jump gives one case for each way, and says how the test came out ([`Program`](../../lib/x86/Thread/Program.hthr)) |
| prove a loop | `Eventually::loop`, with an invariant for each number of turns left ([`Rules`](../../lib/x86/Thread/Rules.hthr)) |
| put pieces one after another | `Eventually::then` |
| call a function that's already proved | `View::calls` and `View::resumes` ([`Calls`](../../lib/x86/Thread/Calls.hthr), and [an example](../../lib/x86/Thread/Programs/Call.hthr)) |
| say that ranges don't overlap, and read memory after a write | `Range::Apart`, `Bytewise::word_written`, `write_elsewhere` ([`Ranges`](../../lib/x86/Thread/Ranges.hthr)) |
| use a proof about some memory inside more memory | `Eventually::inside`. What wasn't given for writing stays as it was ([`Inside`](../../lib/x86/Thread/Inside.hthr)) |
| get to the full machine | `Eventually::on_machine` ([`Machine`](../../lib/x86/Thread/Programs/Machine.hthr)) |
| say what a program asks the kernel for, also one without an end | `Proceeds`, for lists of answers ([`Proceeds`](../../lib/x86/Thread/Proceeds.hthr)), with a rule for each call ([`SystemCalls`](../../lib/x86/Thread/SystemCalls.hthr)). A `Process` is a program that Linux started, and `Process::follows` takes `Proceeds` to it on the full machine ([`Start`](../../lib/x86/Thread/Start.hthr), and [an example](../../lib/x86/Thread/Programs/Hello.hthr)) |
| know what an instruction can change | `Touches` ([`Touches`](../../lib/x86/Thread/Touches.hthr)) |

**Instructions.** One function, [`Act`](../../lib/x86/Thread/Act.hthr), says what each instruction does to a view, using the model's own
arithmetic. One theorem says that the full model does the same (`Insn/Run`). It covers the 64-bit integer
instructions in all four sizes with BMI1, BMI2 and ADX, vectors of 128 and 256 bits with SSE and AVX, SHA, AES,
PCLMULQDQ, scalar and packed floating point, and MOVS and STOS with REP. [The list](x86-instructions.md#what-is-covered) also says what is missing:
above all locked forms, FS and GS, AVX-512 and x87. If the code generator uses one of these, the proof asks for something
false.

Most instructions are a *recipe*, a few lines that say what is read, computed and written, and one line of proof. Everything else follows
from that. [How to add one](x86-instructions.md#adding-one).

[How the view shows vectors](x86-vectors.md): XMM and YMM registers as the value that was written, and lanes in theorems about
bits. MXCSR's settings are in the view, and its flags aren't.

**What a program needs of the processor** is a list of features, such as `[avx, avx2, bmi1]`. `Code::RightWith(features, code)`
computes that the bytes are these instructions on a processor with these features, and `Rights::using(own, features)`
gives the right to use them.

**What an instruction leaves undefined** is chosen anew at each step, so a proof can't use it.

**No special tactic was needed.** `Program::run` computes the steps, and `bv_decide` and `omega` do the words
and the counting. The proofs of a loop's turn are still 10 to 20 lines each, mostly about indexes. That part should come from the
compiler.

**Wrong programs.** `memchr` without the right to read its buffer, `memchr` that reads one byte too far, and `memcpy` that
returns the wrong register: for each, what `Program::run` asks for is
[proved false](../../lib/x86/Thread/Programs/Wrong.hthr). That says the rule can't be used on them. It doesn't say
that no proof exists by another way.

**Checking time is linear in the length of the code**, for code without jumps: 6 to 10 thousand steps for each instruction,
elaborator and kernel together, also with loads and vectors ([the numbers](x86-instructions.md#what-checking-costs)). A path is one
declaration, and one declaration may take 10 million steps. So about 1,500 instructions fit in a path. Longer code needs
a stop in between. The code after an `if` is followed once for each way, so several `if`s in a row need stops where they
meet.

Threads later mean a weaker assumption and another view, not another machine.

**Encoding.** We use Rattle's own encoder and decoder, and port upstream's proof that they agree. That is
about 32,000 lines of proof upstream, and it is under way.

**The operating system.** We want a small model of Unix in pieces, not one model of Linux:

- Each call is a *capability* with a contract: `Reads`, `Maps`, `HasIoUring`. `Posix`, `Linux` and
  `OpenBsd` are bundles of them.
- A program's theorem takes the capabilities it uses as assumptions. Whether it would run on OpenBSD is then a question
  about its type.
- A test at run time gives a capability: `detect_io_uring: … → Option<HasIoUring>`. That such an answer can be
  believed is an assumption of its own, listed as one.

Rattle also has a detailed model of Linux 6.18 processes (`x86-user`, 22,344 lines). A bundle can be proved against
it later, and the programs above don't notice.

## 12. The bytes in the file

**Built** up to the bytes of one routine: `compile` (§10) returns them, and `ok = true` is checked by the kernel with `Refl()`, in
[examples/machine.hthr](../../lib/native/examples/machine.hthr). That is stage 1 below, and it is cheap: evaluating `compile` for one of the four functions there takes
between 2.0 and 5.3 million kernel steps, about a tenth of a second. The cost grows with the length of the code, at about 40,000 steps for a byte. More
than half of it is encoding, about 100,000 steps for each different instruction, and the kernel encodes each only once. As one theorem may take 10 million steps, `Refl()` does for
about 250 bytes. All examples but `divided_often` are below that. So there is no need for a test of a stage in place of running it.

### The object file

**Built** in [lib/native/object](../../lib/native/object), and `heather build` uses it. What Minus decided, and the open questions, are at the end of this section.

`heather build` writes an ELF64 file for the linker, a header for C, and on request the proof. The parts:

| Part | What it is | Trusted? |
| --- | --- | --- |
| `Elf::read` | the format: a function that takes a file apart into sections and symbols, or refuses it | yes, it is the specification |
| `Elf::Linked` | what a linker and a loader make of such a file | yes, an assumption about them |
| `object` | writes the file from the code and the names, for other files and for people, each with its place in it | no, `object_reads` says what `Elf::read` finds in it |
| `Exported` | the claim about one function in the file | read it to know what you get |

**The format is a reader, not a list of bytes.** `Elf::read` says what a file *means*, for any file that it accepts, and knows nothing of our writer. So the
writer's theorem can't hold by both making the same mistake with a layout that only they share. The reader accepts only what it can explain: a file with
relocations, or with a kind of section that isn't described, is refused. Accepting more later means describing more.

**Some names are only for people.** The file also names what isn't exported, so that a debugger, a profiler or a disassembler can say where it is:

```text
0000000000000000 t tables                        the tables of constants, as data and not as code
0000000000000010 t calls::odd::preconditions     tests the preconditions of `odd`
000000000000001f t helper::mix                   a function that others call
000000000000002d t calls::odd                    the code of `odd`, after the tests
000000000000004a T odd                           what C calls: the tests, then the code
```

These are local symbols, which a linker uses for nothing. `Elf::read` lists them apart from the others (`Object::inside`), and `Linked` assumes nothing about them. So a wrong one can mislead a reader but not the theorem.
A function without tests that is exported has only its exported name. The test that buffers are separate is `f::separate`, after the first function that needs it.

**What the linker is assumed to do**, in words: each section that the program has in memory gets an address, its bytes are there, all of it is in the lower half of the
addresses, and a global symbol's address is the start of its section plus the symbol's value. The code section holds what the thread may run (`Rights::Holds`).

**What the theorem says.** `Exported(file, tables, name, n, facts, tested, stack)`: whoever links and loads this file and calls the address of `name` with any arguments in place gets one of two things.

- The call returns the function's result, as in `Answers` (§10).
- The call stops the program, because a tested precondition doesn't hold, the values that are passed make no argument of the function's type, or a buffer that changes has a byte in common with another one.
  `tested` says which parameters are tested, and `facts` which buffers change and which ones come back.

`tables` are the bytes of the [tables of constants](#tables-of-constants), with which the code starts.

The three facts that `Answers` asks for, that the bytes are there, that they are in the lower half, and that the call goes to their first byte, come from `Linked`. The others stay with the caller: the stack, the return address,
and that the buffers are as long as the caller says.

### Who makes sure of a precondition

`memcpy(to, from, n, …)` in Heather asks for proofs that `n` is no more than either length. C passes no proofs. So the code tests what it can before it does anything else:

```text
memcpy:  call  separate      do to and from have a byte in common?
         cmp   eax, 0
         jne   next
         ud2                 yes: the program stops here
next:    call  small         is n <= len(to) and n <= len(from)?
         cmp   eax, 0
         jne   copy          copy is the function's code
         ud2
```

| | Example | At a call from C |
| --- | --- | --- |
| Can be decided from the arguments | `n.toNat() <= len(xs)`, `even(n) == true` | tested |
| A buffer that changes has no byte in common with another one | `to` and `from` in `memcpy` | tested: the addresses and lengths are known |
| Can't be decided by code that we can compile | `h: xs == [1, 2]` | assumed, and listed |
| A proof inside of an argument | the `small` of `struct Digit { value: u64, small: value < 10 }`, or the size of `Rows<32, 32, u32>` | tested, if code can decide all proofs in it |
| An argument with several constructors | `o: Option<u64>`, which is passed as a `Bool` and a word | [assumed](../../issues/choices-as-arguments-untested.md), and listed |
| What nobody can test | `xs` points to as many items as the length says, the stack is large enough | assumed, and listed |

**The tests are compiled Heather code.** `by read` finds a test for each precondition whose type has a `Decidable` instance that it can read, and puts them in one function that returns a `Bool` (`Guard` in
[guard.hthr](../../lib/native/guard.hthr)). `clear` in [clear.hthr](../../lib/native/clear.hthr) tests two buffers. It computes with words that can wrap around, and is proved right for all of them. Buffers that touch are fine, and so is an empty buffer anywhere,
also at `NULL`. Two buffers that are only read may be the same memory.

**A struct with a proof inside is tested as a whole.** C passes the fields that a register or a buffer can hold, and `struct Rows<m: ℕ, n: ℕ, K> { items: List<K>, full: len(items) = m * n }` becomes a pointer and a length.
Not every length is one of a `Rows<32, 32, u32>`. So the guard decides each proof in it from the fields that are passed. If all hold, there is an argument with these fields, and the theorem speaks of that one. If one doesn't, there is none
(`¬Exists<T>(|x| put(x) == u)` in `Fails`), and the program stops. If one of several proofs can't be decided, the others alone don't make an argument. Then nothing about it is tested, and the output names the field.
A later precondition can mention the struct, such as `i.toNat() < len(R.items)`, as long as it doesn't need the proof itself.

**Which test it is doesn't depend on imports.** Another module can say how to decide the same thing, and `heather build` imports the whole compiler besides the file. So for a guard the ways to decide a precondition are tried in a fixed order until one
has code: first those from `std::core` and from the modules that declare what the precondition is about, then the rest of `std`, then all others by name. A decision that another one needs, such as each side of `a < b ∧ c < d`, is chosen for itself. If no way
has code, the precondition is assumed, and the output says what is missing for the first one: ``not tested: `read` can't make code for … (in `rank`)``. `by read(1)` asks for this about the second parameter, and fails with the reason.

**The theorem covers them.** It has no hypothesis that the preconditions hold or that the buffers are separate. If a test fails, the program stops at the `ud2`, and nothing in the buffers has changed. If all of them succeed, the function has the proofs that it asked for.
A function without anything to test has no extra code, and its name is at its code.
Nothing here is about the direction flag. A C program may only call while it is clear, but a caller who left it set gets the right answer, too: `cld` stands right in front of each string instruction
([who makes sure of it](x86-instructions.md#who-makes-sure-that-the-direction-flag-is-clear)).
 `memcpy` has 47 bytes, 32 for the drawing above, and 191 for the two tests.

**The tests take the same arguments as the function**, wherever they are. A test gives back each register that has an argument. Arguments beyond the sixth word stay on the stack, and the test
reads them there. When it starts, two return addresses lie below them, its own and the function's:

```text
[rsp + 16]   the seventh word
[rsp + 8]    where the function returns to
[rsp]        where the test returns to
```

So its convention (`looking`) has these places one further away than C's, and says that it gives back what it finds there. Nothing else about it is special: the same compiler makes its code, and
the same theorem says what a call of it does. A test may use tables of constants, which are the file's, as for any routine.

**What isn't tested is an assumption about the caller, and is listed like an axiom**, in the output of `heather build` and in the header:

```text
Tested at each call, which stops the program if it doesn't hold:
  memcpy: room: n.toNat() <= len(to); fits: n.toNat() <= len(from); to has no byte in common with from
Assumed about the caller:
  memcpy: to points to to_length items that can be read and written, or to_length is 0; …
```

A call from Heather has the proofs, so it needs no tests and goes to the function's own code.

**A file has each routine once.** Its code is one program: the exported functions, all that they call, directly or not, and the tests. The command finds what is called
in the `needs` of the code (§7). If five functions call `mix`, or `mix` is exported, too, there is one `mix`. Functions that take the same buffers share one test for them. Calls inside of a
file are finished when it is written, so no linker has to join them. The calls and the jumps in the drawing come last, 16 bytes for each test.

**Each routine has a theorem of its own**, since the kernel can't evaluate a whole file in one proof. They fit together because the file says beforehand what it claims
([placed.hthr](../../lib/native/object/placed.hthr)). For each routine it lists

- where it starts, and how many bytes in front of it are [left out](#where-a-routine-starts),
- its facts: the buffers that it changes, which ones each buffer that it gives back may be, and its words of stack,
- its code, as literal bytes.

The tables of constants of all routines come before the first one.

`made(layout, x)` says that the compiler gives exactly these bytes and facts for `x`, if all others are as listed. Nothing has to be assumed about the order: a routine may call one that
comes later, or itself. `file_there` takes one such proof for each routine and a cheap test that each starts where the one before it ends, or after its gap. It says that the file, wherever it is loaded, is a program in
memory, which is all that the theorems of §10 ask for. So one more function in a file is one more theorem, and makes none of the others longer.

`stack` is how many words the caller has to leave free below the function's own. It is a number that the kernel computed, or `None` for a function that calls itself, where the number depends on the
arguments. Then the theorem says only that some number is enough. The header has it in bytes: `Uses 48 bytes of stack.`

**What the kernel evaluates: all of it.** For each routine the kernel checks that the compiler gives these literal bytes, and once that `object` gives this literal file. Measured in its steps:

| | code | steps |
| --- | --- | --- |
| `sum` | 92 bytes | 3.7 million |
| `memchr` | 124 | 4.1 |
| `memcmp` | 158 | 5.0 |
| `lower_bound` | 451 | 18 |
| `memcpy` | 47 | 2.1 |
| the test that two buffers are separate | 160 | 6.8 |
| the test of `n <= len(to)` and `n <= len(from)` | 31 | 1.2 |
| the file with all five and their tests | 1,806 | 1.5 |

A theorem that evaluates a program may take 100 million steps, ten times as many as others. So there is room for about 2,500 bytes of code in one function. A long
row of operations is dearer, at about a million steps for each, so [about 100 of them](../../issues/native-reader-long-functions.md) fit. The reader itself takes 500. A longer function is refused, with that reason. A file can have many functions, since each has its own theorem.
A build of five functions takes 4 seconds. Most of it is [opening the modules of `lib/native`](../../issues/many-imports-rescope-names.md)
and [loading what the proofs mention](../../issues/proof-loads-what-it-mentions.md).

So there is one kind of file, and none whose bytes were only computed by a program that nobody checked. When the compiled compiler
runs (stage 3 below), that will be a second kind, and the output must say which one it is.

**How the command does it.** First it asks the kernel for the bytes: `Native::outcome` gives the code of a routine or the reason why there is none, and `Native::file_outcome` the file. Nothing rests on these answers.
The functions in the compiler's language come first in each question and in the proof, and are read once. The first question is `Native::front_outcome`, for what comes before the routines: the tables of constants, and
`copy` if a routine calls it.

**Each routine is compiled by itself, and then they are linked.** `Native::outcome` takes a routine and what is known of those that it calls. It has the routine at an agreed place, with only its own tables in front, and says besides the code
where that refers to something outside: the last 4 bytes of a call, or of an instruction that loads the address of a table. `heather build` gives each its place and fills these in (`Code::link`), as a linker does.
Nothing about this is proved, since the theorems are about the linked bytes.

- Routines whose calls are known are compiled side by side.
- An answer doesn't change with the rest of the program. The kernel's answers are kept by the content of the question ([`answers.rs`](../../crates/k1-modules/src/answers.rs)), so after an edit only what changed is compiled, and those that call it.
- A table that begins like another can have one place by itself and two in the program. Then the routine is compiled once more with all tables.

Then it writes a module with the literal bytes and the theorems above. The file is written only if the kernel accepts that module. `--proof <file>` keeps it, and `heather check` proves it again.

**More sections and relocations** fit without a new start. A section is a name, a kind, flags and contents, and the writer takes a list of them. Tables could have one of their own, which nobody may run. A relocation is
one more section that `Elf::read` accepts, and one more sentence in `Linked`: which four bytes the linker changes, and to what. A static program has segments instead of sections. It shares the header and the numbers in it, and has its own reading.

**There is one path.** What this compiler refuses is an error that names the function and the reason, and nothing is written. A function on `Nat` is refused with the advice to use `u64`. A function that is marked `spec fn`, or
calls one, is refused. So is one in a file with an axiom, or that imports one, since the proof would be worth as much as the axiom.

**`heather run`** makes the same code and checks the same proof before it starts anything. Then it starts a small Linux program with the arguments in it, which needs no C compiler and no linker.
The compiler in the library writes this program too, and there is a theorem about it, in [lib/native/executable](../../lib/native/executable):

| Part | What it is | Trusted? |
| --- | --- | --- |
| `Elf::read_program` | the format: segments, their rights, and the first instruction | yes, it is the specification |
| `Elf::Started` | what Linux has done before the first instruction | yes, an assumption about Linux. `can_be_started` proves that it can hold |
| `call_file` | writes the program for one function and its arguments | no, `program_reads` says what `Elf::read_program` finds in it |
| `Runs` | the claim | read it to know what you get |

*Example:* `heather run main::sum 10,20,12`. The program has two segments. The first may be written, and holds room for nine registers and then the numbers 10, 20 and 12. The second may be run. It sets `rdi` and `rsi`, calls `sum`, stores the registers of
the result, and asks Linux to write the first segment to the output. The claim, `Runs`, holds for all arguments:

> When Linux has started this file, the thread gets to the `syscall` that writes to the output, and the bytes to write are the result of `sum` on the arguments in the file, or it gets to the `ud2` of a precondition that doesn't hold.

Before the command starts the file, the kernel checks that its bytes are those of `call_file` for the arguments that were given (`program_written`). The claim ends at the system call. What Linux does with the bytes isn't in it, and
neither is the Rust code that reads the arguments and shows the result as `42`. It asks for enough stack, as the header does for C: a function that calls itself has no fixed number.

*In a real run:* `Started(file, room, own, x)` is about the rights `own` of the thread and what it has at its first instruction, `x`. If the thread stands there at some time `t` of a run of the whole machine
([`Stands`](../../lib/x86/Thread/Programs/Machine.hthr)), `one_thread` takes `Runs` to that run. [Programs that talk to the system](../language/outside-world-design.md) can start from the same two facts. They also need that `own` allows system calls,
and `can_be_started` works for any such list of features. So there is one assumption about a file that Linux starts, for `heather run` and for whole programs.

**The header isn't proved.** The command writes it from the convention that the proof uses, and the source gives the names. A result with several ways to return has an `enum` with the constructors' names, such as `memchr_None`. What a caller has to know is in comments: what is tested, what is assumed, and which
buffers change. A test calls one function of each shape from C.

**Agreed:** the kernel gets the compiler off the ground, and then the compiler does the work.

The theorem names the literal bytes, so someone has to evaluate the compiler. In stages:

1. **The kernel runs the compiler, or tests a stage's result**, whichever is cheaper for that stage. The old
   compiler tested everything, with more than 7 MB of generated source for one of its certificates. Test only
   where running is too slow, and with a measurement.
2. **The compiler compiles itself**, checked by the kernel that way, once. If that is too slow, a simpler compiler goes
   first and builds the full one. Only if needed.
3. **From then on the compiled compiler runs.** It compiles programs, tactics, and a faster kernel written
   in Heather.

*What is trusted at stage 3?* The first compiled compiler has the full theorem: these bytes compute `compile`. So
when it runs and prints some bytes, they are `compile(p)`, provided that the processor followed the model on that run and
nothing disturbed it. That is one more thing than before, but the same thing that we already assume about every compiled
program. It gets its own entry in the trust base. Anyone who doubts one output can have the kernel recompute that one.

What the *kernel itself* accepts doesn't change. A compiled tactic only suggests proofs. A compiled kernel is a
separate checker with its own theorem.

The rest of the file (sections, symbols, start-up code) belongs to the claim too. The first target is
an object file with an exported C function, then a static program for Linux.

### What Minus decided about object files

On 2026-12-24. The numbers are those of the questions.

- **20. C is gone.** `heather build` and `heather run` have only this compiler. A function on `Nat` is refused. Later an [outside linker](../../issues/executables-without-a-linker.md) shouldn't be needed either.
- **21. The proof is written on request**, with `--proof`. The kernel checks it at each build. A [certificate that travels with a binary](../../issues/certificates-bundled-with-a-binary.md) is for later.
- **22. The constructors have names in C.** How a library chooses another representation, such as a null pointer for `None`, has [a design of its own](representations-design.md), with questions 27 and 28.
- **23. If something can't be compiled and proved, there is no file**, and never one with a weaker claim.
- **24. What can be tested at the entry is tested there**, and the theorem covers the test. The rest is listed. A C function that Heather calls is [an axiom](../../issues/c-functions-are-axioms.md), and some of what is assumed about it could be
  [checked in its machine code](../../issues/foreign-code-checked-properties.md).

### Questions about object files

For Minus. Each works in the recommended way today.

25. **Where are the library's checked modules kept?** The first `heather run` or `heather build` checks this compiler's proofs, 41 seconds on four cores. They are kept in `~/.cache/heather` for all projects of a user. On
   2026-12-23 you agreed that each project keeps everything in its own `target/cache`, before the compiler was among it, and then each new project would start with that wait. *Recommended:* the library's modules in one
   place, a project's own in its `target/cache`. [Decision 1 of the projects](../infrastructure/projects-and-packaging-design.md#6-decisions-for-minus) has the reasons on both sides.
26. **Does `heather run` check the proof about the bytes that it runs?** *Example:* `heather run main::sum 10,20,12` takes 1.7 seconds, and most of that is [loading the compiler and what the proof mentions](../../issues/proof-loads-what-it-mentions.md). *Recommended:* yes, and it does since 2026-12-24. Before,
   the recommendation was no. Answer 23 speaks for it, and without C nothing else stands behind the answer on the screen. The other way is faster, and then the output has to say that nothing was checked.
29. **What happens when a test at the entry fails?** *Example:* C calls `memcpy(to, 4, from, 4, 9)`. The program stops at a `ud2`, and the shell says "Illegal instruction". *Recommended:* leave it so. The C signature is the same as without
   tests, nobody can overlook it, and nothing was changed. The other way is one more way to return, which C has to look at and can forget. `memcpy` has no room for it: its result already takes both registers that C reads.
   Someone who wants an answer writes a Heather function that tests and returns `None`, and exports that one. What a message could say is a question for when Heather programs can write one.
30. **Is a file with an axiom refused as a whole?** *Example:* `parse.hthr` has `axiom fermat: …` for something else and a function `digits`, which doesn't use it. `heather build parse.hthr --export digits` is refused, and so is a file that
   imports `parse.hthr`. *Recommended:* leave it so for now. It is simple, and too strict in the safe direction. Later the kernel could say which axioms a proof uses, and only those would count.
31. **Is one proof of a struct tested if code can't decide another one?** *Example:* `struct Known { value: u64, small: value < 10, xs: List<u8>, all: xs == [1, 2] }`, where only `small` can be tested. *Recommended:* no, and the output names
   `all`. Half of the proofs don't make a `Known`, so the theorem couldn't say what the test is good for. The other way finds some mistakes of a caller, and the assumption stays in the list all the same.

## 13. Ownership

**Agreed:** automatic as in Rust, with room for your own proofs, and the checker itself proved. References can be returned and stored. The details
are proposed: [Ownership for the new compiler](../language/ownership-k1-design.md) has the design, the programs that decide it, a proved prototype
([`references`](../../lib/native/owning/rules.hthr)), and the steps. It corrects one thing below: there is no fact `Unique(xs)`. A reference is a place, several names may mean
the same one, and only `Apart` is a proposition.

[A worked example](../language/outside-world-design.md#6-how-the-compiler-changes-things-in-place) follows one program through this step, and
[`in_place.hthr`](../../examples/compiler-sketch/in_place.hthr) proves it for straight-line code.

In Heather, updating a list gives a new list. The machine wants to change the buffer in place. That
is correct when nobody looks at the old value again. So "in place" isn't a different meaning. It is
an optimization that needs a fact.

- **Inside a function** the compiler can usually see for itself that the old value isn't used again.
- **At a boundary** the signature says it: this argument is lent to be changed, that one
  is only read. `owned` checks that callers and body keep to it, and gives both sides the fact.
- **If the fact is missing**, the compiler refuses and names the second use. It doesn't silently copy.

**Two makers of the same fact.** The checker proves `Unique(xs)` or `Apart(a, b)` by its rules. Where the rules can't
see it, as with two indices into one array, you prove it yourself and the checker takes it. Rust has only `unsafe`
there. We lose nothing by going outside the rules, because the fact is what counts and not who found it.

**One logic for three users.** The ownership checker, the optimizer's memory rules and the machine's region view
all ask when two pieces of memory are apart. They should share one small library of such facts. If the checker and
the optimizer each grow their own, one of them is wrong.

**Proved first.** A checker built by adding cases breaks in new cases. The old one went through this: its
[soundness proof](../language/ownership-design.md) found real bugs and led to simpler rules. Port the rules, the
local invariant and the list of bugs. Its roughly sixty `owned_pin_*` files tied code shapes to their source,
and §7 replaces them.

**Others have parts of this.** [Aeneas](https://arxiv.org/abs/2206.07185) shows that safe Rust *is* a pure function,
which is our direction backwards. [FP²](https://www.microsoft.com/en-us/research/?p=953625) gives rules under which a pure
function needs no allocation at all. Both suggest that the rules can be smaller than Rust's.

## 14. Effects, calls and recursion

### Do we need effects?

**Agreed: no.** A program is lent *things* that it can write to and read from, with `&mut`. It doesn't get a world.
[Programs and the outside world](../language/outside-world-design.md) has the options, the proofs and the open questions. For the
compiler it means:

- **A thing is a value with a representation (§6).** A file may be a descriptor in a register. Standard output may be no register at all.
- **Used once is a condition of compiling** and not a rule of the kernel. Changing a thing in place is correct if each old value is used at most once and
  none is lost. Part E proves that. Until then a small check has to refuse other programs.
- **Order inside one thing is part of the function's value**, so no correct pass can change it. Between separate things the value doesn't show the order. We keep that
  of the source. A program that needs a theorem holds both in one value. Operations on things stay out of the e-graph (§9).
- **The theorem about `main` speaks of every moment**, counted in system calls. So it covers programs that never end or are killed. It names the assumptions
  about Linux that it uses.
- **A loop without a reason to end is a `Run`**: a coinductive list of states.

### Memory

**Proposed:** [Memory: who gives it, and what happens when there is none left](memory-design.md). `v.push(x)` says nothing about memory, and the compiled program is right or stops because it needs more than there is.
`h.attempt(…)` is the one place that asks. [`memory.hthr`](../../examples/compiler-sketch/memory.hthr) proves it for a small machine.

### Calls

A routine that calls another uses the other's theorem, never its code. So `Goes` takes one more argument: what
each callee does. That makes routines separate for proving, compiling and publishing.

### Recursion

This should be strong, not only tolerated. Four ways to run it, best first:

| When | What it becomes |
| --- | --- |
| Every call is the last thing done | a loop |
| Something small remains after it, like `+ 1` or `Cons(x, …)` | a loop that carries the partial result (§9) |
| A bound on the depth is known | real calls, and the bound becomes the stack the contract asks for |
| No bound | real calls with a test for room. Running out is a visible outcome, like running out of memory |

The third row is where we can do better than others. The measure that proves that a function ends often bounds its depth,
such as the height of a tree. *To prove once:* if the body is right whenever its calls with a smaller measure are, the
routine is right. That is the loop theorem again, one level up. It is the next thing to try in the sketch.

## 15. Small languages on top

**Agreed.** A regular expression, a parser or a table lookup can have its own small compiler that ends in the intermediate
language. It returns code with a proof, as §7 does, and shares everything below.

Such a language may have a form of its own in between. A state machine is the natural place to merge states, and doing that
in general code would be much harder. The rule from §2 still holds, because it *ends* in the one path.

Since the compiler is an ordinary function, **known data can become code**: a regular expression, a schema, a routing table.
For a regular expression known when compiling, that is specialization (§9). For one that arrives while the program runs, it
means running the compiler inside the program, which needs memory that may be executed, and waits.

---

# Part 3: getting there

## 16. Order of work

**We make one thing strong, then use it, then improve it.** Not the thinnest slice through everything. The sketch has
fixed what the parts say to each other, so several can be made strong at the same time.

| | Part | Strong when |
| --- | --- | --- |
| A | **Machine views** (§11): one thread, regions, integer instructions, and how code composes. **Built** | hand-written `memchr` and `memcpy` are short proofs against the full model |
| B | **The language and its reader** (§6, §7): numbers as places, all word sizes, buffers with writes, nested loops, calls, recursion | the library's own list, string and number functions are read, without a proof by hand |
| C | **The optimizer** (§9): e-graph, rules, facts, loops, the report of what it did and which facts are missing | on the test programs it finds everything that `gcc -O2` does without vectors, and a rule in a user's file works |
| D | **The way down** (§10, §12): registers, frames, instruction choice, layout, object files, and the processor model back. **Built** for programs with calls and recursion, without counting bits and tables. Open: those, a plan that always passes, the model, object files | every program from B compiles, with no failure branch, and choices follow the model |
| E | **Ownership** (§13), with the shared facts about memory | an in-place sort, a hash table and a growable buffer, with callers checked |
| F | **Numbers** (§5): the class, ranges, large numbers | one generic routine at `u8`, `u64` and `Nat`, each as good as if written for it |
| G | **Programs** (§11, §14): the world, capabilities, start-up | `wc` and `grep` as static programs |
| H | **Itself** (§12) | the compiler compiles the compiler |

A and B can start now. C needs B's language but not its reader. D needs A and the language. E, F and G follow B.
Two pieces are already under way: the encoder's proof, and the elaborator's loops.

**The programs that decide it:** `sum`, `memchr`, CRC-32 with its table, an in-place sort, a hash table lookup, and SHA-256. We
compare their speed with `gcc -O2` and with the old compiler.

## 17. Keeping it small

The old native code was about 252,000 lines, and ownership another 117,000. Much of that was the same
idea proved again for another shape of code. Warnings to act on:

- **A second file that does the same job for another shape.** Stop and find the
  general statement. The sketch did this for operations and for knowledge, and each time many cases became one.
- **A second path.** An experiment that needs its own lives on a branch.
- **A stage beside the one it replaces.** The change that adds the new one removes the old.

Being ambitious and being small go together here. A strong general theorem is what removes the thousand special ones.

## 18. What we take from the old compiler

It still builds from the tag `legacy-final-2026-12` and works, so it is also a reference to test
and measure against.

| Take | From |
| --- | --- |
| Buffers as values, addresses only at the machine | [compilation vision](../compilation-vision.md) §2.5 |
| Results paired with proofs, rules as theorems, facts on request, one law for loops | [optimizer design](optimizer-design.md) §4–6, §12 |
| Register choice as a suggestion that is tested | [register allocation](native-register-allocation-design.md) |
| Success as part of the claim | [proving the compiler](proving-the-compiler-design.md) |
| The ownership rules, the invariant, and the bugs found | [ownership design](../language/ownership-design.md) |
| The processor cost model | [a model of the processor](processor-model-design.md) |
| Separation of a type from its layout | [data representations](datarepr-design.md) |

| Leave behind | Why |
| --- | --- |
| Two front ends, two intermediate languages | the second one never went away |
| A proof file for each code shape | §7 |
| Sixteen files for variants of the C calling adapter | describe the convention once, as data |
| Certificates generated as megabytes of source | §12 |

## 19. Open questions

Mine first where I have a preference.

1. **How do loops without an end compose** (§14)? The [design](../language/outside-world-design.md#11-the-open-questions-one-by-one) has this and
   others.
2. *Answered:* a rule on several operations is an expression on each side (§9).
3. *Answered:* two values that turn out equal later are joined, and scopes don't matter, since a class isn't tied to one (§9).
4. **Does a representation get its own proof style** (§6), or is "memory represents this value" one more fact in the shared
   library of §13?
5. **What does a published `Compiled(f)` contain** (§5): bytes, code, or both, so that callers can place it inside?
6. **What may we assume about the operating system** in the one-thread view (§11)?
7. **How far can the third row of §14 go?** Which measures give a useful bound on depth?

**From the way down** (§10). Minus answered all of these on 2026-12-23. New ones go on from 14.

8. **How is a buffer passed?** *Settled:* a buffer is a pointer and a length, as two words in that order. Dropping a parameter that nobody reads is the optimizer's
   work. Arrays of a fixed size on the stack may come later. They are another thing than `List` and `Vec`: their length is in the type, so it takes no word, and they need room in the
   frame. Nothing is built for them, but a type decides by itself how many words it takes (`words_in`), and a frame has room besides its slots, so there is a place for them.
9. **Which calling convention?** *Settled:* the convention between our own routines is ours to design for speed. It is whatever the current compiler does, and nothing
   more is promised. Heather code can look it up, as the compiler is written in Heather. The C convention is for functions that are declared external in C's style, as with
   `extern "C"` in Rust. So `Convention` stays a parameter, also for each routine that is called, and no limit of the C one may be built into calls between our own routines. The number of the
   way to return is in `rax` today, with the values in `rdx`, `rcx` and so on. Flags or two return addresses would be faster, and are a later change to the convention.
10. **Which processors do we compile for?** *Settled:* the default is the common one, the same as Rust's: `x86-64`, also called x86-64-v1, so every 64-bit x86 processor since 2003.
   It is a named value, `Target`, that `compile` takes, and a command that compiles prints which level it assumed (§10). Newer levels, single features and other processors are
   [worked out in an issue](../../issues/native-processor-levels.md) and not built.
11. **What if a routine is too large?** *Settled:* code and frames over 2 GiB stay refused, by a test. So "every program compiles" has the condition "if it is
   smaller than 2 GiB". Lifting it is [something to think about later](../../issues/native-code-over-two-gib.md).
12. **Who removes the double loops** (§10)? *Settled:* the reader. It makes [one loop for all the results of a loop](../../issues/native-reader-one-loop-for-all-values.md).
13. **Do we take a plan from outside?** *Settled:* not now. `compile_with` stays open for one. What is wanted first is a proof about our own planner: a program that the compiler supports
   always gets a plan that passes. The conditions that remain, such as the size limit and the number of words of arguments, should be things that one can see in the program.

**From the optimizer** (§9). None of these holds anything up: the recommendation is what is built, or nothing is.

300. **Do we add an operation for the high half of a product?** *Settled, and built as recommended:* [`Op::high_product`](#division-and-the-high-half-of-a-product), always on `u64`, since a shorter product fits in a
    longer word. The optimizer uses it for divisions of `u64` by a constant.
301. **How does a fact that is proved in the source reach the optimizer?** *Built as recommended,* on the side of the operations and the optimizer: `known(b)`, whose condition is that `b` is `true`, and which is no code ([section 9](#finding-facts)).
    A program says `if proved(h) { x & 255 } else { 0 }`. *Still open, for the reader:* that hypotheses count by themselves, as in `fn low(x: u64, h: x < 256) → u64 { x & 255 }`. *Recommended:* the reader adds a `known` for each hypothesis in
    scope that it can read as a test. The proofs that places are apart, from the [operations on places](place-operations.md), can come in the same way.
302. **Is every `rule theorem` in an imported file used?** Today yes, so importing a library can change what a function compiles to, and never what it returns. *Recommended:* keep that. The other way is a list in `heather.toml`, which people would forget.
303. **Who moves the test of a loop to its end?** `memcpy` has two jumps in each round and gcc's has one. *Built as recommended,* by the machine stage when it puts [the pieces in order](#the-order-of-the-pieces): it is about where code stands and not about what is computed.
304. **How large may code get for speed?** A loop is split or written out up to 48 operations in all. *Recommended:* leave such numbers in the [planner](../../lib/native/optimize/planner.hthr) until the model of the processor is
    back, and give users no switch for them now.

305. **How does a programmer say that nobody can guess a test?** *Built as recommended,* `if Native::unguessable(xs[m] < c) { … }`: see [a choice in place of a jump](#a-choice-in-place-of-a-jump). Minus agreed on 24 December 2026, and wants the compiler to find
    this out by itself as well, [from a model of the processor](../../issues/optimizer-infers-from-a-processor-model.md).
309. **Two rules for a whole function fit. Which is taken?** For a diagonal matrix, the rules for triangular ones fit too. *Built like this once the reader has such rules* (agreed on 24 December 2026): the one with the most conditions, then what a library says with `before`, then the last one declared, and the report names both ([section 9](#rules-on-whole-functions)). The costs decide first as soon as both sides have a
    proved bound: the cost of a round alone would choose the walk over the binary search.

Settled on 2026-12-22: no new kind of `fn` for asking for code, loops nest, the encoder's proof is ported, e-graphs from the start,
and the kernel starts the compiler, which then runs by itself.
