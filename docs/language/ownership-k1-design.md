# Ownership for the new compiler

> **This is being designed again.** Minus, 2026-12-23: functions must be able to return references, and data must be able to hold
> them. Leaving that out is half a method. So §9 and question 41 are rejected, question 44 is agreed, new memory holds
> something unknown (43), and running out of memory needs a proper model (42). `grow` is a method, `v.grow()`, that takes `&mut`.
> Nothing here should be built as it stands.

Status: **proposed, 2026-12-23**, for part E of [the native compiler](../native/compiler-design.md#13-ownership). What is called *proved* is in
[`owning.hthr`](../../examples/compiler-sketch/owning.hthr), on the compiler's real language, with no axioms. Error messages and the word
`own` are proposals: nothing in the elaborator is built. §10 has the questions for Minus, numbered from 40.

## 1. In short

A Heather function that changes a list gives a new list. The machine wants to write over the old one. That is right when nobody looks at the old one again, and
**ownership is the check that nobody does**.

- **You write ordinary signatures.** `xs: List<u8>` is only read. `xs: &mut List<u8>` is lent and comes back changed. One new word, `own`, gives a buffer away. There is no `owned fn`.
- **Everything inside a function is found.** For each block of memory the compiler knows which name holds its contents *now*. An older name can't be used.
- **A refusal names two places**: the use, and the change that came before it. Nothing is copied behind your back.
- **Where the rules can't see that two parts are separate, you prove it.** It is an ordinary fact about numbers, such as `i ≠ j`.
- **The check is proved.** A program that passes does on a machine that changes memory exactly what the functions say, and touches nothing that wasn't lent. The proof covers loops, branches, joins,
  calls and recursion.

The check is about 400 lines and its proof about 1,400. The old proof had 46,900 lines (0.1 MB of text against 3.6 MB). That isn't the same amount of ground (§8), but it is the part that was hard.

## 2. Four programs

### Swapping two elements

```heather
fn swap(xs: &mut List<u8>, i, j: u64, h: i.toNat() < len(xs), g: j.toNat() < len(xs)) {
    let mut to = Buffer::mk(xs, (by omega: len(xs) <= len(xs)));
    let x = to[i];
    let y = to[j];
    to[i] := y;
    to[j] := x;
    xs := to.items;
}
```

`Buffer` keeps the bound next to the list, so that `to[i]` stays in range after a write. This is what happens to the program:

**1. `&mut` disappears.** `swap` takes a list and returns a list. The call puts the result back in its place. That works today.

**2. The reader makes code.** Each result gets a number:

```text
v0 = xs    v1 = i    v2 = j
v3 = load(v0, v1)
v4 = load(v0, v2)
v5 = store(v0, v1, v4)
v6 = store(v5, v2, v3)
return v6 in the place of v0
```

This is still a function on values. `v0`, `v5` and `v6` are three lists, and a proof can use all three.

**3. The check goes through it with one table:** what does block `a`, the one of `xs`, hold now?

| | `a` holds | |
| --- | --- | --- |
| at the start | `v0` | lent, so it may be changed |
| the loads | `v0` | reading changes nothing |
| `v5 = store(v0, …)` | `v5` | `v0` is gone |
| `v6 = store(v5, …)` | `v6` | `v5` is gone |
| `return v6` | `v6` | it has to come back in `a`, and it does ✓ |

**4. The machine writes in place.** `store` becomes one move to memory. *Checked:* `swap_checked`.

**Refused.** This one reads `xs` too late:

```heather
fn first_then(xs: &mut List<u8>, h: 0 < len(xs)) → u8 {
    let old = xs;
    xs[0] := 7;
    old[0]
}
```

```text
error: `old` is read after its buffer was changed
  3 |     xs[0] := 7;
    |     ---------- this writes over the contents that `old` means
  4 |     old[0]
    |     ^^^ used here
  help: read `old[0]` before the change, or write `copy(xs)`
```

In the sketch the refusal is a value, `used_up(0, 3)`: value 0 is used, and value 3 has taken its place. *Checked:* `lent_and_read_too_late`.

### Insertion sort

```heather
fn sort(xs: &mut List<u8>, n: u64, room: n.toNat() <= len(xs)) {
    let mut to = Buffer::mk(xs, room);
    for i in n {
        // Move the byte at `i` down to its place, `k` steps.
        let mut k = 0;
        while k < i && to[i - k] < to[i - k - 1] {
            let x = to[i - k];
            to[i - k] := to[i - k - 1];
            to[i - k - 1] := x;
            k := k + 1;
        }
    }
    xs := to.items;
}
```

A loop is a label with parameters, and each round jumps back to it. The question at a label is always the same: **where does each buffer parameter lie, whichever way we came?**

- At the start, `to` is what `a` holds.
- Each round of the inner loop ends with the result of its second store, and that is what `a` holds then. So `to` lies in `a` at the start of every round.
- The loop changes `a`. So everything else that was known of `a` is gone inside the loop and after it, *also in the first round*. That is how a loop that reads the old list is caught.

You write no invariant. The compiler guesses where the parameters lie and what the loop changes, and the check tests the guess.

*Checked:* `sort_checked`. **But that code is written by hand.** The [`sort`](../../lib/native/examples/sort.hthr) of the examples is refused today with `used_up(4, 8)`, and the refusal is right. The reader
makes one copy of the inner loop for the buffer and another for the counter, and the second starts from a buffer that the first has changed. [The reader will make one](../../issues/native-reader-one-loop-for-all-values.md),
as Minus settled. Nested loops, calls and an `if` with stores in a loop are read twice as well (§6).

**Refused.** A sort that compares with the unsorted list in its loop: `xs[i - k] < to[i - k - 1]`. `xs` is gone from the first round on. *Checked in small:* `reads_the_old_one`.

### A buffer that grows

```heather
// A sketch: there is no `Vec` in the library yet.
fn push(v: &mut Vec<u8>, x: u8) {
    if v.len == v.room { v := grow(v); }
    v[v.len] := x;
    v.len := v.len + 1;
}

fn grow(v: own Vec<u8>) → Vec<u8> { … }      // takes the old one, gives a larger one
```

After the `if`, the buffer is either the old block or a new one. So at that label `v` can't mean "block `a`". It gets **a name of its own**, and whatever arrives is handed over to it.
Two things have to hold for that: the block may be given away, and nobody else here still has it.

So the check knows two kinds of label parameter, and that is all it needs for growing, for `if c { xs } else { ys }`, and for two buffers that swap roles each round:

| At a label, `v` | means | and the value that arrives |
| --- | --- | --- |
| **stays in `a`** | the block from outside | has to lie in `a` |
| **has its own name** | some block, this parameter's alone | is handed over |

The same table says what a routine's results are. A `&mut` parameter stays in its place. A new buffer is the caller's own.

One thing follows for `push`. It was lent `v` and may end with another block. So for a `Vec`, `&mut` lends *the variable*, pointer and all, as in Rust. For a list whose length can't change, it lends the
contents. The routine then returns the pointer only if it can have moved.

*Checked and proved:* `push_many_code`, a loop that grows its buffer in some rounds. It is written by hand in the form "takes the buffer, returns one".

**Refused:**

```text
let old = v;
v := grow(v);
old[0]                       error: `old` was given to `grow`, which may have moved or freed it      used_up(0, 2)
```

```text
fn count(v: Vec<u8>) → … { … grow(v) … }
                             error: `grow` takes its argument, and `v` was only lent for reading      only_read(0)
                             help: take `v: own Vec<u8>`, or grow a `copy(v)`
```

### A hash table

```heather
fn lookup(keys, vals: List<u64>, n, k, missing: u64, …) → u64 {
    let mut i = 0;
    while i < n && keys[i] != k { i := i + 1; }
    if i < n { vals[i] } else { missing }
}

fn put_in(keys, vals: &mut List<u64>, slot, k, v: u64, …) {
    keys[slot] := k;
    vals[slot] := v;
}
```

`lookup` only reads, so its caller may pass the same list twice and go on using it. `put_in` changes two buffers. Its signature says that they are separate, because two lent places in one call always are. The check of
`put_in` uses that, and the check of each *caller* shows it. *Checked:* `lookup_checked`, `put_in_checked`. A real table hashes `k` to a first slot and grows when it is full. Both are the steps above.

**Refused** inside, and at a call:

```text
let before = keys;
keys[slot] := k;
before[slot]                 error: `before` is read after its buffer was changed        used_up(0, 5)
```

```text
put_in(&mut t, &mut t, …)    error: `t` is lent twice in one call, and may be changed    shared(0, 0)
```

## 3. What you write

| You write | It means | The caller afterwards |
| --- | --- | --- |
| `xs: List<u8>` | I only read it | still has it |
| `xs: &mut List<u8>` | I may change it, and it comes back | has the new contents |
| `xs: own List<u8>` | It is mine now | can't use it |
| `→ List<u8>` | The result is the caller's own | owns it |

- **`owned fn` isn't needed.** It marked functions that the old checker looked at. Now every function that is compiled is looked at, and the signature has the rest.
- **The words mean nothing in a proof.** `own` and plain are the same function type, and a theorem may use `xs` as often as it likes. They are conditions of *compiling*, as [agreed for files](outside-world-design.md).
- **A signature is tested on both sides.** The routine is checked against it, and so is each call. Nobody trusts it.
- **One consequence:** `fn fill(xs: List<u8>, …) → List<u8>`, as the native examples are written today, would only read `xs`. It becomes `own` or `&mut`.

The compiler could infer all this from the body. It should do so for a helper that isn't exported, and show the result. For an exported function a small change to its body would otherwise change what its callers may do.

**The messages.** There are few, and each says what to do:

| Refusal | Says | What helps |
| --- | --- | --- |
| `used_up(v, by)` | `v` is used, but `by` has changed its buffer or taken it | use it earlier, or `copy` |
| `only_read(v)` | `v` was lent for reading, and this changes it or gives it away | `&mut` or `own` |
| `shared(v, w)` | both are the same buffer, and one of them may be changed | separate them, or prove that the parts are |
| `elsewhere(v)` | this should come back in the place that was lent, and lies elsewhere | return it as a result |
| `no_plan` | a guess of the compiler didn't hold | a bug of ours: report it |

The sketch also has `no_place(v)`, for constant tables, which it leaves out.

## 4. The facts

Section 13 says that the checker proves `Unique(xs)` or `Apart(a, b)`. **Half of that can't be right**, and seeing why made the design simple.

**`Unique(xs)` isn't a fact about `xs`.** `xs` is a list, and equal lists are equal. If `Unique([1, 2])` were a theorem, it would hold of every `[1, 2]` in memory, however many there are. Being the only
one is a property of a *name at a point in the program*. So it is an entry in the check's table. You never prove it, and no theorem mentions it.

**`Apart` is a fact about numbers.** "`i` and `j` differ", or "`[a, a + n)` and `[b, b + m)` don't overlap", is an ordinary proposition. `omega` finds it or you prove it. That is where your own proofs go in.

| | made by | used by |
| --- | --- | --- |
| **which name each area holds now** | the check, on the compiler's language | the optimizer: may this load move past that store? The machine: which address is this? |
| **`Apart` for spans of numbers** | `omega`, or your proof | the check, for two parts of one buffer |
| **`Apart` for addresses** | one theorem, from spans in one block | `Frame` in `lib/x86/Thread`, for every store |

The last row mostly exists: [`Range::Apart`](../../lib/x86/Thread/Ranges.hthr), and `elements_apart` in [`shows.hthr`](../../lib/native/machine/shows.hthr), which goes from `i ≠ j` to bytes that don't overlap.

**How your proof gets there.** Code has no proofs in it. But the meaning of an operation already includes what must be true for it, `Fine(o)`. For `load` that is the bound, and the reader proves it from what
you wrote. An operation that lends two parts gets `Fine` = "the parts don't overlap". So `i ≠ j` travels on the same road as `i < len(xs)`. The check only sees an operation that gives two separate areas.

### Lending an element, and two at once

`f(&mut xs[i])` needs nothing in memory when the element is a word: load, call, store. It needs `i < len(xs)`.

```heather
swap(&mut xs[i], &mut xs[j])
```

This loads both, calls, and stores both. **It asks for a proof of `i ≠ j`.** Without one, both results would go to the same place, the last would win, and nothing would tell you. `omega` finds the
proof after `if i != j`, in a loop with `j < i`, and so on. Otherwise:

```text
error: can't show that `xs[i]` and `xs[j]` are different elements
  help: test `i != j` first, or give a proof: `have h: i ≠ j = …`
```

(`swap(xs, i, j)` from §2 needs no such proof. It lends the whole list once.)

**Larger parts are lent by address.** `let (a, b) = xs.split(m)` gives two buffers, and joining them gives `xs` back. When they are neighbours in one block, both cost nothing. In the check, areas become a tree: while `a` and
`b` are lent, `xs` isn't there. This is designed but **not in the prototype**.

## 5. Where the check lives

**On the compiler's language (§6 there), as early as possible.** Three places were possible:

- *On the elaborated function.* It has names and source lines, but also `match` on records, casts, `Loop` and hundreds of library functions. The old checker worked on a language close to this, and needed rules for all its forms.
- *On the machine.* The back end has such a check today, and it is proved. Each buffer has an area and a version, each store makes a new version, and old versions can't be read. But it only says `ok = false`, on code
  that nobody wrote. A buffer parameter has to lie in the same area for every jump, so nothing can grow, and calls aren't compiled.
- *On the compiler's language.* It has five ways to go on and a call. So the proof has six cases.

```text
your function ──elaborate──▶ function + signature ──read──▶ code ──check──▶ code ──optimize──▶ code ──select──▶ machine code
                                │                            ▲      │                      │
                                └── what each parameter allows ─┘      └── refusal, at a source line   └── checked again
```

- **The elaborator** passes on what the signature says, and nothing else.
- **The reader** adds a list from value numbers to source lines. The code itself stays as it is. A wrong line can only spoil a message.
- **The optimizer** is where ownership can break after it was checked. A graph of equal values sees two stores `store(v0, i, x)` as one. A pass that writes a load only where its result is needed may move it behind the store that destroys the buffer.
  Both keep the function's meaning, and both can make it impossible to compile. So the check runs again after the optimizer, and if it refuses, the compiler goes on with the code from before. It is cheap enough for that. The user
  never sees this refusal.
- **The machine** keeps its versions, but its test becomes a theorem: *code that passed the check isn't refused for its buffers.*

## 6. What is proved, and what the prototype taught

**The theorem,** `in_place_right`, in words:

> Take a program in which every routine passes the check. Take any routine and any arguments for which the function returns `x`. Start the machine with the buffers in memory, where each one that may be changed shares its
> block with no other argument. Then the machine returns, and:
> 1. what it returns, and the memory that this points to, is `x`,
> 2. each buffer that should come back in its place lies there, and each result that is the caller's own is new or was given away, and shared with nothing,
> 3. every other block of memory holds what it held before.

`each_run_right` adds that there is only one way to run, so this is what *every* run does. For one real function, as the reader gives it, `fill_in_place` says:

```heather
runs of `fill` on block b, which holds xs, end in a memory `out` with
    out(b) == Some(contents(fill(xs, n, v, room)))    and    out(c) == mem(c)   for every other block c
```

**What the compiler gains.** The first point replaces "the test said ok" by a theorem. The third is what a *caller* needs to keep everything else that it knows, and the back end can't compile calls without it.

**What the theorem doesn't say.** It is about calls that return, as `Goes` is. It doesn't say that memory is freed. It assumes that `grow` finds a free block. Memory is blocks of numbers and not bytes. That step is
done already, in `shows.hthr`.

### What turned out differently

- **The invariant has four lines.** A name that is there lies in its block. Its area is in use. The block exists. An area that may be changed shares its block with no other. The old one had about thirty conditions.
  Two lemmas do most of the work: entering a label's scope, and looking back out of it. Block, loop and call each use both, so the loop is no harder than the block.
- **Guessing and checking come apart.** My guess of what a loop changes was too small, and the growing buffer was refused with `no_plan`. The repair changed the guess and two lines of the proof. Guesses are free to be
  clever, since nothing is proved about them.
- **Every test is needed.** I removed seven, one at a time. Each time the proof failed.
- **Reading together needs no rule.** Two names for one buffer are fine until one of them may be changed. `read_twice` returns the same list twice, for reading.
- **An allocator is a routine like any other.** `grow` is one whose result is the caller's own. That a free block shares nothing is one line (`grow_kept`). The language needs no new operation.
- **The reader does more twice than we knew.** Besides a loop with two results, it reads a loop in a loop, a call in a loop and an `if` with stores in a loop twice, even when only a `Buffer` comes out. In place, each of these is
  refused. It has to be repaired before ownership is useful.
- **The first version is slow for deep nesting.** It looks at a loop's body several times, so the cost multiplies with each level. The back end's versions avoid that: a loop makes *one* new version, and no list is compared.

## 7. Memory

**Who allocates.** A library routine, called by `grow`, `copy` and the like. Its result is the caller's own. A plain update never allocates, because it is refused instead.

**Who frees.** The owner, after the last use. The compiler puts the call there. It knows the place from the same table: the block's last name isn't used again on this way. Then the invariant needs a fifth line, "each block of ours has a
name", and the theorem a fourth point, "nothing is lost". For files, losing one is a refusal, since closing it can fail. For memory, freeing can't, so it is automatic.

**What a growable buffer is.** A value whose *meaning* is a list, `Vec<A>`, and whose *representation* is a pointer, a length and how much room there is. That fits what is settled: a plain buffer is a pointer and a length. What the
memory after the last element holds isn't part of the meaning. So nobody has to clear it, and no program can see it.

**Running out.** The result of a `push` is a list, and a list has no "there was no room". There are two honest ways:

```heather
v.push(x);                       // the run may stop here
match v.try_push(x) { … }        // you decide
```

For the first, the theorem about the compiled program gets a second outcome, as the design has for [`Nat` without a limit and for deep recursion](../native/compiler-design.md#recursion):

> The run returns what the function says, **or** it stops with "out of memory", having touched only what it owned.

A program that never allocates has a theorem without the second half. So `sort` can't run out, and you can see it in the statement. If one also proves how much a program needs, the second half can go for a machine that has that much. The
second way is an ordinary function on a heap that is lent as a [thing](outside-world-design.md).

**Arrays on the stack** may come later as their own type. For the check, such an array is an area that the routine owns and may not give away. The old compiler's trick, a hidden `&mut` parameter, is the same thing.

## 8. The other designs

**A. Ownership in the types**, as in Rust, or as linear or unique types in Clean. `Unique(List<u8>)` would be another type than `List<u8>`.

*For it:* it is well understood, and errors come while type checking. *Why it lost:* a type is there for proofs too. Then `len`, `append` and every lemma exist twice, for unique lists and ordinary ones, or everything is generic in it. The
FP² paper names that doubling as the drawback of uniqueness types (§1.4.1). A proof about `swap` wants `xs` before and after at the same time, which a linear variable forbids. And the kernel or the elaborator would have to be trusted with it, or proved.

**B. Counting at run time**, as in Lean and Koka. Each buffer counts its users. A write looks at the count and copies if it isn't one.

*For it:* it never refuses, and one function serves both cases. *Why it lost:* a copy that nobody asked for is what we agreed against. Whether `sort` is in place would depend on a caller far away. The theorem would then say "right, at some
cost", and each buffer needs a counter. It remains a good *library*: a type `Shared<T>` for the programs that want it.

**C. References as values, with a borrow checker,** as in the old compiler. It had a heap, views that can be stored, joined and returned, a checker for them, and a proof by simulation.

*For it:* it accepts the most, since a function can return a reference into its argument. *Why it lost:* about ten of the 25 bugs in the table below are about views, mostly at joins. Without views as values, those bugs can't be written down.

**D. A check on names,** this design. It gives up returned and stored references (§9). In exchange it has no lifetimes, and its proof fits in one file.

**What others have shown.** [Aeneas](https://arxiv.org/abs/2206.07185) turns safe Rust into pure functions. A `&mut` parameter becomes a function that returns the new value, which is our `&mut` read backwards. For a function that *returns* a `&mut` it
makes a second, "backward" function that says how the change flows back. That is the way to go if we ever want returned references. The proof that its borrow checking is sound came in a [later paper](https://arxiv.org/abs/2404.02680), which also
adds joins and with them loops. [FP²](https://www.microsoft.com/en-us/research/publication/fp2-fully-in-place-functional-programming/) has simple rules for functions that need no allocation at all, with owned and borrowed parameters like ours. It is about
trees and lists of cells. It calls sorting an array in place "much harder" and leaves it out. The rules check a function, but not its callers. For those, Koka counts at run time.

### The old work, part by part

About 117,000 lines in `lib/lang/ownership`, in the tag `legacy-final-2026-12`. I counted the lines there. I didn't run its proofs again.

| Part | Lines | | Why |
| --- | ---: | --- | --- |
| `checker.hthr` | 1,234 | **again, simpler** | The rules for moving and lending carry over. The rules for each kind of expression go, since the language has six forms |
| `steps`, `atom`: paths and when two are apart | 801 | **carry over the idea** | It is `Apart` for fields and indices. It becomes a statement about spans |
| `run`, `verdict`, `level2`: what a program does with a heap | 1,138 | **again, simpler** | The machine in the sketch has 160 lines |
| `body`, `shape`, `sequences`, `io` | 2,445 | **drop** | They read the source language and connect views to lists. A few laws about parts of lists may come back in step 5 |
| `checker_diag` | 636 | **drop** | It found the reason after the fact. Now the check returns it |
| `oracle`: tests the invariant on many programs | 572 | **carry over the idea** | It found five bugs before the proof did. Useful again when parts are lent |
| `sound*` | 46,920 | **drop**, keep the bugs | Roughly 28% is about calls, 22% joins, 12% static facts, 11% writing back, 8% views. Here a call is 320 lines, a join is part of "jump", and the rest doesn't exist |
| `spec_*`: laws for lists and views | 6,808 | **drop** | They tie views to lists. The laws for windows that we need are in [`window.hthr`](../../lib/std/data/list/window.hthr), but for a write next to a window |
| `placement*`, `place_complete` | 27,383 | **drop**, keep the statement | "The right answer, or a stop because there is no room" is the theorem of §7. The back end has areas already |
| `owned*` | 20,066 | **drop** | 14,000 lines read functions and prove it. The new reader replaces them. `owned_modular`'s idea stays: a call is checked by its signature |
| `owned_pin*` | 8,928 | **drop** | One proof for each shape of code |

The comparison isn't quite fair. The old proof covered views and writing back, which we don't have, and the byte layout, which the back end does. Splitting buffers will add to ours. I expect hundreds of lines and not thousands, because it adds one operation
and no new way to go on. If the proof for step 5 below goes over 1,500 lines, the design is wrong somewhere, and we should stop and look.

### The bugs, as tests

The old soundness proof and its oracle found these. *Sketch* names the theorem that tests it here.

| What went wrong | Then | In the new design |
| --- | --- | --- |
| One new object returned twice; a moved parameter returned twice | A1, A2 | *Sketch:* `given_twice` |
| An arm of a join gives one owner twice | J2 | same rule. *Sketch:* `given_twice`, and `two_copies_in_a_loop` for a loop |
| A borrow becomes ownership at a join, or is merged with an owned value | J1, J4 | *Sketch:* `gives_away_a_loan` |
| "New" is claimed for something that isn't | J3 | *Sketch:* `gives_away_a_loan`, `grows_a_loan` |
| A read loan lent on for writing | S1 | *Sketch:* `grows_a_loan` |
| Overlapping arguments of one call | | *Sketch:* `copy_to_itself` |
| The callee's word is taken for where its result lies | S3 | *Sketch:* `comes_back_elsewhere` |
| A loop's result taken from the start of the pass | S4 | *Sketch:* `reads_the_old_one` |
| A body that ends in the wrong kind of exit; a result that names no parameter | A6, A4 | Exits are typed. A signature that names a wrong place is refused at each call |
| A missing function runs as an empty one | S7 | In `ActsOnce`, no code means no run |
| **Sharing equal expressions hides a use after a move** | S8 | *Open:* a rule for the optimizer (§5). Test: two equal stores into one buffer, with a write between them |
| Wrong scale for wide elements; mixed widths | S5, S6 | *Open here,* since the sketch has no bytes. `shows.hthr` proves it for each width |
| **The index changes before the element is put back:** `f(&mut xs[i], &mut i)` | A5 | *Open:* a test for the elaborator when `&mut xs[i]` comes. The index has to be read once, before the call |
| Views: a child still in use, a region with a local or changed index, one of two ancestors lost, one view used twice | A3, J5–J11, S2 | Can't be written. **If returned or stored references ever come, these come back**, and with them the tests |

Three valid programs that the old checker refused are worth keeping as tests as well: a read after a write in only one arm, an owner that reads a part while another is lent, and a choice between two windows at a join.

## 9. Compared with Rust

**What we give up.**

- *References in results and in data.* No `iter_mut()`, no `entry(k).or_insert(v)`. One writes `m.update(k, f)`, returns an index, or returns the changed thing.

```rust
fn longest<'a>(a: &'a mut Vec<u8>, b: &'a mut Vec<u8>) -> &'a mut Vec<u8>    // can't be said here
```

- *Buffers in buffers, at first.* The sketch gives each variable an area. A `Vec<Vec<u8>>` is many blocks. Question 46 says how I'd do it.
- *Closures that keep a loan,* as [settled for callbacks](outside-world-design.md), and threads that share memory. Nothing here is about threads.

**Where we do better.**

- *Two elements at once,* with a proof and no test at run time. In Rust one needs `split_at_mut`, `get_disjoint_mut` (which tests while running), or `unsafe`.

```heather
if i != j { mix(&mut xs[i], &mut xs[j]); }
```

- *The old value stays, in proofs.* `theorem sort_right: Permutation(xs, sort(xs))` speaks of before and after. Rust's verifiers need notation for it, such as `old(xs)`.
- *No lifetimes.* There is nothing that could outlive its owner.
- *The check is a theorem.* A mistake in it can't make a wrong program. It can only make the proof fail.
- *Whether memory can run out stands in the statement.* In Rust, a `push` that finds none ends the program, and no signature says so.

## 10. The order of work, and the questions

Each step is useful if the next one never comes.

| | Step | Strong when | Touches | Needs |
| --- | --- | --- | --- | --- |
| 1 | **The reader reads everything once** | `sort` and `planned` compile, and no loop, call or `if` appears twice | `lib/native/read.hthr`, `forms.hthr` | whoever has the reader. It is [settled](../../issues/native-reader-one-loop-for-all-values.md) |
| 2 | **The check in the compiler,** with versions in place of functions and lists, and a reason for each refusal | all native examples pass or are refused for the stated reason. The theorem is proved for it. Five nested loops check quickly | new `lib/native/owning/`: areas and versions, check, proof, tests from §8 | nothing |
| 3 | **The machine follows it:** label parameters with their own area, and calls that change buffers | a theorem: what passes isn't refused for its buffers. Two buffers that swap roles compile, and `sort` that calls `swap` | `select`, `shows`, `selected`, `compiled` in `lib/native/machine` | `claude/machine-code` for calls. Steps 1 and 2 |
| 4 | **Signatures and messages:** `own`, a deal for each function, source lines | the refusals of §2 look as they do there, tested from the command line | elaborator, `read.hthr`, `crates/k1-cli` | the notation session for the word, and the reader for the lines |
| 5 | **Parts:** `split`, `&mut xs[i]`, two at once with `i ≠ j` | quicksort on two halves. `f(&mut xs[i], &mut i)` is right | one operation in `op.hthr`, its case in the proof, spans to addresses, `lend.rs` | step 2. The operation concerns the optimizer too |
| 6 | **Memory:** an allocator, freeing, `Vec`, running out | a growing hash table. "Right, or no room" is proved, and nothing is lost | `lib/native/owning`, `lib/std`, the contract of a program | step 3, part G for getting memory from the system, and `claude/object-files` for a program that runs |

**The optimizer** needs one agreement and no code from here: the check runs again after it, and the older code is the way back (§5). It should also keep a store from being merged with another. I looked at
`claude/optimizer` as of `8c10c50c6`. It marks operations on buffers as "in order", which is the right hook.

Step 2 and the optimizer both want to know what a block holds now. The areas and versions of step 2 should be the only answer, as section 13 of the compiler's design asks.

### Questions

**40. What is the word for giving a buffer away, and does a plain parameter mean "only read"?**

```heather
fn grow(v: own Vec<u8>) → Vec<u8>
```

Choices: (a) `own` before the type, and plain means read. (b) `move v: …`, the same with another word. (c) Plain means giving away, and `&xs` means read, as in Rust. *Recommended:* (a). Most parameters are only read, so they should need nothing. It changes the
meaning of today's `fill(xs: List<u8>) → List<u8>` when compiled: it has to say `own` or `&mut`.

**41. May a function return something that it was only lent?**

```heather
fn pick(xs, ys: List<u8>, c: u8) → List<u8> { if c == 0 { xs } else { ys } }
```

Choices: (a) No: it takes `own`, copies, or returns an index. (b) Yes, for reading: the result then blocks both arguments until its last use. *Recommended:* (a) now. The check and the proof already allow the simple form of (b), a result that
*is* one lent parameter (`read_twice`). What is missing is a way to write it.

**42. What happens when memory runs out?** For `v.push(x)`. Choices: (a) The run may stop, and the program's theorem says so. (b) Each function that allocates returns an answer that one has to look at. (c) An allocator is lent to each function that allocates.
*Recommended:* (a) as the usual way, with `try_push` for who wants to go on. (c) can be a library for those who want several heaps.

**43. What does new memory hold?** `Vec::with_room(100)`. Choices: (a) Nothing that one can see: the length is 0 and the rest isn't part of the value. (b) Zeros, always. *Recommended:* (a) for `Vec`, and (b) for `List` buffers made with a length, since a
function must give the same list each time.

**44. What if `i ≠ j` can't be shown?** `mix(&mut xs[i], &mut xs[j])`. Choices: (a) Refuse, and ask for a proof or an `if`. (b) Allow it, and say that the last one wins. (c) Test at run time, and stop. *Recommended:* (a). With (b) a wrong index is silent.

**45. When does one see a refusal?** Choices: (a) Only when a function is compiled. (b) Always, for each function that could be compiled. *Recommended:* (a), and in the editor for functions that have native code. Many functions are written for proofs, and
those may use a list as often as they like.

**46. Is a buffer of buffers one area or many?** `rows: Vec<Vec<u8>>` and `rows[i][j] := 7`. Choices: (a) One: whoever owns `rows` owns everything in it, and lending `rows[i]` is lending a part. (b) An area for each row. *Recommended:* (a). It is what `own` should mean for any
value, and it uses step 5 again. To take a row out, one puts another in its place. It is the question where I'm least sure, since nothing about it is proved.
