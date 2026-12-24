# Ownership for the new compiler

Status: **proposed, 2026-12-24**, for part E of [the native compiler](../native/compiler-design.md#13-ownership). This is the second design. In the first, functions couldn't return
references and data couldn't hold them. Minus rejected that as half a method, and this one starts from there.

What is called *proved* is in [`references.hthr`](../../examples/compiler-sketch/references.hthr), without axioms, for a small language with references, loops and calls. What programs mean is in
[`meaning.hthr`](../../examples/compiler-sketch/meaning.hthr). Nothing is built in the elaborator, so error messages and new words are proposals. The questions for Minus are in §12.

## 1. In short

Updating a list gives a new list. The machine wants to write over the old one. That is right as long as nobody goes on using something that the write has spoiled. **Ownership is the check for that.**

- **A reference is a place.** `&mut xs[3]` means "element 3 of `xs`". It isn't a copy of the element, and nothing is given back when it ends.
- **The owner is always current.** `*r := 5` updates `xs` at that moment, in the meaning as on the machine.
- **So references are ordinary data.** A function can return one. A struct, an `Option` or a `Vec` can hold them. They need no rule of their own.
- **On the machine a reference is an address.** The one danger is that the thing at the address has moved or is gone. That is all the check looks for.
- **You write no lifetimes inside a function.** The check finds everything, and it has an answer for every program. That is a theorem (`never_stuck`), so "the compiler couldn't work it out" doesn't exist.
- **What passes is right.** That is a theorem too (`references_right`).

## 2. What a reference is

```heather
let r = &mut xs[3];
*r := 5;
let n = *r + 1;
```

| | in a proof | on the machine |
| --- | --- | --- |
| `r` | the place "element 3 of `xs`" | the address of that element |
| `*r := 5` | `xs := update(xs, 3, 5)` | one store |
| `*r` | `xs[3]`, of the `xs` of now | one load |
| `r` isn't used any more | nothing happens | nothing happens |

A place is a path: a field, an element, what lies in a box, and so on inwards. Paths are plain data, like a list of numbers. That matters: a value can hold one, two can be compared, and a type that contains them is an ordinary type.

`&T` for reading is simpler still. It means the *value*, and the machine looks at it where it lies. It is spoiled by any write that might hit it.

### Several names for the same memory

This was the unclear part of the first design. Here is one array `xs: Vec<u64>` with three names for parts of it:

```heather
let a = &mut xs[0];
let b = &mut xs[i];        // maybe the same element
*a := 1;
*b := 2;
let n = *a;                // (1)
swap(a, b);                // (2)
xs.push(7);
*a := 3;                   // (3)
```

- **(1) is allowed**, although Rust refuses it. `a` and `b` are two places in one list. After the two writes the list is `update(update(xs, 0, 1), i, 2)`, and `n` is its element 0. So `n` is 2 if `i = 0`, and otherwise 1. The machine
  gives the same answer, since it has two addresses that may be equal. Nothing is wrong here, so nothing is refused.
- **(2) is refused**, because `swap` is a function that is given *two* things. Its own text says "put what is in `y` into `x`, and the other way round", and its theorems speak of two separate values. That is only true if the places are apart.
  With `if i != 0 { swap(a, b); }` it passes.
- **(3) is refused.** `push` may move the elements to a larger block. The place "element 0 of `xs`" is still there, but the address in `a` is the old one.

So there are two questions about names, and they are different:

| | asks | asked when |
| --- | --- | --- |
| **May `x` still be used?** | does it hold the present address of its place? | each time it is used |
| **Are `x` and `y` apart?** | does neither lie inside the other? | when both are lent to one call, and to decide whom a change can spoil |

**"Unique" isn't a rule any more.** You may have as many names for one thing as you like. The first design had `Unique` as a property of a name at a point in the program. It is gone. What remains is `Apart(p, q)`, which is an ordinary proposition about two
places. Copying a reference is allowed too. The two copies just aren't apart, so you can't lend both to one call.

## 3. The programs that decide it

Each one shows what you write, what it means, what the check knows, and what the machine does. The names in brackets are the tests in `references.hthr`.
The prototype has lists of nodes and cells. It has no ranges, no `&T` and no types with several shapes, so some programs are marked **not in the prototype**.

### An iterator that gives out `&mut`

```heather
struct Iter<A> { at: &mut List<A> }

fn next(it: &mut Iter<A>) → Option<&mut A> {
    match it.at {
        Nil => None,
        Cons(x, rest) => { it.at := rest; Some(x) }
    }
}

let a = it.next();
let b = it.next();         // `it` is lent again, and `a` is still good
swap(a, b);
```

- **Means:** `it` holds a place in the list. `next` gives the place of the element, and moves `it` one node on.
- **The check:** `next` says of itself that it moves no node (`steady`). So the second call can't spoil `a`. That `a` outlives the loan of `it` is nothing special: `a` is a place in the *list*, and not in `it`.
- **The machine:** a load of `it.at`, a test for the end, an addition, and a store. `Option<&mut A>` is one address, or 0.

*Checked:* `next`, `two_from_iter`, and the loop over it, `adds_one`. The `swap` at the end needs `a` and `b` to be apart. The prototype wants a proof
for that. `next` should say it: "the result is one of the places that `it` held, and `it` holds it no longer". Signatures can't say that yet (step 2).

**For a proof** this has to be better than places, since `for x in xs.iter_mut() { *x += 1 }` should be a `map`. It is: the library proves `for_each(xs, f) == map(xs, f)` once (`each_place` in `meaning.hthr`), and no later proof mentions a place.

### Get, or insert

```heather
fn or_insert(m: &mut Map, k: u64, v: u64) → &mut u64 {
    let mut r = &mut m.entries;
    while let Cons(e, rest) = r {
        if e.key == k { return &mut e.val; }       // out of the middle of the loop
        r := rest;
    }
    *r := Cons(Entry { key: k, val: v }, Nil);
    …
}

*m.or_insert(word, 0) += 1;
```

This is the program that Rust's present checker refuses. It thinks that the loan for the early return is still there at the insertion.

- **The check** has one table for each way. On the way that returns, `e` is good, and it goes out with the result. On the other way, `r` is good, and nothing else is needed. Where the two ways meet, only what both know stays.
- **For a proof:** `or_insert` returns a new map and a place in it. `*p += 1` updates the map there.

*Checked:* `gets_or_inserts`, with the element as its own key. `entry(k)` that returns an `Entry` works in the same way, once types with several shapes are in.

### The longer of two

```heather
fn longest(a, b: &mut List<u8>) → &mut{a, b} List<u8> {
    if a.len() < b.len() { b } else { a }
}

let r = longest(&mut x, &mut y);
r[0] := 5;
let n = x.len();                    // allowed: a write to an element doesn't move anything
x.push(1);
r[0] := 6;                          // refused
```

- **Means:** a place in one of two owners. Which one, only the run knows.
- **The check:** `r` lies somewhere in `a` or `b`. Whatever may move `x` or `y` spoils `r`.
- **The machine:** the result is an address. It was chosen by the branch.

*Checked:* `reads_behind_longest`, `stale_after_longest`. The same for `if c { &mut xs[i] } else { &mut ys[j] }`: `either_array`.

### Walking down with a reference that moves

```heather
fn append(xs: &mut List<u64>, x: u64) {
    let mut r = &mut *xs;
    while let Cons(_, rest) = r { r := rest; }
    *r := Cons(x, Nil);
}
```

- **The check:** at the start of each round, `r` lies somewhere in `xs` and is good. That holds again at the end of the round, so the loop is done.
- **The machine:** the loop is a load and an addition. The insertion takes a new block, fills it, and writes its address at `r`.
- **For a proof:** the loop only goes from a place to one inside it, and touches `xs` nowhere else. So the compiler can show it as a function on what lies *at* the place, and going down is calling it again:

```heather
fn append(xs, x) = match xs { Nil => [x], Cons(y, rest) => Cons(y, append(rest, x)) }
```

*Proved down to memory:* `append_in_place`. If memory holds the list `xs`, the run ends, memory then holds `xs ++ [x]`, and no word outside the list's own memory has changed. *Proved for proofs:* `same_meaning`, that both readings agree.

### Inserting at a cursor in the middle

```heather
let mut r = &mut xs;
for _ in n { r := &mut r.rest; }
let mut node = Cons(x, Nil);
swap(r, &mut node.rest);
swap(r, &mut node);
r.rest …                              // `r` is still good
```

`swap` moves whole trees by exchanging two words. Everything *inside* them is spoiled, since "the third element of `*r`" is now something else. `r` itself is the cell and not its contents, so it stays. *Checked:* `inserts_at_cursor`.

### A list of references

```heather
let mut out: Vec<&mut u64> = [];
for x in xs.iter_mut() { if big(*x) { out.push(x); } }
for x in out { *x := 0; }
```

**The check** has an entry for each owner: the places that are stored somewhere in it. When `x` goes into `out`, that entry gets everything that is known of `x`. `push` moves the blocks of `out`, and the stored places lie in `xs`, which is apart. So they stay good.
*Checked:* `collects`, where `out` is a list of nodes that is built in the loop.

### A row of a table

```heather
let row = &mut rows[i];               // rows: Vec<Vec<u8>>
row[j] := 5;
let other = &mut rows[k];             // maybe the same row
row[j] := 6;                          // fine
swap(other, &mut fresh);
row[j] := 7;                          // refused, unless k ≠ i
```

`rows` owns everything in it, so a place can go through several blocks. *Checked:* `row_of_rows`, `row_replaced`.

### Quicksort with `split`: not in the prototype

```heather
fn sort(xs: &mut [u8]) {
    if xs.len() < 2 { return; }
    let p = partition(xs);
    let (a, b) = xs.split(p);
    sort(a);
    sort(b);
}
```

- **Means:** `xs := sort(take(p, xs')) ++ sort(drop(p, xs'))`, where `xs'` is what `partition` made. Each call to `sort` is an ordinary function on a list.
- **The check:** a range of elements is a place as well. `split` says of its results that they are apart, and that is a theorem about ranges: `[0, p)` and `[p, n)` don't overlap. In Rust it is `unsafe` inside.
- **The machine:** two pairs of pointer and length. Nothing is copied.

### A parser that keeps slices of its input: not in the prototype

```heather
struct Parser { rest: &{input} [u8] }

fn word(p: &mut Parser) → &{input} [u8] {
    let n = letters(p.rest);
    let w = p.rest.take(n);
    p.rest := p.rest.drop(n);
    w
}
```

- **Means:** `rest` is a list of bytes, and so is `w`. A proof about the parser never sees a reference.
- **The check:** the words lie in `input`. They are good until `input` is changed or gone, however often the parser is lent.
- **The machine:** pointer and length for each.

## 4. Things that aren't trees

Owners are trees: each thing is in one place. References are places, and *they* may form any graph.

**A ring, a doubly linked list.**

```heather
a.other := &mut b;
b.other := &mut a;
let c = &mut a.other.other;           // `a` again
```

*Checked:* `goes_round`. Nodes in one pool point to each other, and going round and writing is fine. Rust can't write a ring of `&mut`. There it takes `unsafe`, or types like `Cell` and `Rc<RefCell<…>>`, some of which count and test at run time.

The hard part is *removing* a node. Whoever pointed to it holds a place that is gone. The check doesn't know who that was, so it spoils every stored reference that isn't known to be elsewhere. Then you need a fact that the types don't have:

- **You prove it.** "No node points to `x` any more" is a proposition about the pool. For a doubly linked list it follows from its invariant: only `x.prev` and `x.next` do, and you have just changed those. This is where our proofs do more than Rust, where the
  same argument stands in a comment beside `unsafe`.
- **You use indices.** An arena `nodes: Vec<Node>` with links as numbers. Then a link is an ordinary number, and "it is a node" is an ordinary bound. `nodes` may grow. The standard library's graphs are like this ([`graph.hthr`](../../lib/std/data/store/graph.hthr)). For most
  programs this stays the better way.

The prototype has the ring and one way to bring in a proof (`known`, tested by `surely_apart`). A pool with its own invariant isn't built, and it is the part where I'm least sure how nice it will be to use.

## 5. How the check works

**One table, going through the program once.** For each name, may it be used? For two names, what is known?

| | means |
| --- | --- |
| `apart` | neither lies in the other |
| `beside` | `x` doesn't lie *inside* what is at `y` (it can be `y` itself, or around it) |
| `nothing` | I don't know |

A name is a variable, or an owner. An owner's entry speaks of all places that are stored in it.

**What can spoil something?**

| | spoils |
| --- | --- |
| reading | nothing |
| writing a number or a reference into a cell | no `&mut`. A `&T` is spoiled, unless it is `apart` |
| changing the structure at `y`: growing, moving out (an empty cell stays), freeing a block, another variant of an `enum` | every `x` that isn't at least `beside` `y` |
| lending `y` to a function that doesn't say it is `steady` | the same |
| leaving the scope of an owner | everything in it |

This is the example from above, step by step:

```text
                            a        r        what is known
let r = &mut xs;            –        good
let a = &mut r.first;       good     good     a: nothing about r.     r beside a, r beside r
swap(r, &mut ys);           spoiled  good     r is changed. a isn't known to be beside r. r is.
*a := 5;                    ✗ error
```

**Calls.** A function sees each thing that it is lent as an owner of its own. It knows nothing about where that lies. So a function is checked once, alone. Its signature has two tables: what it counts on at the start, and what is known at the end.
For most functions both follow from the types, and the second is found from the body. You see it when you ask. An exported function should have it written down, so that a change in the body doesn't silently change what callers may do.

This is what lets a result be a place. The function says "somewhere in what you lent me as `b`", and the caller puts its own place in front.

**Where two ways meet**, only what both know stays. A name that one of them has spoiled is spoiled.

**Loops.** Start with the table before the loop, go through the body, and compare. If something is known no longer, take it out and go through again:

```text
let a = &mut xs.first;
loop { *a := 5;  swap(&mut xs, &mut ys); }

round 1:  a is good at the start, and spoiled at the end   → take that out
round 2:  a is spoiled at the start: `*a := 5` is refused
```

Each time the table gets smaller, and it is finite. So this always ends. No guess is involved. *Proved:* `never_stuck`, for every program and every table.

**A proof of your own** goes in where two places are compared: `swap(&mut xs[i], &mut xs[j])` asks for `i ≠ j`. `omega` often finds it, for example after `if i != j`. If it doesn't, you give it.

### Messages

```text
error: `a` may point to memory that has moved
  2 |     let a = &mut xs[0];
  5 |     xs.push(7);
    |     ---------- this may move the elements of `xs`
  6 |     *a := 3;
    |     ^^ used here
  help: take the reference again after the push
```

There are five, and each names what to look at:

| In the prototype | Says | What helps |
| --- | --- | --- |
| `stale(a)` | `a` may be spoiled, and by what | use it earlier, or take it again |
| `overlap(a, b)` | one call is lent both, and they may be the same | a test, or a proof |
| `asks(f)` | `f` counts on something that isn't known here, such as a stored reference that is still good | take the stored reference again |
| `unsteady(f)` | you promised not to move anything, and `f` may | drop the promise |
| `promise` | at the end, the signature isn't true | change the body or the signature |

`no_plan` from the first design, "the compiler couldn't guess it", is gone.

## 6. What you write

| | |
| --- | --- |
| `xs: List<u8>` | I read it. The caller keeps it |
| `xs: &mut List<u8>` | I may change it |
| `move xs: List<u8>`, and at the call `f(move ys)` | It is mine now (question 40) |
| `→ &mut{a, b} T`, `→ &{a} T` | a reference into `a` or `b`. With one possible parameter, leave it out (question 90) |
| `struct Iter<A> { at: &mut List<A> }` | data with a reference in it |
| `v.push(x)`, `v.grow()` | methods on `&mut self`. The compiler may turn them into "old one in, new one out" |

There is no `owned fn`. Every function that is compiled is checked.

**`spec fn`** marks a function that is only for proofs, and [never compiled](spec-functions-design.md). Today K1 half does that. `heather build` refuses to export one, but if a function that you export *calls* one, it is
[compiled without a word](../../issues/spec-fn-in-compiled-code.md). For ownership the word is useful: a `spec fn` may use its arguments as often as it likes and isn't checked.

## 7. What is proved

**The theorem,** `references_right`, in words:

> Take a program in which every routine passes the check, and start with memory that holds what its owners are. Whenever a routine means something, that is, whenever its run on values and places ends in a state `u`, the machine has a run on addresses and stores that ends too, and:
> 1. memory holds what the owners are in `u`, each cell at an address of its own,
> 2. every name that the check calls good holds the present address of its place, and so does every stored reference,
> 3. what the signature says at the end is true,
> 4. every word of memory outside of what was lent is as it was, and so is the address of everything under a `steady` owner.

It holds for loops, branches, early exits, and calls of any depth, with references that are returned, stored and carried round loops.

**The invariant** is the first two points. The idea to test was "the good names divide the memory between them". That turned out to be more than is needed, and it isn't true once two names may mean one element. What is needed is only that *each good name holds the present
address of its place*. So names have nothing to do with each other, until something moves.

**What the prototype taught**

- **Returning and storing cost nothing extra.** They are the same case as a local reference: a place in what was lent. I had expected that to be the hard part.
- **The hard part is calls,** about 1,200 of the 4,300 lines. After a call, memory consists of what the routine left and what it never saw, and one has to show that the two fit together. A routine sees only its own trees, so this is proved once.
- **Loops were easy** (about 40 lines), because the table only shrinks.
- **I expected fewer than 2,000 lines.** The reason isn't a rule that grew cases. No construct needs another one's proof. Memory as trees of blocks has eleven conditions, and the calls and the two built-in routines each show all of them. The formatter's wide layout does the rest.
- **A first version refused `longest`.** The routine wasn't told that its unused registers hold no reference. That was one line in the check, and the proof took the change.
- **Every test is needed.** I weakened the check in seventeen ways, one at a time. Each time the proof failed.

**What is left out, or weaker than it sounds**

- *Not there at all:* `&T`, ranges, `enum`s, owners that are local to a function, traits, threads, freeing, and running out of memory.
- *Types.* A run on values that makes no sense, like reading a number where a reference is, has no meaning, so the theorem says nothing about it. One such condition should become a test: that references which go along with a call lie in something that was lent (`Fit`). In
  Rust this is a lifetime bound. The check accepts such a call today, though it means nothing.
- *`swap` of trees that hold references* is refused. The rule "what is stored in it points elsewhere and goes along unchanged" is missing.
- *The run on the machine exists,* but I didn't prove that it is the only one. The machine does one thing at each step, except for which free block it takes.
- Memory is blocks of words, not bytes.

## 8. Optimizer and machine

In the first design the check ran again after the optimizer, and if it refused, the older code was used. That was a heuristic in the wrong place. Now it isn't needed, by the form of the code and not by care:

- **Before the check,** code speaks of owners and places. Ownership is a question here.
- **After it,** code speaks of addresses, loads and stores, in the order in which they happen. That is plain memory, as in any machine. No pass can break ownership, since there is nothing in the code that has to be "used once".

The table goes along as facts. A load may move over a store if the two are known to be `apart`. If the fact is missing, the load stays where it is, and the code is right but slower. So what the optimizer must prove for each rule is the ordinary theorem, *the same loads
see the same values*, and nothing about ownership. Two stores of the same value aren't merged, because stores are in order. `claude/optimizer` marks such operations already (`in_order`).

This part is a design. Nothing of it is proved in the prototype.

**Facts in one place.** `Apart` for paths, `Apart` for ranges of numbers, and [`Range::Apart`](../../lib/x86/Thread/Ranges.hthr) for addresses are three steps of one ladder. What leads from the first to the third is one line of the invariant: cells with different paths have different addresses (`Lies.apart`).

**Several threads.** `par { f(a) } { g(b) }` for places that are apart has the same answer as one after the other. The reason is point 4 of the theorem: each changes only what it was lent. This isn't proved yet. A lock *owns* a tree. Whoever takes the lock gets the tree among its
owners, and giving the lock back spoils every name into it. For a thread that outlives the call, whatever it was lent has to be moved to it.

## 9. Memory: what this needs from the other design

How memory is given out, freed and runs out is designed in a thread of its own. This design assumes:

1. **A new block shares nothing with a block in use.** The prototype proves it for memory that never runs out: only so many blocks are in use, so there is a next one.
2. **New memory holds something unknown.** A cell needs a state "not set", which one may write but not read. The prototype fills it with 0.
3. **Freeing is a change of structure.** It spoils everything that isn't apart from the block. No rule is needed beyond §5.
4. **If memory runs out in the middle of a function,** each owner still holds a proper value.

Findings for that design, which came up while I was working here:

- *A heap that can be asked is a trap.* If `h.free_bytes()` only reads, two calls with the same `h` have the same answer in a proof, whatever happened in between. The heap has to be lent with `&mut`, or not asked.
- *"It stops when memory runs out" is too weak alone.* A compiler that always stops would satisfy it. It has to say "it stops only right after a request that was refused".
- *How much memory a function needs belongs to its code,* as a list of requests, and not to its meaning. In bytes it is only true for an allocator that one names.
- *The best argument for effects:* a function that allocates, changes something it was lent, and must survive running out, needs `try_` versions of everything that it calls.

## 10. The other designs

**A. "The value now, and a way back."** `&mut T` means a pair: the present value, and a function `back: T → S` that says what the owner becomes. This was the idea to start from. Aeneas does it.

*For it:* it gives the nicest proofs. A function on a `&mut T` is just `T → T`. *Why it isn't the core:*

- `back` is a function. A `Vec<&mut A>` then holds functions, and an owner that is made of functions can't be compared, printed or computed. Its type isn't even well formed if it holds references into itself.
- With `next` called twice, there are two ways back into one list, and they have to be joined in the right order. With `longest`, the way back leads to one of two lists. Each needs a tag that says where it leads. Such a tag is a place.
- Between taking a reference and giving it back, the owner has no value. So a loop that holds one has nothing to state about it.

*What stays of it:* **for a place `p`, the way back is `λ x. put(p, x, owner)`.** So everything in it can be derived. Where a function or a loop touches the owner through one reference only, the compiler should show it as `T → T`. For functions this holds always, since each thing lent is an owner of its own
inside. For loops that walk down it is `same_meaning`. I wrote out by hand what the compiler would make of three programs where it matters, `iter_mut`, `append` and `longest`. In the first two no place reaches the proof. In the third one does, since "one of the two" is what the function says.

**B. The first design: a name holds a buffer or doesn't.** It is [proved for the compiler's real language](../../examples/compiler-sketch/owning.hthr) and can't say most of §3. What it does for whole buffers is the case where every path is one step long. The file stays until step 2 replaces it.

**C. The old compiler.** Its idea was right: a reference had the value and "the path it returns to", and a region was a set of places. Minus asked for a stronger argument than "it was complex". This is it: **it kept two things that both say what memory holds, and most of its proof is about keeping them equal.** A
view had a value of its own, and when it ended, that value was written back into the owner. So each join, call and loop had to say which views are still out, in which order they go back, and what the owner is meanwhile. About ten of its 25 bugs are there, and writing back alone is 11% of the proof.
Here the owner is always current. There is no writing back, so there is no order to get wrong. The second reason is size: it read the source language, and most of its proof was repeated for each form of expression.

**D. Counting at run time,** as in Lean and Koka. It never refuses, but it copies when the count isn't one. We agreed against silent copies. It is a good library type.

### What others can't do

| | What it is | Where it stops |
| --- | --- | --- |
| **Rust's checker, today and next** | loans, found by data flow. The next version (Polonius) accepts "get or insert" with an early return | knows no facts about numbers, so `split_at_mut` is `unsafe` inside, and two elements at once need a test at run time. Walks through a list that reborrow only on one way are still refused. I found no proof for it |
| **[Aeneas](https://arxiv.org/abs/2206.07185)** | safe Rust to pure functions with a way back | the paper excludes nested borrows in signatures and types that contain borrows. Later work adds some. Its [join](https://arxiv.org/abs/2404.02680) can fail ("we do not claim that our approach terminates"). Generics at `&mut T` are excluded |
| **["Partial Borrows in Rust"](https://arxiv.org/abs/2611.20576)** | a mechanized proof for that approach, November 2026 | found that a main lemma of the paper proof is wrong. "Leaves out loops, boxes, copies and two-phase borrows" |
| **RustBelt** | safety of Rust's types, including libraries with `unsafe` | says nothing about *what* a program computes. The value is hidden |
| **RustHornBelt, Creusot** | a `&mut` is (value now, value at the end), where the end is prophesied | covers the most of all. But a prophecy can't be computed, so a specification can't be run. For us a function *is* its specification |
| **Separation logic** (Prusti and others) | "this memory, and separately that" | the strongest language for things that aren't trees. Each step has to say which memory it is about. We would have to teach every proof to speak it |
| **[FP²](https://www.microsoft.com/en-us/research/publication/fp2-fully-in-place-functional-programming/)** | rules for functions that need no memory at all | trees and cells. It leaves out arrays |

**What this design can't do** is in the lists at the end of §7 and in §11. The idea that carries it, an owner with paths into it, isn't new. Lenses are old, and Electrolysis used them for Rust. What I haven't seen elsewhere is that the path is data, so that it can be stored, together with a table that decides when its *address* is good.

### The old work

116,931 lines in `lib/lang/ownership`, in the tag `legacy-final-2026-12`. I counted, and didn't run the proofs again.

| Part | Lines | | |
| --- | ---: | --- | --- |
| `checker` | 1,234 | **again, simpler** | Regions as sets of places, and `move`, carry over. A case for each kind of expression doesn't |
| `steps`, `atom` | 801 | **carry over** | When two paths are apart. It is `Apart` here |
| `run`, `verdict`, `level2` | 1,138 | **again, simpler** | What a program does with memory. 190 lines here |
| `body`, `shape`, `sequences`, `io`, `checker_diag` | 3,081 | **drop** | They read the source language. The check itself now says why it refuses |
| `oracle` | 572 | **carry over the idea** | It tries the invariant on many programs, and found five bugs before the proof did |
| `sound*` | 46,920 | **drop, keep the bugs** | About 28% calls, 22% joins, 11% writing back, 8% views |
| `spec_*` | 6,808 | **drop** | Laws that tie views to lists. Ranges bring a few back |
| `placement*`, `place_complete` | 27,383 | **drop, keep the statement** | "The right answer, or a stop because there is no room" |
| `owned*`, `owned_pin*` | 28,994 | **drop** | One proof for each shape of code. The reader replaces them |

The comparison isn't fair yet: §7 says what is missing here. I expect ranges, `&T` and types with several shapes to add hundreds of lines each. If one adds more than 1,500, the design is wrong there, and we should stop and look.

### The bugs, as tests

References in results and in data bring back a family of bugs that the first design couldn't have. This is what became of each.

| What went wrong | Then | Here |
| --- | --- | --- |
| A reference names an index, and the index has changed since: on return, in a loop, or in one arm of a join | A3, A5, J7, J8 | A place holds the *number*, read once. It doesn't mention the variable |
| After a join, a reference is no longer known to lie in what it came from: a part of it was still in use, one step of the way was gone in one arm, or only the first of two origins was kept | J5, J6, J9, J10 | There is no chain of origins to lose. Each pair of names has its own entry, and a join only takes facts away. `stale_after_longest`, `stale_after_the_other` |
| One reference comes twice out of a join, and a write through the first isn't seen through the second | J11 | It is seen, since the owner is current. Lending both is refused: `maybe_the_same` |
| A dead reference is handed on | S2 | A copy of a spoiled reference is spoiled, and so is what it is stored in. `stale_in_iter` |
| A loop's result taken from the start of the pass | S4 | `stale_next_time` |
| A borrow becomes ownership; "new" is claimed for something that isn't | J1, J3, J4 | A place can't become an owner. `swap` and `move` are the only ways to take something out |
| A read loan lent on for writing | S1 | Comes with `&T` (step 3) |
| One owner given away twice; a moved thing returned twice | A1, A2, J2 | Moving leaves an empty cell, so the second finds nothing. Needs a test when `move` is built |
| Overlapping arguments of one call | | `maybe_the_same`, `not_into_itself` |
| The callee's word is taken for where its result lies, or its signature names what isn't there | S3, A4, A6 | What is known at the end is compared with what the body does (`promise`), and `breaks_its_word` |
| A missing function runs as an empty one | S7 | No code means no run |
| Sharing equal expressions hides a use after a move | S8 | §8: stores are in order and aren't merged. To be proved with the optimizer |
| `f(&mut xs[i], &mut i)`: the index changes before the write back | | There is no write back, and a place has the number. A test for the elaborator |
| Wrong scale for wide elements | S5, S6 | Not here, since there are no bytes. `shows.hthr` proves it for each width |

And valid programs that the old checker refused: a read after a write on one way only, an owner that reads one part while another is lent, and a choice between two windows at a join. The last is `either_array`.

## 11. Compared with Rust

**Where we do better**

- *Two elements at once,* with a proof and no test at run time.
- *Several names for one thing* are fine as long as nothing moves. `Cell` and `RefCell` are mostly there to get around that rule.
- *Rings and links* without `unsafe`, as long as nodes stay, and with a proof when they go.
- *Get-or-insert* and other early returns simply work.
- *The check is a theorem,* and so is that it always answers.
- *Before and after are both there* in a proof, since every state is a value.

**Where Rust does better**

- *It knows that two `&mut` are apart, always.* We have to have the fact, so signatures need it when it matters. Rust gets it from the rule that references can't be copied. Question 91 is about that.
- *`&T` in Rust* can be sent to other threads, and types say so (`Send`, `Sync`). We have only the sketch in §8.
- *Traits on references* (question 93).
- *It exists.* A great many programs have gone through it.

## 12. The order of work, and the questions

Each step is useful if the next one never comes.

| | Step | Strong when | Touches | Needs |
| --- | --- | --- | --- | --- |
| 1 | **The reader makes one loop** for all values | `sort` compiles, and no loop, call or `if` appears twice | reader's files | `claude/reader`. [Settled](../../issues/native-reader-one-loop-for-all-values.md) |
| 2 | **Places in the compiler's language,** and the check for it, with a reason for each refusal | the programs of §3 without ranges, in the real language. The theorem and `never_stuck` for it. Five nested loops check quickly. A call tests that references lie in what is lent. A signature can say that a result came out of `it` | new `lib/native/owning/`; four operations in `op.hthr` | agreement with reader, optimizer and machine code on the operations: step to a part, load, store, lend |
| 3 | **`&T`, types with several shapes, `move`** | the parser, `Option<&mut A>` as one word, `entry` | `lib/native/owning/` | step 2 |
| 4 | **Down to addresses:** the code after the check, and the table as facts | a load moves over a store only with `apart`. Then no second check, by a theorem | `lib/native/owning/`, then `optimize/` and `machine/` by their threads | steps 2 and 3, calls in machine code |
| 5 | **The surface:** references in results and fields, `move`, messages with source lines, the `T → T` reading | the messages of §5 from the command line. `iter_mut` in a proof is a `map` | elaborator, `lend.rs` | the notation thread. Question 90 |
| 6 | **Ranges:** `split`, slices, two elements at once | quicksort on two halves. The parser keeps slices | `lib/native/owning/`, a few laws in `lib/std/data/list` | step 2. It can go beside 3 to 5 |
| 7 | **Memory:** `Vec` that grows, freeing, running out | a growing hash table, and nothing is lost | `lib/native/owning/`, `lib/std` | the memory design |
| 8 | **Threads:** `par`, then locks | the answer of `par` is the answer of one after the other | | step 4 |

Step 2 should start by moving the prototype's `Path`, `Apart` and table over as they are. The proof about calls is the part to keep.

### Questions

41 is rejected, 44 is agreed, and 42 and 43 are with the memory design. 40, 45 and 46 are still open. New ones start at 90.

**40. What is the word for giving something away?**

```heather
fn push(v: &mut Vec<A>, move x: A)          push(&mut v, move a)
```

On 26 November we agreed on `move`, at the parameter *and* at the call. The first version of this document proposed `own`, and had overlooked that. Choices: (a) `move` in both places, as agreed. (b) `move` at the parameter only. (c) No word: plain means giving away, and `&` means reading, as in Rust.
*Recommended:* (a). One sees at the call that `a` is gone. For words, which are copied, neither is needed.

**45. When does one see a refusal?** Choices: (a) When a function is compiled. (b) For every function that could be. *Recommended:* (a), and in the editor for functions that are marked for native code. Many functions are for proofs, and those may use a list as often as they like.

**46. Is a `Vec<Vec<u8>>` one owner or many?** Choices: (a) One: whoever owns `rows` owns the rows. (b) Each row for itself. *Recommended:* (a). The design is now built on it, and `row_of_rows` tests it.

**90. How does one write where a reference points?**

```heather
fn longest(a, b: &mut List<u8>) → &mut{a, b} List<u8>          // (a) the parameters' names
fn longest<'r>(a, b: &'r mut List<u8>) → &'r mut List<u8>      // (b) Rust's letters
```

For a type: (a) `struct Parser(input) { rest: &{input} [u8] }`, (b) `struct Parser<'a> { rest: &'a [u8] }`. *Recommended:* (a). A lifetime *is* a set of places here, so it can say so, and one needn't learn a second kind of variable. It is also what was agreed in November. If there is only one possibility,
nothing is written.

**91. May a `&mut` be copied?** `let b = a;` and then both are used. Choices: (a) Yes. The copies aren't apart, so they can't both go to one call. (b) No, `a` is then gone, as in Rust. *Recommended:* (a). Nothing can go wrong, and rings need it. The price: when a message says "`a` and `b` may be the same", the reason can be a copy
far above. The message should name it.

**92. How does a loop with a reference look in a proof?** The loop in `append`. Choices: (a) As a function on what lies at the reference, when the loop only walks down, and otherwise with places. (b) Always with places, and library lemmas for the common loops. (c) (a), but only where one asks for it. *Recommended:* (a). It decides by the form of the loop,
so one can say beforehand which it will be, and the editor can show it.

**93. Traits on references.** `fn sum<A: Add>(xs: List<A>)` with `A` as `&mut u64`, where `add` writes through its argument. Such a method changes an owner that `sum` doesn't know about. Choices: (a) Refuse a trait on a reference if a method writes through it. Functions that only hold and hand on an `A` work for references. (b) Every generic function gets
a hidden owner to pass along. *Recommended:* (a) first. (b) makes the meaning of every generic function worse for a rare case. It can be offered later to a function that asks for it.

**94. Should `steady` be written?** `next` doesn't move any node, and that is why `a` survives the second call. Choices: (a) It is found from the body, shown on request, and written for exported functions. (b) It is always written. (c) It follows from the type alone: `&mut List` may move things, and another word, such as `&mut [A]`, may not. *Recommended:* (a), and
(c) for slices, which can't change their length anyway.
