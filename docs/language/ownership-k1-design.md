# Ownership for the new compiler

Status: **proposed, 2026-12-24**, for part E of [the native compiler](../native/compiler-design.md#13-ownership). This is the second design. In the first, functions couldn't return
references and data couldn't hold them. Minus rejected that as half a method, and this one starts from there.

Minus has answered the questions (§12), but hasn't read this closely yet. The operations that it adds to the compiler's language are on [a page of their own](../native/place-operations.md).

What is called *proved* is in [`lib/native/owning`](../../lib/native/owning) (start with [`rules.hthr`](../../lib/native/owning/rules.hthr)), without axioms, for a small language with references, loops and calls. What programs mean is in
[`meaning.hthr`](../../examples/compiler-sketch/meaning.hthr). Plain parameters (§6) have a small language of their own, in [`whichever.hthr`](../../examples/compiler-sketch/whichever.hthr). Nothing is built in the elaborator, so error messages and new words are proposals.

## 1. In short

Updating a list gives a new list. The machine wants to write over the old one. That is right as long as nobody goes on using something that the write has spoiled. **Ownership is the check for that.**

- **A reference is a place.** `&mut xs[3]` means "element 3 of `xs`". It isn't a copy of the element, and nothing is given back when it ends.
- **The owner is always current.** `*r := 5` updates `xs` at that moment, in the meaning as on the machine.
- **So references are ordinary data.** A function can return one. A struct, an `Option` or a `Vec` can hold them. They need no rule of their own.
- **On the machine a reference is an address.** The one danger is that the thing at the address has moved or is gone. That is all the check looks for.
- **You write no lifetimes inside a function.** The check finds everything, and it always ends with an answer: the program passes, or here is the reason. It never gives up on a loop, and that is proved too (`never_restless`, §7).
- **What passes is right.** That is a theorem too (`references_right`).

## 2. What a reference is

```heather
let r := &mut xs[3];
*r := 5;
let n := *r + 1;
```

| | in a proof | on the machine |
| --- | --- | --- |
| `r` | the place "element 3 of `xs`" | the address of that element |
| `*r := 5` | `xs := update(xs, 3, 5)` | one store |
| `*r` | `xs[3]`, of the `xs` of now | one load |
| `r` isn't used any more | nothing happens | nothing happens |

A place is a path: a field, an element, what lies in a box, and so on inwards. Paths are plain data, like a list of numbers. That matters: a value can hold one, two can be compared, and a type that contains them is an ordinary type.

`&T` for reading is simpler still. It means the *value*, and the machine looks at it where it lies. It is spoiled by any write that might hit it, so as long as it may be used, the value is the same:

```heather
let a := &xs;
let b := &xs[i];
let c := &xs[k];           // `i` and `k` may be equal: readers don't end each other
let n := *b + *c + (*a)[k];
xs[k] := 5;                // this ends all three
*b                         // refused
```

An `&` can be returned, stored, passed twice to one function, and taken out of an `&mut` for a while. An `&mut` can't be made out of it. *Proved:* [`&T` means the value](#t-means-the-value).

### Several names for the same memory

Here is one array `xs: Vec<u64>` with three names for parts of it:

```heather
let a := &mut xs[0];
let b := &mut xs[i];       // maybe the same element
*a := 1;
*b := 2;
let n := *a;               // (1)
swap(a, b);                // (2)
xs.push(7);
*a := 3;                   // (3)
```

What this *means* is clear, line by line. `a` and `b` are two places in one list. After the two writes the list is `update(update(xs, 0, 1), i, 2)`, and `n` is its element 0: 2 if `i = 0`, and otherwise 1. The machine gives the same answer. So nothing goes wrong at (1). The other two are different:

- **(2)** `swap` is a function that is given *two* things. Its theorems speak of two separate values, and that is only true if the places are apart.
- **(3)** `push` may move the elements to a larger block. The place "element 0 of `xs`" is still there, but the address in `a` is the old one.

So there are two questions about names:

| | asks |
| --- | --- |
| **May `x` still be used?** | does it hold the present address of its place? |
| **Are `x` and `y` apart?** | does neither lie inside the other? That is `Apart(p, q)`, an ordinary proposition about two places |

**The rule is Rust's, with proofs.** Only one name for a piece of memory is in use at a time:

- Using a name ends every other name that may lead to the same memory, except the ones that it was taken from. So `*a` at (1) is refused, unless `i ≠ 0` is known. With `if i != 0 { … }` around it, (1) and (2) are fine. In Rust they aren't.
- **Lending goes back by itself.** `f(a); f(a);` works without a word, and so does walking down with `r := &mut r.rest`. Whoever a reference was taken from can be used again, and that ends the reference.
- `let b := a;` lends too, and so does putting `a` in a list. Using `a` again ends `b`, or the one in the list. Rust says instead that `a` is gone, so this accepts a little more. *Checked:* `gives_back`, and `used_in_between` is refused.

So the sentence to rely on is: **two references are apart, or both only read, or using one of them ends the other.** *Proved:* `one_at_a_time`, for any two variables that hold references, at every point of code that passes, and wherever the two come from: an operation, a loop, a call or a list.
It asks nothing about which one was "taken from" the other. The check does write that down, but only to decide *which* of the two goes on. If it wrote nonsense there, the sentence would still be true.
(Before, the sentence had an exception for "taken from", and what that means after a call one had to read in the check.)

For slices it speaks of any cell of the one and any cell of the other. For two references that are stored in one list there is `two_stored`: they are apart. So nobody has to prove it for a list, and `clear_all` in §6 needs no condition.

*The new proof found a hole.* After `if c { a := &mut *b } else { b := &mut *a }` each of the two counted as taken from the other, so both could be used in turns. Nothing went wrong in memory, but the sentence was false. Now neither outlives the other (`both_from_each_other` is refused).

The rule is stricter than it has to be, as (1) shows: nothing would go wrong if both names stayed. Minus would allow (1), on a condition, and is content with Rust's rule until then (question 91). **The condition for relaxing it later:** the check that allows it is covered by the same theorem, and what it allows can be said in one sentence. No guessing that works for some programs and fails for their neighbours.
This stays easy to do. The rule is a layer of its own on top of the check for addresses, and the proof about addresses doesn't use it. Without the layer, (1) passes already. What would be missing is the sentence that replaces the bold one. Relaxing never breaks a program.

One piece of the rule is already known to be spare. Reading through an `&` ends an `&mut` to the same place, as in Rust. If I take that out, every proof still goes through: the next write through the `&mut` ends the `&` anyway.

## 3. The programs that decide it

Two kinds of lists come up. `LinkedList<A>` is a chain of nodes, for programs that hang nodes on each other. `List<A>` is the ordinary list, and its elements may lie side by side in memory. In a proof both are the same list.

Each one shows what you write, what it means, what the check knows, and what the machine does. The names in brackets are the tests in [`programs.hthr`](../../lib/native/owning/examples/programs.hthr).
The prototype has all of them, for lists of nodes and cells, and for slices.

### An iterator that gives out `&mut`

```heather
struct Iter<A> { at: &mut LinkedList<A> }

fn next(it: &mut Iter<A>) → Option<&mut A> {
    match it.at {
        Nil => None,
        Cons(x, rest) => { it.at := rest; Some(x) }
    }
}

let a := it.next();
let b := it.next();        // `it` is lent again, and `a` is still good
swap(a, b);
```

- **Means:** `it` holds a place in the list. `next` gives the place of the element, and moves `it` one node on.
- **The check:** `next` moves no node, and the check sees that in its code. So the second call can't spoil `a`. That `a` outlives the loan of `it` is nothing special: `a` is a place in the *list*, and not in `it`.
- **The machine:** a load of `it.at`, a test for the end, an addition, and a store. `Option<&mut A>` is one address, or 0.

*Checked:* `next`, which returns one word as here, the program above (`swaps_two_next`), three results at once, an iterator that lies in a list (`swaps_from_list`), one with a counter as a second field (`swaps_two_counted`), and the loop, `adds_one`. §6 shows why `a` and `b` are apart.

**The same source on a flat list.** If the elements of a `List<A>` lie side by side, the iterator is `struct Iter<A> { rest: &mut [A] }`. `next` doesn't change:

```heather
match it.rest {
    Nil => None,
    Cons(x, rest) => { it.rest := rest; Some(x) }
}
```

Here `Cons(x, rest)` is `split` at 1: `x` is the first cell, and `rest` is the slice from 1 on. That the two are apart is the theorem for `split`, used once. So a program doesn't have to say which kind of list it walks through. On the machine the test for the end is a test of the length, and nothing is loaded from the list.

*Checked,* in [`slices.hthr`](../../lib/native/owning/examples/slices.hthr): `next_cell`, two results used together (`two_cells`), and the loop, after which the array is used again (`over_cells`). *Refused:* the array is written to between two calls (`array_under_iter`), the iterator starts again while `a` is still in use (`starts_again`), and `rest` isn't shown to be apart from `x` (`needs_apart`).

**An iterator needn't be in memory.** `next` can also take the slice and give back the rest, `next(rest) → (Option<&mut A>, &mut [A])`. That is what `&mut self` means anyway: the new value comes back. For an iterator that never leaves a function, as in every `for`, this is the better code, and the check is three times as fast (`over_slice`). I would let the compiler do this for each small struct of which nobody takes the address.

**For a proof** this has to be better than places, since `for x in xs.iter_mut() { *x += 1 }` should be a `map`. It is: the library proves `for_each(xs, f) == map(xs, f)` once (`each_place` in `meaning.hthr`), and no later proof mentions a place.

### Get, or insert

```heather
fn or_insert<K, V>(m: &mut Map<K, V>, k: K, v: V) → &mut V {
    let mut r := &mut m.entries;             // a LinkedList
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

*Checked:* `gets_or_inserts`, with the element as its own key.

### A result with several shapes

```heather
enum Entry { Occupied(&mut u64), Vacant(&mut LinkedList<u64>) }

match xs.entry(word) {
    Occupied(n) => *n += 1,
    Vacant(at) => insert(at, word),
}
```

- **The machine:** a type with several shapes is a number that says which one it is, and the places that it holds. `Option<&mut A>` needs only one word, since 0 is no address.
- **The check** needs no rule for `match`. It has a table for each arm already, and `Entry` is a number and a place.
- **What an arm knows.** In the arm for `None` there is no place. So the arm starts with `x := None`, which changes nothing (`none_again`), and gives `x` a new name that has to do with nothing. That is all, and it allows this:

```heather
let found := find(&mut xs, key);
match found { Some(_) => (), None => xs.push(key) }
if let Some(x) = found { *x += 1; }
```

Rust refuses it: `found` was taken from `xs`, and `xs` is changed in between. But where it is changed, `found` is `None`. With the `push` in the other arm it is refused here too.

*Checked:* `counts_words`, `finds_or_inserts`, `takes_twice` (`slot.take()`, after which the slot has nothing to do with the list any more). *Refused:* `insert_where_found`, `entry_is_stale`, and `slot_twice`, which reads the slot twice without `take`.

### The longer of two

```heather
fn longest(a, b: &mut List<u8>) → &mut{a, b} List<u8> {
    if a.len() < b.len() { b } else { a }
}

let r := longest(&mut x, &mut y);
r[0] := 5;
let n := x.len();                   // allowed: a write to an element doesn't move anything
x.push(1);
r[0] := 6;                          // refused
```

The line `x.len()` ends `r` under the rule of §2, so `r[0] := 6` is refused already without the `push`.

- **Means:** a place in one of two owners. Which one, only the run knows.
- **The check:** `r` lies somewhere in `a` or `b`. Whatever may move `x` or `y` spoils `r`.
- **The machine:** the result is an address. It was chosen by the branch.

*Checked:* `reads_behind_longest`, `stale_after_longest`. The same for `if c { &mut xs[i] } else { &mut ys[j] }`: `either_array`.

### Walking down with a reference that moves

```heather
fn append(xs: &mut LinkedList<u64>, x: u64) {
    let mut r := &mut *xs;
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
let mut r := &mut xs;
for _ in n { r := &mut r.rest; }
let mut node := Cons(x, Nil);
swap(r, &mut node.rest);
swap(r, &mut node);
r.rest …                              // `r` is still good
```

`swap` moves whole trees by exchanging two words. Everything *inside* them is spoiled, since "the third element of `*r`" is now something else. `r` itself is the cell and not its contents, so it stays. *Checked:* `inserts_at_cursor`.

### A list of references

```heather
let mut out: Vec<&mut u64> := [];
for x in xs.iter_mut() { if big(*x) { out.push(x); } }
for x in out { *x := 0; }
```

**The check** has an entry for each owner: the places that are stored somewhere in it. When `x` goes into `out`, that entry gets everything that is known of `x`. `push` moves the blocks of `out`, and the stored places lie in `xs`, which is apart. So they stay good.
*Checked:* `collects`, where `out` is a list of nodes that is built in the loop. Two elements of such a list can be used at once if their numbers differ (`two_from_list`).

**Two such things can also be swapped:**

```heather
let mut a := &mut xs[0];
let mut b := &mut xs[1];
let z := a;
swap(&mut a, &mut b);
*a := 5;  *b := 5;                    // fine
*z := 5;                              // refused after *b := 5: `z` may be what `b` holds now
```

Afterwards the check no longer knows which of the two holds which place, only that each came from one of them. That is what the signature of `swap` says, as in Rust, where both have the same type `T`. `swap` has a proof for *every* signature in which the stored places lie outside of `a` and `b`. A place inside of them would be on the wrong side afterwards.
*Checked:* `swaps_slots`, `swaps_readers` for `&`, `written_between` and `taken_before` refused. *Signatures that are refused:* `swap_into_itself`, `swap_says_same`.

### A row of a table

```heather
let row := &mut rows[i];              // rows: Vec<Vec<u8>>
row[j] := 5;
let other := &mut rows[k];            // maybe the same row
swap(other, &mut fresh);
row[j] := 6;                          // refused, unless k ≠ i
```

`rows` owns everything in it, so a place can go through several blocks. *Checked:* `row_of_rows`, `row_replaced`.

### Quicksort with `split`

```heather
fn split(xs: &mut [A], n: u64) → (&mut{xs[..n]} [A], &mut{xs[n..]} [A])

fn sort(xs: &mut [u8]) {
    if xs.len() < 2 { return; }
    let p := xs.partition();
    let (a, b) := xs.split(p);
    a.sort();
    b.sort();
}
```

- **Means:** `xs := (xs'.take(p)).sort() ++ (xs'.drop(p)).sort()`, where `xs'` is what `partition` made. Each call to `sort` is an ordinary function on a list.
- **The check:** a slice is a place with a start and a length. `split` isn't built in. It takes two slices of `xs`, and gives the proof that the second is apart from the first. That proof is one theorem for all lists and all `n` (`parts_far`). In Rust, `split_at_mut` is `unsafe` inside.
- **The machine:** a slice is an address, with its length in a word beside it. Nothing is copied.

*Checked:* `sorts`, in [`slices.hthr`](../../lib/native/owning/examples/slices.hthr), has `partition` and `sort` with its two calls. `splits` writes to both halves in turns.

*Refused:* the same program with two slices that overlap, or where nobody says that they are apart. The second one ends the first (`slices_overlap`):

```text
error: `a` isn't good any more
  3 |     let b := &mut xs[1..4];
    |              ------------- may overlap `a`, which is xs[0..2]
  4 |     a[0] := 5;
    |     ^ used here
  help: start `b` at 2, or show that the two are apart
```

### Two elements of one array

```heather
fn swap_cells(xs: &mut [u8], i, j: u64) {
    if i ≠ j { swap(&mut xs[i], &mut xs[j]); }
}
```

The two elements are apart because of `i ≠ j` (`cells_far`). Here that comes from the `if`. It can also be a condition of the function, and then nothing is tested at run time. `partition` does this at each step. Without the fact the call is refused, as in §2.

### A parser that keeps slices of its input

```heather
struct Parser { rest: &{input} [u8] }

fn word(p: &mut Parser) → &{input} [u8] {
    let n := letters(p.rest);
    let w := p.rest.take(n);
    p.rest := p.rest.drop(n);
    w
}
```

- **Means:** `rest` is a list of bytes, and so is `w`. A proof about the parser never sees a reference.
- **The check:** the words lie in `input`. They are good until `input` is changed or gone, however often the parser is lent.
- **The machine:** pointer and length for each. In memory a slice is two cells, and the length is an ordinary number.

*Checked:* `word_`, two words that are read in turns (`two_words`), and one that is stored somewhere else while the parser goes on (`keeps_words`).

*Refused:* the input is changed and a word is read after it (`input_changed`), also if the word was stored (`input_changed_behind`), and the parser goes on after such a change (`parses_changed`).

## 4. Things that aren't trees

Owners are trees: each thing is in one place. In a ring, a doubly linked list or a graph, several things point to one. With the rule of §2 that can't be done with `&mut`. Here is the same program both ways: a ring in which each node knows both neighbours, and one inserts after a node or takes one out.

**With numbers.** This is what the design offers:

```heather
struct Node { value: u64, prev, next: u32 }
struct Ring { nodes: Vec<Node>, links: ∀ i < len(nodes). nodes[i].prev < len(nodes) ∧ nodes[i].next < len(nodes) }

fn insert_after(self: &mut Ring, at: u32, x: u64) → u32 requires at < len(self.nodes) {
    let new := len(self.nodes);
    let after := self.nodes[at].next;
    self.nodes.push(Node { value: x, prev: at, next: after });
    self.nodes[after].prev := new;
    self.nodes[at].next := new;
    new
}

fn unlink(self: &mut Ring, at: u32) requires at < len(self.nodes) {
    let Node { prev, next, .. } := self.nodes[at];
    self.nodes[prev].next := next;
    self.nodes[next].prev := prev;
}
```

**With references that can be copied.** This is what one gives up:

```heather
struct Node(pool) { value: u64, prev, next: &mut{pool} Node }

fn insert_after(pool: &mut Pool, at: &mut{pool} Node, x: u64) → &mut{pool} Node {
    let new := pool.add(Node { value: x, prev: at, next: at.next });     // `at` is stored, and used again below
    at.next.prev := new;                                                 // stored once,
    at.next := new;                                                      // twice,
    new                                                                  // and returned
}

fn unlink(at: &mut{pool} Node) {
    at.prev.next := at.next;
    at.next.prev := at.prev;
}
```

| | Numbers | Copied references |
| --- | --- | --- |
| Following a link | an addition and a load. No test at run time, since `links` is proved | a load |
| What one proves | `links`: one line in the type, and mostly `omega` | that a node that others point to is never given back |
| The nodes may move, so the ring can grow | yes | no. `pool` has to add without moving, so it is a list of blocks |
| A link has | 4 bytes | 8 bytes |
| Copy the ring, or write it to a file | as it is | every link has to be translated |
| Two rings can't be mixed up | not seen: a number fits both | the type says which pool |

In Rust, numbers cost a test at each step, and that is a reason for wanting pointers there. Here they don't. So I now think that little is lost. The one real advantage on the right is the last line, and a type `Index(ring)` for numbers would have it too. The standard library's graphs work like the left side ([`graph.hthr`](../../lib/std/data/store/graph.hthr)).

The prototype refuses the ring of `&mut` (`no_ring`). One can still write the addresses into memory, but then no name is left that one could go round with. An earlier version without the rule of §2 accepted it, and rightly so: going round and writing is safe as long as no node goes away.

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
| reading at `y`, or writing a number or a reference there | by the rule of §2: every `&mut` that isn't `apart` from `y`, except those that `y` was taken from. A write also spoils such a `&T` |
| changing the structure at `y`: growing, moving out (an empty cell stays), freeing a block, another variant of an `enum` | every `x` that isn't at least `beside` `y` |
| lending `y` to a function that may do that | the same |
| giving an owner's memory back, after its last use (§9) | everything in it. Nothing uses it any more |

This is the example from above, step by step:

```text
                            a        r        what is known
let r := &mut xs;           –        good
let a := &mut r.first;      good     good     a: nothing about r.     r beside a, r beside r
swap(r, &mut ys);           spoiled  good     r is changed. a isn't known to be beside r. r is.
*a := 5;                    ✗ error
```

The first line is the rule against two names, and the theorem of §7 doesn't need it. It asks one more question about two names: "was `y` taken from `x`?"

**And where does it come from?** For each name the table also has the owners and names that its place may have come from. That is what a function says about its results, and it is why two calls of `next` give two places that are apart (§6).

**Calls.** A function sees each thing that it is lent as an owner of its own. It knows nothing about where that lies. So a function is checked once, alone. Its signature has two tables: what it counts on at the start, and what is known at the end.
For most functions both follow from the types, and the second is found from the body. You see it when you ask. An exported function should have it written down, so that a change in the body doesn't silently change what callers may do.

This is what lets a result be a place. The function says "somewhere in what you lent me as `b`", and the caller puts its own place in front.

**Where two ways meet**, only what both know stays. A name that one of them has spoiled is spoiled.

**Loops.** Start with the table before the loop, go through the body, and compare. If something is known no longer, take it out and go through again:

```text
let a := &mut xs.first;
loop { *a := 5;  swap(&mut xs, &mut ys); }

round 1:  a is good at the start, and spoiled at the end   → take that out
round 2:  a is spoiled at the start: `*a := 5` is refused
```

Each time the table gets smaller, and it is finite. So this ends, and no guess is involved. All the examples need two rounds. (That every loop settles is a theorem, `never_restless`. §7)

**A proof of your own** goes in where two places are compared: `swap(&mut xs[i], &mut xs[j])` asks for `i ≠ j`. `omega` often finds it, for example after `if i != j`. If it doesn't, you give it.

### Messages

```text
error: `a` may point to memory that has moved
  2 |     let a := &mut xs[0];
  5 |     xs.push(7);
    |     ---------- this may move the elements of `xs`
  6 |     *a := 3;
    |     ^^ used here
  help: take the reference again after the push
```

```text
error: `longer` may return a reference to `mine`, which is gone when it ends
  1 | fn longer(xs: &mut LinkedList) → &mut LinkedList {
  2 |     let mut mine := Nil;
    |             ---- this variable belongs to `longer`
  3 |     longest(xs, &mut mine)
    |     ^^^^^^^^^^^^^^^^^^^^^^ this is a place in `xs` or in `mine`
  help: return the value itself, or let the caller lend `mine`
```

There are ten, and each names what to look at:

| In the prototype | Says | What helps |
| --- | --- | --- |
| `stale(a)` | `a` may be spoiled, and by what | use it earlier, or take it again |
| `ended(a)` | another name for the same memory was used since, and which | use `a` first, or prove that the two are apart |
| `constant(a)` | `a` is an `&`, and the program writes with it, or takes or passes an `&mut` | take an `&mut` where `a` comes from |
| `closed(x)` | the function only has `x` because something points into it, and takes a reference to it | go through what points there, or take `x` as a parameter |
| `overlap(a, b)` | one call is lent both, and they may be the same | a test, or a proof |
| `asks(f)` | `f` counts on something that isn't known here, such as a stored reference that is still good | take the stored reference again |
| `escapes(f)` | something that `f` is lent points to a thing that isn't lent | one shouldn't see it: such things go along by themselves |
| `outlives(r, x)` | `r` may lead to `x`, a variable of the function, and the caller gets `r`: as a result, or stored in something that it lent | return the value, or have `x` lent |
| `unsteady(f)` | it was to be shown that nothing is moved, and `f` may do it | drop the claim |
| `promise` | at the end, the signature isn't true | change the body or the signature |

`no_plan` from the first design, "the compiler couldn't guess it", is gone.

## 6. What you write

| | |
| --- | --- |
| `xs: List<u8>` | I read it. The caller keeps it |
| `xs: &mut List<u8>` | I may change it |
| `move xs: List<u8>`, and at the call `f(move ys)` | It is mine now. One sees at the call that `ys` is gone |
| `→ &mut{a, b} T`, `→ &{xs[2..]} T` | a reference into what is named in the braces. If only one parameter is possible, leave them out |
| `struct Iter<A> { rest: &mut [A] }` | data with a reference in it |
| `v.push(x)`, `v.grow()` | methods on `&mut self`. The compiler may turn them into "old one in, new one out" |

There is no `owned fn`. Every function that is compiled is checked.

### Braces name places

What stands in the braces is a place, and so any expression for one: a parameter, a field `t.slots`, an element, a range `xs[n..]`. It is read in the values *at the call*. The more exact it is, the more the caller keeps:

```heather
fn tail(xs: &mut [A]) → &mut{xs[1..]} [A]

let first := &mut xs[0];
let rest := tail(xs);
swap(first, &mut rest[0]);        // fine: `rest` lies in xs[1..], and 0 isn't there
```

With `&mut{xs} [A]` the `swap` is refused, because `rest[0]` could be `xs[0]`. *Proved:* `outside_apart`, in [`windows.hthr`](../../examples/compiler-sketch/windows.hthr). An element outside of the named range is apart from all that lies in it, so a write through the result doesn't change it, and a proof about `xs[0]` goes on.
(In the prototype a signature can only name a whole parameter. `rest_from` returns a slice of its slice, and the caller may use the other half of the array beside it: `uses_returned`. A range in the braces needs a number in the signature, which it doesn't have yet.)

A wider name is always allowed, and says less. If the body returns something outside of the name, the function is refused.

### What `next` has to say

`it.at` is a reference, so it is a place, and it can stand in the braces:

```heather
fn next(it: &mut Iter<A>) → Option<&mut{it.at} A>
```

"The result lies in what `it.at` pointed to when you called." That is the first half. The second is that `it` lets go of it: *the result is apart from what `it.at` points to now*. With both, two results are apart:

```text
let a := it.next();    a is apart from it.at
let b := it.next();    b lies in what it.at was before this call, so b is apart from a
swap(a, b);            fine
```

Neither half has to be written. The check finds both, with two things in its table:

- **A field that is lent has a name of its own.** `next` gets `it.at` as one owner and the list as another. So `it.at := rest` replaces everything that was known of `it.at`, and the old value is forgotten. For the caller nothing changes: `it` may lie in a list, `its[i].next()`, and the check still knows that what two different cells hold is apart.
- **A result says which names it comes from.** `a` comes from what `it.at` held, and so does the new `it.at`. The table of `next` says that these two are apart. The caller puts its own names there. On the second call, `b` comes from the new `it.at`, and `a` is apart from that.

### A method, and the fields that it leaves alone

```heather
struct Shop { customers, products, orders, …: Table, count: u64 }

fn add_customer(self: &mut Shop) { self.count += 1;  … self.customers.spot(…) … }

let o := self.orders.spot(r.order);
self.add_customer();
o.fill();                              // still good
```

Rust refuses this: the call lends all of `self`, and that ends `o`. Here the call lends `customers` and `count`, because the code of `add_customer` touches nothing else. **That needs no new rule.** A struct goes in as its fields already, like the iterator above, and a field that the code never touches needn't go in. Which ones it touches is read off the code, and so is in which of them it moves something.

- `o` stays, since `orders` wasn't lent. A place in `customers` ends, and so does one that points to `count`, which is written.
- If a method calls another one with `self`, it touches what that one touches. If it hands on `self` as a whole, as in `swap(self, other)`, it touches everything.
- **What it costs:** a change in the body of `add_customer` can now make a caller fail, which is why Rust doesn't do it. Inside a project the message can say so: "`add_customer` touches `orders`, in line 12". For an exported method I would do as with "moves nothing": the caller only counts on what the signature states, `fn add_customer(self: &mut{customers, count} Shop)`, and without that all of `self` is lent.
- **On the machine** the prototype passes one address for each field that is lent. All fields lie at a fixed distance from `self`, so one address is enough. That is a step for the compiler, and isn't proved here.

*Checked:* `other_field_stays`, `found_in_code`. *Refused:* `its_field_ends`, `written_field_ends`.

### Everything else is a proposition

"These two are apart", "this function moves nothing": neither is a word of the language. Anybody can state and prove them, and the check writes the proof where it can.

- **`Apart(p, q)`** is about places, which are values. So it can stand in any signature, as a condition or as a result.
- **"Moves nothing" is about compiled code, and can't be about the function.** Two functions can be equal and differ in this. `push` followed by `pop` returns the list that it got, so as a function it is the same as doing nothing. On the machine it may have moved every element. So it is written like the claims about memory: `Steady(native(next))`, next to `NeverStops(native(main))`.
  You hardly ever write it. The check looks at the code of what is called. Only for an exported function, or one that is given as an argument, does it have to be stated.

### A list of references

```heather
fn clear_all(rows: List<&mut Row>) {
    for r in rows { r.clear(); }           // `clear` gives back what the row owns
}
```

Could a later `r` lie inside a row that was just cleared? No: all of them could be used when the function was called, so they are apart (§2). Nobody writes that or proves it. Making such a list from `iter_mut` needs no proof either. `[&mut t[i], &mut t[j]]` does need `i ≠ j`, because taking the second one would end the first. In Rust that takes a test at run time.

### How the braces are checked

- **In the function:** what is returned must lie in one of the named places. The check knows from which parameter a reference was taken. For a range it asks for the numbers: `&mut{xs[n..]}` and a result that starts at `n + 1` need `n ≤ n + 1`. If a loop moved `i` along, as in a parser, `&{input[i..]}` needs `i ≤ j` for the new position `j`, and that has to be in the loop's invariant.
- **At the call:** the names in the braces are replaced by what was lent. For `split(&mut v[2..10], 3)` that is `v[2..5]` and `v[5..10]`. Everything that lies elsewhere stays good.

### A plain parameter: whichever fits

This is Minus's answer to question 45. A parameter without `&` or `move` leaves open how it is held:

```heather
fn len(xs: List<u8>) → u64
```

**When it applies.** A function is open in this way if it doesn't change the parameter and doesn't return a reference into it. That is Minus's condition, and I take it as the rule. In both versions the result is then the same kind of thing: something of its own.

*A [trial on real code](ownership-in-the-source.md#an-item-is-only-looked-at) says the opposite: 55 functions of the library need a view here ([question 481](../questions.md)).*

I had proposed more: the reading version could return a *view* into `xs`. But then `→ List<u8>` sometimes means a list and sometimes a view that a later `xs.push(1)` spoils, and the signature doesn't say which. So whoever wants a view writes `&`. Views can be added later without breaking a program, since they only make more programs pass.

The compiler can make two versions of a function: one that **reads** `xs`, as if `&` stood there, and one that **takes** it, as if `move` stood there. Five functions show what happens:

| | The reading version | The taking version |
| --- | --- | --- |
| `len(xs)` | goes through and counts | the same, and then `xs` is given back. That needs no code of its own: the caller can do it |
| `append(xs, ys)`, which puts `ys` behind `xs` | none, if it pushes into `xs`. If its body builds a new list, there is one | pushes into `xs`, and returns it |
| `drop(xs, n)`, the rest of `xs` from `n` on | none: it would return a reference into `xs`. One writes `xs: &List<u8>` and `→ &{xs} List<u8>` for that | returns what is left, and gives the front back |
| `pair(xs) = (xs, xs)` | none, for the same reason | none: one list can't be given away twice. Fine in a proof, and refused when it is compiled |
| `map(xs, f)` | lends each element to `f` and builds a new list. It needs the reading version of `f` | gives each element to `f`, and can write the results into the same memory. If `f` only reads, the element is given back after it |

**The meaning is the same.** Both versions compute `f(xs)`, and a proof about `f` never asks which one runs. They differ in what they say about memory. Reading: `xs` is there as it was, and the result is new. Taking: all that `xs` owned is in the result or was given back.

**It is found without searching.**

1. *In the function:* start with reading for every plain parameter. If the body changes one, gives it away, or returns it as its own, that one is taken. For functions that call each other, repeat until nothing changes. It only ever goes from reading to taking, so it ends, and there is one answer.
2. *At a call:* if `xs` isn't used afterwards and is ours, it can be taken. Otherwise it has to be read. That is seen from the lines after the call.

**No copy is put in,** in either version. That matters, because otherwise a later `log(xs)` would silently turn a cheap `append` into one that copies everything.

**How many versions?** With `n` plain parameters, at most `2ⁿ` for one function, and never more than there are different calls of it. Most functions get one, because the taking version is only worth making if it can use the memory again. A function given as an argument is one more thing that differs, as today for generic functions. An exported function has one: others can't choose, so there one writes `&` or `move`.

**When neither fits,** the message comes at the call:

```text
error: `drop` takes `xs`, and `xs` is still used
  4 |     let rest := drop(xs, 1);
    |                      ^^ it returns a part of `xs`, so it can't just read it
  5 |     log(xs);
    |         -- used here
  help: put line 5 before line 4, or give it a copy: `drop(xs.copy(), 1)`
```

**The reading version is proved** for the language with references (`as_with_copies`, §7): a function that is lent `&xs` does the same as with a copy of `xs`, and `xs` is as it was.

**The choice between the two is proved** in a small language of its own, with functions on trees, `let`, `match`, `if` and recursive calls ([`whichever.hthr`](../../examples/compiler-sketch/whichever.hthr), and the proofs in [`whichever_right.hthr`](../../examples/compiler-sketch/whichever_right.hthr)). When a thing is given away there, a hole is left, and a run that meets a hole is stuck.

- **Each version is right** (`right`). If the program passes, every version that takes at least what it must gives what the function means, and never gets stuck.
- **Nothing is lost** (`nothing_lost`). The cells that a version took and those that it made are the cells of its result and those that it gave back.
- **The search finds the answer** (`least`, `finds`). Suppose that there is any choice of "takes" and "reads" with which the program passes. Then the rounds of step 1 never take more than that choice. Once a round changes nothing, what they found passes. So a function is never refused because the compiler looked badly.

What the rounds find, and what a run then does with memory:

| | must take | cells made and given back |
| --- | --- | --- |
| `length(xs)` | nothing | reads: 0 and 0. Takes `[1, 4, 5]`: 0 and 3 |
| `join(xs, ys)`, which builds a new front | `ys` | reads `xs`: 3 and 0. Takes `xs`: 3 and 3 |
| `merge(xs, ys)` of two sorted lists | both | takes `[1, 4]` and `[2, 3]`: 3 and 3 |
| `doubled(xs) = { let ys = copied(xs); join(xs, ys) }` | nothing | `copied` reads `xs`. `join` takes it if it is ours |
| `twice(xs) = join(xs, xs)` | refused | `join` keeps its second argument, and then the first is gone |

**What turned out differently than on paper:**

- *One rule is enough:* a place may be used if it is apart from everything that is gone. "The body returns it" and "the body changes it" aren't cases of their own.
- *`merge` passes as anybody would write it.* It returns `xs` whole in one case and takes it apart in another. What is gone is counted for each way through the code.
- *How a call picks its version needs almost no proof.* The compiler marks last uses, and then the check looks at the marked body. If it doesn't pass, the unmarked one is used. All that must be proved is that marking changes nothing else (`choice_means`). My first version got just that wrong: it put a wrong body in place, and the check let it through,
  since that body was fine as well, only for another function. The cause is a [trap in the language](../../issues/match-with-ih-names-outer-value.md).
- *Taking pays when the result is as big as what was taken.* Then as many cells are given back as are made (`as_many`), so `join` could write its result over `xs`. The prototype only counts. That the new cells can go where the old ones were is for the optimizer.

*Not in it:* a function as an argument, so `map` in the table above is still on paper. Changing a parameter in place is in the other prototype, and the two aren't one language yet. And I didn't prove that the rounds come to an end. They can only add, and there are only so many parameters, so the compiler needs at most one round for each parameter and one more.

**`spec fn`** marks a function that is only for proofs, and [never compiled](spec-functions-design.md). Today K1 half does that. `heather build` refuses to export one, but if a function that you export *calls* one, it is
[compiled without a word](../../issues/spec-fn-in-compiled-code.md). For ownership the word is useful: a `spec fn` may use its arguments as often as it likes and isn't checked.

## 7. What is proved

**The theorem,** `references_right` in [`check_right.hthr`](../../lib/native/owning/proofs/check_right.hthr), in words:

> Take a program in which every routine passes the check, and start with memory that holds what its owners are. What the arguments and those owners refer to has to be lent too. Whenever a routine means something, that is, whenever its run on values and places ends in a state `u`, the machine has a run on addresses and stores that ends too, and:
> 1. memory holds what the owners are in `u`, each cell at an address of its own,
> 2. every name that the check calls good holds the present address of its place, and so does every stored reference,
> 3. what the signature says at the end is true,
> 4. every word of memory outside of what was lent is as it was, and so is the address of everything under a `steady` owner.

It holds for loops, branches, early exits, variables of the function's own, and calls of any depth, with references that are returned, stored and carried round loops.

**The invariant** is the first two points. The idea to test was "the good names divide the memory between them". That turned out to be more than is needed, and it isn't true once two names may mean one element. What is needed is only that *each good name holds the present
address of its place*. So names have nothing to do with each other, until something moves.

**What the prototype taught**

- **Returning and storing cost nothing extra.** They are the same case as a local reference: a place in what was lent. I had expected that to be the hard part.
- **The hard part is calls,** about a quarter of the proof. After a call, memory consists of what the routine left and what it never saw, and one has to show that the two fit together. A routine sees only its own trees, so this is proved once.
- **Loops were easy** (about 40 lines) in the theorem, because the table only shrinks. That they always settle is another question, and took far more (below).
- **I expected fewer than 2,000 lines** for the rules alone, and it is more. The reason isn't a rule that grew cases. No construct needs another one's proof. Memory as trees of blocks has eleven conditions, and the calls and the two built-in routines each show all of them. The formatter's wide layout does the rest.
- **A first version refused `longest`.** The routine wasn't told that its unused registers hold no reference. That was one line in the check, and the proof took the change.
- **Two names for one field cost little.** `swap(it.next(), it.next())` and the rule of §2 were the last two gaps. The first took about 700 lines, nearly all for calls, and the second about 240, since it is a layer on top. That is 22% more in all, and no older proof had to be thought out again.
- **A function's own variables needed no new rule.** They took about 1,100 lines, and the next part is about them.
- **The rules aren't a fast check.** The one that is run has a shorter table, and is proved to say no more than the rules. It has [a part of its own](#a-function-with-100-names).

### `&T` means the value

In the prototype an `&` is a place, like an `&mut`. That it *means the value* is a theorem about it, and has two halves ([`reads.hthr`](../../lib/native/owning/proofs/reads.hthr)).

**While it may be used, nothing that one can read with it changes** (`still_the_same`). Take any step of a program that passes: an operation or a call. If an `&` may still be used after it, then every cell under its place is as it was. So is every cell *behind* it: where the references lead that are stored there, and those stored behind them, and so on.

**A function can't tell it from a copy** (`as_with_copies`, `lent_unchanged`). Take a function that is lent `&x`. For each of its runs there is one with a copy of `x` that gives the same result, and `x` is the same after it. So `f(&x)` means `f(x)`. All of it holds for slices too. This is what question 45 needs: a plain parameter that is only read may be an `&`, and no proof about the function notices.

The copies matter in the proof when one place is lent twice, as in `pick_one(&xs, &xs)`. With copies these are two owners, and in memory they are one.

**What lies behind an `&`.** This is question 96. `slot` holds an `&mut` to a number:

```heather
let d := &mut **slot;      // the number
let y := &*slot;           // what `slot` holds, and behind it the same number
*d := 5;                   // ends `y`
**y                        // refused: `ended(y)`
```

`d` and `y` lie apart: one is the number, and the other is the cell of the reference. So the rule of §2 alone lets this pass, and then `**y` is another number than before. The finer rule is that a write to `d` also ends each `&` from which one gets to `d`. Before a write the check looks for the owners that hold something near that place, then for those that hold something in one of these, and so on ([`behind.hthr`](../../lib/native/owning/behind.hthr)). What may look into one of them ends. Mostly nobody holds anything there, and then it costs nothing more.

So a method may take `&self` on a thing that holds an `&mut`:

```heather
fn left(it: &Iter<A>) → u64    { it.left }
fn first(it: &Iter<A>) → Option<&A> { … }       // what `next` would give, without moving on

let a := it.next();
let z := it.first();
*a := 5;             // fine: `a` isn't what comes next
f(z);                // so `z` is still good
let b := it.next();  // gives out an `&mut` to the same element, and ends `z`
```

- *What one takes out through an `&` is an `&`,* also if an `&mut` is stored there. So one may have two of them, and can't write (`reads_behind`, `no_write_behind`).
- *The list behind `it` goes along with the call,* as in `next`, but only for reading. In the prototype that is a word of its own in the signature, `behind`. In the language one sees nothing of it.
- *A generic function needs to know nothing.* `peek(x: &mut T) → &T` may be called with a `T` that holds an `&mut`. Its caller sees what lies behind the result, and ends it in time (`looks_by_call`). Before, this was refused.

I expected 800 to 1,500 lines for this. It took about 500, because the new step only *takes away*, and stands before the old ones. So no older proof about an operation or a call had to change.

*Checked:* `asks_between`, `looks_ahead`, `reads_behind`, `writes_behind_other` (an `&` to one of two slots, and a write behind the other). *Refused:* `writes_behind_reader`, `writes_far_behind` (two steps), `writes_behind_stored` (the `&` is stored itself), `next_ends_look`, `no_mut_from_look`.

**A value that holds an `&`** can be copied too, and then both hold the same one. A function can't tell `&x` from `&y` if `y` is such a copy, and what the `&` leads to goes along both times (`as_with_a_copy`). The only condition is that nothing that is stored in `x` leads into `x` or `y` themselves. *Checked on one case:* `copy_of_one_with_an_and`.

**An `&` stays when an iterator moves on:**

```heather
let a := it.next();
let z := &*a;
let b := it.next();   // `z` stays
*b := 5;              // `b` is another element, so `z` still stays
*a := 5;              // ends `z`
```

`it.next()` lends the list too, because what it gives out lies there. For the caller that looked like a write to the whole list, and `z` ended. But `next` only writes to the iterator. So the list goes along `unwritten`, and the check holds the body of `next` to it: no store there, and no call of something that may store there. Which way it is can be read off the code, like "moves nothing". A `next` that also marks each element has to say `along`, and then `z` ends as before.
*Checked:* `reads_over_next`, `writes_the_next`, `marks_along`. *Refused:* `writes_the_same`, `marks_unwritten`, `unwritten_is_closed`.

**An owner that holds both kinds,** like a `Vec<(&K, &mut V)>`, counts as holding `&`. Before, it counted as holding `&mut`, and that was a mistake: one could take out the `&K` and write through it. A loop had the same hole, if a variable was an `&mut` before it and an `&` in its body. Memory was never at risk, but an `&` promises more than that. Now an `&mut` may become an `&`, and nothing goes the other way.
*Checked:* `reads_from_both`. *Refused:* `writes_from_both`, `written_behind_both`, `and_round_a_loop`.

The price is that one can't write through the `&mut V` in such a list, and that is too strict. The table has one entry for all that an owner holds, so it can't tell the two fields apart. The types can: whatever lies at `.1` of an element is an `&mut V`. With types the entry gets one line for each field that holds references, as for a struct that a variable holds. That belongs to part 4 of [the move](#the-plan-for-the-move), which translates real code, with its types.

**Where this stops.** `still_the_same` speaks of an `&` that a variable holds.

**What is lent twice, and what the caller knows then.** After `f(&xs, &xs)` the function's own table says that its two parameters are apart, because it can't know better. The caller doesn't believe that part. So between two results of such a call nothing is known, and one may have to take them again.

### Variables of its own

```heather
fn insert_at(at: &mut LinkedList, x: u64) {
    let mut new := Cons(x, Nil);
    swap(at, &mut new.rest);
    swap(at, &mut new);
}
```

`new` is an owner, just like what `at` points to. The function has two owners then: the one that it was lent, and its own. Everything inside goes on as before, and no rule about stores, calls or loops mentions the difference. Only the two ends are new.

- **At the start** the variables get a block of memory that nobody uses. What the table knew of the other names stays true (`open_right`, `opened_says`).
- **At the end** that block is free again. So nothing that the caller gets may lead into it: no result, and nothing that is stored in what it lent. The table has the answer already, since each row says where its place may have come from (§5).

```heather
fn of_mine() → &mut u64 { let mut x := 5; &mut x }                                    // refused: the result
fn longer(xs: &mut LinkedList) → &mut LinkedList { let mut mine := Nil; longest(xs, &mut mine) }  // refused: it may be `mine`
fn keep(slot: &mut &mut LinkedList) { let mut mine := Nil; *slot := &mut mine; }            // refused: `slot` still has it
```

If one leaves out the test, the proof stops (`nothing_left`). The same happens if one leaves out only the results, or only what is stored, or if only the first variable is asked about.

The last value that a loop found works too. It carries a reference that may not be there yet:

```heather
let mut last: Option<&mut u64> := None;
for x in xs.iter_mut() { if *x != 0 { last := Some(x); } }
if let Some(x) := last { *x := 7; }
```

If `xs` is lent to somebody else before the last line, that line is refused (`last_is_stale`).

One thing is missing: the function gives back the block of its variables, but not what hangs under them. A list that is left in `new` is lost memory, though nothing that is still used goes wrong. Freeing comes with step 7.

### A function with 100 names

The rules know something about every two names. Written down like that, 100 names need a square of 10,000 entries, and a loop asks for all of them. My first check did that, and with 10 names one loop took 5 million steps of the kernel.

**The short table** has a row for each name, with only the names that it *may have to do with*. What isn't in the row is apart:

```text
let r := &mut xs;                     r:  xs
let a := &mut r[0];                   a:  r, xs
let b := &mut r[1];                   b:  r, xs        (0 ≠ 1, so not a)
let n := 5;                           n:  –
```

A new name writes its own row, and one entry in the row of each name that it has to do with. Using a name looks at its own row and at those names. What two older names have to do with each other never changes, unless one is an owner. So a loop compares the owners' rows, and for the others only looks if they are still there.

A variable that gets a new value gets a new name. So each name means one thing for good. Beside the rows the check keeps a list that says which name each variable has now.

**The whole check** ([`check.hthr`](../../lib/native/owning/check.hthr), 700 lines) goes through a program once with this table, and the theorem above is about this check. The rules ([`rules.hthr`](../../lib/native/owning/rules.hthr)) are the statement that people read. They aren't run.

Measured in millions of kernel steps, for a whole function (the machine here does 15 to 45 million in a second, and other work ran beside it):

| What the function makes | 10 | 20 | 40 | 40, and then a loop |
| --- | --- | --- | --- | --- |
| numbers | 0.01 | 0.02 | 0.04 | 1.0 (33 ms) |
| places in one array, nothing known, so each ends the one before | 0.09 | 0.3 | 1.0 | 1.9 (71 ms) |
| places in one array, each with a proof that it is apart from the others | 0.1 | 0.3 | 1.2 | 2.1 (76 ms) |
| places, each inside the one before | 0.1 | 0.5 | 1.8 | 2.8 (97 ms) |
| calls of `append` on one list | 1.0 | 1.8 | 3.4 | 3.6 (0.2 s) |
| calls of `it.next()`, with all results still in use | 3.7 | a little over 10 | over 20 | over 20 |

I measured again after slices came in, and nothing changed. `partition` takes 2.1 million (68 ms), and `sort` 1.1 million (30 ms). For slices in memory: `next` on a flat list takes 0.6 million (22 ms), the loop over it 1.6 million (46 ms), or 0.5 million (12 ms) with the iterator as a value, and `word` of the parser 1.8 million (52 ms).

With 100 names and then a loop: 3.1 million for numbers (0.13 s) and 7.8 million for the second line (0.4 s). Five nested loops take 3.6 million (0.1 s).

**A thousand names, and ten loops.** Unrolled or inlined code easily has a thousand values. Code without loops takes the same few steps for each: 1,000 numbers are 0.5 million steps (8 ms), and 250 rounds of load, compute and store are 5.3 million (0.2 s). But each loop looked at every name there had ever been, so ten loops after such code were out of reach. Now two things keep that small:

- *A name that no variable has any more leaves the table* at the next place where two ways meet, and every loop has one. Nobody can ask for such a name. No theorem needed the old ones: the search for a loop's start only compares what is still there.
- *`only(…)`, a mark in the outline.* The compiler's code makes a new variable for each value and never writes over one. So "some variable has it" is always true there. The mark says which variables are still read further on, and the check forgets the others. The program does nothing at that point. If the mark is wrong, a later use of that place is refused, so nobody has to trust it (`forgets_too_much`).

| | before | now |
| --- | ---: | ---: |
| 10 loops, one after the other | 3.2 million | 2.1 million (0.07 s) |
| 20 loops | over 10 million | 5.1 million (0.2 s) |
| 1,000 numbers, the mark, and one loop | over 10 million | 2.6 million (0.05 s) |
| 1,000 numbers, the mark, and ten loops | over 10 million | 5.8 million (0.2 s) |

A loop still costs about 30,000 steps for each variable that is alive across it. A dead name costs a few hundred.

The last line is the weak one. Twenty results of `next` that are all kept have to be apart from each other, and each call asks about all of them. A loop over an iterator keeps only one, and `for x in xs.iter_mut() { *x += 1; }` takes 0.8 million.

**What still touches many entries,** and why:

- *A name that has to do with many others.* It has as many entries as such names. If all have to do with each other, the short table is a square too. I see no way around that which keeps the facts.
- *Storing into an owner* goes through the names that have to do with the owner, and those that have to do with what is stored.
- *`far`, your own proofs that places are apart.* For 100 places in one array the list itself has 5,000 entries. With slices one says it once for a range.

**Three things came out simpler than expected:**

- *A call has no store rule of its own.* What a routine leaves in something that we lent goes into our owners by the same step as `*r = x`. The row of `x` is made from the routine's own last table, with its names replaced by ours.
- *Where two ways meet,* an old name is left if both ways leave it, and it only gets a new row if it is an owner. What two other names have to do with each other never changes, so there is nothing to join. What the ways *give* is a new name, with one row made of both:

```text
let r = if c { &mut xs[5] } else { &mut ys[6] };        r:  xs, ys
```

- *A loop looks for its own start.* The table before the loop may know too much, as with `r = &mut *(*r).next`, which is only sure to lie somewhere below. The check goes once through the body, joins the two ends, and tries again with that. Which start it finds doesn't matter for the proof, only that the test passes.

**Whose turn it is.** The rules keep two kinds of things: which addresses are good and what is apart, and which name may be used next (Rust's rule, that using `a` ends what was taken from it). Memory depends on the first only. The second is easy to get wrong without noticing, because nothing breaks at once. I had such a mistake in an earlier version:

```heather
fn keep(r: &mut &mut Node, x: &mut Node) { let y = &mut *x; *r = y; (*x).size = 0; }
```

Using `x` ends `y`, but `*r` still holds it, and the check called the owner of `*r` usable. Now the second kind is proved as well: an operation (`turn_right`) and a call (`call_turn_right`) end every name that the rules end. `one_at_a_time` follows for the whole check. Two more theorems are about the edge of a routine. It may count on a turn at its start only if the caller has it to give (`start_turn`), and promise one at its end only if it still has it (`finish_turn`).

**Every test is needed.** I weakened the rules, the table and the check in 141 ways, one at a time, and ran all of them on the present version. 128 of them stop a proof that needs the test. The other 13 are only stopped by an example that must be refused, so no theorem says yet why they are there:

- *Three about a thing that only goes along* with a call. The function can't lend from it itself, neither to write nor to read (`list_is_closed`, `unwritten_is_closed`). The caller counts nothing in there as used, so its own `&mut` into it stays good. The theorem would be: a function touches only what the call counted as used.
- *Reading ends an `&mut`* to the same place. That one is spare (§2).
- *Nine about which names are an `&`.* What is taken out of an `&` is one too, and so is a result that the signature calls one. If the check forgot that and let one write there, the write would end all other readers, so nothing would go wrong in memory. That one can't write is what the signature *promises*. In the real language the types say it. Two of the nine also stop `settles`, but only because that proof takes the test apart, so I don't count it.

This run is worth its time. Four weakenings of the test for `swap` passed at first: nothing said why a signature for `swap` may promise that `*x` still has its turn. Now it is the same test as at the end of any function, and `swap_turn` proves it. Calls had the same gap once, and that is how I found the mistake above.

**What only measuring found.** A row also says where its place may come from. That was a list, and each call put it behind itself, so it doubled with every call. Everything was proved and right, and after ten calls a loop didn't finish. Now it is a set, and `twenty_calls` in the examples watches it.

**Every loop settles** (`never_restless`). The check counts its rounds, so that it is a function that ends, and could refuse a loop that needs too many. The theorem says that this never happens. In each round but the last, something that was known is lost for good, and there is only so much to lose:

- a name is no longer known to mean the same as before the loop,
- a row says one thing less of another name,
- a row has one more owner or name that its place may have come from.

The limit is the sum of all that. It took 1,360 lines, more than I expected, because the last kind needs a proof that no round makes up a new source. One mistake came out: a row could get an entry that says nothing, and a loop counted that as a change.

**A stronger statement found three mistakes.** The theorem said "if a name holds a place, then its address is right". It didn't say that a name which may be used holds something at all. To see whether variables of a function are safe when it returns, I had to add that. After that these came out:

- A call could leave out an argument, and the check accepted it. One of my own examples and one of my measurements did that. Nothing would have been wrong in memory, but the call would have read a register that nobody had filled.
- A name that a call doesn't pass was counted as good inside the routine.
- At its end a routine couldn't leave a name out, even if its signature said that the caller doesn't get it. That refused good programs.

**Sizes.** What a compiler runs is the table and the check, 1,770 lines. The rules, with the meaning of programs and the machine, are 1,760. The proofs are 16,500, of which 4,840 are for the rules, 6,080 for the table, 3,170 for the whole check, 1,470 for the loops, and 940 for the meaning of `&T`. The examples are 1,790. Plain parameters (§6) are apart from that: 630 lines with the examples, and 1,440 of proofs.

The proofs could be a good deal shorter. They are nearly all plain terms, and three that I wrote again with the tactics of today shrank to between a quarter and two thirds. [The issue](../../issues/proof-shapes-of-the-ownership-sketch.md) has the shapes that come back most often, and the four small things that tactics still miss.

**What is left out, or weaker than it sounds**

- *Not there at all:* traits, threads, freeing, and running out of memory.
- *A stored slice of a slice parameter.* In `fn f(xs: &mut [u64])` an iterator over `xs` that lies in memory can't be lent to a function (`in_memory_over_slice` is refused, with `escapes`). What the iterator points into has to go along, as a whole owner, and the check has no fact that says "this slice is all of what I was lent". The iterator as a value is fine there, so a `for` loop is. What helps is such a fact, which a slice loses when it is cut.
- *An owner that holds both* an `&` and an `&mut` counts as holding `&`. So one can't write through the `&mut` in a `Vec<(&K, &mut V)>` until the types come in (above).
- *Types.* A run on values that makes no sense, like reading a number where a reference is, has no meaning, so the theorem says nothing about it. One such condition was missing in the check and is there now: what a lent thing points to has to be lent too (`along_right`, and `list_not_lent` is refused). In
  Rust this is a lifetime bound. One won't have to write anything: what a lent thing points to goes along by itself. `it.next()` lends the list too.
- *That nothing is refused needlessly* isn't proved. The rules and the table are compared on 29 examples, and earlier on about 1,000 random programs, without a difference.
- *The run on the machine exists,* but I didn't prove that it is the only one. The machine does one thing at each step, except for which free block it takes.
- Memory is blocks of words, not bytes.

## 8. Optimizer and machine

In the first design the check ran again after the optimizer, and if it refused, the older code was used. That was a heuristic in the wrong place. Now it isn't needed, by the form of the code and not by care:

- **Before the check,** code speaks of owners and places. Ownership is a question here.
- **After it,** code speaks of addresses, loads and stores, in the order in which they happen. That is plain memory, as in any machine. No pass can break ownership, since there is nothing in the code that has to be "used once".

The table goes along as facts. A load may move over a store if the two are known to be `apart`. If the fact is missing, the load stays where it is, and the code is right but slower. So what the optimizer must prove for each rule is the ordinary theorem, *the same loads
see the same values*, and nothing about ownership. Two stores of the same value aren't merged, because stores are in order. `claude/optimizer` marks such operations already (`in_order`).

So the optimizer works *after* the check, and has to. "Through the pointer at `p`" names the same place before and after a `swap`, but not the same address. A rule that is right for places could therefore make a program that the check refuses.

**What ownership looks like after the check.** The optimizer asked, since it needs a theorem that "code that uses each buffer once still does after me". No owner or place is left by then, only `memory`, and the question becomes whether an old one is ever read. That is a test on the code, with one number `m` for the present memory:

```text
newest(m, load(m', p))        m' is m
newest(m, m2 := store(m', …)) m' is m, and from here on the present one is m2
newest(m, a call)             it gets m, and gives back the present one
newest(m, if … else …)        both sides start with m, and each hands on its own
newest(m, a loop)             memory is one of its parameters, in the body too
```

Three theorems then fit together, each with its own thread:

1. *The check:* what it hands on passes `newest`. In particular nothing of `take_back` is left except the new memory, as machine code asks.
2. *The optimizer:* if code passes `newest`, so does the optimized code. It writes loads and stores only where the program has them, and may drop one. If it drops a store, the present memory is the one from before it.
3. *Machine code:* for code that passes `newest`, one area that is written in place is enough.

Buffers need the same sentence, with one number for each buffer. `newest` isn't built.

**What a load or a store brings along.** Machine code also needs that the bytes are ours and outside the routine's own frame. "Ours" is point 2 of the theorem: a good name holds the address of a cell of what was lent, and memory of what was lent was there before the frame. So with each load and
store the check hands on that its address is the one of a cell of the present memory. That a cell is a range of bytes which doesn't wrap around belongs to what memory *is* (§9). The prototype has words instead of bytes, so there it still has to be shown.

This part is a design. The prototype proves only the two laws about places that it rests on: a load after a store to the same place (`get_put`), and over a store to another one (`get_over_put`).

**Facts in one place.** `Apart` for paths, `Apart` for ranges of numbers, and [`Range::Apart`](../../lib/x86/Thread/Ranges.hthr) for addresses are three steps of one ladder. What leads from the first to the third is one line of the invariant: cells with different paths have different addresses (`Lies.apart`).

**Several threads.** `par { f(a) } { g(b) }` for places that are apart has the same answer as one after the other. The reason is point 4 of the theorem: each changes only what it was lent. This isn't proved yet. A lock *owns* a tree. Whoever takes the lock gets the tree among its
owners, and giving the lock back spoils every name into it. For a thread that outlives the call, whatever it was lent has to be moved to it.

## 9. Memory: how the two designs fit

[The memory design](../native/memory-design.md) says how memory is given out, freed and runs out. It meets the four things that this one needs: a new block shares nothing with one in use, it holds something unknown, freeing is a change of structure, and owners are whole when memory runs out.

It assumes [seven things about ownership](../native/memory-design.md#14-how-it-fits-the-ownership-design). None of them is in the prototype. This is what I expect:

| | | |
| --- | --- | --- |
| 1 | Every block has one owner, and the check knows the last use on every path | **Yes.** One owner is proved (`Lies`). The last use is below |
| 2 | A type says in which owner its blocks lie: `Vec(a)<u64>` | **Yes, with one addition.** The notation is the one we have. New is that an *owner* can be spoiled: if `a` ends or is emptied, `v` is gone. And `v.push(&mut b, 1)` must be refused, so `push` asks for exactly the heap in the type. If `v` came out of an `if` and may lie in `a` or in `b`, it can be read and not grown |
| 3 | At each call, one knows which owners the routine holds | **Yes.** They are the ones in scope that weren't moved. If one was moved in only one branch, the other branch gives it back at its end, so nothing has to be remembered at run time |
| 4 | A lambda can be told to only read what is outside | **Yes, after `&T`.** A lambda is a value with references in it, one for each thing outside that it uses. "Only reads" means that they are all `&`. `net.send(hello)` without `&mut` takes `net` as its own, and one can't give away what one only reads. So it is refused, with no rule for it |
| 5 | `&{} T` for constants | **Yes.** Nothing in the braces: it lies in nothing that ends or changes, so nothing spoils it |
| 6 | `self := new` gives the old value back at once | **Yes.** It is a change of structure at `self`. If `new` has a reference into the old value, that is spoiled, and using it is refused |
| 7 | Free places in five tables at one time | **Yes,** the next part |

### Five free places at one time

This is the import, shortened:

```heather
let c := self.customers.spot(r.customer);
let p := self.products.spot(r.product);
…
c.fill();
p.fill();
```

**The check accepts it as written.** `spot` may move the table that it is lent, and it is lent only `self.customers`. So it spoils what lies there and nothing in the other four fields. Reading another table in between is fine. Reading `self.customers` itself before `c.fill()` ends `c` (`reads_too_early`). The import doesn't do it. *Checked,* with lists for tables: `five_at_once`. A second `self.customers.spot(…)` before `c.fill()` spoils `c`
(`not_two_in_one`), and so does lending all of `self` to something that may move (`not_the_whole`). A method on `self` lends only the fields that it touches ([§6](#a-method-and-the-fields-that-it-leaves-alone)).

**The signature** has to say only where the place is:

```heather
struct Spot(t) { table: &mut{t} Table<K, V>, at: u64, key: K, … }

fn spot(self: &mut Table<K, V>, k: K) → Spot(self)
fn fill(self: &mut Spot(t), v: V)
```

Two things are easy to overlook:

- **A free place isn't part of the table's value.** The room of a table can't be seen, so in a proof `spot` is a number and a reference to the table, and `fill` is "put it in". The address of the free cell exists only in the compiled code, below the type's interface. How a library type shows one thing to its users and another to its own code is a case of
  [linked views](../../issues/linked-views.md), and isn't designed.
- **"Still free" is another fact than "hasn't moved".** A `push` that never grows wouldn't move anything, and could still fill that place. So `fill` needs `at = len(table)`, or that the mark is still empty. As long as whatever puts something in isn't `Steady`, the check has refused it before that.

`Spot` also owns a copy of the name. So it is a variable of the function that both owns something and has a reference in it, which step 2 must allow.

### When does memory go back?

Question 119 there proposes: after the last use, and not at the end of the scope. **Nothing speaks against it,** and I change §5 to match. In detail:

- **The last use of an owner is the last use of anything that may lie in it.** The table knows that. If it isn't sure, memory goes back later, and at the latest where the scope ends. So this never causes a refusal.
- **It needs no trust.** Giving back is put into the program *before* the check, as a change of structure. If it comes too early, the check refuses.
- **In a loop,** an owner from outside is used again in the next round, so it goes back after the loop.
- **Comparing two references is a use.** A freed address can be given out again, and then two different places would look the same.
- **Whoever works on memory behind our back has to hold it.** If Linux reads into a buffer while we go on, or another thread does, the last use *in our text* isn't the last use. Such a call must return something that lies in the buffer and that one can't just drop, such as `Reading(buf)`. The end of the scope has the same problem, so this is no argument for it.
- Locks don't open by themselves at the end of a scope in Rust's way. One opens them. That was so before.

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

The comparison isn't fair yet: §7 says what is missing here. I had expected ranges, `&T` and types with several shapes to add hundreds of lines each, and wrote: if one adds more than 1,500, the design is wrong there, and we should stop and look. All three are in now:

| | Lines added |
| --- | ---: |
| Types with several shapes, `Option<&mut A>` as one word, and `match` | 190, of which 80 are examples |
| `&T`, and that it means the value | 1,790 |
| Slices, `split`, and two elements at once | 1,510 |

**So `&T` is over the line, and I looked.** The 1,790 are about

- 290 for a fact that has nothing to do with `&`: two states with the same cells go on in the same way (`alike.hthr`). Heather can't say that two functions with the same values are equal, so it has to be proved for each construct.
- 220 for the meaning of `&T` (`reads.hthr`), and 160 for examples.
- 1,120 in the rules, the table, the check and their proofs, spread over 15 files. They are for two things, which I can't divide sharply. One is that a reference has a kind, `&` or `&mut`. The other is that two owners of a function may be the same memory, as in `f(&xs, &xs)`. Before, owners were always apart, and that was used everywhere. The two largest pieces, 400 lines in the proofs of the rules and of calls, are mostly for that.

None of it is one idea proved again for another shape of code, which was the disease of the old checker, and types with several shapes then came almost for free. A good part of the last item could be saved by refusing `f(&xs, &xs)`. I think that is too common to refuse. So I would keep the design, but Minus should know that my estimate was wrong.

**Slices are at the line, and I looked there too.** I had expected 500 to 700, since the facts about numbers were there already. Those did stay small, about 60 lines. The rest is this:

- **The check hardly noticed.** `check.hthr` and `table.hthr` have as many lines as before, and their proofs needed about five changes of one line. A slice is one more thing that a name can hold.
- **1,040 of the lines are in the proofs of the rules,** and 180 in the rules. Two sentences that had been true weren't any more. "A reference has one place" became "a reference has these places", which is nothing for an empty slice. And "what a routine is lent has a cell of its own" is false for a slice, which is only a row of cells inside something else.
  Everything that says what memory holds at the start and end of a call used the second one.
- 200 are examples, and 100 the meaning of `&`, now for slices as well.

**Storing them came almost for free.** 35 more lines in the rules, 90 in the proofs, and 110 of examples. No line of the check or the table changed, and two lines in their proofs. A word that is a place can be loaded and stored, whether it is a reference or a slice, and all that the proofs say of what is stored is "where it leads". Before, they said "it is this reference".

That is one idea, proved once. No operation got a second proof for slices: taking an element and taking a slice are one operation, `step`. So here too I would keep the design. But my estimates were too low by half or more nearly every time (plain parameters in §6: 600 expected, 2,080 written). Those for the real language should be read in the same way.

### The bugs, as tests

References in results and in data bring back a family of bugs that the first design couldn't have. This is what became of each.

| What went wrong | Then | Here |
| --- | --- | --- |
| A reference names an index, and the index has changed since: on return, in a loop, or in one arm of a join | A3, A5, J7, J8 | A place holds the *number*, read once. It doesn't mention the variable |
| After a join, a reference is no longer known to lie in what it came from: a part of it was still in use, one step of the way was gone in one arm, or only the first of two origins was kept | J5, J6, J9, J10 | There is no chain of origins to lose. Each pair of names has its own entry, and a join only takes facts away. `stale_after_longest`, `stale_after_the_other` |
| One reference comes twice out of a join, and a write through the first isn't seen through the second | J11 | It is seen, since the owner is current. With the rule of §2 it can't come up. Lending both is refused: `maybe_the_same` |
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
- *Links as numbers cost no test at run time,* since the bound is proved (§4).
- *Two names for one array* are fine if a proof says that they are apart.
- *Get-or-insert* and other early returns simply work.
- *The check is a theorem,* and so is that it always answers.
- *Before and after are both there* in a proof, since every state is a value.

**Where Rust does better**

- *`&T` in Rust* can be sent to other threads, and types say so (`Send`, `Sync`). We have only the sketch in §8.
- *Traits on references.* Refused for now.
- *It exists.* A great many programs have gone through it.

## 12. The order of work, and the questions

Each step is useful if the next one never comes.

| | Step | Strong when | Touches | Needs |
| --- | --- | --- | --- | --- |
| 1 | **The reader makes one loop** for all values | `sort` compiles, and no loop, call or `if` appears twice | reader's files | `claude/reader`. [Settled](../../issues/native-reader-one-loop-for-all-values.md) |
| 2 | **Places in the compiler's language,** and the check for it, with a reason for each refusal | the programs of §3 without ranges, in the real language. The theorems of §7 for it. Five nested loops check quickly, and so do 100 names. The prototype has all of that for its small language. [The plan for the move](#the-plan-for-the-move) has the parts. A function's own variables can own things and hold references: five free places at one time | new `lib/native/owning/`; one constructor each in `op.hthr` and `value.hthr`, for [the operations on places](../native/place-operations.md) | no objections from reader (**none**, 2026-12-24), optimizer and machine code |
| 3 | **`&T`, types with several shapes, `move`.** The prototype has the first two, and which version of a function reads or takes a plain parameter | the parser, `Option<&mut A>` as one word, `entry` | `lib/native/owning/` | step 2 |
| 4 | **Down to addresses:** the code after the check, and the table as facts | a load moves over a store only with `apart`. Then no second check, by a theorem | `lib/native/owning/`, then `optimize/` and `machine/` by their threads | steps 2 and 3, calls in machine code |
| 5 | **The surface:** references in results and fields, `move`, messages with source lines, the `T → T` reading | the messages of §5 from the command line. `iter_mut` in a proof is a `map` | elaborator, `lend.rs` | the notation thread |
| 6 | **Ranges:** `split`, slices, two elements at once. The prototype has all of it | quicksort on two halves. The parser keeps slices | `lib/native/owning/`, a few laws in `lib/std/data/list` | step 2. It can go beside 3 to 5 |
| 7 | **Memory:** `Vec` that grows, freeing, running out | a growing hash table, and nothing is lost | `lib/native/owning/`, `lib/std` | the memory design |
| 8 | **Threads:** `par`, then locks | the answer of `par` is the answer of one after the other | | step 4 |

The reader has read the operations and asked for two things. Both are right, and they are part of step 2:

- **`nowhere`, one more operation.** It takes nothing and gives a place where nothing is. In `let mut last: Option<&mut Node> = None;` a loop has to carry *some* place next to the bit that says `None`. On the machine it is 0. In the table it is a name like a number: its row is empty, so it has nothing to do with any other name, and the check lets it be used. I had written here that it may not be used. That was wrong: where a loop comes round, only what both ways allow stays, so `last` could never be used after it. What keeps one from using it is the bit. A program that writes to `nowhere` has no meaning, so it is up to the ordinary proof that a load or store is allowed (`Fine`), and not to ownership. For that `nowhere` must be a value that no owner has ([how](../native/place-operations.md#the-table)). `sets_last` in the examples is this loop.
- **The length of a buffer or slice is a word next to the place,** and no operation that asks `owners`. In `while o < len(to) { out[o] := 7; … }` the name `to` is from before the loop. An operation would ask an old value of `owners`, and the check would refuse it, though the length can't have changed (the reader's branch has an issue for it, `native-length-of-changed-buffer`). A word has no such question. It fits slices too, which are a place, a start and a length.

### The plan for the move

This is step 2, and the part of step 4 without which no program runs. Each part ends in something that checks. **Parts 1 and 2 are done** (2026-12-24): the prototype is in `lib/native/owning`, and still no program is compiled with it.

**The idea.** The prototype has a small language of its own: registers, blocks that one leaves, and places. The compiler's language has types, values in scope, and labels that take values. One can prove everything again for the second one, or *translate*. I propose to translate, for the check only:

```text
the compiler's code                    its outline, which the check reads
v3 := step(v1, 0)                      r3 := &mut (*r1)[0]
v4 := v2 * 3 + 1                       r4 := a number
jump 'next(v3)                         r9 := r3;  r2 := r9;  leave 0
```

The outline is the same program with everything left out that the check doesn't ask about: types, widths, and what a number is. The check, the table and the big theorem then stay **as they are**, but for two small additions (part 2), since they speak of the small language. New is the proof that a program and its outline do the same.

Why this way? I counted what the 20,000 lines of the prototype talk about:

| | Lines |
| --- | ---: |
| only the table: names, rows, what is known | 14,600 |
| values: trees and places | 2,600 |
| memory: addresses and blocks | 2,500 |

Proving again would touch nearly all of it, most of it only to say the same with other names. That would be the disease of the old checker.

**What could have gone wrong, and is tried:** labels. In the small language a jump hands over nothing. [`outline.hthr`](../../lib/native/owning/outline.hthr) gives each value of a label a register, and a jump writes those before it leaves. The check runs on that as it is. That the outline is *right* isn't proved yet. It is part 5.

#### The parts

| | Part | Ends in | Touches |
| --- | --- | --- | --- |
| 1 ✓ | **Move the prototype** as it is | `references_right` and `never_restless` in `lib`, with all programs and all refusals | new files only |
| 2 ✓ | **What the outline needs from the small language** | `last = None`, handed to a label, has a meaning, and the theorems hold again | `owning/` |
| 3 ✓ | **The types and the operations** | the library checks. A program with `get` and `put` computes | `value.hthr`, **`op.hthr`**, and short lines in 19 files |
| 4 ✓ | **The outline of real code** | the programs of §3 that need no slices, as the compiler's code, pass or are refused with the reason | `owning/` |
| 5 | **The outline is right** | theorem: when a program returns, its outline does too, with the same places | `owning/` |
| 6 | **Down to addresses** | theorem: the code with loads and stores returns the same, and memory holds what the owners are. For the optimizer it hands on three facts with each load and store: from which others its address is `apart`, that it is a cell of the present memory, and whether it goes through an `&`, so that nothing changes there while the `&` is used ([§8](#8-optimizer-and-machine)) | `owning/`, `value.hthr`, **`op.hthr`** for the second and last time |
| 7 | **Loads and stores in machine code** | their bytes do that | `machine/`, by its thread |
| 8 | **The reader makes such code** | `*x += 1` for each `x` of a list, from the source | reader's files, by its thread |
| 9 | **Together** | `append(xs: &mut LinkedList, ys: &mut LinkedList)` hangs one list on the end of the other, from the source to the bytes, and one theorem says so. It needs no new memory | `compile.hthr` |

Parts 1 and 2 disturb nobody. After 3, the reader can start on 8 while I do 4 to 6. After 6, machine code can start on 7.

#### Which file goes where

| In the sketch | In `lib/native/owning/` | Lines | |
| --- | --- | ---: | --- |
| `rules` | `rules` | 1,680 | as it is, but for part 2 |
| `table`, `check` | `table`, `check` | 1,450 | as they are. This is what runs |
| `table_right`, `calls_right`, `turns_right`, `call_turns_right` | `proofs/`, same names | 5,830 | as they are |
| `named_right`, `flow_right`, `check_right`, `one_at_a_time` | the same | 2,590 | as they are |
| `settles` | the same | 1,440 | as it is |
| `rules_right`, `built_in_right`, `own_right`, `opened_right` | the same | 4,940 | as they are, but for part 2 |
| `alike`, `reads` | the same | 630 | as they are. Part 5 uses `alike` |
| `programs`, `slices`, `compare` | `examples/` | 1,120 | as they are. Part 4 adds the same programs as real code |
| `places` (one folder up) | `paths`, `things`, `op`, `proofs/things_right`, `proofs/op_right`. Ranges stay as `windows` | 970 | 880 new lines, and 120 for `windows` |
| `outline` | `outline` | 180 | written again for typed code, 840 lines |
| `append_in_place` | stays, until part 9 replaces it | 280 | |

`entry.hthr` imports `check` and `outline`, and a build loads no proof, as with the optimizer's rules. All files of the folder check in 6 seconds from nothing.

**Theorems that move as they are:** all in the table with "as it is". Among them are `references_right`, `one_at_a_time`, `never_restless` and `call_world`, the hard one about calls.

**Theorems that change:** in part 2, those that go through the operations one by one: `op_right`, and one lemma each in `named_right`, `table_right`, `turns_right`, `one_at_a_time`, `reads` and `settles`. In part 3, the laws of the sketch (`get_put`, `get_over_put`, `outside_stays`, `out_into`) are proved again, for the places of the rules. That took 270 lines instead of 530, since one kind of step is left of three.

**New theorems:** parts 5 and 6. `references_right` stands between them, and nobody has to open it.

```text
the program on values  →  its outline on values  →  its outline on the machine  →  loads and stores
                   part 5                references_right                     part 6
```

#### Part 2: what the small language lacks

- **Copying what is there.** `same` copied a place, and not a `None` or a slice. A label gets whichever it is. Now `same` copies any of the three. Only two proofs open the meaning of an operation, `op_right` and `op_alike`, so this took about ten lines and not the 400 that I expected. The table and the check are as before.
- **`&` and `&mut` are two types.** A copy of an `&` is an `&`, and the outline has to know which to write. For a value that a label takes, only its type can say it. So the compiler's language gets `place` and `look`, and the reader knows which from the source. The small language has both already (`reads` in `same`), so this is work for parts 3 and 4.

#### Part 3: what exactly comes into `op.hthr`

**It is in.** The types are in `value.hthr` and the constructor in `op.hthr`. The operations, their laws and the examples are in `owning/`. The other files needed 67 lines in 18 files, and a small theorem in `read.hthr`. One of them, `optimize/straight.hthr`, is newer than the count below.

**A place in the compiler's language is the same thing as in the rules:** the same path of cell numbers, from the same file, [`paths.hthr`](../../lib/native/owning/paths.hthr). So "with the same places" in part 5 is an equation, and nothing has to be translated.
All owners together are one node, and owner `j` is its cell `j`. Going to a place is then one plain recursion, and [`things.hthr`](../../lib/native/owning/things.hthr) has no case for "which owner". The old `places.hthr` is gone. What it said about ranges is in [`windows.hthr`](../../examples/compiler-sketch/windows.hthr), for the new places.


**One constructor, and not thirteen.** The operations on places get a type of their own, and the compiler's language takes it in as a whole. The types do the same:

```heather
inductive Op {
    …,
    known,
    owning(o: Owning::Op)
}

inductive Ty {
    …,
    owning(k: Owning::Kind)      // place, look, owners. Later slices
}
```

`takes`, `gives`, `compute` and `Fine` get one line each, which leads to the function of the same name in `owning/op.hthr`. Slices, shapes and whatever comes later then change `owning/op.hthr` and no file of another thread.

I tried this on a copy, and all of `lib/native` checks, also with today's `master`. Outside of `value.hthr` (77 lines, nearly all of them the types themselves), `op.hthr` (12) and `owning/`, it took **74 lines in 18 files**. The optimizer's say "nothing is known of this", and machine code's say "refused", since neither ever gets such code. With thirteen constructors, the lines about operations would be thirteen
times as many. `Width` has to stay in `value.hthr`: the reader asks for it by its full name.

**The table of operations changes before it goes in.** The three threads agreed to [the old one](../native/place-operations.md#what-changed-after-the-answers), so they should look at [the new one](../native/place-operations.md#the-table):

- **`step` in place of `part`, `item` and `inside`.** The prototype has one operation from an owned pointer, or a slice, to a cell of what it leads to. The proofs know no place for "the whole block", which is what `inside` gives. For machine code it is a load and an addition, or for a slice only the addition.
- **A place is one cell**: one word or one reference. A struct is lent as its fields. So `step` has the size of an element in bytes and also in cells: field `b` of `xs[i]`, for `struct { a, b, c: u64 }`, is the cell `3·i + 1`, `24·i + 8` bytes in.
- **`nowhere`,** and `place` means `Option<Place>`, as the reader asked. **`look`,** from part 2, and `share` to make one.

#### Part 4: how real code becomes an outline

[`outline.hthr`](../../lib/native/owning/outline.hthr) is 840 lines, and [its programs](../../lib/native/owning/examples/outlined.hthr) are the ones of §3 that need neither slices nor new nodes. All of them are in the compiler's `Code`: `append`, `longest`, `next`, a loop over an iterator, two results of `next` at once, `last = Some(x)`, a `return` out of a loop, and `sum(&x, &x)`. Together they check in half a second.

- **The value number `n` is in the register `n`.** So a refusal that names a register names a value. Only jumps and calls use registers behind those, for copies.
- **`owners` has no register.** The small language has one tree, always the newest. The compiler's code has a new value after each write, and could still use an old one. So the outline knows at each point which values are the newest, and refuses the others (`old_owners`).
- **A call is one step there and at least four here:** `lend`, a `named` for each lent thing, the call, `take_back`, and `out_of` for each reference that comes back. The outline puts them together. If one is missing or names other places, it says which value is wrong. That was the part I feared most, and it took 200 lines.
- **A routine that returns in several ways,** such as `next`, returns in one there, with one more number that says which. The results of the other ways are 0.
- **A routine that gives no owners back has changed nothing.** The outline checks that too. So after `sum(&x, &x)` the caller goes on with the owners that it had.
- **What a routine needs only because something points into it has to be a parameter of the caller,** and not a place inside of one, such as the list behind `it.at`. The small language can take such a reference only to a whole owner. `along_whole` shows the refusal.

**One operation came with it: `named(j)`,** what the routine calls the lent thing number `j`. Before, `into` was meant for that. But with `f(&x, &x)` it gives both parameters the same name, and the routine has two owners. `into` stays for a place that goes along without being lent itself, such as an `Option<&mut A>` as a parameter. The outline doesn't have that yet, and refuses it.

#### Part 5: the outline is right

> If a routine of the program returns in some way with some values, then its outline returns too. Register 0 says which way it was, the results are in the registers behind it, and at each place the tree has what the owners have there.

This is proved for whole programs, with branches, blocks, loops, calls to any depth, and every operation but `into`, which the outline refuses (`code_follows` and `program_answers`, in [`outline_right.hthr`](../../lib/native/owning/proofs/outline_right.hthr)).

Together with the check and `references_right` this gives what the part is for, `passes_so_runs` in [`check_allows.hthr`](../../lib/native/owning/proofs/check_allows.hthr):

> **If a program passes the check, each run of it is a run of the machine**, with the same results, and memory holds what the owners hold.

**Between the two lies one condition: a call means the same in both languages only if what is lent for writing is apart from everything else that is lent.** The code gives back one thing after another, and the small language all at once. The code doesn't know that they are apart. The check does. So the theorem about the outline asks for `Allowed`: this holds at each call that the run gets to, and each place that is copied is there. `all_sure` says that whatever passes the check is `Allowed`, however deep the calls go.

[`whole.hthr`](../../lib/native/owning/examples/whole.hthr) uses all of it on a program with two routines, a memory with two lists, and a run: the lists are exchanged by the routine that is called, and exchanged back.

**What isn't covered:** a program that asks something from outside, such as a system call. Each routine that is called has to be in the program.

What a register shows depends on what the outline knows of the value (`Right`, in [`shown.hthr`](../../lib/native/owning/proofs/shown.hthr)):

| The outline says | The register has |
| --- | --- |
| `good` | the number, or the place, with 0 for `None` |
| `own(j)` | the same, and it is the place of the owner `j` |
| `named(j, x)`, `seen(…)` | nothing. The *value* is what `named` and `lend` make of those before it |
| `back(refs)` | the place in our names, while the value is in the names of the routine |

##### Mistakes that the proof found

Each was in the outline or in the operations, and no example had shown it. The program is what would have gone wrong.

| Mistake | The program | Now |
| --- | --- | --- |
| `put` looked at the place that is written to, and not at the value that goes there | `let r = longest(x, y); *slot = r;`, where `r` is still in the names of `longest`. The code stores one place, and its outline another | refused: `stores_abroad` |
| What goes along was lent "for writing", though nobody writes there | `next(it, xs)` for two iterators over one list. The two lists that go along are the same one, and are given back one over the other | a third way, `along`. Lending it for writing is refused: `along_not_written` |
| `take_back` asked only for the sizes | a routine gives back a list whose stored `&mut` leads to nothing that the caller lent. In the code it is `None` then, and in the outline a hole | `Fine` asks that each reference leads to something lent, and that what wasn't lent for writing is as it was |
| `step` didn't look at its index, and a branch not at its bit | none that a reader would make. They are words, and words are always there | the outline looks at every argument |

**One mistake was in the theorem itself, and an example found it.** For whole programs it asked at first that a routine that isn't in the program does nothing. But a system call is such a routine, and it does something. So no ordinary program met the condition, and the theorem said nothing about any of them. It was proved without a hole, and it stood in the branch for a few hours. It came out when I wanted to use it on a real program. So from now on, a theorem with conditions gets an example in the same commit that meets them all.

##### The size

| | Expected | Lines |
| --- | ---: | ---: |
| Copies, labels, scopes, start and end of a routine, words | 2,350 | 2,400 |
| The operations | 550 | 700 |
| `block`, `branch`, `repeat`, and two ways to one label | 250 | 710 |
| Calls: the trees | 700 | 650 |
| Calls: the registers, and several ways to return | 600 | 1,330 |
| Whole programs | not counted | 125 |
| What passes the check is `Allowed`, and the theorem down to the machine | 300 | 350 |
| `swap` | 100 | 215 |
| **Together** | **4,850** | **6,510** |

I was wrong by a third again. In both cases it was the same: the idea was right and short, and I hadn't counted what stands between. Where two ways lead to one label, everything that is known has to be shown again for what both know. And between the caller's registers and the routine's there are the copies of the arguments, the places that are lent, the numbers of the results, and a test for each way to return.

**What the 6,510 lines were.** 546 were imports that nobody needed, since an import passes on what it imports itself. They are gone, and with 13 case splits that I had written out by hand it is 5,970 now. 480 more put equations together by hand (`chain`, `mapped`, `along`). I replaced 50 of them by `by ground`, and it found 10. Of the other 40, 17 end with the message `constructor arity`. The [known cause](../../issues/ground-applies-a-number.md) is that `ground` misreads a function that returns a function, and `find`, `outward` and `loans` are such functions. So better tools would make it shorter by a tenth, and not small.

##### What would have made it small

Minus: "Proof getting huge is usually a sign of needing more compositional pieces that can abstract over all the random tricky obtuse details." So, for all of `owning/proofs`:

| | Lines | |
| --- | ---: | --- |
| What the rules mean in memory | 5,360 | needed |
| The short table says no more than the rules | 6,120 | |
| Part 5: from the compiler's code to the small language | 5,970 | |
| Loops always settle, and Rust's sentence about two references | 3,410 | **not needed for the theorem about the machine.** It doesn't import them |
| `&` as a copy | 940 | not needed for it either. [What both are good for](../../issues/ownership-theorems-for-people.md) |
| The check, put together | 950 | needed |
| **Together** | **22,740** | |

**1. A block needs a name of its own.** *This is the large one.* I named each thing by its *way there*: "the rest of the first list" is `[1, 0]`. Such a name is only right for one routine, and only until something moves. So each call renames everything on the way in and on the way out, and `swap` renames all that lies in the two trees. About 5,300 lines are in theorems that speak of these renamings, a quarter of all: in the rules for memory, in the table after a call, and once more in part 5.

A block that has one name for good is renamed by nobody. In [`blocks_in_heap.hthr`](../../examples/compiler-sketch/blocks_in_heap.hthr) "everything else is as it was" is half a line in each theorem, and comes straight from the contract of a heap. A call is then a routine that works on the same heap, and `swap` exchanges two words.

*What it costs:* in the source `&mut` is about ways: the function gives back a new tree, with something else at one place in it. So one has to show once that the tree which one reads off the blocks changes at just that place. That is true because each block has one owner. I haven't tried how long that is.

**2. Check the answer, and not the one who finds it.** The check keeps a table that is quick to look things up in. 6,120 lines prove that each step on this table is right: a new row, a renamed one, two tables that meet, a call. But one short theorem (`tells_weaker`, 19 lines) already says: *if a comparison finds that this table claims no more than that one, it is so*. The check uses it where a routine begins and where it ends. Used after every step, nobody would have to prove how the table is made, and that a loop settles wouldn't matter either.

*What it costs:* time. Comparing two whole tables after each operation is what the first version did, and it was too slow with a hundred names. It would have to compare only the rows that an operation touches. I believe that this works, and I haven't tried it. [What one comparison costs](../../issues/ownership-compare-tables.md) is measured.

**3. Values, and not registers.** The small language has registers that are written again. The compiler's code has values, and each keeps its number for good. About 1,200 lines of part 5 are only about copying values into registers before a jump, and that none is overwritten too early.

**What follows from it.** I wouldn't rewrite what is there: it is proved, and it is used. But the owned block of [`Vec`](../native/push-to-memory.md) gets all three from the start: a name for good, facts that are compared, and values. When references into blocks come (`&mut v[i]`), they should be built on that and not on the trees. If it stays small, it can take the place of the rest.

The other way would be that the check reads `Code` directly. Then this part goes away, but the 19,700 lines about the small language would have to be proved again for a language with types, scopes and labels that take values.

#### The order with the other branches

1. **Machine code's `Ty::thing` is on `master`,** so nothing is left to wait for. I repeated the trial there, and part 3 still takes 74 lines in the same 18 files.
2. **Part 3 is the first step of mine that touches `op.hthr`.** It is one commit, made on the `master` of that day, with a full test. The other threads merge it before they go on. Until then I work on parts 1 and 2, which can start at any time.
3. **The optimizer's `cmov` doesn't matter.** It uses `select`, which is there, and none of its changes meets one of part 3. It may come before or after.
4. **Vectors want `op.hthr` too:** [their design](../native/vectors-in-the-source.md#which-files-change) adds a type and six operations in its third step. That is another line in the same places as part 3, so the two shouldn't happen on the same day. Which is first makes no difference. One constructor `lanes(o: …)` for the six would save them as many lines as it saves here.
5. **Part 6 is the second time,** with `memory` as a type, and a load and a store at an address. These two aren't dull lines: machine code has to prove them. So its thread should say when.

#### Who does what

| Part | Reader | Optimizer | Machine code |
| --- | --- | --- | --- |
| 1, 2 | – | – | – |
| 3 | looks at the new table. Merges | the same | the same |
| 4, 5 | may start on 8. Around a call it writes `lend`, `named`, the call, `take_back`, `out_of`, always in this order, since the outline makes one call of the five. If one is missing, the check refuses | – | – |
| 6 | – | one line in `in_order` for each of the two. The laws `load` after `store` as rules, when it likes. The theorem that code which passes `newest` ([§8](#8-optimizer-and-machine)) still does afterwards | agrees to the two operations. `memory` is one area with a version |
| 7 | – | – | `load` and `store` at an address, with the fact that the bytes are ours and outside of the frame. Addresses that wait until they are used, so that `step` costs no instruction of its own |
| 8 | `&mut` parameters, `&mut` of a field or element. For each type in memory, the theorem that says what lies where | – | – |
| 9 | – | – | the theorem about bytes, for a routine that is lent memory |

#### Sizes

My estimates have been too low by half or more nearly every time. So here are two numbers: what I would have written before, and what I expect after that experience.

| Part | At first sight | More likely | Why |
| --- | ---: | ---: | --- |
| 1 | 0 new, 19,700 moved | 100 | imports and names |
| 2 | 150 | 400, and it was 10 | two cases in about ten proofs. It was two |
| 3 | 200 | 400, and it was 1,100 | I had counted what the other files need, and not that the sketch's 970 lines had to be written again for the places of the rules |
| 4 | 300 | 700, and it was 840, and 330 for the programs | half of it is calls, with several ways to return |
| 5 | 1,000 | 2,500, and it was 6,510 | calls again: what is lent, seen from both sides |
| 6 | 1,200 | 3,000 | words become bytes, and a cell gets a size |

**Parts 5 and 6 were what I was least sure of.** For part 5 I had said that something is wrong if it passes 3,000 lines. It has passed them, and what I had feared didn't happen: that a call is one thing in the outline and five in the code took work and no trick. The lines are above. Part 6 has nothing like it.

**What comes after part 9 and not before:** a function's own variables in memory, which need a place in the frame (machine code), new nodes (`fresh`, which needs [the memory design](../native/memory-design.md)), and slices in the compiler's language, though their proofs are there from part 1 on.

### Answered by Minus

- **40.** `move` at the parameter *and* at the call.
- **41.** (Functions can't return references.) Rejected, which is why there is a second design.
- **42, 43.** With the memory design.
- **44.** A missing fact is refused. No silent copy.
- **45.** A plain parameter is whichever fits (§6), if the function neither changes it nor returns a reference into it. A function that fits neither way, like `both(xs) = xs.sorted() ++ xs.reversed()`, is fine in a proof and refused at the first call that is compiled.
- **46.** `Vec<Vec<u8>>` is one owner: whoever owns `rows` owns the rows.
- **90.** `&mut{a, b} T`, with any expression for a place in the braces (§6).
- **91.** Rust's rule for copies, now. Two names for one place may be allowed later, on the condition in §2.
- **93.** Traits on references are refused for now. Minus thinks about it, and nothing here depends on it.
- **94.** "Moves nothing" is a property that one proves, and no word of the language (§6).
- **95.** Step 2 may go into the compiler, once the reader, the optimizer and the machine code have no objections.
- **96.** (`let y := &*slot`, where `slot` holds an `&mut`.) Yes, with the finer rule: such an `&` is also a name for what lies behind, and a write there ends it. So `it.left()` takes `&Iter`. It is in and proved ([§7](#t-means-the-value)).
- **97.** `f(&xs, &xs)` stays allowed. It is in and proved.

**92** is part of a [larger question](../../issues/linked-views.md): simple and detailed views of one thing, linked by proofs. So for a loop with a reference both readings are there, as a function on what lies at the reference and with places, and the theorem that they agree is generated with them (`same_meaning` is that theorem for `append`). A proof takes
the one that it likes.

These answers came to me through the session that coordinates the work, and in `docs/questions.md`.

One worry about 45 remains. Whether `map(xs, f)` can use the memory again changes when somebody adds `log(xs)` further down. Nothing is copied, but a new list is made. `map(move xs, f)` settles it, and then the `log` is refused.
