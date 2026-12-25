# From `Vec` to memory: the reader's answer

*This is the answer to [push-to-memory.md](push-to-memory.md), from 2026-12-24, before anything of it was built.*

*Since 2026-12-25, `Slots<u64, n>` in the source is a block, and [section 7 of the design](compiler-design.md#7-reading-a-function) says how it is read. **Point 1 below turned out simpler:** `Slots::new` needs no number, and an expression is known by its term as before. A block that was changed isn't known any more, so where the program needs that value again, the
reader makes another block. `turns` below gets two that way, as soon as `a` and `b` are both changed. Point 2 is built, with a field in ℕ and a proof beside it. `room` could stay a field. For running out there are theorems of their own, and the meaning of code is as it was ([both](compiler-design.md#7-reading-a-function)). Point 3 is how `RawVec` is written now, and point 4 is [`by through`](push-to-memory.md#by-through).*

**In short:** the way is right, and a block fits into the reader. It is one more kind of value, next to words and buffers, and goes through loops, structs, `Option`s and both arms of an `if` as a buffer does today. Four things have to be different from the page. The first one would make its own example wrong.

## 1. Two new vectors are one expression

```heather
fn turns(n: ℕ) → RawVec<ℕ> × RawVec<ℕ> {
    let mut a := RawVec::with_room<ℕ>(0);
    let mut b := RawVec::with_room<ℕ>(0);
    for i in n { a := a.push(i); b := b.push(i * i); }
    (a, b)
}
```

The reader reads an expression once: [before something would run, it looks whether the same expression has run](compiler-design.md#7-reading-a-function). The same means the same term, whichever `let` it's in. *Tried:* two `let`s with the same loop over `n` give code with one loop, and `Refl()` proves it.

Here that is wrong. `a` and `b` would be **one block**, and step 3 would refuse the program: "`b` is used after `a.push(i)` has changed it". The optimizer does the same, since equal operations are one node of its graph.

As values they are equal, so no theorem can notice. What I propose:

- **`take` gets a number that means nothing:** `take(k, n)` gives `n` places, whatever `k` is. The reader counts `k` up. Then two of them are different operations, and the optimizer keeps them apart without an exception.
- **An expression that gives a new block is known by its place, and not by its term.** One `let` is one block, however often the name is used. Two times `with_room(0)` in the source are two blocks. All else stays as it is: `work(n)` in two `let`s runs once.

That is also what one expects as a reader of the source. And it's the only place where the reader has to know that blocks are special.

## 2. The length stays an `ℕ`, and the block says how large it is

The page says that `len` becomes a `u64`. Then `push` can't be proved any more. A `Slots` in the source can be as large as one likes, and with `len: u64` and `len < size`, `len + 1` can be 0. *Tried:* that is a theorem of one line, with `len = 2^64 - 1` and `size = 2^64`.

So the library should stay with `ℕ`, as it is in `raw_vec.hthr`, and the reader finds the word:

- **`len: ℕ` with a proof `len <= size` beside it is kept as a word.** That a block has fewer than 2^64 places is known in the code, as it is for buffers. The reader does this for `len(xs)` and for `i` in `for i in m` today. New is that it can be a field, also of what a loop changes.
- **`room` shouldn't be a field, but a function of the block.** So `Block<A>` without a number in its type, and `size(b)`, as `List<A>` and `len(xs)`. In `Slots<A, room>` the reader would have to find out from the type of one field what another one is. `fn RawVec::room(v) → ℕ { v.block.size() }` keeps all that one wants to say: `squares_ask_once` stays as it is.

**Running out.** The page has it right that this is one case, and it can be cheap. The meaning of code (`Goes` in [code.hthr](../../lib/native/code.hthr)) gets a clause for `take(k, n); rest`: *if* `n` is below 2^64, `rest` goes on with the new block. All theorems of the reader already begin with "if every value here fits its register" (`Small` in [read.hthr](../../lib/native/read.hthr)), so I expect one new theorem and one new case there, and no changed statement.
The price: "code leaves in one way only" is then true only of code without a `take`. That is what step 3 makes, so it has to come before everything that uses this theorem.

## 3. What is good belongs into the type

`RawVec::get` in `blocks.hthr` is `if k < self.len { self.slots.look(k) } else { None }`. That can't be read, by nobody: `look` asks whether a place was written, and memory doesn't know. Only `Slots::get(i, h)` can become a load, with the proof `h` that it was. This proof follows from `Full(v)`, which isn't in `RawVec`.

If it is a field, as `fits` is, then `get` can use it, the reader finds it as it finds each proof in a struct, and no register holds it:

```heather
struct RawVec<A> {
    block: Block<A>,
    len: ℕ,
    full: ∀ i: ℕ, i < len → block.Written(i),      // so `len <= size` follows
}
```

The law gets smaller too. `KeptAs` needs no `good`, and `Fits(raw, f)` is `means(raw(r)) = f(means(r))` for all `r`.

## 4. The rule of step 2 is a step of its own, before the reader

For an `Option` that a loop changes, the reader has a function from the value to words: a number for the arm, and its fields. Its theorem for loops is about such a function (`put` in `read_loop`). A `Vec { items }` has none, since the room isn't in it. So the reader can't do this rule on the way. It would have to write the program with `RawVec` first in any case, and then read that.

So I'd have it as a step from Heather to Heather: from `remember_vec` to `remember_raw`, with `remember_by_rule` as its proof. One can look at what comes out, and prove about it that it asks for memory once. The reader then gets a program that has nothing new in it. The code that walks through a program (`view.rs`) can be shared, so this can be mine.

**It can wait.** If `Vec` in the library *is* the struct with a block, then `v.items()` and `items_push` are all that a proof needs, as `turns_are` shows. The rule is only for programs on a `Vec` that is a list.

## The three questions

| | |
| --- | --- |
| **Does it fit into reading loops once?** | Yes. A block is a value, a loop has it in its state, and each `write` gives the next one. Only 1 above is special |
| **A `Vec` in a struct?** | It is its fields: a block and a word |
| **In one arm of an `if`?** | Both arms go to a label that takes a block and a word, as with buffers today. The page has this right |
| **In an `Option<Vec>`, or what a loop has found so far?** | An `Option` is kept as a number and the fields of all arms. `None` has no block, so something has to stand there. For buffers that is the empty one. So **`take(k, 0)` has to be free:** no question to the heap, and nothing to give back |
| **Where does `for x in v` come in?** | As `for x in v.items()`, and there `v.items()` is read as `part(block, 0, len)`, a buffer. All that is there for buffers follows, also [the loops with lanes](compiler-design.md#7-reading-a-function): they become an equation about `len` and `xs[i]` before anything else happens. The proof that `part` asks for is `full` |
| **`for x in v { v.push(x); }`?** | As a value that is fine: the loop goes through the old items. In memory it isn't, so step 3 has to refuse it, with these two lines in the message |

## What I would do, and when

1. `Block` with `take`, `write`, `read`, `size` and `part`, once these operations are in the compiler's language: a table entry and one theorem each, and point 1.
2. An `ℕ` in a field that a proof beside it bounds. This is worth having without `Vec`, for each struct with a buffer and a length, so I can begin with it now.
3. The rule, last.

**Least sure of:** point 1 for calls. If `f(n)` gives a new vector and is called twice with the same `n`, then two calls have to stay two calls. The reader sees it in the type of the result. The optimizer sees two equal calls, so a call that gives a block needs such a number, too.
