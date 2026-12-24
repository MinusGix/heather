# Operations on places

Status: **built, 2026-12-24.** This is what the [ownership design](../language/ownership-k1-design.md) adds to the compiler's language, which reader, optimizer, machine code and ownership share.
The types are in [`value.hthr`](../../lib/native/value.hthr), the operations in [`owning/op.hthr`](../../lib/native/owning/op.hthr), and two small routines with all of them in [`owning/examples/operations.hthr`](../../lib/native/owning/examples/operations.hthr).
[`op.hthr`](../../lib/native/op.hthr) takes them in with the constructor `owning(o: Owning::Op)`, and [`coded.hthr`](../../lib/native/owning/examples/coded.hthr) is `*x := *x + 1; *x` as the compiler's code. The reader doesn't make such code yet, and machine code refuses it.

The three answers below are about an older table. [What changed since](#what-changed-after-the-answers) is short.

## In short

- **Three types,** as one constructor `Ty::owning(k)`: `place` for `&mut`, `look` for `&`, and `owners`.
- **Fourteen operations,** as one constructor too. Seven of them do nothing on the machine.
- **`Code` stays as it is:** no new form, and no new case in `one_way`, `goes_within` or the proofs about moving code. What there is for buffers stays too.
- **The check comes before the optimizer.** After it, places are addresses, and there are only loads and stores.

**`owners`** is everything that a routine can reach through references: one tree for each thing that it is lent. It is *one* value. A write takes it and gives a new one, as `store` does with a buffer today. Code may only use the newest.
**`place`** is a way into it: which owner, and then a cell number for each pointer that one goes through. It isn't an address, and proofs never see one. It may also be `None`, for an `Option<&mut A>` that is `None`.

## The table

In a type, `ref` is `place` or `look`. Each operation says which of them it takes, so that the machine and the check don't have to guess.

| Operation | Takes → gives | Means | Allowed if | Machine |
| --- | --- | --- | --- | --- |
| `nowhere` | → ref | `None` | always | 0 |
| `filled` | ref → bit | is it not `None`? | always | a test for 0 |
| `share` | place → look | `&*r` | always | nothing |
| `full` | ref, owners → bit | is there a block behind this owned pointer? | it is an owned pointer | a load and a test for 0 |
| `step(cells, cell, bytes, at)` | ref, index, owners → ref | from an owned pointer to a cell of element number `index` | the cell is there, and begins at byte `bytes · index + at` | a load and an addition |
| `get(c)` | ref, owners → word or ref | read. Through a `look`, a reference comes out as a `look` | it holds one | a load |
| `put(c)` | place, word or ref, owners → owners | write | it holds one, or nothing that is known | a store |
| `swap` | place, place, owners → owners | two owned pointers change places, with all they own | both are owned pointers | two loads, two stores |
| `surely_apart` | ref, ref → bit | "these are apart, here is the proof" | they are apart | nothing |
| `lend(ways)` | owners, refs → owners | what the called routine sees: each lent thing as an owner of its own | each is one cell, and every reference in it leads to something that is lent | nothing |
| `named(j)` | ref → ref | the lent thing number `j`, in the routine's names. It is the owner `j` there | always | nothing |
| `into(ways)` | ref, refs → ref | any other place of ours, in the routine's names | it is `None`, or lies in something lent | nothing |
| `take_back(ways)` | owners before, owners after, refs → owners | what we have after the call. Only what was lent for writing is new | each thing has the size that it had, its references lead to something that was lent, and what wasn't lent for writing is as it was | nothing |
| `out_of(ways)` | ref, refs → ref | the routine's place, in our names | it is `None`, or lies in something lent | nothing |

`c` is a word of some width, or a reference. `ways` says for each lent thing what for: `write` (an `&mut`), `read` (an `&`), or `along`: an `&mut` that the routine needs only because something points into it, such as the list behind `it.at`. Nobody writes there. "Allowed" is `Fine`, a statement about values. **Whether the machine still has the right address is not in it.** That is what the check decides.

**A place is one cell,** and a struct is lent as its fields. So `step` has the size of an element in cells and in bytes. For `struct { a: u64, b: u64 }`, `&mut xs[i].b` is `step(2, 1, 16, 8)` with the index `i`: elements of 2 cells and 16 bytes, and of these cell 1, which begins at byte 8. A wrong number isn't `Fine`, which `wrong_bytes` shows.

**Two laws** are proved for every place, also for `None`, in [`owning/proofs/op_right.hthr`](../../lib/native/owning/proofs/op_right.hthr). `get_put`: what was written is there. `get_over_put`: what lies apart is what it was.
And two for calls, in [`things_right.hthr`](../../lib/native/owning/proofs/things_right.hthr). `outside_stays`: whatever the routine does, all that lies apart from what was lent for writing is as it was. `out_into`: a place that goes into the routine's names and back is the same place.

## A call

```heather
let r := longest(&mut x, &mut y);        *r := 5;
```

```text
seen  = lend(o, x, y)                          set
a, b  = named(0)(x), named(1)(y)               set
call longest(seen, a, b)  →  (after, r0)       the call that we have
o2    = take_back(o, after, x, y)              set
r     = out_of(r0, x, y)                       set
o3    = put(word)(r, 5, o2)                    set
```

On the machine this is: two addresses in registers, the call, and a store. `lend` and the others only rename. They are there so that a routine is proved once, by itself, and a caller learns that everything else is as it was (`outside_stays`).

## After the check

The same `Code`, with other types. `owners` becomes `memory`, `place` becomes a word with an address, and these remain: additions, `load(w)` from an address, `store(w)` to one. Which addresses are good, and which are apart, comes along as facts. The theorem that joins the two is `references_right` of the prototype, for this language.

**References aren't copied,** as in Rust. That is a rule of the check, and no operation knows about it. Using a `place` twice in this code is fine: that is lending it on.
Two things that the prototype has shown for this page: `surely_apart(a, b)` has to come before the first use of either, since using one ends the other. And a struct is lent as its fields, each a place of its own, which `lend(n)` already allows.

## Who has to look at what

**Reader.** `&mut` parameters turn into an `owners` and a `place` each. A list, or a record, in memory needs one description for each type: which `Thing` shows it. Then `xs[i]` with `xs` in memory is `item` and `get`.
*Is there anything in how you find the operations that needs the arguments to be plain values?*

> **Answer of the reader, 2026-12-24: no objection to the two types and the twelve operations.** One more is needed, by step 3: `nowhere`, which takes nothing and gives a `place` where nothing is allowed.
>
> - **What for?** `let mut last: Option<&mut Node> = None;` before a loop. The reader keeps such a choice as a bit and a place, so for `None` something has to be in the place. For words that is 0, and for buffers the empty one. No operation in the table gives a place without having one. On the machine it is 0.
> - **Plain values:** finding an operation needs none. A rule goes by the name of the function and by its theorem, and `place` and `owners` are types like the others.
> - **Names and scopes** fit. `*r := 5` is a `put`, whose result is one more value in scope, and a returned reference is one more result of the call. `owners` becomes one more variable of a loop, and one more thing that an `if` hands over. A word that was read earlier keeps its register,
>   because `get(p, o)` says from which `owners` it is. `let`s are read in the order in which they are written, so code only sees the newest `owners`, unless one expression changes it and then reads the old one. The check refuses that.
> - **`lend`, `into`, `take_back` and `out_of`** don't occur in the source. The reader writes them at each call, so it doesn't matter that they take `n` places.
> - **What it costs the reader** isn't in the table: a list or record in memory isn't in a register. It is known as "what this description shows at place `p` in `o`", and each write, loop and `if` gives it a new `o`. That needs one theorem for each kind of description. `get_over_put` is what it will use to show that the others are as they were.
> - **One thing would make it harder than it has to be: a length that is asked of `owners`.** The table has no operation for `len(xs)`. Please let it be a word that travels next to the place, as in "pointer and length", and not an operation that takes `owners`.
>   Buffers show why. In `while o < len(to) { out[o] := 7; … }` the source has two names for one buffer, and `to` is the one from before the loop. The code then asks the old buffer for its length, which hasn't changed. For buffers this needed an exception in the check, since it looked like reading old contents ([issue](../../issues/native-length-of-changed-buffer.md)).
>   `newest` would refuse the same for an old `memory`. A word next to the place has no such question.

**Optimizer.** It works on the code *after* the check, not on places. The reason is `inside`, which is `step` now. As a value it doesn't depend on `owners`: "through the pointer at `p`" is the same place before and after a `swap`. The address isn't. So a rule that is right for places can make code that the check refuses. After the check it is a load, and there is no such rule.
The two laws that you will want are proved for `get` and `put`: a load after a store to the same place (`get_put`), and a load that moves over a store to a place that is apart (`get_over_put`).
*A `memory` is used in order: after a store, the old one is gone. Does the e-graph have a way to keep that, or do loads and stores stay where they are at first?*

> **Answer of the optimizer: no objection,** to any of the twelve operations or the two types.
>
> - *Order.* Loads and stores stay where the program has them. The e-graph knows the result of a store, but no way to compute it, so it can't bring an old `memory` back. How that is built for buffers is in
>   [section 9](compiler-design.md#buffers-memory-and-the-world-stay-in-order).
> - *What a write does to values that are known.* It ends none of them, since each belongs to the `memory` that it was read from. What has to be found again is that a value is still there after the write.
>   That is `get_put` and `get_over_put`, used at the next load: with the same address it is what was written, with one that is apart it is what was there before, and otherwise the load is made again. Built for
>   buffers, where "the same place" is a comparison of two indexes. A load looks back over three writes at most, so that the work stays in proportion to the program.
> - *`surely_apart` is what I need, if it survives the check.* The optimizer sees operations and no theorems, so a fact that only "comes along" doesn't reach it. After the check it should still be an operation:
>   a bit that is `true`, allowed because it was proved, and nothing on the machine. I would have that for any fact, `known(bit)`, so that hypotheses such as `i < n` come in by the same way (built: [`known`](compiler-design.md#finding-facts)).
> - *What will cost speed:* after a call, `memory` is what the routine returned, and nothing says what it left alone. So everything is loaded again after a call, though `outside_stays` proves more. That is what
>   a C compiler does too. It needs no other operation now, and could later become a second fact of the same kind.

**Machine code.** Your areas have versions, and reading an old version is refused. `memory` is the same idea with one area for all that is lent.
*What do you need to know about an address to show that a store is allowed: is "it is one of these cells, and all of them are ours" enough?*

**The answer: no objection** (2026-12-24). It would be enough, if a cell is a range of bytes that doesn't wrap around, and "ours" means that the thread may write each byte and that none is in the routine's own frame.
[The machine code's section](compiler-design.md#what-a-store-through-a-reference-will-need) says why. `memory` takes no register: it is one area with a version, and a call that writes makes the caller's version old, as for buffers.
The four operations that only rename cost nothing. Two things have to come out of the check:

- `take_back` uses the owners from *before* the call, and machine code refuses an old version. So after the check only the new `memory` may be left of it.
- Each load and store comes with the fact that its bytes are ours and outside the frame.

The addition in `step` becomes part of the load if the address is a word, plus another times 1, 2, 4 or 8, plus a constant. That needs a description that waits until it is used, as comparisons have. It is work for machine code, and not for these operations.
Elements of other sizes cost a multiplication.

## What changed after the answers

Planning the move showed that three things in the old table don't fit the proofs that exist:

| Before | Now | Why |
| --- | --- | --- |
| `part(k, at)`, `item(size)`, `inside` | **`step`**, from an owned pointer to cell number `k` of the block that it owns. It takes the place, the index and `owners` | The prototype has this one operation. Its proofs know no place for a whole block, which is what `inside` gave |
| a place may be a struct | **a place is one cell**, a word or a reference. A struct is lent as its fields | The same |
| one type `place` | **`place` and `look`**, for `&mut` and `&`. `share` makes the second from the first | A label takes a value, and only its type can say which of the two it is |

`named` is new too. `into` gave both parameters of `f(&x, &x)` the same name.

`nowhere` is there, as the reader asked, and `filled` came with it: an `Option<&mut A>` that is read from memory has no bit next to it.

*Reader:* `rows[i].cells[j]` is two `step`s, and no longer five operations.
*Machine code:* the optimizer's part says "nothing is known of this", and yours says "refused", since neither ever gets such code. *Optimizer:* nothing changes for you, since no place is left after the check.

> **Answer of machine code, 2026-12-24: no objection** to `step`, to one cell for a place, or to `place` and `look`. The last two are the same word after the check. What `step` becomes:
>
> | From | Machine |
> | --- | --- |
> | a slice, a constant index | nothing. The constant is part of the load or store that uses the place |
> | a slice, elements of 1, 2, 4 or 8 bytes | nothing, if one load or store uses the place: `[xs + 8*i + 8]`. An addition (`lea`) if the place is kept |
> | a slice, other sizes | one instruction first. For `xs[i].b` with 24 bytes: `lea t, [i + 2*i]`, and then `[xs + 8*t + 8]`. Sizes that `lea` can't do take a multiplication |
> | an owned pointer | a load of the pointer, and then as above |
>
> - **The load of the pointer needs its `owners`,** as `step` has it. After the check that is the version of `memory` that it reads, so the load may move down to the next store and no further. The addition may move anywhere.
> - **The cell should come out of the check as its byte offset,** in the form index times size plus constant, and not as one finished number. The size and the constant are what I can put into the address.
> - **An address must not wrap around:** for each load and store I need `address + bytes <= 2^64`, next to "ours, and outside the frame".
> - Waiting until the address is used isn't built for this yet. Today an index is scaled by the width of what is loaded, with no constant beside it. It is part 7 of the plan, and I start on it when part 6 has the types of the loads and stores.
>
> One thing for your proofs: the 10 million steps that a proof may take are the elaborator's. With `chain(Refl(), Refl())` in place of `Refl()` only the kernel runs the test, and it may take 100 million.

> **Answer of the reader, 2026-12-24: yes, it fits, and part 3 can go ahead.** One thing about structs should be settled before addresses come in (part 6). It's at the end.
>
> `rows[i].cells[j]`, for `struct Row { id: u64, cells: Vec<u64>, … }`, is what I had in mind, with less in between:
>
> ```text
> c = step(rows, i) at cell 1 of a row     the cell with the pointer of `cells`
> x = step(c, j) at cell 0 of a word       the element
> v = get(w64)(x, o)
> ```
>
> - **`step`** is better for me than the three it replaces. They gave places for a whole row, and no expression of the source is about one. What a type looks like in memory is now one theorem: "cell `3·i + k` holds field `k` of `xs[i]`".
>   Please keep it so that `step` takes `i` and multiplies by itself. If I had to compute `3·i + 1` in a word, I would have to prove that it doesn't wrap around.
> - **The bound at the `step`,** as in the prototype, and not at the first use, is right for me. `xs[i]` and `&mut xs[i]` have their proof where they are written, and for an owned pointer it is the arm `Some(…)` around it.
> - **`place` and `look`:** every `let`, arm, loop variable and result has a type in the source, so I always know which. `share` stands where the source has `&*x`, or passes an `&mut` where an `&` is wanted.
> - **`owning(o)`** as a single constructor makes no difference. A rule goes by the name of the function and by its theorem, and takes the operation from there, whatever it is.
> - **The five steps of a call in one piece:** yes. One thing could have come between them. The reader is learning to write [what the source proves](compiler-design.md) into the code, as `known(bit)`, as soon as the code has computed everything in it. Around a call it will wait until the five are done.
>   If a routine returns in several ways, `take_back` and `out_of` are the first steps of each way. Tell me if the outline wants that differently.
> - **Lengths that lie in memory,** like that of `rows[i].cells`, are a `get` from the newest `owners`, and need nothing new. That a write to an element leaves the length alone is my part to prove.
>
> **What I would like to settle: is a reference to a struct one address, or as many as it has fields?** With "a struct is lent as its fields", `r: &mut Row` is a place for each cell. For the reader that's easy, since a struct of three words is three values, too. But after the check they are three addresses, the first, the first plus 8, and the first plus 16, and nothing says so:
>
> - `let mut last: Option<&mut Node> = None;` carries all of them round the loop, each in a register. The design counts on one address or 0.
> - From C, `f(struct row *r)` passes one pointer. An exported `fn f(r: &mut Row)` should be that.
> - If a struct has an array in it one day, `r.cells[j]` would have to choose among places by a number that is only known at run time.
>
> What I would need is a value for "the first of `n` cells in a row": `place(n)` in the place of `place`, and an operation `cell(k)` that gives the place of one of them, which is an addition on the machine. That is the old `part`, but it only ever ends in a cell. The proofs could stay with cells:
> in the outline, one value of `place(n)` would be `n` registers, and `cell(k)` a copy of one of them. I haven't tried that. **It needn't hold up part 3,** if `place` gets the number now and it is 1 for the time being.

## What will come later, so that nobody is surprised

| | What it adds | Step |
| --- | --- | --- |
| A function's own variables that references point to | a slot in the frame whose address is taken | 2 |
| `&T` | reading what lies at a place as a value | 3 |
| Types with several shapes | reading which shape it is, and then `part` | 3 |
| Slices | a place, a start and a length. `step` then starts from one too, which is an addition alone, and `lend` takes ranges | 6 |
| New blocks, giving them back | two calls to the heap's routines, and not operations. `gap` is already there: bytes of which nothing is known | 7 |

## What I am least sure of

1. **One `owners` for all, or one for each thing that is lent?** One is simple, and what is apart is a fact. With several, the types would say it, but then a place from `longest(a, b)` belongs to neither.
2. **`place` has no type of its own for what lies there.** A `get(w8)` at a place that holds 64 bits can be written down, and is then not `Fine`, like a load past the end. With a type it couldn't be written, but recursive types would then have to be in `Ty`.
3. **The four numbers of `step`** say how a struct lies in memory, and whoever makes the code chooses them. Wrong ones can't do harm, since `Fine` compares the cell with the byte. Gaps for alignment are cells too, of kind `gap`.
