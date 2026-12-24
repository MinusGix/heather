# Operations on places

Status: **proposed, 2026-12-24, please object.** This is what the [ownership design](../language/ownership-k1-design.md) adds to [`op.hthr`](../../lib/native/op.hthr), which reader, optimizer, machine code and
ownership share. Nothing in `lib/native` has changed yet. The table below is a checked file, [`places.hthr`](../../examples/compiler-sketch/places.hthr), with its laws proved.

## In short

- **Two types more:** `place`, and `owners`.
- **Twelve operations more.** Four of them do nothing on the machine.
- **`Code` stays as it is:** no new form, and no new case in `one_way`, `goes_within` or the proofs about moving code. What there is for buffers stays too.
- **The check comes before the optimizer.** After it, places are addresses, and there are only loads and stores.

**`owners`** is everything that a routine can reach through references: one tree for each thing that it is lent. It is *one* value. A write takes it and gives a new one, as `store` does with a buffer today. Code may only use the newest.
**`place`** is a way into it: which owner, and then steps, such as "part 1", "through the pointer". It isn't an address, and proofs never see one.

## The table

| Operation | Takes → gives | Means | Allowed if | Machine |
| --- | --- | --- | --- | --- |
| `part(k, at)` | place → place | field `k`, which starts `at` bytes in | always | an addition, usually folded into the load |
| `item(size)` | place, index → place | element number `index` | always. Using it needs the bound | a scaled addition |
| `inside` | place, owners → place | through an owned pointer | something is there | **a load** |
| `full` | place, owners → bit | is something there? | it is an owned pointer | a load and a test for 0 |
| `get(c)` | place, owners → word or place | read | it holds one | a load |
| `put(c)` | place, word or place, owners → owners | write | it holds one, or nothing that is known | a store |
| `swap` | place, place, owners → owners | two owned pointers change places, with all they own | both are owned pointers | two loads, two stores |
| `surely_apart` | place, place → bit | "these are apart, here is the proof" | they are apart | nothing |
| `lend(n)` | owners, `n` places → owners | what the called routine sees: each lent thing as an owner of its own | every reference in them leads to something that is lent | nothing |
| `into(n)` | place, `n` places → place | a place of ours, in the routine's names | it lies in something lent | nothing |
| `take_back(n)` | owners before, owners after, `n` places → owners | what we have after the call | each thing has the size that it had | nothing |
| `out_of(n)` | place, `n` places → place | the routine's place, in our names | | nothing |

`c` is a word of some width, or a reference. "Allowed" is `Fine`, a statement about values. **Whether the machine still has the right address is not in it.** That is what the check decides.

## A call

```heather
let r := longest(&mut x, &mut y);        *r := 5;
```

```text
seen  = lend(2)(o, x, y)                       set
a, b  = into(2)(x, x, y), into(2)(y, x, y)     set
call longest(seen, a, b)  →  (after, r0)       the call that we have
o2    = take_back(2)(o, after, x, y)           set
r     = out_of(2)(r0, x, y)                    set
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
>   Buffers show why. In `while o < len(to) { out[o] := 7; … }` the source has two names for one buffer, and `to` is the one from before the loop. The code then asks the old buffer for its length, which hasn't changed, and is refused as if it read old contents ([issue](../../issues/native-length-of-changed-buffer.md)).
>   `newest` would refuse the same for an old `memory`. A word next to the place has no such question.

**Optimizer.** It works on the code *after* the check, not on places. The reason is `inside`. As a value it doesn't depend on `owners`: "through the pointer at `p`" is the same place before and after a `swap`. The address isn't. So a rule that is right for places can make code that the check refuses. After the check it is a load, and there is no such rule.
The two laws that you will want are proved for `get` and `put`: a load after a store to the same place (`get_put`), and a load that moves over a store to a place that is apart (`get_over_put`).
*A `memory` is used in order: after a store, the old one is gone. Does the e-graph have a way to keep that, or do loads and stores stay where they are at first?*

**Machine code.** Your areas have versions, and reading an old version is refused. `memory` is the same idea with one area for all that is lent.
*What do you need to know about an address to show that a store is allowed: is "it is one of these cells, and all of them are ours" enough?*

## What will come later, so that nobody is surprised

| | What it adds | Step |
| --- | --- | --- |
| A function's own variables that references point to | a slot in the frame whose address is taken | 2 |
| `&T` | reading what lies at a place as a value | 3 |
| Types with several shapes | reading which shape it is, and then `part` | 3 |
| Slices | a place, a start and a length. `lend` then takes ranges too | 6 |
| New blocks, giving them back | two calls to the heap's routines, and not operations. `gap` is already there: bytes of which nothing is known | 7 |

## What I am least sure of

1. **One `owners` for all, or one for each thing that is lent?** One is simple, and what is apart is a fact. With several, the types would say it, but then a place from `longest(a, b)` belongs to neither.
2. **`place` has no type of its own for what lies there.** A `get(w8)` at a place that holds 64 bits can be written down, and is then not `Fine`, like a load past the end. With a type it couldn't be written, but recursive types would then have to be in `Ty`.
3. **`at` and `size` are numbers in the operation.** A wrong one names a place where nothing is, so it can't do harm. Gaps for alignment are parts too, of kind `gap`.
