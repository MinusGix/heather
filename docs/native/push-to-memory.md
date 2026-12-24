# From `Vec` to memory

Status: **proposed, 2026-12-24.** Minus prefers this way: `Vec` is a type of the library, made of an owned block, and the compiler knows only blocks. In the compiler nothing is built. What the page says about the source is checked in two examples, [`blocks.hthr`](../../examples/compiler-sketch/blocks.hthr) and [`blocks_in_heap.hthr`](../../examples/compiler-sketch/blocks_in_heap.hthr).

## In short

- **The compiler gets one new thing: an owned block of `n` places.** One can take it, write a place, read a place that was written, and it is given back.
- **What it has to prove about that is the contract of the heap,** plus one sentence: *a place that was written holds that*. Proved for every heap, in 72 lines.
- **The reader can read nearly all of it today.** A struct with a block, its room and a proof that the length fits, in a loop, with a write in each round: that compiles. What is missing is a *new* block, whose places aren't written yet.
- **A program that uses `Vec { items }` gets the one with blocks by a rule.** The law "each kept value means one value" is enough for that, also with an owner inside. It isn't enough at the lowest step, from a block to an address.

## One program, all the way

```heather
fn remember(n, k: ℕ) → Option<ℕ> {
    let mut seen: Vec<ℕ> := Vec::new();
    for i in n { seen.push(i * i); }
    seen.get(k)
}
```

| Step | What stands there | Who proves it, and how often |
| --- | --- | --- |
| 1. What you write | a list that grows | |
| 2. `Vec` as a block | `push` is library code: if it is full, take a larger block, move the items, give the old one back. Then write | the library, once for each operation. A rule puts the program together |
| 3. The block as an address | `take`, `store`, `load` and `give` of a heap | the compiler, once for all programs |
| 4. Machine code | as today | as today |

**Step 2 is checked for this program.** `remember_by_rule` says that both compute the same. Its proof has two lines, and a rule can write them:

```heather
let ⟨full, same⟩ := loop_fits(in_block, n, _, _, λ i h => push_fits(i * i), …);   // each round fits, so the loop does
trans(…, get_items(_, full, k), …)                                                // and reading at the end
```

`push_fits` and `get_items` are from the library. `loop_fits` is one theorem for all loops of the form `for i in n`. (In the example `grow` still copies with `++`, and rooms are `ℕ`. With a loop that moves each item it is in [`vec_with_room.hthr`](../../examples/compiler-sketch/vec_with_room.hthr).)

**Who wants to speak about memory does it in step 2.** `room` is a field there. And a proof that doesn't want to, sees `v.items()`: `turns_are` is about two vectors that grow in turn, and its proof speaks of lists only. These are proved:

| Question | In the source? | |
| --- | --- | --- |
| How much does this value hold? | **Yes.** `n` pushes end with room for at most `2 * n + 4` | `fill_room` |
| Does this loop ask anybody? | **Yes** | [`squares_ask_once`](../../examples/compiler-sketch/raw_vec.hthr) |
| How much has this vector asked for, all in all? | **Yes.** Its room never gets smaller, so its room at the end says it: at most twice as much | `all_asked` |
| How much does a *function* hold on its way? | **No** | `once_is_twice` |

The last row doesn't change with a room that one can see. `once` makes one vector and asks for its length twice. `twice` makes two and holds both. Each returns a number, and `once = twice` is proved by `Refl()`. So [`needs`](memory-design.md) stays a question about the code. It gets easier to answer, though: the code says which blocks are there at the same time, and the source says how large each one is.

## 1. The block

**Its value** is a list of places, each written with something or not: `[Some(7), None, None]`. That is `Slots<A, n>` of the library.

| Operation | Gives | Allowed if |
| --- | --- | --- |
| `take(n)` | `n` places, none written | |
| `write(b, i, x)` | the block with `x` at `i`. The old `b` is gone | `i < n` |
| `read(b, i)` | what is there | it was written |
| `part(b, from, m)` | `m` places from there on, as a buffer, for reading | all of them were written |
| `give(b)` | | the compiler puts it in, right after the last use of `b` |

**What the theorem says.** `Has(h, s, b, slots)` means: in the heap `s` there is a block at `b`, and each place that is written in `slots` holds that word. Under a place that isn't written there can be anything. Then:

| | For its own block | For every other block `c` |
| --- | --- | --- |
| `taken` | it has `n` places, none written, *whatever* the heap found there | is as it was |
| `wrote` | the place has `x` | is as it was |
| `reads` | the word that is there is the one that was written | |
| `gave` | | is as it was |

*Is that the contract with other names?* **Yes, but for one thing.** The second column is the contract as it stands. The first adds only `Has`: that a written place holds its word.

*Right after the last use* matters for `grow`. The old block and the new one are both there while the items move, and then nobody needs the old one. If it went back only where the code jumps or returns, a round in which two vectors grow would hold both old blocks to its end, and a bound for one vector would be no bound for two.

`in_turn` is the witness for the second column: of two blocks each is written in turn, and afterwards the first still has its 1.

**The step in the compiler** then goes through code and puts a heap in. Its theorem:

> Take any heap that keeps the contract, and a run of the program. The new program returns the same, **or it ran out**. If it ran out, what it had printed by then is a beginning of what the program prints. All blocks that belong to others are as they were.

- *Printing is in it from the start.* The things that a program is lent (its output) go along, and on "ran out" they come back as they are at that moment. "A beginning" is needed because a program could otherwise print nonsense and then run out.
- *Before a line of its proof,* `remember`, `turns` and the primes have to meet all conditions, with a memory and a run, as [`whole.hthr`](../../lib/native/owning/examples/whole.hthr) does for the check.

**When the heap asks Linux for more,** four things are different from a fixed room:

1. **The contract is the class [`Remembers`](../../lib/std/memory/memory.hthr),** and not [`Heap` and `Limit`](../../lib/std/memory/heap/contract.hthr), which the example still uses. Those have two promises that only a fixed room can keep. After a no they say nothing about the heap, but a heap that asks Linux *has* asked, so it is another heap with the same blocks. And they say that what is left depends only on what the blocks hold. With Linux it depends on what Linux says next. A fixed room, an arena and the heap that asks Linux all keep `Remembers`.
2. **"It ran out" has to say at which request, and why.** Otherwise a heap that always says no would keep it. `Short(s, log)` is the reason. For the heap that asks Linux it says: no piece had room for these `n` words, and Linux said no to what would have been enough.
3. **The heap is no buffer in the compiler's language.** What a routine may touch as a buffer is fixed when it is called, and this gets longer while it runs. It is one row of words from a fixed address, and a program is lent it, as it is lent its output. It takes no register. So `read` and `write` become calls, and not loads and stores in a buffer.
4. **A part of it *is* a buffer,** for the routine that gets it. Every routine that works on a buffer gets a second entrance for that, two instructions long. So a loop over the items is a routine of its own, and runs as fast as on any buffer. This is [built](compiler-design.md#more-memory-while-the-program-runs), and `print_primes_on` runs with it.

What the step needs from a heap is then the same for all three: the types of its value, and routines for `take`, `give`, `read` and `write` with their theorems. More than one vector is no problem for any of them: [`Now::push`, `Now::give_back` and `Pushed::other`](../../lib/std/memory/vec/among.hthr) say that every other block is as it was.

**A loop over a `Vec` in the vector registers.** `part` gives the items as a buffer. On the machine that is an address in the heap and a length. No item is copied, and its value is the list `v.items()`. So all rules about lists hold for it, `Loop::each_in_lanes` too, whether they come before this step or after it. The buffer may only be used until the next `write` or `take`.

## 2. What the reader needs

I tried it with today's reader:

| | |
| --- | --- |
| `struct V { room: u64, block: Sized(room.toNat()), len: u64, fits: len <= room }` | **works.** It is three words. The type that depends on the room and the proof `fits` make no trouble |
| `if free: v.len < v.room { put(v, x, free) } else { v }`, in a loop that has `v` as its state | **works** |
| `room: ℕ` | refused: "no word holds this number" |
| `Slots<u64, n>` | refused, since it is a list of `Option`. **This is the form that is missing:** a `Slots` is one value, the block |
| `Slots::new<A, n>()` | comes with it, as `take` |

So `raw_vec.hthr` needs two changes. `len` becomes a `u64`. And `room` stays in the type, but isn't stored a second time: it is the size of the block, as `len(xs)` is that of a buffer.

**One real snag: a room that no word holds.** `grow` asks for twice as many places. In the source that is a `ℕ` and always works. In a word it can be too large. Nobody can prove that it isn't, and nobody has to, because no heap has so much. So `take` gets its size as a sum of two words, and if that is too large, it has run out.

**For the user this is the same as "it ran out", and so it is one case in the theorem.** That case says: *the program came to a `take` of `n` places, and there weren't `n` places.* Whether `n` is a million or more than 2⁶⁴ makes no difference in it. The reader's theorem speaks of the same point: "it computes `f`, or it comes to a `take` of more places than a word can count". The step then turns both reasons into one.

## 3. The law

```heather
struct KeptAs(A, R: Sort) { means: R → A, good: R → Sort }
```

and an operation fits if `means(raw(r)) = f(means(r))` for each good `r`, and the result is good again.

**It is enough from the source down to blocks.** Checked: `Vec` by a block with `push` and `get`, whole loops (`loop_fits`), two steps one after the other (`then_fits`), and a list of kept things (`each`). For `Option<Handle>` in a word it is `Represented` without `put`.

**An owner inside does no harm.** At this step a block is a value like any other. But there are two things that the law can't see, and that somebody else must look after:

| | The law says | Who sees it |
| --- | --- | --- |
| the old vector is used again after a `push` | fine, both are values | the compiler, in step 3: each block is used once for changing |
| a block is forgotten | fine, `means` doesn't mention it | step 3 as well: a block that is still ours is given back |

**It isn't enough for step 3.** An address alone means nothing. What it means depends on the heap, and that changes. So there the law needs two more things: `means` gets the heap, and each operation says that all other blocks are as they were. That is `Has` and the second column above. It is needed in this one place, and everything above it is free of it.

**What else came up:**

- *Results of another type.* `get` goes from `R` to an `Option`. So "fits" is between two kept types, and a plain type is kept as itself.
- *Comparing.* `v = w` for two vectors is no question about their blocks, since the rooms may differ. It needs an operation of its own.
- *Where a compiled function takes a `Vec` from outside,* `Passing` asks for a function from the value to words. There is none here, since the room can't be known from the items. For C one exports the function on blocks.

## `Vec<Vec<u64>>`

It is a block whose places hold blocks. The type of the step doesn't change, only what a place can hold: a word, or a small struct with owners in it. So the type of the block should have that from the start: `block(of: Item)`, with `Item` a word, or a row of items, or an owner.

- *What it means* is what is checked as `blocks_in_block`: first the block means a list of blocks, and then each of these means a list.
- *Changing an inner one* needs no reference: `xss[i].push(x)` moves the inner vector out of its place, pushes, and puts it back. `Slots` has `take` for that. On the machine that is three words read and three written.
- *Giving it back* means giving back each inner one first. The block doesn't know which places are written, but its type does: "the first `len`". So **a type with a block of owners has to say how it is given back**, as `drop` in Rust. Without that it is refused.
- *`&mut xss[i]`* that lives longer than one line is a reference into a block, and there the check of ownership begins.

## Rules for the block

[The proofs about references](../language/ownership-k1-design.md#what-would-have-made-it-small) became large for reasons that one can avoid from the start:

1. **A block has one name for good.** Not "the rest of the first list", which is only right for one routine and until something moves. A call works on the same heap with the same names, and nothing is renamed on the way in or out. *Example:* that a write leaves all other blocks alone is half a line in [`blocks_in_heap.hthr`](../../examples/compiler-sketch/blocks_in_heap.hthr):

   ```heather
   λ c other => stays(h, s, _, c, trans(_, _, _, now(c), another(other)))
   ```

   For the trees of the check it is a part of what is true of all memory, and is shown again for each operation and each call.
2. **What the compiler finds out, it compares, and nobody proves how it was found.** Which blocks are ours at a label is a proposal. A test says whether it fits at each jump, and one theorem says that the test is enough. Such a set has a few blocks, so the comparison is cheap. For the check of references [it isn't](../../issues/ownership-compare-tables.md).
3. **Values, and no registers that are written again.** A changed block is a new value, as everywhere in the compiler's language.
4. **Each theorem about whole programs comes with a program** that meets all its conditions: `remember`, two vectors that grow in turn, and the primes.

## A program that is refused

The law can't see this mistake, since both vectors are fine values. So the compiler has to, and it names both lines: the one that changed the block, and the one that uses the old one.

```heather
let old := seen;
seen.push(1);
old.get(0)
```

```text
error: `old` is used after `seen.push(1)` has changed it
  2 | seen.push(1);
    |      ^^^^ the same block, which is changed in place or given back here
  3 | old.get(0)
    | --- used here
  help: read `old.get(0)` before line 2, or make a copy: `let old := seen.copy()`
```

## Why not a list type in the compiler

That was my first proposal: a type for lists that grow, with `push` as an operation of the compiler.

- Doubling, copying and giving back would have been proved *in* the compiler. Now they are library code, and the next container needs no change of the compiler.
- Nobody could have said anything about the room in the source.
- It would have been less work for the first program, because `Vec { items }` is already the value of such a type. That is what step 2 has to do now, and it turned out to be small.

## Who does what

| | |
| --- | --- |
| **Reader** | a form for `Slots<u64, n>`, and for `len` of it as the size. Then the rule of step 2: in a program on `Vec`, a value that means `r` is kept as `r`, and each operation is replaced by the one that fits |
| **Memory** | `RawVec` with `push`, `get` and `grow` as a loop, the theorems `push_fits` and `get_items` for it, and the heap that asks Linux, with its contract. Done: the contract, the heap in the source and as machine code, and its theorems for many vectors at a time |
| **Ownership** (this session) | the type and the operations of the block, step 3 with its theorem, what is refused |
| **Optimizer** | nothing for the first program. For lanes over `part`: that a buffer made before a loop stays outside of it |

## The order

1. The block in the compiler's language. It is one more type in `lib/native/owning`, where everything outside takes `owning(…)` as a whole.
2. Step 3 without a proof, on code written by hand: `remember`, `turns`, a block that waits while another one goes through a routine. Run before and after, with the same results.
3. The statement, with `remember`, `turns` and the primes as witnesses. **Then a look at it, before its proof.**
4. The reader's form for `Slots`, and `remember` on `RawVec` from its source to bytes.
5. The rule of step 2, and `remember` as you wrote it.

If the proof of step 3 grows too large: it can also be left out, and the compiler proves for each program that this one is right, always with the same claim, `Has` for each block. It takes longer for each build, and the theorem about the file is the same.

**Least sure of:** step 3 for calls. A routine gets blocks, changes some, and the caller's others have to stay. In `blocks_in_heap` this is the second column and costs nothing, because a block has the same name everywhere. [Part 5](../language/ownership-k1-design.md#what-would-have-made-it-small) shows what it costs if that isn't so.
