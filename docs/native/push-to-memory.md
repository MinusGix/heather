# From `Vec` to memory

Status: **2026-12-24: the block and the step are built, and [three pieces of the proof](#the-proof-in-pieces) are done.** The statement itself isn't proved. Minus prefers this way: `Vec` is a type of the library, made of an owned block, and the compiler knows only blocks. [What is built](#what-is-built-and-the-statement) has the statement that is to be proved, for a look before the proof. What the page says about the source is checked in two sketches, [`blocks.hthr`](../../examples/compiler-sketch/blocks.hthr) and [`blocks_in_heap.hthr`](../../examples/compiler-sketch/blocks_in_heap.hthr).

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

`push_fits` and `get_items` are from the library. `loop_fits` is one theorem for all loops of the form `for i in n`. (In the example `grow` still copies with `++` and not in a loop, and rooms are `ℕ`.)

**Who wants to speak about memory does it in step 2.** `room` is a field there, so [`squares_ask_once`](../../examples/compiler-sketch/raw_vec.hthr) can say that a loop never asks for more. And a proof that doesn't want to, sees `v.items()`: `turns_are` is about two vectors that grow in turn, and its proof speaks of lists only.

## 1. The block

**Its value** is a list of places, each written with something or not: `[Some(7), None, None]`. That is `Slots<A, n>` of the library.

| Operation | Gives | Allowed if |
| --- | --- | --- |
| `take(n)` | `n` places, none written | |
| `write(b, i, x)` | the block with `x` at `i`. The old `b` is gone | `i < n` |
| `read(b, i)` | what is there | it was written |
| `part(b, from, m)` | `m` places from there on, as a buffer, for reading | all of them were written |
| `give(b)` | | the compiler puts it in, where nobody needs `b` any more |

**What the theorem says.** `Has(h, s, b, slots)` means: in the heap `s` there is a block at `b`, and each place that is written in `slots` holds that word. Under a place that isn't written there can be anything. Then:

| | For its own block | For every other block `c` |
| --- | --- | --- |
| `taken` | it has `n` places, none written, *whatever* the heap found there | is as it was |
| `wrote` | the place has `x` | is as it was |
| `reads` | the word that is there is the one that was written | |
| `gave` | | is as it was |

*Is that the contract with other names?* **Yes, but for one thing.** The second column is the contract as it stands (`now`, `stored`, `gave`). The first adds only `Has`: that a written place holds its word. For that the memory session's sketch has the three lemmas already.

`in_turn` is the witness for the second column: of two blocks each is written in turn, and afterwards the first still has its 1.

**The step in the compiler** then goes through code and puts a heap in. Its theorem:

> Take any heap that keeps the contract, and a run of the program. The new program returns the same, **or it ran out**. If it ran out, what it had printed by then is a beginning of what the program prints. All blocks that belong to others are as they were.

- *Printing is in it from the start.* The things that a program is lent (its output) go along, and on "ran out" they come back as they are at that moment. "A beginning" is needed because a program could otherwise print nonsense and then run out.
- *Before a line of its proof,* `remember`, `turns` and the primes have to meet all conditions, with a memory and a run, as [`whole.hthr`](../../lib/native/owning/examples/whole.hthr) does for the check.

**A loop over a `Vec` in the vector registers.** `part` gives the items as a buffer. On the machine that is the heap from an address on, and so much of it, with the operations `suffix` and `prefix` that are there. No item is copied, and its value is the list `v.items()`. So all rules about lists hold for it, `Loop::each_in_lanes` too, whether they come before this step or after it. The buffer may only be used until the next `write` or `take`.

## What is built, and the statement

| | |
| --- | --- |
| [`owning/op.hthr`](../../lib/native/owning/op.hthr) | the five operations of the compiler's language |
| [`owning/memory.hthr`](../../lib/native/owning/memory.hthr) | the step, 582 lines. It gives new code, or says why not |
| [`owning/memory_says.hthr`](../../lib/native/owning/memory_says.hthr) | **the statement: `Step_right` and `Prints_a_beginning`.** Not proved |
| [`owning/heap_in_code.hthr`](../../lib/native/owning/heap_in_code.hthr) | *proved:* every memory that keeps the class `Remembers` does what the statement asks of a heap, once its four routines are compiled |
| [`owning/fixed_code.hthr`](../../lib/native/owning/fixed_code.hthr) | *proved:* these four for a room of a size that never changes, blocks of several pages included |
| [`examples/blocks.hthr`](../../lib/native/owning/examples/blocks.hthr), [`blocks_print.hthr`](../../lib/native/owning/examples/blocks_print.hthr) | six routines by hand in the compiler's code, run before and after the step |
| [`examples/blocks_met.hthr`](../../lib/native/owning/examples/blocks_met.hthr) | *proved:* `remember`, two vectors in turn, and the primes meet every condition of the statement, and a block of 600 words |
| [`examples/blocks_refused.hthr`](../../lib/native/owning/examples/blocks_refused.hthr) | what the step refuses and why. Beside most of them is a twin that differs in one number, and that it takes |

**Before and after give the same,** computed by the kernel:

| | Before | After |
| --- | --- | --- |
| `remember(9, 7)`: a block that grows from 0 places to 4 and to 12 | 49 | 49 |
| `turns(4, 3)`: two that grow in turn | 3 and 9 | 3 and 9 |
| `waits(4)`: one block waits, while another goes through `push` four times | 77 | 77 |
| the primes below 12 (below 8 with the heap) | `2 3 5 7 11` | `2 3 5 7` |
| the same below 12, with too few pages | | ran out, having printed `2 3 5 7` |

After `remember` the heap's own table is as it was before: all was given back.

### The statement

> **`Step_right`.** Take a program `p`, and `q`, which the step made of it. Take any heap that does [what a heap has to do in the code](#what-a-heap-has-to-do). Call a routine with some values. Say that `p` comes to an end, or that it asks for more than a word can count. The blocks among the values lie in the heap where the new values say. Then one of two things is true:
>
> 1. **`q` returns in the same way as `p`, with the same values.** Their blocks lie in the heap where `q` says, no two at one place. Every other block is as it was, and there are no blocks but these. So nothing is lost.
> 2. **`q` ran out.** `p` comes to a point where it asks for `n` places, the heap hadn't got `n`, and the output is as it is in `p` at that point. All blocks that `q` wasn't given are as they were.
>
> **`Prints_a_beginning`.** What the output is at such a point is a beginning of what `p` prints in the end.

- *`n` is more than a word can count* is no case of its own. It is one of the two reasons in "the heap hadn't got `n`".
- *What a routine only reads* stays with the caller, and the caller may lend it twice, `f(b, b)`. What it gets for good can't be lent at the same time.
- *It speaks of the compiler's code.* On one side the reader's theorem joins it to the source, and on the other the theorem about machine code joins it to the bytes.

#### What a heap has to do

The new code has four routines and the types of the heap's value (`Heap_code`), and nothing else of it:

| Routine | It gets | It returns |
| --- | --- | --- |
| `take` | the heap, `a` and `b` | whether there were `a + b` words, where they begin, and the heap |
| `give` | the heap, where a block begins and its size | the heap |
| `word` | the heap, a block and a number | the word |
| `set_word` | the heap, a block, a number and a word | the heap |

| Memory | What never changes of its value | What each change gives anew |
| --- | --- | --- |
| A fixed room | the number of pages | one buffer |
| One that asks Linux | | the thing from outside, and one word |

`In_code` says what the four do to the blocks, and it names no buffer and no page. `take` gives a block that wasn't there, or says no with a reason. **After a no the blocks are as before, but it may be another heap:** one that asks Linux has asked. A block without places is nowhere, and none of the four fails for it.

**This was different until the memory session's branch was tried with it.** The statement asked that a no changes nothing, and the step read words as loads from a buffer. A memory that asks Linux keeps neither.

`remembers_in_code` gives `In_code` for *any* memory with the class `Remembers`. So a memory needs its four routines compiled, and nothing has to be proved about blocks a second time.

### What came out on the way

Writing the statement down and looking for a program that meets it found these. None was seen by running programs:

| | |
| --- | --- |
| **The step was wrong** for `change(b, b)`, where `change` gets the first and reads the second: the old program reads what was there, the new one what was just written | refused now: `same_twice` |
| **The step let a program go back** to what its output was before it printed. Then what was printed isn't a beginning of anything | an output is used once, like a block: `old_output` |
| The condition "the new program has only routines of the old one" was false for every program, since the heap's routines are new | |
| The condition "the buffer has fewer than 2⁶⁴ words" was asked of every heap there is | each heap says itself what it needs (`Holds`), and every operation keeps it |
| **The step let a program run out after it had dropped its output.** Then the new code returned the one from before | refused now: `dropped_output` |
| A heap was allowed to say yes to more words than a word can count. Then the size of the block is wrong | `Took` says that the size is a word. Every `Remembers` memory keeps it |
| The condition "after a no nothing has changed" was false for the heap that asks Linux | the heap may be another one with the same blocks |
| The condition "a routine with a plan has code" was false for a routine with the same number and other types | |
| The conclusion spoke of *some* block with the same content, and not of the one that was given | |

So three of the conditions couldn't be met by any program. `blocks_met.hthr` can't be written if there is another one like them.

### The proof, in pieces

| | Piece | It says |
| --- | --- | --- |
| **done** | [`one_block.hthr`](../../lib/native/owning/proofs/one_block.hthr) | For take, write, read, size and give: what happens to this block, and that every other block of ours still has its name, its place and its words. What isn't ours is as it was |
| **done** | [`raw_runs.hthr`](../../lib/native/owning/proofs/raw_runs.hthr) | The step writes code without types. If that leaves to a label with some values, so does the code with types that `typed` finds |
| **done** | [`ends.hthr`](../../lib/native/owning/proofs/ends.hthr) | Rules for a jump, an operation, a branch, a sequence, a loop and a call. Nothing in them knows of blocks |
| next | in step | Which number of the new code has which value of the old one, and that each of the five keeps this |
| | control | The step at each kind of code, with the rules above |
| | calls, whole programs | `Step_right`, and `Prints_a_beginning` |

- **A block's name is the number of the value that has it.** `who(c)` is the name of the block at `c`. So two values can't have the same block, and no theorem has to say it.
- **One theorem has all changes of the heap in it,** `tidy_put`: something is put at one place that belongs to nobody else, or taken from there. Take, write and give are three uses of it.
- **A loop is in step with the old one,** or it is left for a reason. A reason that is good in a later round has to be good from the start, which is what "ran out" needs.

### What isn't in it

- **Only words of 64 bits** in a block. The type has blocks of blocks and rows, and the step refuses them.
- **On "ran out" nothing is given back.** The program ends there. For `attempt` that has to change, and the statement gets a third sentence in case 2.
- **A block is given back where control leaves its scope,** and not right after its last use. So a program may need more at one time than it has to. The [memory session](#is-an-owned-block-enough) wants the earlier moment from the beginning. The statement is the same for both. I'd let the step get the moment as a proposal: it may give back any block of ours anywhere, and a later use is refused as `gone`. Then nobody has to prove how the last use was found.
- **A block that a routine only reads can't go around a loop.** It is refused as `only_lent`.
- **Reading a part of a block as a buffer** (`part_of_block`). The step refuses it (`no_parts`), until a routine can be called on a part of the heap. The memory session builds that.
- **The memory that asks Linux has no compiled routines yet.** Its model keeps `Remembers`, so what is missing is a `RoutinesDo` for it. The witnesses are all for a fixed room.
- **For a fixed room, the reason for a no is weak once a block of more than a page was asked for:** `Fixed::Short` says only that. A free page may lie between two that are taken. The memory that asks Linux gives a better one.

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

## Programs that are refused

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
| **Memory** | `RawVec` with `push`, `get` and `grow` as a loop, the theorems `push_fits` and `get_items` for it, and the heap that asks Linux, with its contract. **`Lies` isn't needed any more:** it said that the heap had heard only the requests of this one list |
| **Ownership** (this session) | the type and the operations of the block, step 3 with its theorem, what is refused |
| **Optimizer** | nothing for the first program. For lanes over `part`: that a buffer made before a loop stays outside of it |

## The order

1. ✓ The block in the compiler's language. It is one more type in `lib/native/owning`. The compiler outside takes `owning(…)` as a whole, and only the prices in `std/cost/native` name each operation.
2. ✓ Step 3 without a proof, on code written by hand: `remember`, `turns`, a block that waits while another one goes through a routine. Run before and after, with the same results.
3. ✓ The statement, with `remember`, `turns` and the primes as witnesses. **Now a look at it, before its proof.**
4. The reader's form for `Slots`, and `remember` on `RawVec` from its source to bytes.
5. The rule of step 2, and `remember` as you wrote it.

If the proof of step 3 grows too large: it can also be left out, and the compiler proves for each program that this one is right, always with the same claim, `Has` for each block. It takes longer for each build, and the theorem about the file is the same.

**Least sure of:** step 3 for calls. A routine gets blocks, changes some, and the caller's others have to stay. In `blocks_in_heap` this is the second column and costs nothing, because a block has the same name everywhere. [Part 5](../language/ownership-k1-design.md#what-would-have-made-it-small) shows what it costs if that isn't so.

## From the memory session

Asked on 24 December: is there one thing between `Vec { items }` and `VecAt`, is an owned block all that the compiler has to know, and what can be proved about memory in the source? And before that: is the contract right for a heap that asks Linux?

### `Vec` as Rust has it, and what one sees of it

In Rust the compiler knows nothing of `Vec`. It is a library type with three words: a block, a length and the room. `push` is library code, and it is the library that asks the allocator. The compiler knows who owns the block, and gives it back when nobody uses it any more.

The same can be written in Heather, and it checks today: [`RoomVec`](../../examples/compiler-sketch/vec_with_room.hthr), 236 lines with its proofs.

```heather
struct RoomVec<A> {
    room: ℕ,                                       // how many places there are
    slots: Slots<A, room>,                         // the block
    len: ℕ,                                        // how many are used
    fits: len <= room,
    filled: ∀ i: ℕ, i < len → slots.Written(i),    // so an item can be read
}
```

`Vec { items }` is what one sees of it if one doesn't care about room. The function for that is `view`:

| Theorem | It says |
| --- | --- |
| `push_view` | `v.push(x).view() = Vec::push(v.view(), x)`, whatever room `v` has |
| `new_view` | `RoomVec::with_room(n).view() = Vec::new()`, for every `n` |
| `push_stays` | as long as there is room, nobody is asked |
| `fill_room` | `n` pushes end with room for at most `2 * n + 4` |

**So yes, there is one thing between the two, and I propose both types.** `Vec` stays for programs that don't care: two with the same items are equal. `RoomVec` is for those that do, and it is how `Vec` works.

**What stays a step of the compiler,** and what doesn't:

| In the library | In the step |
| --- | --- |
| when a list grows, how much larger it gets, what is copied | where a block lies, who is asked for it, when it is given back, "ran out" |

The right half can't be in the source. An address isn't something that a theorem about `push` should see, and "ran out" would be in every type. The left half should be, since that is what one wants to reason about.

**The order I'd take:** first `RoomVec`, then `Vec`. A function on `RoomVec` needs nothing new in the reader but blocks: it is a struct, and its value says which words it is. A `Vec` doesn't say that, since many `RoomVec` look like the same one. So the theorem about a function `f` on `Vec` has to be: for *every* `RoomVec` that looks like `v`, it returns *one* that looks like `f(v)`. The steps for that are `push_view` and its like, one for each operation.

### Is an owned block enough?

Then the step knows a block instead of a list: take one with `n` places, read a place, write a place, give it back.

| | What it is made of | Are the four enough? |
| --- | --- | --- |
| `Slots<A, n>` | it *is* the block | yes. Reading takes a proof that the place was written, so nobody reads what lies there by chance |
| `RoomVec` | one block | yes |
| `Marked<A, n>` | two: the marks and the slots | yes. All marks are cleared first, which is a loop of writes |
| `Table`, `HashMap` | the same two | yes. Growing puts each entry into the new table |

**They are enough for items that are words.** Items that own something themselves, as in `Vec<Vec<u64>>`, need two things more:

1. **Taking out.** Reading such an item moves it, and then the place counts as not written. Otherwise two would own the same block. `Slots::take` is this.
2. **What to do at the end.** A block doesn't know which of its places are written. `RoomVec` does, and `Marked` does. So the type has to say how it is given back, as with `Drop` in Rust.

**What `grow` needs so that the old block goes back in time:**

```heather
let mut new: Slots<A, more> := Slots::new();       // from here on, both are there
for i in self.len { new.set(i, self.slots.get(i, …)); }
self := RoomVec { room: more, slots: new, … };     // nobody uses the old one any more
```

It needs the rule "give back right after the last use". The rule above gives back where the code jumps, returns or splits. That is the same moment as long as `grow` is a routine of its own. But take a round of a loop in which two lists grow, with both `grow`s written into it: then both old blocks stay until the end of the round. The program holds more than it has to, and the bound for one list is no bound for two. So I'd make it the rule from the beginning.

If there is no room for `new`, nothing has changed yet, and the old block is still there. That is the way back that says "ran out".

A fifth operation, "make this block larger where it lies", is only about speed. The library can use it when it is there.

### What can be proved about memory in the source

| Question | In the source? | |
| --- | --- | --- |
| How much does this value hold? | **Yes.** It is a field | `fill_room` |
| Does this loop ask anybody? | **Yes** | `push_stays`, and `squares_ask_once` in [raw_vec.hthr](../../examples/compiler-sketch/raw_vec.hthr) |
| How much has this list asked for, all in all? | **Yes.** Its room never gets smaller, so its room at the end says it: at most twice as much | `all_asked` |
| How much does a *function* hold on its way? | **No** | `once_is_twice` |

The last row doesn't change with a visible room. `once` makes one list and asks it twice. `twice` makes two and holds both:

```heather
fn once(n: ℕ) → ℕ { let v := squares(…, n); v.len + v.len }
fn twice(n: ℕ) → ℕ { let v := squares(…, n); let w := squares(…, n); v.len + w.len }

theorem once_is_twice: once = twice { Refl() }
```

Two functions are different only if they *return* different room. These return a number.

So `needs` stays a question about the code, as in the [memory design](memory-design.md). But it gets much easier to answer. The code says which blocks are there at the same time, and the source says how large each one is. The proof of `fill_needs` carries "the room is at most `2 * i + 2`" through the code of one program. Here that is `push_tight`, proved once for all lists.

### The contract, if the heap asks Linux

**[contract.hthr](../../lib/std/memory/heap/contract.hthr) isn't the right one.** Two things in it only a fixed room can keep:

1. **After a no, nothing is said about the heap.** With a fixed room nothing has happened then. A heap that asks Linux *has* asked. It is another heap, with the same blocks.
2. **`Limit.same`:** "what is left depends only on what the blocks hold". With Linux it depends on what Linux says next.

The one to prove against is the class [`Remembers`](../../lib/std/memory/memory.hthr). A fixed room, an arena and the heap that asks Linux all keep it, and the primes run on any of them.

**Does "the heap had refused a request" say what question 113 agreed to?** Only if the theorem also says *which* request, and why. A heap that always says no would keep the short form. `Short(s, log)` has the reason:

| | What `Short` says |
| --- | --- |
| Fixed room | the requests need more pages than there are, or one is for more than a page |
| Asking Linux | no piece has room for these `n` words, and Linux said no to what was enough for them |

The second one still allows two other reasons: more than 32 TiB, and more than 255 pieces. I want to get rid of the pieces.

**More than one list.** This is done, for any memory: [among.hthr](../../lib/std/memory/vec/among.hthr).

| Theorem | It says |
| --- | --- |
| `Now::push` | the item is behind the others, and every other block is as it was. Or there was no room, and all blocks are as they were |
| `Now::give_back` | the block is gone, and all others are as they were |
| `Pushed::other` | another list still lies where it did, and still shares no block with this one |

Which requests came before doesn't matter there. "Is there enough" is a question of its own.

### What the heap is in code

**One row of words from a fixed address, which only gets longer.** A position is a number of a word, as today. The pieces are the heap's own business.

**But it isn't a buffer.** What a routine may touch as a buffer is fixed when it is called, and this gets longer while it runs. So for the compiler it is a thing that the program is lent, like its output. It takes no register.

For the step this means: don't write `item(v, k)` as a load from a buffer. I'd give the step, for each heap,

- the types of the heap's value: one buffer for a fixed room, the thing and one word for Linux,
- the routines `take`, `give`, `word` and `set_word`, with their theorems.

Then the step is the same for all three, and it makes calls. A loop over many items gets them as an ordinary buffer: any routine that works on a buffer can be called on a part of the heap. I am building that now.

A call for each single word is slower than a load. Making it one load again is possible later, and is a change in one place of the machine's proofs, since what a thread may touch is already allowed to grow there.
