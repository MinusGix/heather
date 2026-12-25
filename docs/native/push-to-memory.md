# From `Vec` to memory

Status: **2026-12-24: the block and the step are built, and [`Step_right` is proved](#the-proof-in-pieces):** for every program that the step takes, the new one does what the old one does, or it runs out. [`Prints_a_beginning`](../../lib/native/owning/proofs/prints_right.hthr) is proved as well: if it runs out, what it had printed is a beginning of what the old one prints. Minus prefers this way: `Vec` is a type of the library, made of an owned block, and the compiler knows only blocks. [What is built](#what-is-built-and-the-statement) has the statement that is to be proved, for a look before the proof. What the page says about the source is checked in two sketches, [`blocks.hthr`](../../examples/compiler-sketch/blocks.hthr) and [`blocks_in_heap.hthr`](../../examples/compiler-sketch/blocks_in_heap.hthr).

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

`push_fits` and `get_items` are from the library. `loop_fits` is one theorem for all loops of the form `for i in n`. (In the example `grow` still copies with `++`. With a loop that moves each item it is in the library, as [`RoomVec`](../../lib/std/memory/vec/room.hthr).)

**Who wants to speak about memory does it in step 2.** `room` is a field there. And a proof that doesn't want to, sees `v.items()`: `turns_are` is about two vectors that grow in turn, and its proof speaks of lists only. These are proved:

| Question | In the source? | |
| --- | --- | --- |
| How much does this value hold? | **Yes.** `n` pushes end with room for at most `2 * n + 4` | [`squares_room`](../../lib/std/memory/vec/room/programs.hthr) |
| Does this loop ask anybody? | **Yes** | [`squares_ask_once`](../../lib/std/memory/vec/room/programs.hthr) |
| How much has this vector asked for, all in all? | **Yes.** Its room never gets smaller, so its room at the end says it: at most twice as much | [`all_asked`](../../examples/compiler-sketch/vec_with_room.hthr) |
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

## What is built, and the statement

| | |
| --- | --- |
| [`owning/op.hthr`](../../lib/native/owning/op.hthr) | the five operations of the compiler's language |
| [`owning/memory.hthr`](../../lib/native/owning/memory.hthr) | the step, 842 lines. It gives new code, or says why not |
| [`owning/memory_says.hthr`](../../lib/native/owning/memory_says.hthr) | **the statement: `Step_right`**, which is proved in [`step_right.hthr`](../../lib/native/owning/proofs/step_right.hthr), **and `Prints_a_beginning`**, proved in [`prints_right.hthr`](../../lib/native/owning/proofs/prints_right.hthr) |
| [`owning/heap_in_code.hthr`](../../lib/native/owning/heap_in_code.hthr) | *proved:* every memory that keeps the class `Remembers` does what the statement asks of a heap, once its four routines are compiled |
| [`owning/fixed_code.hthr`](../../lib/native/owning/fixed_code.hthr) | *proved:* these four for a room of a size that never changes, blocks of several pages included |
| [`owning/growing_code.hthr`](../../lib/native/owning/growing_code.hthr) | *proved:* these four for the memory that asks Linux |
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
| A routine was allowed to return a block that still belongs to its caller, if it doesn't change it. Then two would own it | `Rest_stays`: none of the blocks that come back was there and not given away |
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
| **done** | [`in_step.hthr`](../../lib/native/owning/proofs/in_step.hthr), [`five_in_step.hthr`](../../lib/native/owning/proofs/five_in_step.hthr) | Which number of the new code has which value of the old one (`In_step`). Every operation keeps it, with one theorem for all, `go_on` |
| **done** | [`five_ends.hthr`](../../lib/native/owning/proofs/five_ends.hthr) | The calls that the step writes for the five. If what comes after them ends well, so do they |
| **done** | [`giving_back.hthr`](../../lib/native/owning/proofs/giving_back.hthr) | Any number of blocks goes back, while others are on their way to somebody and still lie there |
| **done** | [`labels.hthr`](../../lib/native/owning/proofs/labels.hthr), [`handing_on.hthr`](../../lib/native/owning/proofs/handing_on.hthr), [`leaving.hthr`](../../lib/native/owning/proofs/leaving.hthr) | A jump: some values go to the label, the blocks that nobody needs go back, and what the label keeps stays |
| **done** | [`coming.hthr`](../../lib/native/owning/proofs/coming.hthr), [`arriving.hthr`](../../lib/native/owning/proofs/arriving.hthr) | Behind the label the new code is in step again |
| **done** | [`asks_right.hthr`](../../lib/native/owning/proofs/asks_right.hthr) | A program that comes to its end never asks for more than a word can count |
| **done** | [`control_says.hthr`](../../lib/native/owning/proofs/control_says.hthr), [`control_right.hthr`](../../lib/native/owning/proofs/control_right.hthr), [`loops_right.hthr`](../../lib/native/owning/proofs/loops_right.hthr) | The step is right for a jump, a branch, a sequence and a loop, if it is right for their parts |
| **done** | [`ops_right.hthr`](../../lib/native/owning/proofs/ops_right.hthr), [`blocks_right.hthr`](../../lib/native/owning/proofs/blocks_right.hthr), [`take_right.hthr`](../../lib/native/owning/proofs/take_right.hthr) | It is right for every operation, and for running out. **`code_right`: for all code, if it is right for calls** |
| **done** | [`after_call.hthr`](../../lib/native/owning/proofs/after_call.hthr), [`ways_back.hthr`](../../lib/native/owning/proofs/ways_back.hthr), [`one_way_back.hthr`](../../lib/native/owning/proofs/one_way_back.hthr), [`call_args.hthr`](../../lib/native/owning/proofs/call_args.hthr), [`calls_in_code.hthr`](../../lib/native/owning/proofs/calls_in_code.hthr), [`any_call.hthr`](../../lib/native/owning/proofs/any_call.hthr) | It is right for calls. What comes back belongs to nobody until it goes to its label, so it counts with the blocks of others, and nothing about giving back had to be proved twice |
| **done** | [`starting.hthr`](../../lib/native/owning/proofs/starting.hthr), [`step_right.hthr`](../../lib/native/owning/proofs/step_right.hthr) | A routine's start, and **`Step_right` for calls of any depth** |
| **done** | [`blocks_proved.hthr`](../../lib/native/owning/examples/blocks_proved.hthr) | What it says of `remember`, of two vectors in turn, and of the primes, with four pages. Nothing is assumed any more |
| **done** | [`things_later.hthr`](../../lib/native/owning/proofs/things_later.hthr), [`things_kept.hthr`](../../lib/native/owning/proofs/things_kept.hthr), [`things_go_on.hthr`](../../lib/native/owning/proofs/things_go_on.hthr), [`prints_right.hthr`](../../lib/native/owning/proofs/prints_right.hthr) | **`Prints_a_beginning`.** From the point on where the program asks for memory, each output that it still owns is the one from there or a later one, and so is the one that it returns |
| **done** | [`asks_in_order.hthr`](../../lib/native/owning/proofs/asks_in_order.hthr) | The same for a program that doesn't come to its end, since it asks for more places than a word can count: **what it had printed at any request is a beginning of what it had printed at that one.** So it is one too if Linux refuses something earlier |
| **done** | `primes_print` in [`blocks_proved.hthr`](../../lib/native/owning/examples/blocks_proved.hthr) | **The primes below 12, in one sentence:** the new program prints them, or it runs out, and what it has printed is a beginning of them |

**One thing is refused that wasn't before.** Where a program can run out, each output that it owns has to be the newest one. A program could otherwise keep the output from before a line was printed, ask for memory, and return the old one. Then what was printed when it ran out would be no beginning of what it returns. The proof found this. `back_to_the_first` in [`blocks_refused.hthr`](../../lib/native/owning/examples/blocks_refused.hthr) is such a program, and `nobody_asks` is the same one without the block: the step takes it. In the source a program changes its one output in its place, so I don't expect the reader to make such code.

- **A block's name is the number of the value that has it.** `who(c)` is the name of the block at `c`. So two values can't have the same block, and no theorem has to say it.
- **One theorem has all changes of the heap in it,** `tidy_put`: something is put at one place that belongs to nobody else, or taken from there. Take, write and give are three uses of it.
- **A loop is in step with the old one,** or it is left for a reason. A reason that is good in a later round has to be good from the start, which is what "ran out" needs.

### When a block goes back

**Right after its last use, also in the middle of the code.** In front of each piece of code the step gives back every block of ours that neither this code mentions nor a label keeps. And a label keeps only what the code behind it still needs. Two programs in a room for one block of 512 words, in [`blocks_after_use.hthr`](../../lib/native/owning/examples/blocks_after_use.hthr):

| | In that room |
| --- | --- |
| write and read one block, then a second one | works: `room_for_one`. Before, the first block stayed to the end, and it ran out |
| the same, but read the first block once more at the end | runs out: `no_room_for_two`. Both are needed at once |
| read a block in a loop, then take a second one | works: `room_after_the_loop` |

**The moment is only a proposal.** `first_right` in [`take_right.hthr`](../../lib/native/owning/proofs/take_right.hthr) says that it is right to give back *any* blocks before *any* piece of code. If one is used afterwards, that use is refused as `gone`. So nobody had to prove how the last use is found, and another way to choose the moment needs no new proof.

### It runs, and what is missing for a `Vec` in the source

**One function goes all the way today,** to an object file that a C program calls. `square_of(n, k)` takes a block of `n` places, writes the squares into it, and reads number `k`. `heather build` compiles [its code with a heap](../../lib/native/owning/examples/squares_in_memory.hthr) as it does any other, with the proof:

```sh
heather build lib/native/owning/examples/squares_in_memory.hthr --root lib --export square_through_block --obj squares.o --header squares.h
```

| `n`, `k`, in a room of 4 pages | |
| --- | --- |
| 600, 599 | 358801. The squares lie in the room, from word 512 on, over two pages |
| 1536, 1535 | 2356225. That is all of the three free pages |
| 1537, 0 | ran out |

`square_through_block_right` says it for all arguments: the square, or it ran out. [A test](../../crates/k1-cli/tests/blocks.rs) does what the table says. The code with the block, and the proof that it computes `square_of`, come from the source ([`squares.hthr`](../../lib/native/owning/examples/squares.hthr)): `by read` makes both.

**What joins the reader to all this** is one theorem, [`native_on_memory`](../../lib/native/owning/on_memory.hthr). It takes the `Native(f)` that the reader makes for any function, here with blocks in its code. It says for all arguments and any memory: the new routine returns what `f` returns, or it runs out, and what it had printed is a beginning.

| From whom | What | Why |
| --- | --- | --- |
| **the reader** | **1.** *Done* ([how](compiler-design.md#7-reading-a-function)). `Slots<u64, n>` is a value of type `Ty::owning(block)`: a list of places. Taking new ones is `take_block`, writing one is `write_block`, and reading one is `read_block` ([`native/slots.hthr`](../../lib/native/slots.hthr)). | `by read` makes what was written by hand in `squares.hthr`, and code from any program with a [`RoomVec`](../../lib/native/examples/squares_in_room.hthr) |
| | **2.** The function with a `Vec` becomes the one with a block by [the rule](#one-program-all-the-way), before it is read. [What that takes](#vec-in-the-source) | nobody writes blocks |
| | **3.** *Done*, for memory from Linux: `heather build` puts it into each routine that has a block, one after the other ([`program_on_linux.hthr`](../../lib/native/owning/program_on_linux.hthr)), and [says so](program-memory.md#a-program-that-says-nothing-about-memory) | no function needs a text of its own |
| **the start of a program** | **4.** *Done.* `Filled` says that the room is zeros (`m.zeros`), and `Standalone::Does` is only asked about that. So `main` is what the code does with a room of zeros | [`pass.hthr`](../../lib/native/examples/pass.hthr) shows how a proof uses it, with its page: `along(…, m.zeros, …)` |
| | **5.** *Done.* `errors.out_of_memory()` writes the line and gives the status 71. `AllOrOutOfMemory(main, ran, why)` is the promise: the program does what `main` says, or it has written a beginning of it, then `out of memory`, the status is 71, and `why` holds, such as that Linux refused. (Without a reason, a program that always gives up would keep the promise too.) | [`ends.hthr`](../../lib/std/memory/examples/primes/ends.hthr) proves it for the primes with a heap that asks Linux. Your last function calls it on the way "ran out" |
| **this side** | **6.** *Done* for a whole program, for a room: [one theorem](#one-theorem-for-a-whole-program) | |
| **the memory** | **7.** *Done.* [`RoomVec`](../../lib/std/memory/vec/room.hthr) is the vector that the reader reads: a block, its room, and its [length as a word](#what-a-length-is), with `new`, `push`, `v[i]`, `v[i] := x` and `len`. For each there is the theorem that it does what the one on `Vec` does (`push_view`, `at_is`, `set_items`, `len_is`). `Loop::words_both` carries that through a loop, and [one program](../../lib/std/memory/vec/room/programs.hthr) is written both ways and proved the same (`square_same`) | 2 has its theorems, and 1 something to try. The reader reads all of it, such as `square_in_room` |
| | **8.** *Done.* The same start as in 6, with the memory that asks Linux in place of a room ([`start_on_linux.hthr`](../../lib/native/owning/start_on_linux.hthr)). Nobody says how many pages there are, `main` doesn't ask for a memory, and the only reason to run out is that Linux refused | nobody writes `memory: &mut Growing` any more, unless they want to |
| | **9.** A loop over the items on the memory from Linux, as a call through the second entrance (`part_of_block`). For one function it is written by hand (`space_divided`). It has to come out of the step for any | without it such a loop calls a routine for each item. The word in place, `v[i]` as one load, is the [machine code's](compiler-design.md#what-blocks-will-need) |

**What each side hands to the next.** The library gives 2 its theorems (7). The reader gives `Native(f)` with blocks in its code (1, 2). The step makes a program with a heap of it (6, and 8 for memory from Linux). `heather build` compiles that one (3). Nothing goes back from a later step to an earlier one, so each can be tried with a piece that is written by hand in front of it.

### One theorem for a whole program

```heather
fn there → InHeap::Main_there { InHeap::Main_there::mk(140, 141, [Lent::output, Lent::errors], 1, false, 4, InHeap::uses_of(olds)) }
fn olds → List<Part> { [part(write_errors::native), …, part(square_of::native), part(main::native)] }     // with blocks
fn plans → InHeap::Plans() { InHeap::plans_of(olds) }
theorem passes: InHeap::Passes(there, plans, olds) { InHeap::Passes::mk(Refl(), Refl(), Refl(), Refl(), last_words, Refl(), InHeap::plans_small(olds, Refl())) }
```

**This is all that has to be written for a program,** whatever its functions are. `there` has the number of `main`, the number of the new start, what `main` is lent, which of these are the errors, whether it takes the arguments of the command line, how many pages there are, and which items its blocks have beside `u64` (`uses_of` finds that). The numbers of all other routines and what they call are in the parts already, so nobody writes them out. `olds` is in the order in which `heather build` has it: each routine after those that it calls. `last_words` is the usual `link` for `Errors::out_of_memory::native`, which has to be among them.

`InHeap::memory_parts(there, plans, olds)` is then what is compiled: the start, the 14 routines of the heap, four more for each other width of items that is used, and each old routine, with a heap if it needs one. For every program that passes, [`program_in_memory.hthr`](../../lib/native/owning/program_in_memory.hthr) says:

| Theorem | |
| --- | --- |
| `runs_in_memory` | With anything in the room, the start returns what `main` returns. **Or it ends early:** each thing that `main` was lent is as it was at that point, and that is a beginning of what `main` says. Then the errors got the line `out of memory`, and the status is 71 |
| `starts_in_memory` | The same for all that Linux can put into memory at the start, with or without `args`: there is such a result |
| `does_in_memory` | Without `args` and with a room of zeros this is `Standalone::Does`, all that `Standalone::made` needs for the file. `new_main` is what the program does |
| `all_or_out_of_memory` | For an output and errors: `AllOrOutOfMemory(main, new_main, why)`, the promise in the words of `std::world::tell`. The reason is `Too_little`: at that point the old program asks for so many items of some width, and the room didn't have the words for them |

- **The start** makes the heap, calls `main`, and has the other way back. It is one piece of code for any list of things that `main` is lent, and proved once for all of them.
- **Which routine needs a heap is found by `plans_of`,** and also which blocks a routine gets for good. That is only a proposal: if it is wrong, the program doesn't pass.
- **[`square_program.hthr`](../../lib/native/owning/examples/square_program.hthr) meets every condition,** for all answers of Linux. Its `main` writes a block and reads it. [The primes below 500](../../lib/native/owning/examples/primes_program.hthr) pass the test too, with 9 routines before and 24 after. What their old `main` does for every answer of Linux is the reader's part.

**The example found a gap.** The step refused each program that leaves early with its output, as `?` and `return` do. It took what is used up on that way as used up for the code behind as well. Now a label keeps all that isn't used up on a way *to it* (`used_on_ways`). No proof changed for this, since what a label keeps is a proposal too.

**What is missing:** the finished file of such a program. The kernel can't run the compiler over so many routines in one proof. `heather build` does it routine by routine, and so the file comes with 3.

**With `args`, whether it runs out could depend on more than the texts,** as far as anybody has proved: the program sees the address and all bytes of the stack. So there it does *something that keeps a promise* about the texts, for each start. [`Standalone::Keeps`](../../lib/native/promised.hthr) is that, and `made_so` says it about the file. `starts_in_memory` is the same for a room, and `main` in `square_program.hthr` meets it with `args` too (`starts_with_args`).

### What a length is

**In `RoomVec` it is a `u64` today,** since that is what lies in memory. (Settled on 24 December 2026.) For a program that writes `Vec` this isn't enough, and the reason is one item:

```heather
fn keep(all: &mut Vec<u64>, x: u64) { all.push(x); }
```

| How long `all` was | `Vec::push` | `RoomVec::push` with a `u64` |
| --- | --- | --- |
| 3 | one item more | one item more |
| 2⁶⁴ − 1 | one item more | nothing happens, since no word holds the new length |

So "both compute the same" needs a proof that there are fewer than 2⁶⁴ − 1 items. In a loop over a `u64` it follows from the loop. `last_first` reads its input in pieces, and nothing in it says how long the input is. No computer ever comes there: a vector with so many items doesn't fit in any memory, so the program has run out long before. But that has to be *said* somewhere, and the vector can't say it.

**So the vector that takes the place of a `Vec` counts in ℕ.** `push` always adds an item then, without a condition. In registers the numbers are words, for the reason that is always the same: the length is at most the size of the block, and a block that is there has fewer than 2⁶⁴ places. This is the case that question 32 waited for ([numbers in words](numbers-in-words.md)). Its rule 1 stays for everybody else: nobody who writes `Vec` sees these fields.

What is left is a larger block that no word can count. There `take` has run out, as with a full heap.

### `Vec` in the source

*Agreed: a program and its proofs say `Vec`, and the compiler proves that the one with room computes the same ([116](memory-design.md), and [123](../questions.md) with the reason).* The first goal is [`last_first`](../../lib/native/examples/last_first.hthr) with `Vec` in the place of `RoomVec`, and nothing else changed.

| | What | Where | |
| --- | --- | --- | --- |
| 1 | **Done.** The vector that counts in ℕ, `RawVec`. Each method of `Vec` has a theorem that both do the same, without a condition | [`vec/raw.hthr`](../../lib/std/memory/vec/raw.hthr) | memory |
| 2 | From `main` with `Vec` to `main'` with room, and the proof of `main'(…) = main(…)`. **Done:** `heather build` [writes `main'`](#what-the-build-writes), and [`by through`](#by-through) proves that it is the same | [`vectors.rs`](../../crates/k1-cli/src/build/native/vectors.rs), and [`through.rs`](../../crates/elab-v2-arena/src/tactics/through.rs) | memory |
| 3 | **Done.** A field `used: ℕ` with `used <= room` beside it is a word, and `room` is the size of the block in the next field. `omega` finds both from the proofs in the struct | [the reader](compiler-design.md#7-reading-a-function), at "A number in a struct is a word" | reader |
| 4 | `take` of more places than a word can count: "the code computes `f`, *or it asks for such a block*". **The reader has it:** `by read` makes `Asking(f)`. If the function prints, too, what it had printed by then is a beginning of what `f` prints. On the other side the step takes such a program (`Gets_on` in [memory_says.hthr](../../lib/native/owning/memory_says.hthr)), and [`asks_in_order`](../../lib/native/owning/proofs/asks_in_order.hthr) says what it had printed. [`arrives_on_linux`](../../lib/native/owning/arrives_on_linux.hthr) is the theorem about the whole program. **Open:** an output with a page in front, as `main<W: Write>` gets it | the reader's theorems, [read_or.hthr](../../lib/native/read_or.hthr), [read_loud.hthr](../../lib/native/read_loud.hthr) and [asking.hthr](../../lib/native/asking.hthr) | reader and memory |

1 and 2 can be proved and tested without 3 and 4: `main' = main` is a theorem about two functions of the source. 3 and 4 are what [the reader's list](../../issues/native-reads-the-library-vector.md) had before the vector with a `u64` went around them.

#### `by through`

```heather
theorem main_same(input: Input<File<StandardInput>>, out: Output): with_room::main(input, out) = main(input, out) { by through }
```

`with_room` has the text of the program, with `RawVec` for each `Vec`. Nobody says anything about the other functions of the program, or about its loops. **The tactic goes over both programs side by side,** and at each point it knows how a value of the one is seen in the other: a vector by its `view`, a pair by its two parts, an `Option` by what is in it, a struct of the program by its fields.

| In the program | The proof about it |
| --- | --- |
| `all.push(x)` and the other methods | the theorem about the method, such as `RawVec::push_seen` in [raw.hthr](../../lib/std/memory/vec/raw.hthr) |
| a loop | if each round can swap places with `view`, so can the loop. One theorem for each form that a loop has ([through.hthr](../../lib/std/memory/vec/through.hthr)) |
| `if`, `match`, `?` | both arms, after what is tested |
| `while` with a `break` | a round gives the next state with a proof that the loop comes to an end. That proof is carried over to the other loop (`Lower::seen`) |
| `all.len() - 1 - i` | the places where the two differ, one after the other |
| a call | the same for its body |

So the proof has the shape of the program, and nothing in it is rewritten. The [test](../../crates/k1-cli/tests/through.rs) has [eighteen programs](../../crates/k1-cli/tests/through.hthr), such as `last_first` and a sort that swaps, and some pairs that differ. The message shows both sides at the place where they do.

**What it doesn't know yet:** a struct that has a proof about its vector; a type with cases that has a vector in one; a function that calls itself with a vector that has changed; and vectors of vectors.

#### What the build writes

A program `last.hthr` gets a second module, `with_room::last`. It is the file once more, with `RawVec` for `Vec`, and only with what `main` needs and what has a vector in it: `keep`, `say` and `main`, but not `with_digit`. That one is shared. Each line stays where it is, so a message has the right line number.

This module is what is compiled. The promise is about the `main` of the source, and one step in its proof goes from the one to the other:

```heather
have given_4: old.Gives(o, m, Written::started(…), source_back) := old.gives_at(λ(r: …) => r, (by through: started(…) = Written::started(…)), given_3);
```

If the program has other modules with vectors, each gets its copy. Which functions these are is found by their names. That can be one too many, and it doesn't matter for the proof, since the kernel checks what comes out.

*Decided against:*

- *A `Vec` that carries a proof that it is short enough.* Then `push` needs that proof, in every program.
- *A condition in the theorem about the whole program,* "if no vector gets 2⁶⁴ − 1 items". It would be true. But somebody has to say what "a vector in this program" is, for every program, and whoever reads the theorem has to think about it.
- *A vector that remembers that it was too long.* What it answers for item 5 would have to come from somewhere.

### Blocks of `u8`, `u16` and `u32`

They lie packed: a block of 1001 bytes takes 126 words of 8 bytes, not 1001. Nobody writes anything for it. The code says `take_block(w8)`, and the step does the rest.

**The memory stays one of 64-bit words.** An item is a part of a word:

```heather
item_in(w, word, k)      = word >> (k * bits(w)), cut to bits(w)
with_item(w, word, k, x) = (word & !(ones(w) << (k * bits(w)))) | (x << (k * bits(w)))
```

So neither the heaps nor what is proved about them changed. `Remembers` still speaks of words. [`packed.hthr`](../../lib/native/owning/packed.hthr) says once, for all widths, what it means that the words `ws` are the items `xs` (`Packed`): item `i` lies in word `i / per(w)`, as number `i % per(w)`. Reading, writing and a new block are proved from this. `u64` is a case of it, and its code is the same as before.

| | |
| --- | --- |
| [`items.hthr`](../../lib/native/owning/items.hthr) | the four functions, for any memory and any width: `items_take`, `items_give`, `item_read`, `item_write` |
| [`heap_in_code.hthr`](../../lib/native/owning/heap_in_code.hthr) | **any memory with `Remembers` has blocks of every width that it has routines for** (`remembers_in_code`) |
| `fixed_code_for`, `growing_code_for` | the room of one size, and the memory that asks Linux. A program chooses the widths, and one with `u64` only gets nothing new |
| [`bytes_program.hthr`](../../lib/native/owning/examples/bytes_program.hthr) | a whole program with blocks of `u8`, `u16` and `u32` in two pages. It meets every condition |
| [`bytes_in_memory.hthr`](../../lib/native/owning/examples/bytes_in_memory.hthr) | compiled code, with a [test](../../crates/k1-cli/tests/blocks.rs): C sees its own arrays in the memory, and the bytes behind the last item are untouched |

**"Ran out" says what was asked for:** so many items, and how wide (`Wanted`). The reason that the memory gives is about the words for them (`words_for`).

**What it costs.** Reading an item is one load, and writing one is one store of its width. The memory still tests whether the item's word is there. [How that is proved](compiler-design.md#items-of-1-2-and-4-bytes-in-words).

### What isn't in it

- **Blocks of blocks and rows.** The type has them, and the step refuses them and says so (`other_items`).
- **On "ran out" nothing is given back.** The program ends there. For `attempt` that has to change, and the statement gets a third sentence in case 2.
- **A call through the second entrance of a routine** is refused (`is_as_it_was`), in code with a plan and without one. No program with blocks has one: they come with the memory that asks Linux, and so after the step.
- **A block that a routine only reads can't go around a loop.** It is refused as `only_lent`.
- **Reading a part of a block as a buffer** (`part_of_block`). The step refuses it (`no_parts`). A routine can be called on a part of the memory from Linux now, through its [second entrance](compiler-design.md#more-memory-while-the-program-runs). That holds for packed items too: `through_items(w8, …)` in [`growing`](../../lib/native/growing.hthr), with an [example](../../lib/native/examples/packed_run.hthr). For the step that is one routine more in `Heap_code`: it gets the heap, where the part begins and how long it is, and the other arguments.
- **The memory that asks Linux has its routines since then:** [`growing_code.hthr`](../../lib/native/owning/growing_code.hthr) has `RoutinesDo` and `In_code` for it. The step puts it into the primes ([`primes_on_linux.hthr`](../../lib/native/owning/examples/primes_on_linux.hthr)), and that is a program that runs. The witnesses in `blocks_met` are for a fixed room.
- **For a fixed room, the reason for a no is weak once a block of more than a page was asked for:** `Fixed::Short` says only that. A free page may lie between two that are taken. The memory that asks Linux gives a better one.

## 2. What the reader needs

I tried it with today's reader:

| | |
| --- | --- |
| `struct V { room: u64, block: Sized(room.toNat()), len: u64, fits: len <= room }` | **works.** It is three words. The type that depends on the room and the proof `fits` make no trouble |
| `if free: v.len < v.room { put(v, x, free) } else { v }`, in a loop that has `v` as its state | **works** |
| `room: ℕ` | refused: "no word holds this number" |
| `Slots<u64, n>` | was refused, since it is a list of `Option`. **Since 25 December it is one value,** the block |
| `Slots::new<A, n>()` | comes with it, as `take` |

So the vector in the library, [`RoomVec`](../../lib/std/memory/vec/room.hthr), has these fields: `room: u64`, `places: Slots<A, room.toNat()>`, `len: u64` and two proofs. In registers that is three words, as in Rust: the room, the address and the length.

*Decided against:* a second type for a block that says its size itself, `Block<A>`. It was built first, and `RoomVec` was on it. It saves the word for the room, since the memory knows the size of each block. But the library had two types for the same thing then, and `Slots` with a number in its type is the one that has the theorems and that the reader follows. On `Slots`, `room.hthr` is shorter too.

**One snag, and how it went away: a room that no word holds.** `grow` asks for twice as many places, and in a word that can be too much. My first idea was a case of its own in the reader's theorem. It isn't needed: the room of a `RoomVec` is a word in the source already, and [`more_room`](../../lib/std/memory/vec/room.hthr) stops at the largest one. So the source never asks for more than a word can count, and "it ran out" has one reason, the memory.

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
| **Memory** | Done: [`RoomVec`](../../lib/std/memory/vec/room.hthr) with its theorems, the contract of a heap, the heap that asks Linux, in the source and as machine code, its theorems for many vectors at a time, and that `heather build` puts it in. Next: [9](#it-runs-and-what-is-missing-for-a-vec-in-the-source) |
| **Ownership** (this session) | the type and the operations of the block, step 3 with its theorem, what is refused |
| **Optimizer** | nothing for the first program. For lanes over `part`: that a buffer made before a loop stays outside of it |
| **Machine code** | nothing for the first program, and no objection. [Which form of the code is fast](compiler-design.md#what-blocks-will-need): `push` in place and only `grow` as a routine, `part` before a loop that reads, one heap in the whole program. `read_block` and `write_block` cost no call any more: the heap's routines for one word are [tiny](compiler-design.md#tiny-routines), and their code stands in the loop. In the memory that asks Linux it is [the same](compiler-design.md#one-word-of-the-memory-from-linux). For [items narrower than a word](compiler-design.md#what-blocks-will-need) the step can call two routines for a byte, as it calls those for a word. What a byte of the words is can be defined and proved now, before any new operation |

## The order

1. ✓ The block in the compiler's language. It is one more type in `lib/native/owning`. The compiler outside takes `owning(…)` as a whole, and only the prices in `std/cost/native` name each operation.
2. ✓ Step 3 without a proof, on code written by hand: `remember`, `turns`, a block that waits while another one goes through a routine. Run before and after, with the same results.
3. ✓ The statement, with `remember`, `turns` and the primes as witnesses, and its proof for all programs. A first function runs, [called from C](#it-runs-and-what-is-missing-for-a-vec-in-the-source).
4. ✓ The reader's form for a block, and a program on [`RoomVec`](../../lib/native/examples/last_first.hthr) from its source to a file.
5. The rule of step 2, and `remember` as you wrote it.
6. ✓ A block goes back [right after its last use](#when-a-block-goes-back).
7. *Done.* [Blocks of `u8`, `u16` and `u32`](#blocks-of-u8-u16-and-u32), packed.
