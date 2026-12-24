# From `v.push(x)` to memory

Status: **proposed, 2026-12-24, please object.** Nothing of it is built. It is for the sessions that work on the reader, on memory and on ownership. [Who does what](#who-does-what) has the borders.

Today somebody has to write by hand what a program does with its memory: [`main_on`](../../lib/native/examples/primes/in_room.hthr) for the primes, and [its proof](../../lib/std/memory/examples/primes/right.hthr). `heather build` should do that.

## In short

- **The reader treats a `Vec` as a value,** as it treats a buffer. `push` gives a list that is one longer. The reader knows nothing of a heap.
- **One step of the compiler puts the memory in.** It takes code with lists and returns code with a heap, by itself. We prove that step *once*, for all programs. So nobody writes `main_on`, and there is no proof for each program.
- **For a list in a variable, the check is small:** each list is used once for changing, and given back where nobody needs it any more. The check with references is needed when a program lends `&mut v[i]`, or has lists in lists.
- **The step doesn't know where the room comes from.** It is proved for every heap that keeps the [contract](../../lib/std/memory/heap/contract.hthr).

## The smallest program

One list, one loop, one `push`, and one item that is read again, so that the memory matters:

```heather
fn remember(n, k: u64) → u64 {
    let mut seen: Vec<u64> := Vec::new();
    for i in n { seen.push(i * i); }
    match seen.get(k.toNat()) { Some(x) => x, None => 0 }
}
```

### 1. The reader

It writes the code of the function with four new operations. In a proof, a value of the new type is a list of words.

| Operation | Takes | Gives |
| --- | --- | --- |
| `none` | | `[]` |
| `push` | a list, a word | the list with the word at its end |
| `length` | a list | how many there are, as a word |
| `item` | a list, a word | the item there. It asks that there is one |

```
loop with (i = 0, v = none)
    while i < n
    x = i * i
    w = push(v, x)
    again with (i + 1, w)
after it: l = length(v);  if k < l then item(v, k) else 0
```

The theorem of the reader is the one of today: this code computes `remember(n, k)`. There is nothing new to think about, since `push` *is* `++ [x]` there.

*Today it stops here:* `` `read` can't make code for `v3.snd.items`: this is not there at run time ``.

### 2. Each list once

`w = push(v, x)` changes the memory of `v`. So `v` must not be used after it. That is the whole rule for a list in a variable, and it is the same as for a buffer. The step goes through the code and keeps the set of lists that are *ours* at this point:

| | what is ours |
| --- | --- |
| at the start of a round | `v` |
| after `w = push(v, x)` | `w`. No longer `v` |
| at `again with (i + 1, w)` | nothing. `w` is handed on to the next round |
| after the loop | `v` |
| after `item(v, k)`, before the function returns | `v` is still ours, and nobody gets it. So **here it is given back** |

*That is the answer to "who finds the last use":* wherever the code jumps, returns or splits, a list that is ours and isn't handed on is given back. Later we can give it back earlier, right after its last use. Then a program needs less memory at one time.

### 3. The memory

A list becomes three words: where it begins, how long it is, and how much room it has. The heap goes along as one more value.

| Before | After |
| --- | --- |
| `none` | the words 0, 0, 0 |
| `length(v)` | the second word. No code at all |
| `item(v, k)` | a read in the heap |
| `w = push(v, x)` | a call of [`VecAt::push`](../../lib/std/memory/vec/at.hthr), with [two ways to return](ran-out.md): with the new three words, or "ran out" |
| `v` is given back | a call of `give` |
| a routine with a list as a parameter | the same routine with the heap and three words |
| a routine that can run out | one more way to return |

What comes out is ordinary code with a buffer and words. The optimizer and the machine code get nothing new to do.

## What is proved, once

> Take a program that passes, and any heap that keeps the contract, in which each list that the routine gets lies where its three words say. If the routine returns some values, then the new routine returns the same ones, with the lists in the heap, **or it ran out, and the heap had refused a request.**
>
> The blocks that belong to others are as they were. On "done", what is in use afterwards is what was in use before and what the result owns.

The first half is what `main_on_right` says for the primes. The second is why it works for a program of several routines: a caller has to know that its *other* lists are still there.

"It ran out" stays in the theorem. That a certain program has enough room is a theorem about that program, as `sixteen_pages` is for the primes.

## One that is refused

```heather
let old := seen;
seen.push(1);
old.get(0)
```

```text
error: `old` is used after `seen.push(1)` has changed it
  2 | seen.push(1);
    |      ^^^^ the same list, which grows in place here
  3 | old.get(0)
    | --- used here
  help: read `old.get(0)` before line 2, or make a copy: `let old := seen.copy()`
```

In a proof this is fine, and `old` is the list from before. The compiler doesn't put in the copy itself.

## What the check of ownership gives, and what it doesn't

| | |
| --- | --- |
| **It gives,** proved | if a program with `&mut` passes, the machine does what the code says ([`passes_so_runs`](../../lib/native/owning/proofs/check_allows.hthr)). It names the second use when it refuses |
| **It doesn't find last uses.** | It says that a name must *not* be used any more. That one *won't* be used any more is another question, and part 2 above answers it |
| **It has no operation that makes a new node.** | The small language has one, `fresh`, with its proof. The compiler's code doesn't yet |
| **For a list in a variable it isn't needed.** | There is no reference that could go stale |

So the first programs with `push` don't have to wait for the ownership check. These do:

| Program | Why |
| --- | --- |
| `let r := &mut v[i]; *r := 5;` | `r` leads into the block, and a `push` in between moves it |
| `fn longer(a, b: &mut Vec<u64>) → &mut Vec<u64>` | the caller doesn't know which one it gets |
| `Vec<Vec<u64>>`, a tree, a hash table with lists | an owner lies in the memory of another one, and giving one back means giving back all in it |

For the last row, owners in the check and lists here have to become one thing: a list is an owner whose block can grow. That is where this page and parts 6 to 8 of the [plan](../language/ownership-k1-design.md#the-plan-for-the-move) meet. I'd build the small thing first, and not wait with it.

## Who does what

| | Has to do | Doesn't have to know |
| --- | --- | --- |
| **Reader** | `Vec::new`, `push`, `len`, `get` and `v[i]` as the four operations. A `Vec` in the state of a loop, as a parameter, and as a result. For the primes also `list_any_bit(primes.items, …)`, which is a loop over the items | that there is a heap, and which use is the last |
| **Memory** | `push`, reading and giving back, as routines with their code. **Their theorems for a heap in which other lists lie too** (below) | how code looks |
| **Ownership** (this session) | the type and the four operations in [`owning/op.hthr`](../../lib/native/owning/op.hthr), the step with its proof, the refusals | how a heap finds room |
| **Machine code, optimizer** | nothing for the smallest program | |

**1. For the memory session: more than one list.** [`Lies`](../../lib/std/memory/vec/right.hthr) says today that the heap has heard only the requests of this one list (`heard: Heard(heap(count), s0, asked(step), s)`). With two lists that is false after the first `push` of the second one. What the step needs of `push(h, v, x)`:

```heather
// `v` lies in `s`. On "done", `after` does in `s2`, with `x` behind it, and every other block is as it was.
(b: Nat) → (b = v.start → Empty) → (b = after.start → Empty) → s2.block(b) = s.block(b)
```

The requests are only needed for "is there enough", so they can be a theorem of their own.

**2. For the memory session: what is the heap in code?** Today it is one buffer, `Pages(count).words`. If it asks Linux for more, is it still one buffer at one address, with room at its end that isn't ours yet? Then nothing changes here. If it becomes several pieces, the machine code needs to know of them, and I'd like to know early.

**3. For the reader:** is it easier to get `push` as an operation, as I propose, or as a call of a routine? With an operation, `Vec` needs a line like those for buffers. I propose operations, because then the code says which list grows, and the step doesn't have to look for names of routines.

## Why not otherwise

| | |
| --- | --- |
| **Write `main_on` for each program, with its proof** | That is what stands there for the primes: 89 lines and 166 of proof. A machine would have to find that proof anew for each program, with its loops and its invariants. The invariant is always the same one, "each list lies where its words say". So it belongs into one theorem |
| **Let the reader do it** | The reader ties code to a function. It would have to know owners, last uses and the heap, and its rules for loops would all get a second form |
| **Do it all with the trees and references of the check** | It is the right thing for lists in lists, and needs parts 6 to 8 first. A list in a variable has no reference, and shouldn't wait |
| **After the optimizer instead of before it** | Then it would have to move `push` and `item` past each other, and know that they are about the same memory. Before it, they are stores and loads in a buffer, which it already leaves in order |

## The order

1. The type and the operations. A program written in code, by hand, with one list. Everything that reads operations takes `owning(o)` as a whole, so this touches the files in `lib/native/owning` and few others.
2. The step, and what it makes of `remember`, compared by running both.
3. The proof, against the contract. First for one routine with a loop, then for calls.
4. With the reader: `remember` from its source. Then the primes, and `in_room.hthr` and `right.hthr` are deleted.

**It is done when** `heather build` takes `primes.hthr` as it is, without the files beside it, and the theorem about the file is the one that is there now, plus "or it ran out".

**What I am least sure of:** the size of step 3. My estimates were too low every time. What speaks for a smaller one here is that no names of places are translated at calls, which was most of the work in part 5. What speaks against it is "ran out": at each call there are two ways on, and on one of them everything that is ours goes back.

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
