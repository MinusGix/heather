# From `v.push(x)` to memory

Status: **proposed, 2026-12-24, please object.** Nothing of it is built. It is for the sessions that work on the reader, on memory and on ownership. [Who does what](#who-does-what) has the borders.

Today somebody has to write by hand what a program does with its memory: [`main_on`](../../lib/native/examples/primes/on_heap.hthr) for the primes, and [its proof](../../lib/native/examples/primes/right.hthr). `heather build` should do that.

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
4. With the reader: `remember` from its source. Then the primes, and `on_heap.hthr` and `right.hthr` are deleted.

**It is done when** `heather build` takes `primes.hthr` as it is, without the files beside it, and the theorem about the file is the one that is there now, plus "or it ran out".

**What I am least sure of:** the size of step 3. My estimates were too low every time. What speaks for a smaller one here is that no names of places are translated at calls, which was most of the work in part 5. What speaks against it is "ran out": at each call there are two ways on, and on one of them everything that is ours goes back.
