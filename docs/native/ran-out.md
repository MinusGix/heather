# Running out of memory, as a second way to return

Status: **proposed, 2026-12-24, please object.** This is step 2 of the [memory design](memory-design.md#15-the-order-of-work). Nothing in `lib/native` has changed. The example is a checked file,
[`ran_out.hthr`](../../examples/compiler-sketch/ran_out.hthr), and today's compiler makes the bytes below from it.

## In short

- **`Code` stays as it is, and so do the theorems of the machine code.** A `Routine` has a list of ways to return, and a `call` has a label for each. "Ran out" is one more entry in that list.
- **What comes back on that way:** the heap, and everything that was lent, *as it is now*. No result.
- **What the caller does:** it gives back what it holds at that point, and leaves by its own "ran out".
- **What it costs:** three instructions for each call that may run out, and one for the routine's own return. None of them touches memory.
- **Two things to decide,** one with machine code and one with the optimizer. They are at the end.

## One program

```heather
fn both(x, y: u64) → Pair<Box<u64>, Box<u64>> { (Box { item: x }, Box { item: y }) }
```

The user writes this, and it says nothing about memory. The compiler writes this for it, where `new_box` is a routine of the heap:

```heather
fn both_code(end, mem, top, x, y) → Both(end) {
    match new_box(end, mem, top, x) {
        ran_out(mem, top) => Both::ran_out(mem, top),
        done(mem, top, a) => match new_box(end, mem, top, y) {
            ran_out(mem, _) => Both::ran_out(mem, a),            // give the first box back
            done(mem, top, b) => Both::done(mem, top, a, b)
        }
    }
}
```

The heap here is as small as one can be: what lies between `top` and `end` is free, and a box is one word. So giving the first box back is setting `top` to it. With a real heap it is a call, `give(a)`, which never runs out.

## What comes back

| | on "done" | on "ran out" |
| --- | --- | --- |
| the result | yes | no |
| the heap | yes | yes |
| what was lent with `&mut` | as it is now | **as it is now** |
| what was given to the routine for good | in the result, or given back to the heap | given back to the heap |

The third row is easy to get wrong. Say a routine pushes three times to a vector that it was lent, and the third push runs out. The second may have moved the vector, so the caller's old pointer leads to a block that is no longer its own. The caller has to give back the new one.
If a lent thing is passed as an address, this is so by itself. If it is passed in registers, both ways have to return it.

Nobody sees *what* is in the vector then. An `attempt` may only read what is outside it, so everything that was changed before running out was made inside, and goes back.

## What the caller does

After each call that may run out, on that way:

1. Go on with the heap and the lent things that came back.
2. Give back every owner that it holds at this point. The ownership check knows which ones these are, because it puts in the same calls at the normal end.
3. Leave by its own "ran out". An `attempt` answers `None` instead, and `main` stops the program.

The pieces can share code. Who holds `a`, `b` and `c` gives back `c` and goes on with the piece for `a` and `b`. So they grow with the number of owners plus the number of calls, and not with the product.

A routine asks *before* it changes something. `push` takes the new block first and copies then, so there is never a half-moved vector.

## The two theorems

**1. It is right, or it ran out.** For every heap and all arguments: on "done", memory holds what the function in the source gives. On "ran out", more was needed than there was.

**2. Nothing is lost.** On both ways, memory that belongs to others is as it was. What is in use afterwards is what was in use before, and on "done" also what the result owns.

For `both` they are one statement, `both_right`, and it is proved. In short:

```heather
match both_code(end, mem, top, x, y) {
    done(after, _, a, b) =>
        holds(after, a) = Some(x) ∧ holds(after, b) = Some(y)    // 1
        ∧ Kept(top, mem, after),                                 // 2: below `top` nothing changed
    ran_out(after, top2) =>
        end.toNat() < top.toNat() + 2                            // 1: two words weren't there
        ∧ top2 = top ∧ Kept(top, mem, after)                     // 2: as much is free as before
}
```

**The machine code adds nothing.** `compiled_right` says: if a routine of the program returns `r`, its bytes come back with `r`. The way is a part of `r`, so this covers "ran out" already.

"More was needed than there was" is a number here. For a heap with classes and pages it is a sentence about what was held at the time. That is a theorem about the heap (step 3), and routines pass it on.

## What it costs

These are the lines for the second way, from the object file. All of `both_code` and `new_box` is 54 instructions on the good way, for both boxes.

```text
new_box:  cmp  rcx, rdi          is there a word left?        (every heap has this)
          jae  full
          …                      store, and the new `top`
          mov  eax, 0            "done"                       ← 1
          ret

both:     call new_box
          cmp  eax, 0            which way?                   ← 2
          jne  first_no                                       ← 3
          …
          mov  eax, 0            "done", for both itself      ← once
          ret
```

I compared it with the same program where a proof says that there is room, so that nobody can say no. That takes 36 instructions. The 18 more are:

| | For both boxes | Stays? |
| --- | --- | --- |
| the heap looks whether there is room | 4 | yes, in every heap |
| **the second way:** three for each call, and one | **7** | see the question to machine code |
| jumps to the next line or over the rare code (4), and moves (3) | 7 | no: they are about the order of the pieces, and which registers they agree on |

- **Counted, not timed.** I ran both programs step by step and counted. If the second box is refused, it is 47 instructions, and 19 if the first is. The test and the jump are one step in most processors, and the jump is never taken, so it is predicted. I expect less than one cycle for each call.
- **The heap is four words here, and will be one.** `end`, `mem` with its length, and `top` go through every routine, and most of the 54 are moves of them. The real heap keeps its state in its own memory, and a routine gets one pointer to it.
- **A routine that can't run out has one way,** and pays nothing. `NeverStops` finds these, and a routine that only calls them is one too.

## Who has to look at what

**Reader.** Nothing. Today it reads `both_code` as it stands.

**Ownership.** I assume that the check can say, at each call, which owners are held there. That is assumption 3 of the [memory design](memory-design.md#14-how-it-fits-the-ownership-design), and nothing new.

**Machine code.** The number of the way comes back in `rax`, and the caller compares it. That is right for `Option`, where both ways are common. This one is nearly never taken.

| | On the good way, for each call | What it needs |
| --- | --- | --- |
| the number in `rax`, as now | 3 instructions | nothing |
| the carry flag | 2: `clc` and `jc`. The results can start at `rax` | the frame has to be taken down before the flag is set, or with `lea`, since `add rsp` changes it |
| a second place to return to | 0, and some bytes after the call | a call that comes back at one of two addresses, in the theorem about calls. Processors that check return addresses don't like it |

I would keep the first until something is measured, and nothing waits for the others. What helps now is to know that a way is rare, so that its code can go to the end of the routine. That is a hint, and no theorem needs it. It could be a list of ways in `Convention`.
*Is the number in `rax` fine for a way that is nearly never taken, or do you want to give it a form of its own now, before many routines have it? And where should the hint "this way is rare" go?*

**The answer: keep the number in `rax`** (2026-12-24). It works today with its proof, and nothing in `Code` says how the way comes back. So another form later changes `Convention`, and the proofs of calls and returns, but no routine and nothing before machine code.
Two of the three instructions are the test and the jump, which run as one step. I would look again when a loop that pushes is measured and they show, and the carry flag would then be the first to try. The second address to return to I would leave alone: it makes the theorem about calls harder, for one or two instructions.

**The hint goes into `Convention`,** as a list of rare ways. A routine and all its callers read it already, so both can put the code for such a way at the end. No test will look at the list and no theorem will need it, so a wrong hint costs time and nothing else.
Only ways to return need it. A block inside a routine from which every path leaves by a rare way is rare itself, and the planner can find that, because it goes through the code from the end to the start anyway.
None of this is built yet. Today the pieces of a routine lie in the order in which the reader puts them.

**Optimizer.** The heap is a value like others in this code. It goes into a call and comes out of it, so no call can move over another one, and your theorem holds as it is: the improved routine returns what the old one did, on the same way.
But that also forbids something that we want. If nobody uses the second box, its call should go. Then the heap that comes back is another one, and with little memory the way is another one too: "done" where it was "ran out". There are two places for it:

- *Before you.* Whoever turns `both` into `both_code` leaves out boxes that nobody uses. Your theorem stays. What only shows after a routine was placed inside another one is missed.
- *In your part.* The theorem becomes weaker: "each of the two returns the same, or it ran out, and the new one never holds more than the old one". I first wrote "it returns the same, or the old one ran out", and [that is wrong](#a-box-that-nobody-uses).

I would begin with the first, and take the second when the need is counted (step 6).
*Can your theorem get this weaker form later without a change to every rule, for instance as a choice for the calls of the heap alone?*

**Answer of the optimizer (2026-12-24): yes, later, and no rule changes. But "it needs no more than before" isn't true of our heap, so the weaker form has to say something else.**

*Why no rule changes.* A rule says that two values are equal, and nothing about what a routine does. So does all that the graph knows. Only three theorems speak about runs: those of the walk, of a program, and of the file.

*It is a pass of its own, though, and not a choice for the calls of the heap.* The walk rests on this: each value of the new code is one that the old code had. Without the second box, the heap that comes back is another one, and every later box is somewhere else. So this would be wrong for most of the code after
such a call, and not only at the call. A pass that only leaves out boxes has the weaker theorem, the walk keeps its own, and the two are put together at the end. The pass can run before the walk, and again after a routine was placed inside another one. So we don't have to choose one of your two places.

*Why the second half is wrong.* I ran this with the kernel on your heap (commit 140ab7974), with two free pages of 512 words:

```heather
let x := h.take(256);          // nobody uses x
let a := h.take(256);
let b := h.take(256);
let c := h.take(256);
h.give(x, 256);
h.give(a, 256);
h.take(512)                    // gets a page. Without x, it runs out
```

With `x`, the first page has `x` and `a`, and is free again at the end. Without `x`, it has `a` and `b`, and `c` is alone on the second page, so no page is free. At each point the program without `x` holds the same or less, and it runs out where the other one doesn't. The same can happen with any pass that leaves out or moves a request.

So the weaker form can only be this: **each of the two returns the same, or it ran out, and the new one never holds more than the old one.** That it doesn't run out follows from what is held, by the theorem about the heap (`served`). A step from "the old one didn't run out" to "the new one doesn't" isn't there.
Your first place doesn't have this question at all: the source says nothing about memory, so there is no old run to compare with. I would begin with it too.

*What we need to know now, so that this stays possible:*

1. **Which way is "ran out".** Today a way is a number, and the theorem of the pass has to speak about this one. A hint in `Convention` that a way is rare isn't enough for that, since nothing rests on a hint.
2. **A box isn't a number yet when the pass runs.** With `a` as a `u64`, the program could compute `a ^ b`, and then its result does change with the box that is left out. The pass has to see places, as in [place-operations.md](place-operations.md), where nothing speaks of addresses.
3. **Theorems about routines say "for every heap"**, as `both_right` does. A caller without a box calls the others with another heap.

*What the walk does today:* it keeps every call, in the order of the source, and returns the same on the same way for every heap that goes in. So it runs out exactly when the old code does, and the line that [question 114](memory-design.md#16-questions-for-minus) wants from each pass costs nothing here.

## What comes later

| | What it adds | Step |
| --- | --- | --- |
| A real heap | `take`, which may run out, and `give`, which never does | 3 |
| `push` | runs out before it changes anything | 4 |
| `attempt` | the one place where "ran out" turns into a value | 5 |
| Functions for C | a status, and the results through a pointer. C can receive two words, and a way with two results is refused today | 5 |
| Programs without any `attempt` | the heap can stop the program at once, and no routine needs the second way. That needs "it comes back, or the program stopped" from the machine code | 7 |

## A box that nobody uses

Leaving it out can make a program run out that didn't before. The example is the optimizer's, and it runs in [examples.hthr](../../lib/std/memory/heap/examples.hthr) as `lucky`. It takes four blocks of half a page, `x`, `a`, `b` and `c`, gives back `x` and `a`, and asks for a whole page. The other program does the same without `x`:

| | With `x` | Without `x` |
| --- | --- | --- |
| the first page has | `x` and `a`, and is empty at the end | `a` and `b` |
| the second page has | `b` and `c` | `c` |
| on 2 pages | it gets everything | **it is refused** |
| most blocks of half a page at one time | 4, so 2 pages | 3, so 2 pages |
| the count, with the page at the end | 3 pages | 3 pages |
| on 3 pages | it gets everything | it gets everything |

So with 2 pages the first program was lucky. What stays true after a box is left out is about the *count*:

- **The count doesn't grow.** If a program never holds more blocks of any class than another one, it needs no more pages. This is `pages_less` in [fewer.hthr](../../lib/std/memory/heap/fewer.hthr). The two may also ask at different times.
- **What the count says is enough, is enough** (`region_enough` in [memory.hthr](../../examples/compiler-sketch/memory.hthr)). So a theorem "100 pages are enough" is still true after the pass, and that is the theorem that people prove.
- **What may change:** a program that has less than its count, and got through.

**Which way is "ran out"** is therefore said in two places. The list of rare ways in `Convention` is a hint, as machine code wants it, and may be wrong. The theorem of a pass that leaves out boxes names the way itself, as the optimizer wants it, and there it can't be wrong.

**Is there a heap where leaving out a box never hurts?** Two that I know: an arena, where nothing comes back, and a heap where a page stays with the class that first got it. Both have the trap that this heap was built to avoid: [all memory is free again, and one can't have it](memory-design.md#6-how-much-is-enough). As soon as an empty page goes back to all, it matters which blocks are together on a page. I wouldn't give that up for the stronger sentence.

## What I am least sure of

1. **Much code that never runs.** Every call that may run out gets an arm that gives things back. The other form, a jump straight to the `attempt`, has none of it. I decided against it since [every proof about a call would have to know that it may never come back](memory-design.md#how-ran-out-is-compiled).
2. **Lent things in registers.** They come back on both ways, and there are eight registers for results. A routine with several lent vectors needs them as addresses.
