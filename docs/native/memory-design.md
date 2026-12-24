# Memory: who gives it, and what happens when there is none left

Status: **proposed, 2026-12-24**, for parts E and G of [the native compiler](compiler-design.md). It is a design with prototypes. The first three steps of §15 are done: the types, "ran out" on paper, and a heap. The compiler doesn't use them yet. §16 has the questions for Minus, numbered from 110.

*Proved* means that it is in one of three files, which check without axioms:

| File | What it is |
| --- | --- |
| [`memory.hthr`](../../examples/compiler-sketch/memory.hthr) | any heap, a machine, programs with growing vectors, and "the right answer, or it needs more than there is" |
| [`memory_asking.hthr`](../../examples/compiler-sketch/memory_asking.hthr) | the same from the source's side: the server of §2, and the traps |
| [`memory_effects.hthr`](../../examples/compiler-sketch/memory_effects.hthr) | the same with memory as an effect, to compare |

References and lending belong to [the ownership design](../language/ownership-k1-design.md), which is proposed too. §14 says how the two fit together.

## 1. In short

**You write `v.push(x)`, and nothing about memory.** `v` means a list, and `push` puts one more at its end. That there might be no room is a fact about the
machine, so it stands in the theorem about the compiled program:

> It gives the right answer, or it stops because it needs more memory than there is. How much it needs is a number that one can compute and prove things about.

**If your program should go on without the memory, ask in one place:**

```heather
match h.attempt(λ => self.larger()) {
    Some(new) => …,            // what `larger` gives. It knows nothing about heaps
    None => …                  // there wasn't enough. All that it took is free again
}
```

- **`h` is a heap that one is lent**, as a file is. Whether there is room can differ from day to day, so it comes in as an argument.
- **A program that must not stop can say so.** `NeverStops(native(serve))` is a statement about compiled code. It is refused with the line of the `push` that spoils it.
- **A piece may also change what it is lent, if it takes all its memory first:** `h.attempt_change(&mut shop, λ shop => shop.add(r))`. It comes from an import that touches five tables (§11), and **isn't decided yet** (question 111).
- **New memory holds nothing until one writes to it.** Reading it earlier isn't undefined. There is no way to write it down.
- **Memory goes back after its last use,** and that nothing is lost is part of the theorem.
- **No effects.** I had one agent argue for them as hard as it could, and another for this (§11). They do some things better, and those stay without an answer here. I think a second kind of function costs more than they are worth.

**What became of the idea in the task:**

| The idea | |
| --- | --- |
| The heap is a thing that one is lent. It decides, and theorems hold for every heap | **Yes** |
| `v.push(x)` says nothing, and the compiled program is right or stops | **Yes**, with `NeverStops` next to it. Without that, theorems about programs that go on mean nothing (§5) |
| The need is a number computed from the function | **No: from its code.** Two equal functions can need different amounts. That is a third trap (§4) |
| The heap argument can be left out of a call when a heap is in scope | **No.** It hides which heap, and that is all that matters about it (§13) |

## 2. One program, all the way

A server that stores numbers under keys. It must not stop.

```heather
fn Store::answer<H: Memory>(self: &mut Store, h: &mut H, r: Request) → Reply {
    match r {
        get(k) => Reply::found(self.get(k)),
        set(k, v) => {
            if self.make_room(&mut h) {
                self.put(k, v);                       // into a free slot, never asks
                Reply::done
            } else { Reply::busy }
        }
    }
}

fn Store::make_room<H: Memory>(self: &mut Store, h: &mut H) → Bool {
    if self.has_room() {
        true
    } else {
        match h.attempt(λ => self.larger()) {          // a new store with the same rows
            None => false,
            Some(new) => { self := new; true }         // the old one goes back here
        }
    }
}

fn main<N: Net, H: Memory>(net: &mut N, h: &mut H) {
    let mut store := Store::new();                     // takes nothing yet
    loop {
        let r := net.next();
        let reply := store.answer(&mut h, r);
        net.send(reply);
    }
}
```

`larger` is a loop of `push`. It was written by someone who didn't think of running out, and needn't have.

**What one proves about it.** `server_good`: after every round, for every net and every heap, each request that came has got one reply, and the reply fits. A question gets what was stored, and never
`busy`. Only `set` can be refused, and then the store is as before. *Proved* for this program in a simpler form: a list of rows in place of a hash table, `larger` that only changes a number, `λ _ =>` in place of `λ =>`, and rounds that are counted in place of `loop`.

Nothing in the theorem says when it is `busy`. In the source nobody knows. That comes from below.

### Step 1: it begins

Linux gives pages, by `mmap`. The heap is a piece of our own code that cuts them up. `Store::new()` has no block at all. So a program that never pushes takes nothing.

### Step 2: a push that grows

`larger` fills a new vector. Follow it when four are in, and the fifth comes:

| | block 0 | block 1 | holds |
| --- | --- | --- | --- |
| before | `7 7 7 7`, full | | 4 |
| ask for 12 | `7 7 7 7` | `? ? ? ? ? ? ? ? ? ? ? ?` | **16** |
| copy | `7 7 7 7` | `7 7 7 7 ? ? ? ? ? ? ? ?` | 16 |
| give the old one back | free | `7 7 7 7 ? ? ? ? ? ? ? ?` | 12 |
| store | free | `7 7 7 7 7 ? ? ? ? ? ? ?` | 12 |

For the program, `[7, 7, 7, 7]` has become `[7, 7, 7, 7, 7]`. The seven `?` are room that nobody can see. The proof says of them only that there are some:

```heather
struct Lies(xs: List<Nat>, p: Place, mem: …) {
    rest: List<Nat>,                                  // anything at all
    there: mem(p.block) = Some(append(xs, rest)),
    …
}
```

### Step 3: it runs out

The request for 12 is refused. `larger` can't say so, since its result is a store. So it *returns another way*: each routine that may ask has a second way to return, called "ran out". On that way it gives back what it holds.
Here that is block 0. Its caller does the same, and so on, up to the `attempt`. There it becomes `None`.

**The program can't tell this from an `attempt` that never began.** `larger` is a function. It wrote only to its own memory, so nothing that somebody else can see has happened. This is where being a language of functions pays off: in C++ or Rust, code that is left halfway may
have changed something. (The sketch proves both sides of this, what the machine leaves behind and what `attempt` means in the source. That the two fit together is argued, and is step 5 of §15.)

Without an `attempt` around it, "ran out" goes up to the start. There the program says where and how much, and exits.

### Step 4: how much was needed

What a program asks for can be computed without any machine. For six pushes, oldest first: `took 4`, `took 12`, `gave 4`, `gave 12` at the end. The most that was held at one time is 16. So:

```heather
theorem sixteen(dirt: …): attempt(simple(true), fill(6), Nil, fits_in(16, dirt)).fst = Some([7, 7, 7, 7, 7, 7]) { Refl() }
theorem fifteen(dirt: …): attempt(simple(true), fill(6), Nil, fits_in(15, dirt)).fst = None { Refl() }

theorem fill_needs(n: Nat): needs(fill(n), Nil) <= 3 * n + 1        // for every n
```

`Refl()` means that Heather ran the machine and looked. `dirt` is what new blocks hold. It is a variable here, so this holds whatever they hold.

### Step 5: the round is over

After an `attempt`, whichever way it went, every block of the others holds what it held, and there is as much room as before (minus what the answer itself keeps). In the sketch the server copies each answer out, and then `served` says: **the millionth request has exactly the room that the
first one had**, as long as the store itself hasn't grown. A server that loses a little each round can't have this theorem.

### With texts in place of numbers

A key of unknown length has to be put somewhere. Who asks for that?

```heather
let r := net.next();                                  // lies in the net's own buffer. We are lent it until the next `next`
…
set(k, v) => match h.attempt(λ => Row::new(copy(k), copy(v), self.larger_if_full())) {
    None => Reply::busy,
    Some(row) => { self.put(row); Reply::done }       // moves it in, never asks
}
```

The net has one buffer from the start, and refuses a request that doesn't fit. `get` lends `send` a piece of the store. Only what is *kept* is copied, inside the `attempt`. The shape is always the same: **take first, then change.**

### Programs that are refused

**One that would stop.** Somebody adds a log:

```heather
    loop {
        let r := net.next();
        log.push(r);                                  // new
        …
```

`server_good` still holds. As a function, the program is as good as before. But this isn't true any more:

```text
theorem goes_on: NeverStops(native(main)) { by compiled }
                                            ^^^^^^^^^^^
error: `main` can stop when memory runs out
  server.hthr:31   log.push(r);        asks for memory outside any `attempt`
  help: put it in an `attempt`, or keep only the newest ones: `Ring::new(1000)`
```

**One that reads too early:**

```heather
let mut s := Slots::new<u64, 8>();
s.write(0, x);
s.get(3)
```

```text
error: slot 3 may not have been written
  `get` needs a proof of `s.written(3)`
```

**One that can't be undone:**

```heather
h.attempt(λ => { net.send(hello); self.larger() })
```

```text
error: `net` is changed inside `attempt`
  if memory runs out, all that was done here has to be as if it had never been. What was sent can't be
```

The second kind can be had today, since it is only a proof that is missing. The other two messages are proposals.

## 3. What is proved

`memory.hthr` has a small language: `v.push(x)` where `x` may look at everything in scope, one after the other, `if`, a loop, and `let mut v := Vec::new(); …` with an end where `v` goes back. For it:

- **`run_right`**, for *every* program and *every* heap: the machine does what the values say, or it stops at a request that was refused. Either way each vector lies in blocks of its own, and everybody else's memory is unchanged. The heap has to give blocks that nobody uses, and leave the others alone. It may refuse whenever it likes.
- **When does it stop?** That depends on the heap, so there is a theorem for each kind:

| | The heap | It answers `None` only if |
| --- | --- | --- |
| `attempt_right` | never has a hole | the most that was held at one time is more than the room |
| `classes_right` | rounds sizes up to classes, and a free block serves only its own class | all that has to be cut, a new block whenever its class has none free, is more than the room |
| `arena_right` | gets nothing back | all requests together are more than the room |
| `region_right` | **the real one**, [`std::memory::heap`](../../lib/std/memory/README.md#the-heap): pages, classes, and an empty page goes back to all | the pages for the most that each class held at one time are more than there are. A block of more than a page counts as so many of a page. If nobody can move pages, then also: such a block was asked for |

- **`enough`**: turned round, with enough room there is an answer. For the first heap.
- **All of it comes back**, also after `None` (`Back` in `attempt_right`). For the first heap. An arena is different (§8).
- **`served`**: a server gives each request its right answer, or that request needs more than the room *at the start*. For the first heap, and as `region_served` for the real one.
- **`fill_needs`**: `3 * n + 1` is enough for `n` pushes.
- **`load_right`**: what was written is what one reads, whatever was in the block (§7).

The first three heaps are models. The real one is a program in Heather. It hands out words of a list, keeps its own table in that list, and whole programs run on it in the checker: `six_runs` has 3 pages and gets its six numbers, `six_refused` has 2 and gets `None`.

`answer` and the needs are functions of the program. None mentions a machine. Growing takes the new block *before* it gives the old one back, so "it is all there while copying" isn't assumed.

**What it doesn't have:**

- *Bytes.* A block of the real heap has a place in a list of words. That the list is memory, and the place an address, is what the machine code proves for every program.
- *Results that keep memory.* Each answer is copied out. So `served` isn't yet about the server of §2, whose store grows. `lib/std/memory/store` has such a store, proved on the real heap: [a server in 1 MiB](../../lib/std/memory/README.md#a-server-in-1-mib), whose table grows until it answers `busy`. It asks the heap directly and not with `attempt`.
- *An `attempt` in the middle of a program,* and with it the theorem that joins the two files.
- References, vectors in vectors, recursion, and threads. Nothing was compiled.

**As machine code.** `heather build` compiles `Pages::new`, `take` and `give` of the real heap, with a proof about their bytes. [heap_for_c.hthr](../../examples/compiler-sketch/heap_for_c.hthr), [run from C](../../examples/compiler-sketch/heap_for_c.c), gives the same blocks as in the checker, and `the_heap_runs_in_c` tests that. For blocks of 3 words:

| | Instructions |
| --- | --- |
| `take`, with an open page | 178 |
| `give` | 128 |
| both, measured | 22 ns, where `malloc` and `free` of glibc take 9 |

So it is two to three times as slow. Most of it is reading and writing the table again for each block. Making an empty heap of 32 pages takes 27,000 instructions, since each bit is written alone.

**It fits the ownership prototype.** There, memory is numbered blocks of words too, a block is in use or not, and there is always a free one. `new_block` says what our heap's *yes* means in those words: the block wasn't in use, now it is, and no word outside of it has changed. What changes for them is only that the answer can be *no*, and that a new block isn't full of zeros.

## 4. Traps

Each of these looks harmless and can't be had:

```heather
theorem same_answer(try_push: List<A> → A → B, v, x): try_push(v, x) = try_push(v, x) { Refl() }
theorem same_contents(raw: Nat → List<Nat>):          raw(4) = raw(4)                 { Refl() }
theorem same_need(need: … → Nat, xs):                 need(once, xs) = need(twice, xs) { Refl() }
```

1. **`try_push(v, x)` always gives the same answer.** So whatever may answer yes today and no tomorrow is an argument. That is `h`.
2. **Two new blocks hold the same**, if new memory is a function of its size. So it is no function at all: the block's contents belong to the machine, and the source has no name for them (§7).
3. **`once` and `twice` need the same.** `once` makes a list and uses it two times. `twice` makes two equal lists and holds both. As functions they are equal, by looking. On a machine that does as it is told, the second needs twice as much. So no question about a *function*
   can be "how much memory does it need". It is a question about *code* (§6). In `memory.hthr`, where programs are code, two of them are proved to mean the same and to need 4 and 16 (`same_meaning`, `other_need`).

The third one also closes a door: a condition like `requires need(f, x) <= h.room()` in the source of an ordinary function can't mean what it says.

### May one ask how much is free?

The ownership design found another one: *a heap that one can ask must be lent with `&mut`, or proofs go wrong.* I agree, and tried it on a program that asks, makes a list, and asks again:

| `h.free()` | What one can prove | |
| --- | --- | --- |
| only reads `h` | both answers are the same (`same_free`, by `Refl()`) | false on a machine |
| is lent `&mut h` | nothing. They may differ (`may_differ`: first 9, then 5) | right |

**But `&mut` isn't enough.** Ask, make a list, then take what was said to be free. If the heap's laws say "what `free` promised, the next `take` gives", then one can prove that it works (`still_there`). On the machine the list took some of it in between, and nobody told `h`.

So the heap that everybody shares **has answers and no laws.** `h.free()` can be offered with `&mut`. Its answer is good for choosing, as in "take the large buffer or the small one", and never for a proof. A program has to be right whatever it says.

## 5. Running out: who decides what happens

| | You write | Who it is for | What one knows |
| --- | --- | --- | --- |
| **Say nothing** | `v.push(x)` | nearly everybody | the source's theorem has nothing about memory. The compiled one adds "or it stopped" |
| **Ask once** | `h.attempt(λ => …)` | a server, an editor that opens a large picture, a sort that would like a second buffer | the right answer or `None`, and after `None` nothing has changed |
| **Hold a heap** | `v.push(&mut arena, x)` | who manages memory: arenas, two heaps side by side, a cache | what that heap's laws say |

All three are ordinary functions. The first two need something from the compiler, and the third is a library.

### Which theorems survive

"Right, or it stopped" is weaker than it looks. Its effect depends on the theorem:

- *"What it wrote is right", "it logs before it sends", "it never sends a wrong reply"*: these hold at every moment. A program that stops early has done a beginning of what it should. They survive.
- *"It answers every request", "it finishes"*: these don't. A program that stops at once would satisfy "right, or it stopped".

CakeML's authors say this about their own theorem: a compiler whose programs always run out of memory at once [would satisfy it](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/E43ED3EA740D2DF970067F4E2BB9EF7D/S0956796818000229a.pdf/the-verified-cakeml-compiler-backend.pdf),
and [liveness doesn't carry over](https://cakeml.org/oopsla20.pdf). So ours says two more things:

1. **If it stopped, it needed more than there was.** So a program that stops at once with a gigabyte free isn't a correct translation. What "there was" means is in §10.
2. **`NeverStops`** for programs that must go on. With it, and with what we assume about Linux (§10), the compiled program does everything that the source does.

**`NeverStops(native(f))`** speaks of the compiled code of `f`. It says that outside every `attempt` there is no request and no recursion without a bound, in the routine or in one that it calls.

- `a + b` on numbers without a limit is a request too, unless it is known that they stay small.
- The compiler finds this by looking at the code. So a `push` that is never reached counts, unless a proof has removed it.
- What has a known size and lives as long as `main` is taken *before* `main` begins, and so is the stack. If Linux refuses that, the program says so before it has done anything.

`heather build` lists the places where a program can stop, as `heather check` lists axioms. Who depends on it writes the theorem, and a later change that spoils it is refused.

One thing it doesn't say: `attempt` may answer `None` each time. "It answers `done` to the first thousand" needs a number (§6).

### The rules of `attempt`

```heather
class Memory<H> { enough: &mut H → Bool }                        // is there enough for what comes next?

fn attempt<A, H: Memory>(h: &mut H, f: Unit → A) → Option<A> {
    if h.enough() { Some(f(())) } else { None }
}
```

That is the whole meaning, and in the source it is no special thing. `attempt_says` holds for every heap.

**The compiled code just runs `f`.** If `f` finishes, we say that `enough` was true. If it runs out, we say that it was false. The program knows nothing else about `h`, so it can't notice. (A file works like this too: what one will read is already in the value that one was lent.)

- **Only for a heap of which the source knows nothing.** If a program could see into it, it could prove false things: that `f` took nothing from `h`, or that there is always enough (`took_nothing` and `always_enough`, both by `Refl()`). So `main` is lent its heap as "some `H` with `Memory`". If one writes a heap of one's own, for a test, `attempt` on it is compiled as it stands above, like any function.
- **The piece only reads what is outside it.** What it makes is its own. So it can't change a buffer of its caller in place, send, or write to a file. The check on ownership says this, with the message of §2. Half of it exists: a lambda that changes something lent is refused today.
- **It catches running out of stack too** (§9).
- **It says nothing about why, or how much would have been enough.** `None` could come from any place in `f`. If that matters, use two.
- **It can be inside another.** A piece that wants to ask for itself is lent the heap again: `attempt_with(&mut h, λ h => …)`, with the same theorem.
- **An arena for code that never heard of one:** `let mut a := h.arena(1 << 20);` and then `a.attempt(λ => parse(text))` runs `parse` with everything taken from `a`. This arena is a heap that the source knows nothing about, like `h`. One with a room that one can see is for pushing by hand, and silent code never touches it.

### Changing something in place, and surviving

The ownership design names this as the best argument for effects: *a function that allocates, changes something it was lent, and must survive running out, needs `try_` versions of everything that it calls.* Take a table that is lent, and a library's `insert`, which grows it when it is full:

```heather
h.attempt(λ => table.insert(k, v))                    // refused: `table` is outside
```

**Take first, then change.** All that may ask comes first. What changes the table comes after it, and never asks. There are two forms:

1. **The piece makes new things, and one puts them in after it.** That is `make_room` in §2, and needs only the rule above.
2. *Proposed, not decided:* **the piece changes `t` itself, and nothing in it asks after the first change:**

```heather
h.attempt_change(&mut table, λ table => table.insert(k, v))
```

If memory runs out in the second form, nothing was changed yet. So after a no, everything is as before, exactly as with `attempt`. *Proved* for every list of requests and changes, and for all answers of the heap (`all_or_nothing`). That a routine keeps the order is for the compiler to check, and isn't written.

**What the check looks at.** Each routine asks, changes what it was lent, both in this order, or neither. A change followed by a request is refused, with the line of both:

```text
error: `self.log.push` may ask for memory, and `self.customers` was changed before it, on line 12
  if there is none, that change can't be undone. Take the room before the first change
```

- **Making a table larger is not a change.** Nobody can see its room (question 116). After a no it may be larger than before, with the same rows. So a little less is free than before, and that is the one thing that doesn't come back.
- **A loop that takes and changes in each round is refused,** since the second round asks after the first has changed something. Make it two loops, or one `attempt_change` for each round.
- **The library has to offer both halves.** `table.spot(k)` finds the place of `k`, or takes a free one. `spot.fill(v)` never asks. `insert` is one after the other.

**If that doesn't fit,** since a piece learns what it needs only by changing things, or since a library does both in turns:

- Work on a copy and put it in at the end. Costs memory and time, and is right.
- A heap in one's own hands, with an answer at each step. That is the `try_` way.
- *Later, perhaps:* `h.attempt_on(&mut table, …)` without the rule. If memory runs out, `table` is **whatever it was at that moment**. The heap decides that too, so one knows only that it is a table (*written down* as `attempt_on`). It is right for things that one throws away after a no, such as a cache. It can't be used for types that carry a proof, since halfway the proof may not hold.

With effects, the last one can say more: each place where the program may stop is visible in it, so one can prove what holds there. §11 has a program where that matters.

### How "ran out" is compiled

Two ways, and I'd take the first:

- **A second way to return.** After a call that may run out there is one test, or one jump that is never taken. The way back gives back what this routine holds, as its normal end does. It is ordinary code, and the compiler already has [routines with several ways to return](compiler-design.md#19-open-questions). It
  costs a little code for each call. [One page](ran-out.md) follows a small routine through it, with today's bytes.
- **A jump to the `attempt`,** which frees everything that was taken since. That is less code, but the heap must know "since", and every proof about a call has to know that the call may never come back.

**Which heap a silent `push` uses** is one hidden argument, a pointer in a register. Outside any `attempt` it is the main heap.

A function that is exported to C and may run out returns a status, as for an `Option`.

## 6. How much is enough

**The need belongs to the code, and there are two halves.** The program's half is the list of requests: `took 4, took 12, gave 4, …`. It depends on the values, and can be computed by running the code in Heather. The heap's half makes a number of it:

| Heap | What the list costs | True for |
| --- | --- | --- |
| gives freed memory out again, and never has a hole | the most that was held at one time (`need`) | blocks of a single size. And large blocks of whole pages, since each can get a stretch of addresses of its own. Holes between those cost nothing |
| sizes in classes | a new block whenever its class has none free (`cost`). For each class that comes to the most that was held at one time | small blocks |
| arena | all requests together (`taken`) | an arena |

For the program that fills a vector with 6 elements, throws it away and fills another, these are 16, 24 (classes of 8, 16, 24, …) and 32. All three are *proved* by running them.

**"It held more than there was" isn't true for every allocator.** One that keeps blocks where they are can be full of holes. Even the best one can need about `½ · log₂` of the largest size times as much as is in use ([Cohen and Petrank](https://csaws.cs.technion.ac.il/~erez/Papers/compaction-pldi13.pdf), who give Robson's bound).
Appel and Naumann proved a `malloc` correct and [gave up on one number](https://www.cs.princeton.edu/~appel/papers/memmgr.pdf) for this reason. They count per class. So:

> The heap that we build decides which number is true. I'd take **classes for small blocks and whole pages for large ones**.

**Classes have a trap of their own,** *proved* as `stays_with_class`. What was cut for a class stays with it. A vector of 6 fits into 24. After two small ones were there and are gone, it doesn't fit any more, though all the memory is free again. For a server this would mean that the thousandth request has less room than the first. So a page whose blocks are all free has to go back to where every class can get it.
**The heap of step 3 does that,** and `served` holds for it. Its number, for a new heap (`region_enough`):

> For each class, the most blocks that were held at one time, rounded up to whole pages. All of these together, and the pages of the table.

It counts as if all classes had their most at the same moment. So it is always enough and sometimes too much: 14 numbers in a vector count as 3 pages, and 2 will do, since the first is empty again when the last is asked for (`page_comes_back`).

**A run that got through says nothing about another one.** A program that leaves out a block that nobody uses can be refused where it wasn't before, because the others lie together in another way ([an example that runs](ran-out.md#a-box-that-nobody-uses)). Only the number can't grow. So a promise about memory is always a promise about the number.

**Code that asks for itself** gets a list that depends on the answers. One counts as if each answer were yes. That is enough for the theorem: until the first no, everything went as on that path, so if there is a no, that path needs more than there is. For one `attempt` in the middle: what is held at that moment and what the piece needs are together more than the room.

**When does one compute it?** The optimizer changes code. So the need is computed from `code(f)`, the compiler's own form of `f` *before* it is optimized, and each pass proves one more thing: *it never holds more than before*. Then the number doesn't grow (`pages_less`), and a new version of the compiler doesn't break a theorem about need. It isn't the promise that a run which had enough by luck still has enough. Most passes only remove requests. Two can add to the need: sharing a result keeps
it longer, and moving work out of a loop does it even if the loop runs zero times. They may do that with words in registers, and with a request only if the need doesn't grow.

CakeML measures [in the middle of its compiler](https://research.chalmers.se/publication/535760/file/535760_Fulltext.pdf) instead, and says why not at the source: their passes would have to be repeated in the measure.

**What one does with it.** Mostly nothing. For a program that must have enough, one would write:

```heather
theorem enough_for_all(xs: List<u64>, small: len(xs) <= 1000000): needs(code(index), xs) <= 64 * 1024 * 1024 { … }
```

`fill_needs` shows what the proof is: an invariant of the loop, "after `i` pushes the room is at most `2 * i + 2`, and the need so far at most `3 * i + 1`". It took about 60 lines by hand. That is too many. For the library's containers it should be done once, as `push` costs at most 3 per element.

A size is computed without a limit in the meaning. The compiled `n * size` may not fit into 64 bits. Then it is more than there is, and the answer is no.

## 7. What new memory holds

**You don't know.** The answer to "may I have 12?" is in the sketch:

```heather
yes(b: Nat, found: List<Nat>, after: S, size: len(found) = n, …)
```

`found` is just there. No law says anything about it, so no theorem can depend on it. The border that has to be trusted is only the one to Linux, and there too we believe nothing about the contents. The heap above it is our own code.

**But it has no name in the source.** Four types, by what one can know about room:

| Type | Its value | Its memory | Asks |
| --- | --- | --- | --- |
| `List<A>`, a plain buffer | the list | pointer and length | when it is made |
| `Vec<A>` | **the list, and nothing else** | pointer, length, room | when it is full, and in `with_room` and `reserve` |
| `Buffer<A, n>` | a list, with a proof that it has at most `n` | pointer, length, and `n` if it isn't known when compiling | when it is made, with `n`. Never later |
| `Slots<A, n>` | `n` slots, each written with `x` or not written | pointer, and `n` likewise | when it is made |

So whoever gives a block back knows how large it is, and tells the heap. The blocks need no header.

**`Vec`: room that nobody can see.** `Vec::with_room(100)` *is* the empty vector, and `v.reserve(n)` *is* `v`. There is no `v.room()`: two equal vectors could give different answers, so it can't be a function. Lean does the same: `Array.emptyWithCapacity(n)`
[is equal to `#[]`](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean). So `v` can be compared, printed and reasoned about as a list, and how it grows can change without breaking a proof.

**`Buffer`: room that everybody can see.** It is for code that must not ask: `b.push(x, fits)` takes a proof of `len(b) < n`. After `Buffer::new<A, n>()` nothing asks any more, so `NeverStops` sees it at once. Zig came to the same split from the other side: `append(gpa, x)` can fail
and names the allocator, `appendAssumeCapacity(x)` can't and doesn't. Theirs assumes, ours proves.

**`Slots`: memory that is written in any order,** as in a hash table. Its value is a list of `Option<A>`, where `None` means "not written". The machine stores no `None`. It has `n` elements and doesn't know which of them count:

```heather
theorem new_holds(found: List<Nat>): Holds(nothing(len(found)))(found)        // new memory, whatever it is
theorem load_right(…): Holds(slots)(mem) → slot_at(slots)(i) = Some(x) → load(mem)(i) = x
```

- *Reading needs a proof* that the slot was written. Without it there is no call that one could write. So it is impossible, and not undefined.
- *Asking "was it written?"* is fine in a proof. Compiled, it is refused, because nobody remembers. A hash table remembers in marks of its own: one byte for each slot, filled at the start, and a proof in its record that the marks tell the truth. Then finding a mark *is* the proof. The library has this as a type, `Marked<A, n>`.
- *If the elements own memory,* giving back the table means giving back each written one. Only the marks know which. So a type with `Slots` of such elements has to say how it finds them, with a proof that it agrees. `Vec` and `Buffer` say "the first `len`".

**In the library** these are in [lib/std/memory](../../lib/std/memory/README.md), with their theorems and two hash tables on top. `Slots` calls it `s.Written(i)`, and `s.look(i)` is what a proof may ask.
`Table<K, V, homes, room>` has a fixed size and asks once. `HashMap<K, V>` grows. In both, the entries stand in the order of their homes and keys, so where they are doesn't depend on how they got there.

**A list of `n` zeros** is something else: `List::filled(n, 0)` has contents, the same ones each time, and somebody has to write them. New pages from Linux are zero, so a large one can be free. That uses a promise of Linux, with a name of its own: `ZeroPages`.

**Reading the garbage on purpose** isn't offered. It would be possible without trouble in the logic: the heap would *answer* with the bytes, like a file. There is a trick for sparse sets that wants it. But it would also be a way to print what the program had there before, such as a password, and with one of Linux's ways to give pages back (`MADV_FREE`) such a byte
may change between two looks. Question 115.

## 8. Giving it back

**Each block has one owner. It goes back after the last use of the owner, or of a reference into it.** The compiler puts that in; there is nothing to write and nothing to forget. (The ownership design ends an owner with its scope. After the last use is earlier, so less is held at one time. Question 119.)

**"Nothing is lost" is a theorem and not a hope.** For a function: every block that it took is given back, or is part of its result. In the sketch this is `books` in `Good` (all that was taken is given back or still held) and `Back` (at the end nothing is held). Results that keep a block aren't in it yet. It includes the way out through "ran out", where leaks usually are. Zig [tests that place](https://raw.githubusercontent.com/ziglang/zig/0.15.1/lib/std/testing.zig) by letting each allocation fail in turn. Here it is proved for all of them.

**To Linux.** A large block goes back at once. An empty page of small blocks goes back to the heap, which keeps a few and returns the rest. With a fixed room (§10) the heap keeps everything.

**Long chains.** Giving back a tree or a list with a million cells must not need a million frames, or it runs out of stack while freeing. And it can't ask for memory. The way out: a cell that goes back is no longer needed, so the to-do list is written into the cells themselves. Each block has room for one pointer, so the smallest class is 8 bytes. Rust has the plain version, and long lists overflow
the stack there unless one writes the loop by hand.

**Values used twice.** `let t := tree; f(t); g(t)` only reads, and that is free. To *keep* one tree in two places means a copy, or a type `Shared<A>` with a count next to the value. Heather's data has no cycles, so counting gives everything back. That is a library type for later, and never something that the compiler chooses without saying so.

**The wrong heap.** A block has to go back where it came from. Inside an `attempt` this can't go wrong: a piece can't change what is outside, so it can't grow a vector from another heap. Two places are left:

- *Its result.* `let mut v := a.attempt(λ => numbers()); …; v.push(1);` would grow a block of the arena `a` with the main heap.
- *By hand.* `if v.push(&mut a, 1) { v.push(&mut b, 2) } else { false }` with two arenas checks today (`mixed`), and every theorem about its values holds. In [Zig](https://raw.githubusercontent.com/ziglang/zig/0.15.1/lib/std/heap/arena_allocator.zig), freeing in the wrong arena does nothing and says nothing.

Both have one answer: a vector from an arena *lies in* it, and its type says so, as the type of a parser says into which input its slices point. That is the ownership design's notion, and §14 asks for it.

**An arena** gives everything back at its end, and nothing before. So a try that fails has used it up: of 19, one vector fits, and after a larger one was tried it doesn't (`arena_used_up`). `attempt` on an arena should therefore remember where it began, and go back there after a no. Nothing of the piece is alive then. That isn't in the sketch.

**A heap of one's own that isn't an arena** would need `v.give_back(&mut h)`, and a check that nobody forgets it. I'd leave that out until somebody needs it.

## 9. Stack, arrays on it, and constant tables

**The stack is memory with the same question.** The compiler computes what each routine takes. A known depth gives a number that the caller must have ([§14 there](compiler-design.md#recursion)). An unknown depth gives a test at each call, and the answer "no" is the same "ran out": the same way to return, caught by the same `attempt`, counted by the same `NeverStops`. A user
sees one notion and not two.

`needs` has two numbers then. The one for the stack is less stable: how deep the calls go is known early, but the size of each frame only at the end. So calls are counted in the code, and weighed with the frames that the compiler reports. That is how it was done [for CompCert](https://www.cs.yale.edu/homes/qcar/data/veristack-tr.pdf). A new version of the compiler can change this
number.

**Who gives the first stack?** Linux gives each program one that grows when it is touched, up to a limit. If it can't grow, the program is killed without a word. So `main` doesn't run on it. The few instructions before `main` ask Linux for a stack of our own, of the computed size, or of a chosen one (say 8 MiB) if the depth isn't known, with a page below it that may not be touched. A no is then
an ordinary answer, before anything has happened.

**Arrays on the stack** need no word. `let mut line := Buffer::new<u8, 4096>()` has a size that the compiler knows, and `line` doesn't leave the function. So it goes into the frame. Whether it is there or on the heap changes no value, so it is the compiler's choice, like registers. Who relies on it writes `NeverStops`: a buffer in the frame isn't a request, and
one that ended up on the heap would be named. Large ones stay on the heap (say, above 64 KiB), since stack is what runs out first. A frame larger than a page has to touch each page in order, or it could jump over the guard page.

**A constant table is in the file.** `fn crc_table → List<u32> { … }` is closed, so its value is known when compiling. It becomes bytes that may only be read:

- It needs nothing, takes no time, and is there before `main`.
- It is lent for reading, forever. It has no owner, so nobody gives it back.
- *Refused:* `let mut t := crc_table(); t[0] := 1;`. There is no memory of one's own to change. `copy(crc_table())` is, and asks.
- A closed tree or a text works in the same way. Its cells are in the file.

So "lent forever" is a third kind next to "my own" and "lent for this call", and a function that only reads doesn't notice.

## 10. Linux

Linux may promise memory and not have it. It finds out when the page is touched, and then it kills a process. [Its manual](https://man7.org/linux/man-pages/man2/mmap.2.html) says: "By default, any process can be killed at any moment when the system runs out of memory."

**So this is an assumption, with a name:** `Backed`, "memory that Linux gave is there when it is touched". What does one lose if it is false? The program is killed. That is a run which ended early, and it has done a beginning of what it should:

| Theorem | Needs `Backed`? |
| --- | --- |
| whatever holds at every moment | no |
| if it stopped *by itself*, it needed more than there was | no |
| it answers every request, it finishes | yes. And `NeverStops`, and that nobody kills it for another reason |

So most theorems don't mention it, and `heather check` lists it for those that do. It covers the stack too.

**How to make it more likely true,** for who cares: take everything at the start and write to each page. `MAP_POPULATE` alone isn't enough, as the call doesn't fail if it couldn't. `mlock` promises that pages stay. The machine can also be told not to promise too much (`vm.overcommit_memory = 2`). None of these stops a user with `kill`.

**Where the room comes from, and what "there was" means.**

- *(a) On demand.* The heap asks Linux whenever what it has isn't enough. "What there was" is what the heap has from Linux at the moment when Linux refuses. So the theorem says two things: *Linux refused a request, and the need is more than what the heap had.* A program that stops without asking Linux isn't right. How much it will be, nobody knows beforehand. Linux can also refuse because this process has a limit.
- *(b) A fixed room,* taken at the start. Then it is a number, and `enough` applies: with `needs(…) <= room` the program doesn't run out. If Linux says no, it says so before the program has done anything.

**(a) is built and runs** (2026-12-24): [one page with a program](program-memory.md). The heap lies at addresses from 2^36 on, and each time it asks for the bytes right behind those that it has. If Linux says no, it asks for half, down to what is needed. How that goes through the compiler stands in [the compiler's design](compiler-design.md#more-memory-while-the-program-runs), and what is assumed of Linux in the [trust base](../trust-base.md#proofs-about-machine-code-in-libx86thread).

I'd take (a), and let a program ask for (b). Question 113. With (b) the pages are there already, and large blocks have to share them. Either they are moved to addresses side by side, or holes come back into the count. [Question 121](#16-questions-for-minus) is about this, and the heap is written so that they are moved.

**How pages are moved** ([shelves.hthr](../../lib/std/memory/heap/shelves.hthr)). Say 20 pages of the heap are free, and no two of them side by side. A block of 20 pages gets a *place* behind the heap, and Linux moves the free pages there, one after the other. What was at one address is at another then, and no word is copied (`mremap`). When the block is given back, its pages come back to the heap.

```
heap:     [a][.][b][.][c][.] …             . is free
places:                       [.][.][.] …   the same pages, now side by side
```

The places are the program's own memory from the beginning, like the heap. That sounds like a lot: 16 MiB for a heap of 1 MiB. But a page that nobody has written to is only an address, and takes no memory. So a program can write to the same addresses from its first instruction to its last, and nobody has to say what it may do when.

*Is there always another place?* There is a row of places for 2 pages, one for 4, one for 8, and so on, and each row has twice as many pages as the heap. A block gets a place that isn't twice too large. So if all places of a size were taken, their blocks would have as many pages as the heap, and there would be none for another. That is a theorem, [`never_full`](../../lib/std/memory/heap/places.hthr).

**What is assumed for that,** the class `PageCalls`. It has two routines, `move_page` and `fresh_pages`:

> A routine changes the pages that it names, and no others. When it comes back, the program can read and write them.

- *That a page really moves* isn't assumed. No promise says what new memory holds (§7). If Linux refuses, the block is right all the same. It uses the page that is at that address already, so the program takes one page of memory more than its room.
- *A refused call can leave a hole* where the page should go. The kernel does that if it has no memory of its own, or if somebody lowers the program's limits while it runs. Then the routine asks for a new page there. If it can't have one, the program stops with a message. The [issue](../../issues/heap-asks-linux-to-move-pages.md#what-the-heap-relies-on) has the steps.
- *The usual refusal* does no harm: a process has at most 65,530 pieces of address space (`vm.max_map_count`), and Linux counts them before it changes anything. The heap needs about two and a half for each of its pages, so up to some 80 MiB this doesn't happen. A larger heap works too, but may take more memory than its room.
- The assumption can't contradict itself: [pretend.hthr](../../lib/std/memory/heap/pretend.hthr) has two small ones in place of Linux, one that moves pages and one that refuses every call. A heap is right with both.

[`linux_server_right`](../../lib/std/memory/store/fixed.hthr) is the theorem about the server in 1 MiB with this, whatever Linux answers. What the machine's side needs for the two calls is written down for its session in [this issue](../../issues/heap-asks-linux-to-move-pages.md), with [what was tried in C](../../examples/compiler-sketch/shelves.c).

**The theorem about a program,** in the words of [the outside world](../language/outside-world-design.md#7-what-we-assume-about-linux):

> Take any run of the bytes in a system for which the assumptions hold. Then there are things *and a heap*, giving the answers that this run got, so that the program's system calls are a beginning of those that `main` makes with them. The heap's own calls aren't counted, and neither is the message when it stops. If it stopped by itself before `main` ends, then a request outside every `attempt` was refused, or the stack was full, and it needed more than there was.

## 11. Compared with effects

**The question:** should `push` have the type `… → Unit ! Memory`, with handlers that say what happens when there is none? Two agents wrote the same programs, one for each side, and tried to break the other. The effect side is written here as one would like to have it. `memory_effects.hthr` has it as a tree of requests, which today's Heather can express.

### The same five programs

**A hash table that grows**

```heather
// Effects
fn insert(t: &mut Table<K, V>, k: K, v: V) ! Memory { if t.full() { t.grow(); } t.put(k, v); }
theorem (heap, t, k, v): insert(t, k, v) finishes with u → u.get(j) = if j = k { Some(v) } else { t.get(j) }

// Here
fn insert(t: &mut Table<K, V>, k: K, v: V) { if t.full() { t.grow(); } t.put(k, v); }
theorem (t, k, v): let old := t.get(j); t.insert(k, v); t.get(j) = if j = k { Some(v) } else { old }
```

*Effects:* one sees that `insert` can run out. *Here:* the theorem is an equation about `t`, and other proofs can rewrite with it at once. With effects one first proves which plain function the tree computes, and rewrites with that. For pushing a list into a vector that is `push_all_does`, and then "for every heap, right or stopped" follows (`push_all_right`, *proved*). Here that part
belongs to the compiler's theorem.

**Going on with less**

```heather
// Effects
fn sort(xs: &mut List<u64>) ! Memory? { if may_take(len(xs)) as buffer { merge_sort(xs, buffer) } else { heap_sort(xs) } }

// Here
fn sort<H: Memory>(h: &mut H, xs: &mut List<u64>) {
    match h.attempt(λ => merge_sorted(xs)) { Some(ys) => { xs := ys; } None => heap_sort(xs) }
}
theorem (both): sort(xs) = sorted(xs), for every heap
```

*Effects:* `sort` has no parameter that its callers have to pass on. *Here:* the same length and the same proof. *Proved* on both sides as `sort_with_does`: if both ways to sort agree, it doesn't matter what the heap answers.

**A server that must not stop**

```heather
// Effects
fn serve(net, store) ! {} { loop { let r := net.next(); net.send(try { handle(&mut store, r) } else { busy }); } }
theorem: in the type. `! {}` means that nothing is left that could stop it

// Here
fn main(net, h) { loop { let r := net.next(); let reply := store.answer(&mut h, r); net.send(reply); } }     // §2
theorem goes_on: NeverStops(native(main))
```

*Effects:* the promise is in the type, and the mistake is found while checking, without compiling. And `handle(&mut store, r)` may change the store in place and ask while it does. *Here:* a theorem that somebody has to write, and `make_room` has to come before the change.

**Two heaps side by side**

```heather
// Effects
let tree := within(arena(1 << 20)) { parse(text) };              // `parse` never heard of arenas
within(a) { v.push(1) }; within(b) { w.push(2) };                // when they alternate

// Here
let tree := arena.attempt(λ => parse(text));
if v.push(&mut a, 1) { w.push(&mut b, 2) } else { false }
theorem: a full `b` doesn't change what gets into `v`
```

A draw for whole pieces. When they alternate, "the nearest handler" is the wrong idea, and an effect needs a name for each heap. That is a parameter again. *Proved:* with effects, code in an arena costs the outside one number, whatever it does (`arena_need`). Here, whatever the arena answers, everything gets into the list on the main heap (`all_get_in`).

**A callback that allocates**

```heather
// Effects
fn map<A, B, e>(xs: List<A>, f: A → B ! e) → List<B> ! e          // one for all
names.map(λ n => n ++ "!")

// Here
fn map<A, B>(xs: List<A>, f: A → B) → List<B>
names.map(λ n => n ++ "!")                                        // the plain one, nothing to see
h.attempt(λ => names.map(λ n => n ++ "!"))                        // if one wants to know
```

*Here:* shorter for these, and `map` keeps the theorems that it has. Only a callback that looks at the answer for *each element* needs a `map` that passes the heap along. *Effects:* there it is still the one `map`. *Proved:* if the callback computes `g`, then for every heap one gets `map(xs, g)` or a stop (`map_in_right`).

### A sixth program: an import that touches five tables

Those five are small, and in the server one table grows. So here is the kind that I was afraid of. Each row of a file names an order, a customer, a product and a count. A shop has a table for customers, one for products, one for orders, a list of lines, and what was sold of each product. New names are copied from the file. If memory runs out, we stop and say how many rows are in.

**With effects,** one writes it as it comes:

```heather
fn Shop::add(self: &mut Shop, r: &Row) ! Memory {
    let c := self.customers.number(r.customer);         // the number that it has, or a new one
    let p := self.products.number(r.product);
    if p = len(self.sold) { self.sold.push(0); }
    let o := self.orders.number(r.order, c);
    self.lines.push(Line { order: o, product: p, count: r.count });
    self.sold[p] := self.sold[p] + r.count;
}

for r in rows {
    if try { shop.add(r); true } else { false } { got := got + 1; } else { break; }
}
```

It can stop at seven places: three tables and two lists may grow, and two names are copied. **What is in the shop then?** Perhaps a customer without an order. Effects let me say that this is fine, and make me prove it at each of the seven: every line has its order, every order its customer, every product its place in `sold`.

That proof *fails*, at the fifth place: the product is in, and `sold` has no place for it. A report that goes through the products would read past the end. So effects find a mistake here. It is right if `sold` gets its place first. If I want "this row is in, or nothing has changed", effects don't give it. I have to take first there too, or undo by hand.

**Here, with the rule of `attempt`** ("only reads what is outside"), it can be written, and isn't nice:

```heather
struct RoomForRow {
    customers: Option<Table<Text, u32>>,                // a larger one, if it is full
    products: Option<Table<Text, u32>>,
    …                                                   // three more, and the two names
}

match h.attempt(λ => shop.room_for(r)) {
    None => { break; }
    Some(room) => { shop.put(room, r); got := got + 1; }
}
```

A type that only carries room, with a field for each table. If somebody adds a sixth table and forgets it here, then `put` asks for memory outside of the `attempt`, and only `NeverStops` notices.

**Here, with `attempt_change`:**

```heather
fn Shop::add(self: &mut Shop, r: &Row) {
    // Take. If there is none, nothing has changed
    let c := self.customers.spot(r.customer);           // where it is, or a free place and a copy of the name
    let p := self.products.spot(r.product);
    let o := self.orders.spot(r.order);
    let line := self.lines.spot();                      // a free place at the end
    let sum := self.sold.spot_at(p.number());
    // Change. None of these asks
    c.fill();
    p.fill();
    o.fill(c.number());
    line.fill(Line { order: o.number(), product: p.number(), count: r.count });
    sum.add(r.count);
}

for r in rows {
    match h.attempt_change(&mut shop, λ shop => shop.add(r)) { Some(_) => { got := got + 1; } None => { break; } }
}
```

```heather
theorem (for every heap): shop = the shop at the start, with the first `got` rows added
```

*Proved,* with lists in place of tables, and one request for the line and its sum together: as it comes, a no can leave a customer and a product without an order (`half_a_row`). Taking first means the same function (`both_add`) and keeps the rule, which the other doesn't (`only_one`). Then a row is in, or nothing has changed (`row_or_nothing`), and the theorem about the whole import is a few lines (`bring_in_right`).
*Not proved:* `spot`, which holds a free place in five tables at one time. That is the ownership design's to allow (§14, assumption 7).

| | As it comes, with effects | Take first, with `attempt_change` |
| --- | --- | --- |
| Lines in `add` | 6 | 10 |
| After a no | what one proves, at each of 7 places | as before, and nobody proves it for this program |
| A sixth table that is added carelessly | a place more, where the proof may fail | refused, with the line |
| What the library needs | one `number` | `spot` and `fill` as well |
| The caller | needs `! Memory`, or a handler | hears nothing |
| "All rows or none" | undo by hand, or a second shop | a second shop. Taking first for a million rows is no use |

**What I take from it:**

- **It changed the rule, not the answer.** As I had proposed `attempt`, this program needs a type like `RoomForRow`. That was too tight, and `attempt_change` repairs it (question 111).
- **Taking first costs four lines here, and buys the stronger promise.** Whoever wants "the row or nothing" has to do it with effects too.
- **Effects are still better if something halfway is good enough,** and one wants to know exactly what. Also if one can't know what to take before changing something: a graph that finds its next nodes by adding the last ones, or a plugin that edits a document in turns. There I'd use copies, and would envy effects.

I wrote this program myself, so it is one try and no proof that larger ones are comfortable.

### What effects do better

1. **The border of a library.** If `sort` starts to allocate, its type changes, and everybody who calls it hears of it. Here only those hear of it who wrote `NeverStops`.
2. **Changing in place, asking in between, and going on.** One writes it as it comes, and can prove what holds at each place where it may stop. Here one has to take first and change afterwards. That was fine for the import, and isn't for a program that learns what it needs by changing things.
3. **One `map` for every callback,** also those that ask for each element.
4. **The need belongs to the program,** since a program is data. No trap 3.
5. **No `h` to pass along** from `main` to the place that asks. A server has it in a field, so it was short in our programs. In a deep library it won't be.

These are real. For 1 and 2 this design has no full answer. The second is the one that could change my mind.

### Why still not

- **`Memory` would be on nearly everything.** `Cons` takes memory. So do `++`, and `+` on numbers without a limit. Then `map`, `sort` and `a + b` have an effect, and so does a language for mathematics. If those are left out, one needs "or it stopped" as well, and effects come *on top* of this design and not in its place. Koka has effects in every type, and its
  `map` builds a list and says nothing about memory.
- **A second kind of function,** `A → B ! e`, with a second kind of proof, variables for effects, their inference, and a translation that every tactic has to look through. That is a price for all programs.
- **Leaving early isn't safe by itself.** *Proved* (`careless_loses`): code that gives back a buffer of its caller and then runs out is caught by `attempt`, which says "nothing happened". The room went from 10 to 14, and the caller still has the buffer. So for "after a no, all is as before" one needs the rule of §5 ("only reads what is outside") anyway, and with that rule a plain
  function is enough. Without the rule one has to prove what is left, for each place.
- **Handlers can go on twice.** *Proved* (`freed_twice`): a program that gives back what it took leaves 20 as 20. Under a handler that tries both answers it leaves 28, since one block went back twice. One more rule to check.
- **If a program never looks at whether it got memory,** then all it does is compute a result and make a list of requests. That is §6, without a tree.

**What would change my mind:** if "take first, then change" turns out too tight in real programs, or if much of the library has to ask for each element. The import came close to the first: it was too tight, until `attempt_change`. If a real program needs what is halfway, as the graph above does, that would count for effects. Then I'd first try `attempt_on` and heaps by hand, which is how Zig programs do all of it.

## 12. How others do it

| | Who gives it | When there is none | New memory | What I take from it |
| --- | --- | --- | --- | --- |
| **Lean** | runtime | the process ends. The logic doesn't know | never visible | room isn't part of the value |
| **Koka** | runtime | not in the types | never visible | a language with an effect in every type leaves this one out. But [`fip`](https://webspace.science.uu.nl/~swier004/publications/2023-icfp.pdf) marks a function that takes no memory and needs a constant stack, and the compiler checks it. That is close to `NeverStops`, for one function at a time |
| **Zig** | an argument, for each call that may grow | an error that one has to handle | `undefined`, `0xAA` in safe modes | the split `append` and `appendAssumeCapacity`. [They moved](https://ziglang.org/download/0.14.0/release-notes.html) from an allocator in the container to one in the call |
| **Rust** | a type parameter, [stable for `Vec` and `Box` since 1.100](https://raw.githubusercontent.com/rust-lang/rust/master/RELEASES.md) | `push` ends the process, `try_reserve` answers | `MaybeUninit`, undefined if read | that `try_` versions of everything are ["a bunch of duplicate code"](https://raw.githubusercontent.com/rust-lang/rfcs/master/text/2116-alloc-me-maybe.md). The library still has little more than `try_reserve`. Linux's own version has only the kind that may fail |
| **SPARK** | runtime | an exception [outside the analysis](https://docs.adacore.com/spark2014-docs/html/ug/en/usage_scenarios.html) | must be filled | a warning: code that handles it "would be considered unreachable". If the logic says that asking always works, the case where it doesn't is dead code |
| **CompCert** | the model | [never happens](https://raw.githubusercontent.com/AbsInt/CompCert/master/common/Memtype.v): "we are modeling an infinite memory" | one value, "undefined" | a version with a [bound on the stack](https://www.cs.yale.edu/homes/qcar/data/veristack-tr.pdf): count calls in the source, and weigh them with the compiler's frame sizes. That is our two halves |
| **CakeML** | taken once, at the start | the behaviour is a beginning of the right one | | the shape of our theorem, and a [second theorem](https://research.chalmers.se/publication/535760/file/535760_Fulltext.pdf) with a bound, after which nothing is missing |
| **Separation logic with credits** | the proof holds `n` credits | can't happen with enough credits | | [credits for space](https://www.chargueraud.org/research/2022/space_with_gc/space_with_gc.pdf): a push on a stack takes some, a pop gives them back, and the total appears only at the whole program. For time, a push costs a constant amortised. This is how a proof about `needs` should look in a library |
| **Low\*** | explicit | an answer | [a buffer of `option a`](https://raw.githubusercontent.com/FStarLang/FStar/v2024.09.05/ulib/LowStar.UninitializedBuffer.fst), and reading needs a proof | `Slots` |

I found nobody who has all of it: nothing in the source, a proof that stopping means "too little", recovery for plain code, and a way to say "this one never stops". Each part alone exists.

## 13. Decided against

| | Why not |
| --- | --- |
| **Effects** for memory | §11. To be looked at again after step 5 (question 118) |
| **A heap that is found from scope** | Heather finds *proofs* by itself, and [never data](../language/proofs-from-scope-design.md), since with a proof nobody asks which one it was. With a heap that is the whole question. Adding a parameter `arena` to a function would change where its `push` takes memory from, without a change in its body. It also saves little: the `&mut h` in calls, and not the results or the tests |
| **A heap in every signature** | Honest, and Zig lives well with it. But `a + b` and `Cons(x, xs)` take memory, and theorems about lists would all have a heap in them |
| **`try_` versions as the main way** | Everything twice, up to the place that can do something. Each function in the chain gets a test after each call, and a theorem with two cases. After a no in the middle, half of the work is done and somebody has to undo it |
| **A refusal type that can be empty** (`Result<Unit, H.No>`) | Tried. With a heap that never refuses one still writes `let _ :=`, and the same text on another heap loses a real no. A class whose *answer* is its own choice works better: `()` for one that never refuses, a `Bool` for one that may (*proved*, `push_does`) |
| **The vector carries its heap** | Two vectors couldn't share one, since a heap is a value that changes |
| **Laws for the shared heap** ("what fits is given") | §4: *proved, and false on a machine* (`both_works`, `still_there`). Laws are for a heap that silent code can't touch, such as an arena that one pushes into by hand |
| **`need(f, x)` in the source** | Trap 3 |
| **Zeros in all new memory** | Costs time, and hides mistakes: a forgotten write reads as 0. With `Slots` the mistake is an error |
| **A name for unknown contents** | Trap 2 |
| **Running out ends the program, and nothing says so** | What Rust and Lean do. Then a theorem "it answers every request" is simply wrong |
| **A garbage collector** | Ownership says when each block goes back. And a collector's own need would be in every number |

## 14. How it fits the ownership design

**What [that design](../language/ownership-k1-design.md#9-memory-what-this-needs-from-the-other-design) needs from this one:**

| | |
| --- | --- |
| A new block shares nothing with a block in use | **Yes,** part of the contract of a heap (`new_block`) |
| New memory holds something unknown. It may be written and not read | **Yes.** `Slots` is that state, with a proof for reading (`load_right`) |
| Freeing is a change of structure, and spoils what isn't apart | **Yes,** nothing to add |
| If memory runs out in the middle, each owner still holds a proper value | **Yes, up to proofs.** `push` takes the new block before it touches the old one. So at each request every vector is whole. But a type that carries a proof may be halfway through a change |

**Its findings:** a heap that can be asked must be lent with `&mut`: agreed, and it isn't enough (§4). "It stops when memory runs out" is too weak: agreed. "Only right after a refused request" is the first half, and "the need was more than there was" is the second (§5). The need belongs to code: agreed (§6). Its best argument for effects: §5, and the second point of §11.
Its earlier questions 42 and 43 are 110, 111 and 116 here.

**What this one assumes about it.** Each is written so that it can be denied:

1. **Every block has one owner, and the check knows the last use** of the owner and of the references into it, on every path.
2. **A type can say in which owner its blocks lie,** as `Parser(input)` says where its slices point: `Vec<u64>` *in* `a`. Then "the wrong heap" is an ordinary error of ownership, and `a.attempt(…)` can return something that lies in the arena.
3. **At each call, the check knows which owners the routine holds,** so that the compiler can give them back when the call returns by "ran out".
4. **A lambda can be told to only read what is outside.** Also when it takes a thing apart and returns it: `attempt(λ => net.send(hello))` without `&mut` gives a new `net`, and has to be refused too. That design doesn't speak of lambdas yet.
5. **A reference can point into nothing that ends:** `&{} T`, for constants. With places in the type, this needs no new idea.
6. **`self := new` gives the old value back** in that moment, before the function goes on.
7. **Free places in several fields can be held at one time,** as `c`, `p`, `o`, `line` and `sum` in the import of §11, while the tables can still be read, and nothing else can be put in. Each is a reference into one field of `self`.

If 7 can't be had, `attempt_change` works for one table at a time, and the import needs `RoomForRow`. If 2 can't be had, arenas work only for pieces whose answer is copied out. The rest of the design doesn't change.

## 15. The order of work

Each step is useful if the next one never comes.

| | Step | Strong when | Needs |
| --- | --- | --- | --- |
| 1 | **The types:** `Vec`, `Buffer(n)`, `Slots(n)` in `lib/std`, with their meaning and theorems. No compiler | a hash table with marks is written and proved with them | nothing. **Done:** [lib/std/memory](../../lib/std/memory/README.md). [Question 120](#16-questions-for-minus) is about its size |
| 2 | **A second way to return,** "ran out" | a routine calls one that may run out, and both theorems say so | nothing, it turned out: the code has it already. [Written down](ran-out.md), with two questions for the others, and proved for [one program](../../examples/compiler-sketch/ran_out.hthr) |
| 3 | **A heap:** pages, and classes for small blocks, where an empty page goes back to all. Written in Heather and compiled like everything else | it meets the contract `Heap` of the sketch, with real addresses. `classes_right` and `served` hold for it | 2. **Done** for a region that somebody hands to it: [lib/std/memory/heap](../../lib/std/memory/README.md#the-heap). Blocks of more than a page too, with (b) of [question 121](#16-questions-for-minus). More memory from Linux is there too (step 7). The machine code and the proof for the [two calls](../../issues/heap-asks-linux-to-move-pages.md) that move pages are not |
| 4 | **`push` and giving back** | `Vec` grows in a loop. "Right, or it needs more than there is" and "nothing is lost" hold for the bytes | 3, and ownership: assumptions 1, 3 and 6. The routines and their proof [are there](../../lib/std/memory/vec/right.hthr) for lists of up to a page. What is left is that the compiler writes the calls |
| 5 | **`attempt` and `NeverStops`,** with their messages. `attempt_change` too, if it is agreed | the server of §2 compiles, `goes_on` is proved, and its three broken versions are refused with those texts. The import of §11 runs with too little memory and has whole rows, in the form that is agreed by then. One theorem joins the source's `attempt` with the machine's | 4, and ownership: assumption 4, and 7 for `attempt_change` |
| 6 | **The need:** `needs` on the code before the optimizer, "it never holds more than before" for each pass, bounds for the library's containers | `fill_needs` for a real `Vec`, in a few lines. `heather build` prints the list | 4. The optimizer [agrees](ran-out.md#who-has-to-look-at-what): today it keeps every call, so there the line costs nothing |
| 7 | **Programs:** pages and the first stack from Linux, the two calls that move pages, `Backed`, the theorem about `main` | the server runs for a day in 1 MiB, and answers `busy` when it should. [The program and its theorem](../../lib/std/memory/README.md#a-server-in-1-mib) are there, on lists of words | 5, and part G. **One program is through,** with a list that grows, in a fixed room and with memory from Linux. [The page about it](program-memory.md) has the three memories side by side |
| 8 | **Arenas,** two heaps, small arrays in the frame, long chains without stack | a parser that never heard of arenas runs in one | 5, and ownership: assumption 2 |

**What would help with a heap in one's own hands,** and is small: `v.push(&mut a, 1) && w.push(&mut b, 2)` is [refused today](../../issues/lending-after-and-or.md), since the second call may not run. It could be read as the `if` that it is.

**Least tested:** that "ran out" costs as little as I think, and whether "take first, then change" is comfortable in a program of a few thousand lines. The import of §11 is a first answer to the last one, on paper.

## 16. Questions for Minus

**Answered on 2026-12-23,** passed on by the session that coordinates the work: 110 and 112 to 119 as recommended, and `attempt` in its first form for 111. `λ => e` for a function without arguments is agreed too. **Not decided: `attempt_change`,** the second form in 111. Nothing may depend on it until it is.

**110. Does `v.push(x)` say nothing about memory?**

*Agreed on 2026-12-23: (a).*

```heather
fn squares(n: u64) → Vec<u64> { let mut v := Vec::new(); for i in n { v.push(i * i); } v }
```

Choices: (a) Yes. The source has the plain theorem, and the compiled one adds "or it stopped, since it needs more than there is". (b) Each function that may ask is marked, `squares(n) → Vec<u64> asks`, and the mark is checked but isn't a type. (c) Effects.
*Recommended:* (a). (b) shows at the border of a library that something may ask, which (a) doesn't. It would be on most functions, and it could be added later without changing a program's meaning.

**111. Is `h.attempt(λ => …)` the way to go on, with the rule that the piece only reads what is outside?**

*Agreed on 2026-12-23: (a). (d) is open.*

*(d) came after the first version, and I recommend it in place of (a).*

Choices: (a) Yes, and `try_push` only for containers on a heap of one's own. (b) `try_push`, `try_insert` and so on in the whole library, as was once proposed for Rust. (c) `attempt` without the rule: after a no, what the piece was changing is whatever it was at that moment.
(d) As (a), and a second form `h.attempt_change(&mut shop, λ shop => shop.add(r))`: the piece may change `shop`, if nothing in it asks after the first change. *Recommended:* (d). In both forms, after a no everything is as before. The import of §11 shows why (a) alone is too tight. The price is "take first, then change", and a library that offers both halves. (c) can come later as a third form, `attempt_on`, for things that one throws away after a no (§5).

**112. Must a program that may stop say so?**

*Agreed on 2026-12-23: (a).*

Choices: (a) No. `heather build` prints where it can stop, and who cares writes `NeverStops`. (b) Yes: `main` says `may stop`, or it is refused. *Recommended:* (a). Most programs may stop, and a word that is always there isn't read.

**113. Does the main heap ask Linux when it needs more, or take a fixed room at the start?**

*Agreed on 2026-12-23: (a).*

*Again on 2026-12-24,* about the first program, which had memory of its own from its start: "Giving memory at start is useful in some programs as a method, but, why not just as an allocator typeclass? […] we don't want to hackily just assume ahead of time a certain memory allowance, infeasible for practical work even if good as something optional for some specific code." So a fixed room is one instance of the class `Memory`, for programs that choose it. It isn't what a program gets if it says nothing. [One page](program-memory.md) shows the three.

Choices: (a) On demand, and a program can choose a fixed room. On demand the theorem is "it stopped because Linux refused, and it needed more than it had". With a fixed room, `needs(…) <= room` can be proved to be enough. (b) Always fixed. That is what CakeML does. *Recommended:* (a). Most programs don't know a good number.

**114. Is the need computed before the optimizer or after it?**

*Agreed on 2026-12-23: (a).*

Choices: (a) Before, and each pass proves that it never holds more. The number stays true with a new compiler, but is sometimes too large. (b) After: exact, and it may change with each version. *Recommended:* (a). It costs one more line in the theorem of each pass. Sharing results and moving work out of loops would have to leave requests alone, unless the need doesn't grow. For the stack only the depth can be known before, since frames get their size at the end.

*Added on 2026-12-24, and it doesn't change the answer:* "needs no more" has to be about the number, and not about a run. With exactly as much memory as before, a program that asks for less can still be refused ([an example](ran-out.md#a-box-that-nobody-uses)). With as much as the number says, it can't.

**115. May a program look at what it found in new memory?**

*Agreed on 2026-12-23: (a).*

Choices: (a) No. (b) As an answer of the heap: `h.found(n)` gives bytes that nothing is known about. *Recommended:* (a), until somebody has a program that is much faster with (b).

**116. Is `Vec`'s room invisible, with `Buffer(n)` for who needs to see it?**

*Agreed on 2026-12-23: (a).*

```heather
Vec::with_room(100) = Vec::new()                                  // holds by Refl()
```

Choices: (a) Yes. (b) `v.room()` exists, and two vectors with the same elements can be different. *Recommended:* (a). With (b), `v.push(1)` and `v ++ [1]` aren't equal.

**117. Where does a small array go: is that the compiler's choice?**

*Agreed on 2026-12-23: (a).*

`let mut line := Buffer::new<u8, 4096>()`. Choices: (a) Yes. Into the frame if its size is known, it is below a limit, and it doesn't leave the function. (b) A word for it, such as `Buffer::on_stack<u8, 4096>()`, that is refused if it can't be done. *Recommended:* (a). `NeverStops` finds out if it went to the heap.

**118. Do we close the question of effects for memory?**

*Agreed on 2026-12-23: (b), as described.*

Choices: (a) Yes. If they come one day, then for another reason. (b) Leave it open until step 5 has run on a larger program. *Recommended:* (b) in this form: we build steps 1 to 5 without them, and look again if "take first, then change" turns out too tight. Nothing in those steps would be thrown away. The import of §11 didn't change this: it needed a better rule, and no effects. It is one program, on paper.

**119. When does memory go back: after the last use, or at the end of the scope?**

*Agreed on 2026-12-23: (a).*

```heather
let big := read_all(file);
let n := count_lines(big);          // the last use of `big`
long_work(n);
```

Choices: (a) After the last use, so `long_work` has that room. (b) At the closing brace, as in Rust. *Recommended:* (a). Rust waits because giving back can *do* something there, such as opening a lock. Here it only gives memory back, and no value can tell when. The ownership design has (b) today, so this one is for both.

**120. When does a hash table shrink?**

*New, from step 1.*

`HashMap` has room for 3, 6, 12, 24, … entries. With the 13th entry it moves to a table for 24. Now one entry is removed.

- (a) It moves back at once. The size always follows from the number of entries. So two tables with the same entries are the same, and no operation's cost depends on what was done before. This is what is written and proved now.
  A program that adds and removes one entry again and again, just at 12 and 13, moves all of them each time.
- (b) It stays large until the program says `m.shrink()`, as in Rust. No such border, but the size then remembers the largest number there ever was: two tables with the same entries can differ, and going over a table that was large once stays slow.
- (c) It moves back when it is only a quarter full. Moves are rare, as adding many entries pays for them, and the size still remembers a little: the same entries can be in one of two sizes.

*Recommended:* (a). It gives the plainest theorem, `HashMap::ext`. A program that works at a border, or can't afford a move, says how many entries there can be and takes `Table`, which never moves.
A table in one piece can't have everything: if it is always the same for the same entries, it has to move at some border, in both directions.

*Found with the [server in 1 MiB](../../lib/std/memory/README.md#a-server-in-1-mib):* moving back needs memory too, since both tables are there for a moment. So with (a) or (c) a `remove` can be refused when the heap is nearly full, or the table has to stay large then, and its size does depend on the past.
In that server the table only grows. Nobody else wants the memory there, and `remove` always works. It is a table of its own, so nothing is decided by it: for `HashMap`, which programs use without thinking of memory, I still recommend (a).

**121. A program with a fixed room: is that one piece of memory, or a number of pages?**

*New, from step 3. It matters for step 7.*

A server gets 1 MiB. Its hash table grows and asks for 80 KiB. Today's heap says no to every block over 4 KiB, since a block has to lie in one page.

- (a) One piece of memory, and a large block takes pages side by side. It works without an operating system. But there can be holes: 20 pages are free, and no 20 in a row. The number of §6 then has to be several times as large as what is held, for the worst case.
- (b) A number of pages, 256 here. Small blocks come from pages as now. For a large block, Linux moves free pages to addresses side by side (`mremap`). There are plenty of addresses, so there are no holes, and "it held more than there was" stays the truth. The price is a call to Linux for each large block, and one more thing that Linux can refuse: a process may have about 65,000 such pieces. Then the program takes more memory than its room, but goes on. A vector that grows makes few of these calls.

*Recommended:* (b), and (a) later for programs without an operating system. The theorems count pages already, and don't ask where they lie.

*Built with (b) in the meantime, and it can be undone.* Three things came out:

- **Most large blocks need no call.** The heap looks for free pages side by side first, and only moves some if there are none. So (a) is in there too: a heap without a mover (`Alone`) does just that, and its theorem has one more reason to refuse.
- **Everything else stayed as it was.** The contract of a heap didn't change, and `served` holds with the same proof. A block of 700 words counts as two of a page.
- **Moving isn't free.** On Linux 6.18 a page took 3 to 6 µs there and back, so some 80 µs for the 20 pages of the table above. As many new pages from Linux took about 10 µs. So a program with a fixed room pays for that when its free pages lie apart, and otherwise not.

If you choose (a), the mover goes, and with it `away.hthr`, `moves.hthr`, `places.hthr`, `shelves.hthr` and the half of `whole.hthr` that is about it. The search for free pages side by side stays.
