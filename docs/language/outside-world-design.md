# Programs and the outside world

Status: **a proposal for discussion, 2026-12-22.** Nothing here is decided. It asks from the start how a Heather program should
read, write and wait. It weighs the earlier answers ([one `Io` world](effects-capabilities-design.md),
[interfaces over it](effects-locality-design.md), and [a program generic in its world](../native/compiler-design.md)) as
options, and not as rules. What is claimed as *proved* is in [`world.hthr`](../../examples/compiler-sketch/world.hthr), which checks
without axioms.

## 1. The short answer

**Give a program things, not a world.** A thing is an ordinary value that a function may be lent and may change:

```heather
fn greet<W: Write>(w: &mut W, name: Text) {
    w.write("Hi ");
    w.write(name);
}
```

- `W` can be a terminal, a file, a socket, a buffer in front of one of them, or plain memory in a test.
- `&mut` has an old and simple meaning here: the value goes in, and its new value comes out next to the answer. There are no
  references and no effects. A theorem about `greet` is a theorem about an ordinary function.
- No world appears in it. The world is met once, in the compiler's theorem about `main`.
- Where the *order* between two things matters, they are one thing. A terminal that you talk with is one `Console`, and it keeps a history.

**This needs two things from the language.** `&mut` has to come back, because it was lost in the K1 cutover. Ownership has to
stop a program from copying or dropping a file. Everything else is library code.

`Text` is bytes here, and a `String` is written as UTF-8.
The syntax above doesn't check today. The sketch spells it `fn greet<W>(inst to: Write<W>, w: W, name: Text) → W`, which means the same.

## 2. What we ask of an answer

1. A function says what it needs, and works with anything that provides it.
2. It reads like a normal program. It isn't full of plumbing.
3. A proof about it is a proof about a function. There is no second logic.
4. A theorem holds for the real system, where other programs run and calls fail.
5. Nothing can be done twice, lost, or made up.
6. It compiles to system calls with nothing around them.
7. Programs that never end are included.
8. One can test it without an operating system.

## 3. The options

| | What a function looks like | Good | Bad |
| --- | --- | --- | --- |
| **A. One `Io` value** | `Io → Io`, one concrete type | One history. Simple to compile | Every function can do everything. The world is an ordinary value that one can take apart |
| **B. Generic in the world** | `fn f<W: Console>(w: W) → W` | Says what it needs. Opaque, because `W` is unknown | One `W` for everything, so a file and a socket can't be two arguments |
| **C. Things** | `fn f<R: Read, W: Write>(r: &mut R, w: &mut W)` | As B, and each thing is separate. Memory and files are alike | The order between two things isn't visible |
| **D. Effects and handlers** | `fn f() → Unit ! {Console}` | Little plumbing. Callbacks just work | A second kind of function and a second kind of proof. Resuming twice needs copied stacks |
| **E. A tree of requests** (a monad, `ITree`) | `fn f() → Program<Unit>` | Order, endless runs and comparing programs are all easy | Programs become data to interpret. Two languages: with and without `do` |
| **F. No contact at all** | `fn step(s: S, input: Text) → (S, Text)` | Simplest to prove and to test | Turns programs inside out. Somebody has to write the loop |

**These aren't rivals at every level.** F is what the compiled `main` really is. E is how one *states* something about all programs, and
the sketch uses such a tree for that. A is what exists at the bottom, once. The question is what ordinary code should look like, and there
I'd pick C.

### Why not effects

I looked for something that effects do and lending can't.

- *Callbacks* are the strongest case. §6 has an answer for those.
- *Generators, async, search with backtracking* resume a function many times or later. They change control flow, and have nothing to do with
  files. They fit better as libraries over trees (E), each with its own compiler.
- *Passing a logger through ten functions* is real plumbing. Effects hide it. Here it is a parameter, as in Rust or
  [Zig](https://debasishg.github.io/blog/effects/). I think seeing it is worth it.

Against that, each theorem would need a case for effects, forever. [Work on effects as capabilities](https://infoscience.epfl.ch/record/288487)
goes the same way as C: an effect is permission to use a value that you hold.

### Why not one world, generic or not

B was my last proposal. It has one weak point that C repairs: `W` is *everything*. With `cat` from a file to a socket, one `W` must be
both. Then reading `W` may change what was written to `W`, as far as the types say, and each proof has to say that it doesn't. In C they are two
values, and that a write leaves the input alone needs no proof.

## 4. Is it honest to have two values?

That was the reason against C in November: a terminal **echoes**. What I write may change what I'll read. So input and output aren't
independent, and two separate values would be a lie.

**That objection turns out to be wrong.** The sketch proves `apart_is_enough`:

> Take any program, and any single world, where each answer may depend on everything that happened before. That run is
> the same as a run with two separate values: *what will be read*, and *what has been written*.

The input value isn't "what the keyboard is thinking of". It is what this run will read. If a theorem holds for all inputs, it holds
for that one, whatever produced it. So separate values lose no truth. (The proof has one input and one output. Several of each should go the same way,
but that isn't proved yet.)

They do lose two *statements*:

- **Order between them.** "It wrote the question before it read the answer" can't be said with two values.
- **A relation between them.** "What I read is what I wrote" needs something that knows both.

When you need either, use one thing that has both operations and a history. §6 has the example. The choice belongs to the author, function
by function.

## 5. What a thing is

**A value that can't be copied or thrown away.** At run time it holds what it needs. A Linux file holds a descriptor. A buffered one holds
a buffer too. Standard output may hold nothing. So it needn't have size zero, and it can carry data that is particular to a
platform.

**An interface is operations only.** What they *mean* is a second record that only proofs receive:

```heather
class Write<W> { write: W → Text → W }

record Writes<W>(c: Write<W>) {
    text: W → Text,                                          // what has been written so far
    adds: ∀ w t. text(c.write(w, t)) == append(text(w), t)
}
```

So a program can't peek at what was written, since it has no such operation. A proof can. Reading is the mirror image: `coming` is what will still be
read.

**Things are built from things.** The sketch has three, and each is tested on the same `cat`:

| Around any writer | What is proved |
| --- | --- |
| nothing | `cat_copies`: what is read is written, in order, for anything that reads and anything that writes |
| a buffer | `buffered_cat_copies`: the same after a flush. *Nothing new about `cat`* |
| a writer that may fail or stop half way | `try_cat_beginning`, `try_cat_all`: what came out is a beginning, and all of it if no failure is reported. *Nothing new about `cat`* |

The last one surprised me. `Careful<W>` remembers the first failure and writes nothing after it. It carries the proof
"no failure means that nothing is missing" in a field. So `cat` ignores errors, and yet its caller can't get a wrong answer without
being told. For programs that must react at once, an interface whose `write` returns the failure is just as possible.

### Lending

`x: &mut T` in a parameter means: `T` comes in, and `T` goes out beside the answer. The call puts it back in its place.

- `f(&mut os.stdin, &mut os.stdout)` lends two fields. They are different places, so that is fine.
- `f(&mut a, &mut a)` is refused.
- A reference can't be stored or returned. That keeps the meaning simple. Swift and Hylo do the same and call it
  [mutable value semantics](https://arxiv.org/abs/2106.12678).

This is the answer to "using a world twice is troublesome, but returning it is ugly". After the call the old value has no name any more, so there
is nothing to use twice. And nobody writes the return.

The compiler passes a pointer, or a register, or nothing. We had this surface before the cutover, with exactly this meaning
([§24 of its design](sequencing-surface-design.md)).

**Lending isn't enough alone.** A function that *owns* a file could still copy it (`let b = a`) or forget it. Today K1 accepts both. The
theorem would then speak about one of two versions, while both writes really happened. So the compiler must refuse such a program until
[ownership](ownership-design.md) checks it. A small use-once check would do at first.

## 6. The hard cases

**Order matters.** A database writes to its log *before* it answers. That is a statement about one history, so log and connection belong to one thing:

```heather
class Console<W> { write: W → Text → W,  read: W → Pair<Option<Text>, W> }

record Recorded<W>(c: Console<W>) {
    history: W → List<Event>,
    …                                        // each operation adds itself to it
}
```

The sketch proves that an echo server answers each line with that line, after any number of rounds, against someone whose next line depends on
everything said so far. *I haven't tried the log itself.* I expect a thing `Both<A, B>` that holds the two and one history.

**A function that takes a function.** `map(xs, |x| w.write(x))` changes `w` at each call. In pure terms the callback is `S → A → Pair<B, S>`,
where `S` is what it changes:

```heather
fn map_with<A, B, S>(xs: List<A>, f: S → A → Pair<B, S>) → S → Pair<List<B>, S>
```

`map_with_nothing` proves that the usual `map` is the case where `S` is nothing. So a library needs **one** `map`. The elaborator can choose `S`
by looking at what the callback lends: `|x| w.write(x)` lends `w`, so `S` is `W`. Nothing in the signature of `map` mentions
effects. This is where dependent types help a little: `S` is an ordinary argument that is computed and never written. A plain `for` loop
already does it by hand. The elaborator part isn't built.

**A loop until the end of the input.** It needs a reason to stop. `cat` has one: what is still `coming` gets shorter. The program can't see that
value, and only the proof uses it.

**A program that never ends.** There are two kinds.

- *It is waiting for more input*, like `cat` on a terminal. `so_far` proves for programs of this shape: after any number of lines of an endless input, what it has written is a
  beginning of what it would write if the input ended there. So a theorem about inputs that end says what has happened
  at every moment of one that doesn't. The shape in the sketch is a step for each line. It isn't stated yet for every program, and the
  compiler's theorem has to do that.
- *It is a server.* Then it is a step, repeated, and its theorem is about every moment (`server_echoes`).

**Opening a file while running.** `files.open(name)` returns an `Option` with a new thing. What does reading it give? Not "what I
saved there", since another program may have changed it. That assumption is a law of its own, which a theorem has to name if it needs it. *Not tried
in this version.* The open part is what `files` may still say while the file is open.

**Several inputs at once.** With two sockets, which one speaks first isn't known. The arrival order becomes part of what will be read: one
thing `Inbox` gives pairs of (who, what). Clocks and random numbers are the same: things that one reads.

**Threads.** Separate things can go to separate threads, and a shared one can't. That is a good start, and more needs the shared memory
model. We stay with one thread for now.

**A program is killed half way.** Its history is a beginning of the full one. The compiler's theorem should say that once, for all programs.

## 7. Where the world is

`main` receives a record of things, for example `os.stdin`, `os.stdout`, `os.args` and `os.files`. Below it is the compiler's theorem:

> For every system in the model, the bytes make exactly the system calls that `main` asks for, in that order, and stop
> where it stops.

Here the world exists: as a state of the machine and the operating system. By `apart_is_enough`, a user can read that theorem as one
about separate things. What each thing's laws say about Linux is proved once, in its instance. So the answer to "that still includes worlds" is:
yes, one, in one place, and your programs don't mention it.

What stays an assumption is that Linux behaves as the model says. The [trust base](../trust-base.md) has to list it.

## 8. What it costs

- **Generic code has to be specialized**, as in Rust. Otherwise each write is a call through a table. The compiler does that anyway.
- **More parameters.** A function that logs has a log. A record of things (`app.log`, `app.db`) keeps that short.
- **You decide what is one thing.** A wrong choice shows up late, when you want to prove something about order. Changing it changes signatures.
- **The compiler must keep order.** Two writes to separate things may not swap, since outside they aren't separate. A pass that treats
  them as plain values could do exactly that. So operations on things stay in the order of the source, and passes must not copy
  or drop them.

## 9. Compared with what we decided before

- **One concrete `Io`** (November): it stays, as the bottom. Programs no longer name it.
- **"Restricted interfaces are the default"** (November): this is that idea, finished. The new part is that the things may be separate values.
- **Loops over the world mean `Partial`** (Minus, 2026-11-03), and a world whose input ends was rejected then, because it leaves out terminals.
  I'd reopen this. The reason was good for a theorem that only talks about the end. A theorem about every moment covers a terminal too. In
  return, loops stay ordinary functions and proofs stay ordinary inductions. `Partial` remains for a loop that has no reason to
  stop and isn't a server.
- **Interaction trees** remain useful in the compiler, and for comparing two programs.

## 10. What to build

1. **String literals.** Done with this document. `"Hi"`, `'é'` and `b"Hi\n"` work again, given `import std::text::string` or `std::data::bitvec::core`.
2. **Lending in K1**: `&mut` in parameters and at calls, places like `os.stdout`, and methods that change `self`
   ([issue](../../issues/lending-in-k1.md)).
3. **The callback that lends** (§6), on top of that.
4. **A use-once check**, before any of this is compiled.
5. **The library**: `Read`, `Write`, buffers, failures, `Console`, files.
6. **`main` and the compiler's theorem**, with `cat` as the first program.

## 11. Open questions

1. How do two things get *one* history without changing the functions that use only one of them? (`Both<A, B>` in §6.)
2. Does an operation report failure at once or keep it for later? Both work. The library should have one default. I lean to keeping it, since
   forgetting to look can be refused by ownership: a `Careful` has to be finished, and finishing gives the answer.
3. What may a program assume about the file system while others use it?
4. How much of `S` in §6 can the elaborator find? What if a callback lends something that the caller lends too? (It has to be refused.)
5. Is a thing without data really free, also in a record and across calls?
