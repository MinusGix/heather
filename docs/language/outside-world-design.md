# Programs and the outside world

Status: **agreed in outline with Minus, 2026-12-22**: programs get *things* and not a world, and used-once is a condition of
compiling and not a kernel rule. `main` is generic too, so there is no `Io` type at the bottom (§7). The details are proposals, above all
callbacks (§8) and the meaning of loops without an end (§9). §11 has the open questions.

**The library is built, 2026-12-24.** [What is built](#13-what-is-built) shows it, with seven programs, the three assumptions about Linux, and what
came out different from the plan. A write says whether it worked, and [§16](#16-a-write-says-whether-it-worked) has the reasons. [What machine code has to give](#14-what-machine-code-has-to-give) is for the thread that compiles `main`.

What is called *proved* in §2 to §9 is in [`world.hthr`](../../examples/compiler-sketch/world.hthr) or [`in_place.hthr`](../../examples/compiler-sketch/in_place.hthr),
the first sketches. Both check without axioms.
Earlier designs ([one `Io` world](effects-capabilities-design.md), [interfaces over it](effects-locality-design.md)) describe the
toolchain before K1.

## 1. In short

**Give a program things, not a world.** A thing is an ordinary value that a function may be lent and may change:

```heather
fn greet<W: Write>(w: &mut W, name: Text) → Result<Unit, Error> {
    w.write(b"Hi ")?;
    w.write(name)
}
```

- `W` can be a terminal, a file, a socket, a buffer in front of one of them, or plain memory in a test.
- `&mut` means: the value goes in, and its new value comes out next to the answer. `greet` is an ordinary function, and so are proofs about it.
- **A theorem says what a program does.** What that means for a file, or for a log, is applied afterwards.
- If the order between two things matters, one value holds both.
- Programs that never end have a meaning too: what one sees at every moment.
- What we believe about Linux is a list of small named assumptions. A theorem names those that it uses.

**The language needs two things for this.** `&mut` is built ([how to use it](../proof-guide.md#lending-with-mut)). What is missing: the compiler has to refuse a program that
copies or loses a file. Everything else is library code.

`Text` is bytes, and `b"Hi "` is one.

## 2. The options

| | What a function looks like | Good | Bad |
| --- | --- | --- | --- |
| **A. One `Io` value** | `Io → Io` | One history. Simple to compile | Every function can do everything |
| **B. Generic in the world** | `fn f<W: Console>(w: W) → W` | Says what it needs | One `W` for everything, so a file and a socket can't be two arguments |
| **C. Things** | `fn f<R: Read, W: Write>(r: &mut R, w: &mut W)` | As B, and separate things are separate | The order between two things isn't visible, unless one asks for it |
| **D. Effects and handlers** | `fn f() → Unit ! {Console}` | Little plumbing | A second kind of function and a second kind of proof |
| **E. A tree of requests** | `fn f() → Program<Unit>` | Easy to compare programs | Programs become data to interpret |
| **F. No contact at all** | `fn step(s: S, input: Text) → (S, Text)` | Simplest to prove | Turns programs inside out |

We take **C**. Files, sockets and terminals are different things, and in a language for proofs that difference should be visible.

**Why not effects?** I looked for something that they do and lending can't. Callbacks have an answer in §8. Generators, async and searching with
backtracking resume a function later or many times, which has nothing to do with files. They fit better as libraries. Passing a logger
along is real plumbing, but then one can see it.

E and F still have uses. The sketch uses a tree (E) to state something about *all* programs.

## 3. How interfaces work

**You write them. Nothing is generated.** There are three parts:

```heather
class Write<W> { write: &mut W → Text → Result<Unit, Error> }          // 1. what one can do

instance Write<Text> { write := λ w t => (Ok(()), w ++ t) }            // 2. how this type does it

class Writes<W: Write> {                                               // 3. what it means
    text: W → Text,
    adds: ∀ w: W, ∀ t: Text, {
        let mut after := w;
        let answer := after.write(t);
        Told(text(after), text(w) ++ t, answer)                        // `Ok`: all of it. `Err`: a beginning
    },
    …
}
```

`write` takes a `W` and returns the new one behind its answer, so its type is `W → Text → Pair<Result<Unit, Error>, W>`. Written without `&mut`, a call gives that pair.

**A `class` is found, a `struct` is given.** That is the only difference between the two words. For `greet(w, name)`, Heather looks
up how a `W` is written to. A struct is an ordinary value that you pass yourself. The sketch gave the meaning as a struct, since one type may have several.
In the library it is a class too: each type had one, and a theorem then says `<W: Writes>` and nothing else.

**When compiled, both disappear.** The compiler makes a `greet` for each `W` that is used, as Rust does. The call to `write` then goes straight to that type's
own function, and may be placed inside.

**A program has one proof, for anything that it can write to.** It says what the thing was given, and what each answer means ([§16](#one-theorem-is-proved-and-the-others-follow)):

```heather
theorem copy_tells<R: Read, W: Write>(from: R, to: W): {
    let was := to;
    let all := (Read::all(from)).fst;
    let copied := copy(&mut from, &mut to);
    Outcome(all.trouble, all.text, was, to, copied)
}
```

Then each kind of thing adds its own meaning once, for all programs:

| The thing | What follows for `copy` |
| --- | --- |
| a text in memory | it is that text |
| a buffer in front of anything | the same, once it is closed (`Buffered::given`) |
| a file, which can fail half way | what arrived is a beginning, and all of it if the answer is `Ok` (`Given::tells`) |
| a log next to a terminal | which came first (`Logged`, §5) |

That is what I like most about this design.

## 4. May things be separate values?

A terminal echoes: what I write changes what I'll read. A disk is shared by all files. So is it a lie to have separate values?

**No, and the reason is what such a value means.** An input isn't "the keyboard". It is *everything that will be read from it in this run*. An output is
everything written to it so far. In any run that really happens, each thing gave certain answers. Write those down, one list per thing. The program can't
tell that run from one where the lists were fixed in advance.

`apart_is_enough` (the program's answer) and `sent_apart` (what each thing was sent) prove this for every program, for any number of things, and for an outside where each answer may depend on
everything that happened before with anyone:

```text
  one outside                                  separate values
  ───────────                                  ───────────────
  write "name?" to the terminal                terminal, output:  "name?", "hi Ada"
  read the terminal  →  "Ada"                  terminal, input:   "Ada"
  read the config    →  "hi"                   config,   input:   "hi"
  write "hi Ada"                               same answer from the program
```

So a theorem that holds for all inputs holds for this run, whatever caused those inputs. An echo is one more way to come by an input.

**This is also how we say that we don't know.** Reading from Linux gives *something*. The theorem quantifies over it, and so it covers bad luck,
other programs and users who type nonsense. Nothing is "undefined". What we do know about the answers is an assumption with a name (§7).

**What gets lost is what relates two things:** which came first, or that one read gives what another wrote. If they are separate, one can't even say it. If you
need to say it, hold both in one value. It is as in Rust: what can't be split isn't split.

## 5. Two things and one order

"Write to the log before you answer" is the usual example. I expected this to be the ugly part. It isn't:

```heather
struct Logged<L, W> {
    log: L,
    out: W,
    order: List<Did>,         // only for proofs, the last one first
}
```

`shop.note(t)` writes to the log and `shop.write(t)` to the other output. Each notes that in `order`. A `Logged` is itself something to write to, so the functions that do
the work know nothing about it:

```heather
fn welcome<L: Write, W: Write>(both: &mut Logged<L, W>, name: Text) {
    both.note(name);
    greet(&mut both, name);
}

theorem log_first<L: Write, W: Write>(both: Logged<L, W>, name: Text): {
    let before := both.order;
    welcome(&mut both, name);
    both.order = [Did::sent(f"Hello, {name}!\n"), Did::logged(name)] ++ before
} { Refl() }
```

The proof is `Refl()`: Heather runs `welcome` and looks. With the two calls swapped, it is refused. [`shop.hthr`](../../examples/world/shop.hthr) proves it for a server at
every moment: nothing is confirmed that isn't in the log. The first list in `order` has every moment in it, since what was done before is the rest of the list.

**So `greet` doesn't change when somebody starts to care about order.** Only the one who cares does. And at run time `order` doesn't exist.

## 6. How the compiler changes things in place

`write(w, "Hi ")` gives a *new* file value. The machine has one file and changes it. When is that the same? This section follows one program through the compiler.
[`in_place.hthr`](../../examples/compiler-sketch/in_place.hthr) has this step, small and proved.

**1. The source.**

```heather
fn greet(w: &mut File, name: Text) {
    w.write("Hi ");
    w.write(name);
}
```

**2. Every value gets a name.** `&mut` disappears here. It meant "comes in, and goes back":

```text
v1 = write(v0, "Hi ")
v2 = write(v1, name)
return v2 in the place of v0
```

This is still an ordinary function. `v0` is the file before, `v1` in between, `v2` after. All three exist, as numbers do in mathematics.

**3. The compiler keeps one list: which name is each real file right now?**

| | file 0 is | the machine does |
| --- | --- | --- |
| at the start | `v0` | |
| `v1 = write(v0, "Hi ")` | `v1` | `append "Hi " to file 0` |
| `v2 = write(v1, name)` | `v2` | `append name to file 0` |
| at the end | `v2`, and `v2` is what has to come back ✓ | |

The machine knows no names. It gets the last column.

**4. A wrong program gets stuck in that list.**

```text
v1 = write(v0, "a")        file 0 is v1
v2 = write(v0, "b")        which file is v0?  None any more.   → refused: used_up(v0)
```

```text
v1 = write(v0, "a")        file 0 is v1
return v0                  but file 0 is v1                     → refused: lost(v1)
```

The second is the function that writes and doesn't say so. Both refusals name the value, so the message can point at the line that used it first.

**5. What is proved,** once, for all programs that aren't refused:

> Run the machine's orders on the real files. Afterwards, each file holds exactly the value that the function returns for it.

The proof is built together with the orders. For each line it uses one small fact: *no other file changes*. The list itself needs no trust. A wrong entry
can't be given a proof.

**So this is what "used once" is:** the question "which file is `v0`?" has an answer when it is asked. No type is linear, and the kernel knows nothing about it. In a proof, `v0`, `v1` and `v2` can be used as
often as you like.

**What the small example leaves out:**

- *Memory works the same way.* For a buffer, "file 0" is a block of memory, and `xs[i] := x` is a store instead of a system call.
- *Calls.* A function with `&mut` promises: this place holds `x` when I start, and what I return for `x` when I'm done. So the caller moves on by one name, as for `write`.
- *Branches and loops.* Both arms must leave each place with the same name, and a round must leave it as the next round expects it.
- *Parts.* Two slices of one buffer are two places if they don't overlap. Often the compiler sees that. If not, you prove it.
- *Reading* doesn't use a value up. Many may read, as long as nobody changes it meanwhile.

**If it is refused,** you have two choices: restructure, or write `copy`. The compiler never copies by itself. So this style doesn't cost you clones that you don't see. All of this is
[part E of the compiler](../native/compiler-design.md#13-ownership).

**What `&mut` adds.** The compiler could find all this inside one function without it. `&mut` is for the border between functions: the caller sees what may change, and theorems about the caller
know what doesn't. It isn't a reference. It can't be stored, and nothing in Heather has an address. [Mutable value semantics](https://arxiv.org/abs/2106.12678) is the
name for this elsewhere.

### Lending a part

`greet(&mut app.out, name)` lends one field. **That works for every record without saying anything.** The other fields aren't touched, so `f(&mut app.log, &mut app.out)` is fine too.
Places that overlap are refused: `app` and `app.log` in one call, or `app.log` twice.

A field that another field says something about can't be lent by itself, as `n` in a record with a proof about `n`. The message names the other field. One lends the whole record then.

*Not built: elements.* This could go further than Rust, since what counts is a proof that two parts are apart: `&mut xs[i]` and `&mut xs[j]` are fine if you know `i ≠ j`.
[The issue](../../issues/lending-in-k1.md) says what it needs.

*Not built either: a type with its own rule.* Only a type that keeps something *about* its parts has to say more. `Logged` (§5) must note each write in `order`. If one could take `b.out` out and put it back, the note would be missing. So such a type
replaces the usual way for its fields. That is rare, and only its author sees it. Today nothing stops a program from lending `b.out`.

### Keeping the order

**Inside one thing, order is part of the function's value.** `v2` is made from `v1`. A compiler that swaps the two writes computes another value, and can't be proved correct.

**Between two separate things there is no such link.** The function's value is the same in either order, so a proof about the function can't protect it.
`Logged` repairs exactly this: the second write needs the `order` that the first one made. The link is there again, although the program never sees it.

So the compiler keeps the order of the source as a matter of habit. If you need a *theorem* about it, hold both.

## 7. What we assume about Linux

**There is no `Io` type, at the bottom either.** `main` is generic like everything else:

```heather
fn main<R: Read, D: Files<R>, O: Write, E: Write>(args: List<Text>, out: &mut O, errors: &mut E, disk: &mut D) → Result<u8, Error> { … }
```

The names of its parameters say what it gets (`args`, `input`, `out`, `errors`, `disk`, `clock`), and its answer is the exit status. The target says what the types are and which system calls their operations become. In Heather they stay unknown types. The compiler's theorem, still to be proved, would be:

> Take any run of the bytes in a system for which the assumptions hold, and any number `n`. Then there are things, giving the answers that this run got, so that
> the first `n` system calls of the run are the first `n` that `main` makes with them.

A list of calls and answers appears in that statement. It is part of the statement, and nothing that a program can name.

**Assumptions are small and have names.** One class has a call, and says nothing about its answer. Another says what we believe:

```heather
class Send<F> {
    send: &mut F → Text → Answer<u64>,      // `did(n)`: it took n bytes. Or a signal came first, or it failed
    …
}

class TakesPart<F: Send> {                  // if it says that it took `n` bytes, it took the first `n`
    sent: F → Text,
    took: ∀ file: F, ∀ t: Text, Took(sent, file, t, F.send(file, t)),
}
```

There are three, all in [`linux.hthr`](../../lib/std/world/linux.hthr):

| Assumption | What it says |
| --- | --- |
| `TakesPart` | If `write` says that it took `n` bytes, then the first `n` of those that it was given are now at the end of the output. If it says anything else, it took nothing |
| `Gives` | The bytes that `read` gives are the next ones of the input. No bytes mean the end. A signal loses none |
| `Renames` | `rename` puts the whole new file in the place of the old one, or does nothing. The other calls leave all names alone. This includes that nobody else writes to these names meanwhile |

A theorem names those that it uses, as in `copy_on_linux<R: Gives, F: TakesPart, D: Renames<F>>`. What `ask` answers needs none of them: it holds for whatever was typed.

**What isn't in the list is checked, or not claimed:**

- *A count that can't be true*, such as 100 bytes taken of 12, is noticed (`Error::impossible`). It costs one comparison.
- *A clock that goes back* is held at the last time (`Forward`). [§13](#13-what-is-built) has the rest about time.
- *What a file has in it* is never assumed. `Open` says that a name gives a file or a reason why not, and nothing more. The sketch proves that one can't have more by accident:
  `not_everywhere` gives a disk where someone else always writes last.
- *That input ends*, and that signals do, looks like an assumption, since the classes have a number that gets smaller. It isn't one. The theorem above speaks of the first `n` calls, and for those one can take
  things that end after the run's answers so far.

For a program that Linux started, there is also [what it gives a new program](#14-what-machine-code-has-to-give) (point 5), and that it leaves the program alone and answers its calls (point 3).

`heather check` should list what a theorem assumes, as it does for axioms. The [trust base](../trust-base.md) has to say which ones the tests
compare with a real kernel.

### Specific when you want it

Being generic is a choice for each function. One can also ask for more:

```heather
fn copy<R: Read, W: Write>(from: &mut R, to: &mut W)          // anything
fn watch<L: Linux>(os: &mut L, folder: Path)                  // only Linux has this
```

`Linux` is a class that combines others: `class Linux<L> extends Files<L>, Clock<L>, Inotify<L>`. Such a bundle is for comfort. It doesn't add assumptions that aren't in
its parts. A function for Linux still works in a test, with a pretended `L`.

### What can happen below us

Linux can do things that we don't see. They are of different kinds, and need different answers:

| What happens | What we do |
| --- | --- |
| We don't know what a call will answer | The theorem holds for every answer. Nothing to assume |
| Someone changes a file between two of our calls | The same. The next answer is one more that we don't know |
| Linux answers something impossible, such as 5000 bytes read into 4096 | The code checks it, which costs one comparison. Then it needn't be assumed |
| The power fails while a file is replaced | The text is on the disk before the name stands for it (`sync`, then `rename`). So the name has the old text or the new one, but which one isn't promised |
| A write "worked", but the power fails before it is on the disk | `write` never claimed that. It says that Linux took the text. "On the disk" is another statement, for `sync` |
| Something changes our memory: a debugger, a bug in Linux, a broken chip | Nobody can check that. It is an assumption, it is in the list, and if it is false the theorem says nothing |

So there are two rules. **What can be checked is checked, and not assumed. What can't be checked is assumed by name.**

## 8. Functions that take a function

**A plain function, `A → B`, is one as in mathematics.** `sort(xs, less)` may call `less` twice, in any order, or not at all, and nobody can tell. It may
use values from around it: `|n| n + k` is plain. A callback that writes to a file isn't, and is refused here.

**A closure is an ordinary type** (Minus's idea, 2026-12-22, instead of a keyword):

```heather
record Closure<S, A, B> {
    state: S,                       // what it carries
    call: S → A → Pair<B, S>        // what it does, and what it carries afterwards
}

fn map<S, A, B>(xs: List<A>, f: Closure<S, A, B>) → …
```

**For now one writes the record, like any other** (agreed 2026-12-22). There is no inference for closures:

```heather
let step = Closure(state = w, call = |w, name| { let w = greet(w, name); (len(name), w) });
let result = map(names, step);      // the lengths, and w
```

This moves `w` into the closure and gets it back at the end. A shorter way of writing it can come later. It would find `S` from what the body lends, for any record that says how to
make one from a state and a function. It has to follow the [rules for surface forms](../elaborator/small-elaborator-design.md#4-what-a-new-surface-form-must-bring).

**Kinds of closure are properties, and anyone can define one.** Rust has three fixed kinds. Here they are ordinary types about a closure:

| An author asks for | by | |
| --- | --- | --- |
| nothing (Rust's `FnMut`) | `f: Closure<S, A, B>` | |
| one that changes nothing (`Fn`) | `r: Reads(f)`: after each call the state is as before | Then it *is* a plain function: `reading_is_plain` |
| one that can be called once (`FnOnce`) | another record, with `call: S → A → B` | the state is used up |
| one that can be copied | `inst c: Clone<S>` | a constraint on `S` like any other |
| calls that may trade places | `o: AnyOrder(f)` | `neighbours`: `map` leaves the same state in either order. Threads would want this. *Rust can't say it* |

For `|n, x| (x + n, n)`, `Reads` holds by `Refl()`. For a closure that writes to a file it doesn't hold, and the refusal should say which property is missing.

**What is built:** the types and theorems, in the sketch.

**Later: generators.** A function that stops in the middle and goes on later is also a state and a step: `next: S → Option<Pair<Item, S>>`. One can write that by hand too. A short form would build `S`
from the body, as one for closures would. Nothing needs it yet.

## 9. Programs that may never end

**Coinduction is the natural meaning, as you say.** It is simpler than what we had. A run is what one sees while it goes:

```heather
coinductive Run(S) { now: S, later: Run(S) }
```

`while more(s) { body }` always has such a run, whether it ends or not. The state `S` holds the things that were lent. So one sees at every moment what has been written.

**An ordinary loop is one that ends.** `ends_with` proves: if a function obeys the loop's equation, then where the run stops, it has the function's answer. So there
aren't two kinds of loop, only loops with and without a reason to stop:

| | What it is | How one proves something |
| --- | --- | --- |
| with a reason (`decreases`, a `for`, an input that ends) | a function | induction, as always |
| without one | a `Run` | what holds before a round holds after it (`kept`). Then it holds at every moment |

One can say "at every moment" by coinduction (`Always`) or by counting the rounds. `always_at` and `at_always` prove that both say the same.
So the author never has to choose, and tactics can use whichever is easier.

**`cat` on a terminal** (`copying_does`): at every moment, it has written exactly what it has read. The reader needn't promise an end. If it does promise one, `cat` is an
ordinary function.

**Compared with `Partial`**, the earlier choice for this: `Partial` counts steps and shows the result at the end. A run without an end shows nothing. `Run`
shows the state at each step, and that is the part one wants to talk about for a server. So I'd replace `Partial` by `Run` here. The reason for `Partial` stays right: a loop that may not end must
not pretend that it does.

**What it costs:** a function that calls such a loop may not end either, and its type says so. I think that is bearable, because it is nearly always the outermost loop. A
server's round, or the evaluation of one line in a shell, is an ordinary function. *This is the part that I'm least sure of.* The next test is a program with such a loop inside another one.

**Perhaps `Run` isn't needed for most of this** ([question 150](../questions.md)). While building the library I didn't use it once. A server's loop is a `for` over what comes in, and everything that comes in
has an end in Heather. That is no lie, because the theorem about `main` (§7) speaks of the first `n` calls, for every `n`. A server that has run for a year has made some number of calls. Take the input that
gives the answers of that year and then ends: `main` made the same calls with it. So what is proved about the calls
of `main`, for every input that ends, holds at every moment of a run without an end: nothing is confirmed that isn't in the log, and what was written begins what should be written. It says nothing about the exit status, and there is none.

What is left is a loop that only writes, as in `yes | head`. It would need the same for writing: an output that fails after some number of writes. Nobody has written that yet.

**Killed half way** is the same statement. The run was at some moment, and what holds at every moment holds then. One thing is missing: a kill can come between two
writes of one round. So "every moment" must also mean between any two system calls. A theorem about `order` can say that, because each entry is one call.
The compiler's theorem has to be stated per system call too, and not per round.

## 10. Costs

- **You decide what is one thing.** A wrong choice shows late, when you want to say something about order. Then signatures change, though only of those functions
  that care (§5).
- **More parameters.** A record of things (`app.log`, `app.out`) keeps that short.
- **Threads aren't here.** Separate things can go to separate threads, and that is a good start. Sharing needs the memory model, and one thread is all we compile for now.

## 11. The open questions, one by one

**1. What does lending a part mean?** The usual rule works without saying anything, and a type may replace it (§6). *Open:* how one writes the replacement.

**2. How do failures work?** The point is that one can't miss one. `write`, `close` and everything that prints return a `Result`, and so does each piece that is read ([§16](#16-a-write-says-whether-it-worked)).
A call whose answer is thrown away is refused ([`unheard.hthr`](../../examples/world/unheard.hthr)), and `?` hands the trouble on:

```heather
for piece in &mut file {
    out.write(piece?)?;
}
```

A buffer tells it later, at the latest when it is closed. Around `main` that happens by itself, and the exit status can't be 0 then. Dropping a buffer without closing it is refused only by the used-once condition (§6), which isn't built.

**3. What may a program assume about files?** Nothing by default. The list grows only when a theorem needs something (§7).

**4. Callbacks:** §8. One writes the record oneself for now. *Later:* a short form, and how a record says that a lambda can make it. A closure that lends something can't be stored for later, since the loan would never end.

**5. Is a thing without data free?** It should be: its representation is "no registers". It has to be tested inside records, across calls and in generic code.

**6. How do loops without an end compose?** (§9) I'd take `Run` in the type, and decide again when a real program has such a loop inside another one.

**7. Must values for proofs be marked?** I said yes, and **I now think no**. The compiler can see it:

- *Proofs and types* never exist at run time. Their type says so.
- *A reason to stop* stands after `decreases`. That place is only for proofs.
- *A field like `order`* is written, and no program ever reads it. Removing what nobody reads is one of the compiler's usual passes.

A mark would only be a promise: "tell me if some program does read this", since then the list would really be built and grow. That can come later, if somebody misses it.

The programs now ask for one piece at a time. Only proofs look at the list of all pieces.

**8. What is least tested?** Two claims carry the rest. The step of §6 is proved only for code without branches, loops and calls. And the theorem about `main` (§7) is stated and has never been
proved, not even for a tiny program. Both come before more library.

## 12. What to build

1. **String literals.** Done: `"Hi"`, `'é'`, `b"Hi\n"`.
2. **Lending.** Done: `&mut` in parameters, class fields and at calls, in programs and theorems. Callbacks that lend are records one writes. [Elements of a list](../../issues/lending-in-k1.md) are left.
3. **Types that replace the usual way to lend a part** (question 1).
4. **The library.** Done ([§13](#13-what-is-built)): reading, writing, buffers, failures, order, files, time, and what stands around `main`.
5. **`Run` as the meaning of a `while` without a reason to end**, if question 150 leaves anything for it.
6. **The used-once condition**, first as a small check, then as ownership.
7. **`main` and the compiler's theorem**, with `cat` as the first program and one without an end as the second. The Heather side is ready ([`main.hthr`](../../lib/std/world/main.hthr)), and so is the processor's
   (§14, point 3). [§14](#14-what-machine-code-has-to-give) has what is missing between them.

## 13. What is built

[`lib/std/world`](../../lib/std/world), or `import std::world;`. It has three layers. Each has a theorem that uses only the one below:

| | What it speaks of | In |
| --- | --- | --- |
| **What a program sees** | A text that grows, and pieces that come: `Write`, `Read`, `Lines`, `Blocks`, `Files`, `Drafts`, `Terminal`, `Clock`, `Logged` | `write` `read` `copy` `lines` `blocks` `copy_lines` `noted` `number` `files` `drafts` `terminal` `clock` `logged` |
| **What buffers and failures do** | Small writes are collected. After trouble nothing more is written, and it isn't forgotten: `Buffered`, `Input`, `Console` | `write` `paged` `read` `console` |
| **What Linux's calls answer** | It did it, a signal came first, or it failed. It may take or give less than was asked for: `Send`, `Receive`, `Open`, `Rename`, `Tell` | `linux` |

`main` has what stands around a `main`, and `pretend` a Linux for tests, which answers what the test says. All three assumptions hold there, so they don't contradict each other.

**From top to bottom, with [`hgrep`](../../examples/world/hgrep.hthr).** The program is written and proved for any disk and any outputs:

```heather
fn search_all<R: WholeLines, F: Read, D: Files<R> + Folders<F>, O: Write, E: Write>(
    word, alone: Text,
    paths: Paths,
    out: &mut O,
    errors: &mut E,
    disk: &mut D,
) → Result<u8, Error> {
    let mut paths := paths;
    let mut noted := Noted::new(out);
    let whole := each_path(b"hgrep", search(word, alone), &mut disk, &mut paths, &mut noted, &mut errors);
    out := noted.inner;
    if ! whole? { Ok(2) } else if noted.some { Ok(0) } else { Ok(1) }
}
```

`main` takes the word and the names out of its arguments and calls this.

- **[`each_path`](../../lib/std/world/paths.hthr) goes through the files and the folders** ([more](#folders-in-folders)). A program only says what it does with one file.
- **[`each_file`](../../lib/std/world/each_file.hthr) is the same for files alone,** as in `cat`, which gives it `copy_file`. One that can't be read gets a line on the errors, and the others have their turn. `EachFile::gives` says what both outputs were given, for any such program. So `cat` has lost 200 lines, most of them proof, and `hgrep` never had them.
- **[`copy_lines`](../../lib/std/world/copy_lines.hthr) is a `copy` that only takes the lines that fit.** It gives each piece to the search, and `copy_lines::tells` says what comes out. A `Label` says whether the name of the file stands in front of each line, and a line that is printed ends with a newline, also the last one of a file that has none there. `copy` and it are both loops over an input, so they share one theorem, `EachPiece::tells` in [`copy.hthr`](../../lib/std/world/copy.hthr).
- **`R: WholeLines`** is an input whose pieces end where a line ends ([`blocks.hthr`](../../lib/std/world/blocks.hthr)). So the search gets many lines at once and needn't think of half ones. `Blocks::new(input)` makes one of any input, and `ByLines { disk: … }` a disk with such files.
- **The search is a value** that brings its proof along ([`search.hthr`](../../lib/std/text/search.hthr)):

  ```heather
  struct LineSearch {
      fits: Text → Bool,
      // The next line that fits, and what comes after it.
      next: Text → Option<(line: Text, rest: Text)>,
      right: ∀ text: Text, text.fitting(fits) = match next(text) {
          None => [],
          Some((line, rest)) => [line, ..rest.fitting(fits)],
      },
  }
  ```

  [`LineSearch::word(word)`](../../lib/std/text/word_lines.hthr) looks for the word at 64 places in a round, and then for the line around it. [`SearchTable::search`](../../lib/std/text/regex/line_search.hthr) goes through the text with a table of bytes and only stops at a line that fits. The program and its theorems are the same for each of them, and for `LineSearch::plain(fits)`, which tries one line after the other.
- **[`Noted`](../../lib/std/world/noted.hthr)** is an output that remembers whether it was given something. That is what a `grep` says with its status.

`main` for any disk and any outputs has two theorems, `main::gives` and `main::works`. The layers below turn them into a claim about a run of `hgrep WORD NAME... > arrived` on Linux:

```heather
theorem hgrep_promises<I: Fetch, R: WholeLines, F: Read, D: Files<R> + Folders<F>, O: TakesPart, E: Writes>(
    word, name: Text, more: List<Text>, input: I, out: O, errors: E, disk: D,
): {
    let found := Paths::found(disk, waiting([name, ..more]), 0);
    let files := files_of(found);
    let lines := files.flat_map(with_word(word));
    // Each of them with a newline at its end, and behind the name of its file, unless that is the only name.
    let shown := files.flat_map(printed(word, only(name, more)));
    let mut to := File { raw: out };
    let status := run(started([word, name, ..more]), b"hgrep", input, &mut to, &mut errors, &mut disk);
    let arrived := O.sent(to.raw);

    // `with_word(word, file)` are the lines of a file with the word in them, and no others.
    (∀ file: Found, file.trouble = None → ∀ line: Text, line ∈ with_word(word, file) ↔ line ∈ file.text.lines() ∧ line.Has(word))
        ∧ if status = 0 {
            // There are some, and all of them arrived, in the order of the files.
            all_read(found) ∧ lines != [] ∧ arrived = O.sent(out) ++ shown
        } else if status = 1 {
            // Each file was read to its end, and there are none.
            all_read(found) ∧ lines = [] ∧ arrived = O.sent(out)
        } else {
            // Something went wrong: a file or a folder can't be read, or there was no room for the lines. What
            // arrived until then isn't said here.
            ¬(all_read(found) ∧ Takes(File { raw: out }, shown))
        }
}
```

`Paths::found` is what is there when the program looks: the files with these names, those in the folders with these names, and those in the folders in them.

Pieces that end in the middle of a line, short writes, signals and full disks are all covered, and the author of `hgrep` didn't have to think of them. But for one thing: **a program says which status an error has** (`failed` in `Program`). `cat` says 1. For a `grep`, 1 means "not found", so it says 2. Before that was there, `hgrep` on a full disk would have ended with "not found", since only the end of the program sees that the last page doesn't fit.

**The programs**, in [`examples/world`](../../examples/world). `cat`, `wc`, `hgrep` and `copy` have a theorem down to Linux's calls, the others one for anything to read from and write to:

| Program | What is proved |
| --- | --- |
| `cat` | All files that can be read, in order, and a line for each one that can't. If the status is 0, the output has each file to its last byte. And if all can be read and there is room, the status is 0 |
| `wc` | The three numbers are those of the whole file, wherever the pieces are cut |
| `hgrep` | As above |
| `copy` | Whoever opens the name sees the old text or all of the new one, never a part. *Writing over the old file doesn't have that property*, and `writing_over_is_not_safe` proves so |
| `ask` | At any terminal: each question is shown before its answer is typed, the first line that is a number counts, and the reply comes after it. A terminal that went away is an error, and not the end of the input |
| `timed` | The number is the time that the copying took |
| `shop` | Nothing is confirmed that isn't in the log, also if the disk with the log is full |
| `unheard` | *Refused:* it writes and doesn't look whether that worked |

**A terminal is one thing.** With `input` and `out` apart, a program that asks a question had a mistake that nobody could state. `out` has a buffer, so the question stayed there while the program already waited for the answer. The theorem about `ask` was true
all the same, since it spoke of two things and not of their order. Now there is one thing for both:

```heather
fn next_year<T: Terminal>(terminal: &mut T) → Result<Unit, Error> {
    let age := ask_until(&mut terminal, question, number, again)?;
    match age {
        None => Ok(()),
        Some(n) => terminal.write(…),
    }
}
```

- `Terminal` has `write` and `line`. `Talks` says that what was shown and typed is one list (`Said`), so "the question comes before its answer" is a statement about a program (`next_year_says`).
- `Console` makes a terminal of a file that one can read and write. It has a buffer too, and shows it before it waits. **`Screen::all_shown`:** when it waits for a line, all that was said is on the screen, or there was trouble.
- `Someone` is a person for tests, who looks at the screen and answers only when the question is there. With the old mistake they never answer.
- `talk` stands around such a `main`, as `run` does around the others: if the status is 0, all that was said is on the screen (`talk_says`).

What isn't assumed: that a line comes at all, or that the answer was typed after the question was read. Somebody can type ahead.

**What may one rely on with a clock?** On nothing that Linux says, and that is enough:

| | |
| --- | --- |
| *It doesn't go back* | It is what Linux promises for `CLOCK_MONOTONIC`. `Forward` holds the last time with one comparison, so `Forward::later` is a theorem about any clock, and no assumption |
| *How fast it runs* | Nothing. Linux corrects its speed, it stands still while the machine sleeps, and a program can be kept waiting between two calls for any time |
| *What a time means* | Only the difference of two times means something. It counts from some moment, on Linux from about the start of the machine |
| *How it goes with other things* | Nothing. "This took so long" is a claim about a clock and a file, so one thing has to hold both (`Beside`) |

So a program can measure and give up after some time, and its theorem says what it does for each time that it is told. A theorem that says "within a second" can't be proved, and would be false. The date is another clock, which people can set. It isn't there yet.

**What came out different from the plan:**

- **Meanings are classes** and not structs that one passes (§3).
- **Linux's calls are apart from files.** The sketch had one layer. Now `File` makes a write out of `send`, which may take only a part or be interrupted. That is the one place where a program tries again.
- **Replacing a file is a thing of its own** (`Drafts`). Opening a file for writing makes it empty first, so it can't be half written only if the new text goes somewhere else. What a name has held is a list of texts.
- **How long something took is a claim about two things**, a clock and a file. So one thing has to hold both (`Beside`), as for the order of two outputs. A program doesn't notice.
- **A file is given back to the disk that it came from:** `disk.close(file)`. At first a file closed itself, by a function to `Unit`. Such a function says nothing, so no theorem could tell a program that closes its files from one that doesn't, and a compiler could have left the call out ([question 153](../questions.md)).
- **`Run` wasn't needed** ([question 150](../questions.md), §9).
- **`Ignore` and `Undisturbed` aren't there**, since no program asked for them.

**What a compiled program gets** is in `output`, `input` and `disk`: `Output`, `Errors`, `StandardInput` and `StandardDisk`, each with what Linux will answer in it. A program can be written for any of them, `R: Read` or `D: Files<R>`, or name them. `StandardDisk::opens_name` is an example of what can be said there: whatever Linux answers, `disk.open(name)` asks it to open `name`, and for nothing else.

**What isn't there yet:** adding to a file, reading from the middle, folders, `stat`, the environment, the date, waiting, sockets. Without `stat`, `cat` can't refuse an output that is also one of its inputs, as GNU's does.
`disk.close(file)` closes a file, and nothing stops a program from forgetting it. That is for the used-once condition (§6).

**The old models** in `lib/std/sys/os/linux` are built around one `Io` world and trees of requests, on the x86 model that `lib/x86` replaced. Worth keeping when that model goes:

- `calls.hthr`: what each call may answer, down to the range of the error numbers, and that a descriptor is only the low 32 bits of a register. The layer `linux` agrees with it.
- `x86_64/io.hthr`: which registers a call uses and which it destroys. §14 has that.
- `elf64/core.hthr`, `x86_64/image.hthr` and `x86_64/stack_growth.hthr`: how a file is loaded, and how the stack grows. The theorem about `main` starts there.

The rest (`world/`, `trees/`, `x86_64/sim*`, `wp`, `determinism`) says in another way what §4 and `linux` say now, and can go with the old x86 model.

## 14. What machine code has to give

For the thread that owns `lib/native/machine`, for step 7. The issue is [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md).

**1. An operation for a system call.** It takes a number that is known when compiling, up to six words, and perhaps a buffer that Linux may fill. It gives a word, and that buffer with new contents.

| | |
| --- | --- |
| Before | The number is in RAX, the words in RDI, RSI, RDX, **R10**, R8, R9. (A function call has RCX in the fourth place) |
| After | The answer is in RAX. RCX, R11 and all flags can be anything. Every other register is as before |
| Memory | Only the buffer that Linux may fill has changed, and it can hold anything, also after a call that failed |

`Answer::of(rax)` reads the word: from `-4095` to `-1` it is an error, and `-4` a signal. A count is compared with the size of the buffer before anyone uses it.

**2. A meaning.** A call with the same words answers something else each time, so it isn't a function of its arguments. **Proposed:** what the outside will answer is one more argument, a list that has no register.
The operation takes the first answer, and the calls made so far are a list too. A routine then *is* a function of all its arguments, and `Answers` can stay as it is.
If no answer is left, the routine stops there. That is what makes the next point simple.

*Answer from the machine code side (2026-12-24). Built for `write`, as a routine whose code is given and not as an operation ([System calls](../native/compiler-design.md#system-calls)):* **a list without a register fits.** Three things make it so, and one changes:

- *No words.* A type whose values take no words needs no place, so plans, slots and frames stay as they are. The state that the proofs carry gets one field for it, which every instruction but a system call leaves alone.
- *Old values are refused.* Each thing is treated like a buffer, with a version. A call makes a new version, as a store does. Code that uses `out` as it was before the call is refused, as for an old buffer. So the last point of 6 comes with this.
- *One list for each thing*, and not one for all. `out` and `disk` are separate values, so each has its own answers and its own calls so far. A run gives both lists: each call says which thing it belongs to. The order
  between two things isn't in this theorem, which is what section 6 says of them.
- **Changed: when no answer is left, the meaning goes on.** If the routine had no value there, `Answers` would say nothing about such a run, and that is the run of point 3. So the operation gives a fixed answer when the list is empty,
  and `Answers` says: the routine comes back with its value, *or* it is at a system call whose thing has no answer left, and the calls made so far begin those in its value. Lists of calls only grow, so the second half stays true for a
  routine that calls this one.

For example, `out.send_all(b"Hello!\n")` with the answers `[3, -4]`: the run writes `Hello!\n`, then `lo!\n`, a signal comes, and it is at the third call. The value has at least the calls `[Hello!\n, lo!\n, lo!\n, …]`. The two that were made begin
it, and the third is the one that the processor is about to make. Point 3 is then `Answers` for `main` with the first `n` answers of a run.

So `Answers` doesn't stay word for word: it gets the lists before and after, and the second way to finish. Routines without such an argument keep today's statement as a special case.
Two more things for whoever builds on it. The new contents of a buffer come with the answer, and are laid over the old ones, so its length stays. And `SYSCALL` isn't an instruction that a thread runs in `lib/x86/Thread`: the run stops in front of
it and goes on behind it with the answer. That can be said beside `Eventually`, without a change there. The registers are one more `Convention`: R10 in the fourth place, and RCX and R11 not kept.

**The form that we want from `lib/x86/Thread/Outside.hthr`**, for whoever proves the calls of a run. It is `Eventually` with a world beside the thread: `left`, the answers that are still to come for each thing, and
`calls`, those made so far.

```heather
inductive Goes(own: Rights, Q, Stopped: World → Views): World → View → Sort(1) {
    // The thread gets there by itself, and the world stays.
    runs(o, v, h: Eventually(own, λ w => Goes(own, Q, Stopped)(o, w), v)),
    ends(o, v, h: Q(o, v)),
    // It is at SYSCALL, and an answer is left. For every RCX, R11 and flags, it goes on behind the instruction.
    answered(o, v, which: Nat, at_: AtCall(own, v), some: next(o, which) = Some(a), h: (u: Undefined) → Goes(own, Q, Stopped)(after(o, which, v, a), behind(v, a, u))),
    // It is at SYSCALL, and none is left.
    waits(o, v, which: Nat, at_: AtCall(own, v), none: next(o, which) = None, h: Stopped(o, v))
}
```

The names are only a sketch, and it needn't be one inductive type if two are easier. What counts for us:

1. `Eventually` goes in as it is, so that the theorems for each instruction and for calls between routines stay.
2. There is a `then`: if `Q` holds after the first part and the second part starts from there, both go together, with the *same* `Stopped`. That is how code after a system call is joined, and how a routine is called.
3. `Stopped` can be weakened, since a caller knows less about where a callee stopped.
4. An answer is the word in RAX and, for a call that fills a buffer, the bytes of that buffer. `after` writes these bytes and nothing else, and needs that the thread may write there.
5. Which thing a call belongs to is said by the code, and not found out from the number in RDI.

**This is built** (2026-12-24), in [`Proceeds`](../../lib/x86/Thread/Proceeds.hthr). It is called `Proceeds`, since `Goes` is taken in `Machine/Moment`:

```heather
inductive Proceeds(own: Rights, Q: World → Views, Stopped: World → Sort): World → View → Sort(1) {
    // It is there.
    ends(o, v, holds: Q(o, v)),
    // It gets to `K` by itself, and goes on from each view there.
    runs(o, v, K: Views, gets: Eventually(own, K, v), next: (w: View) → K(w) → Proceeds(…, o, w)),
    // It is at SYSCALL. If the thing has an answer left, it goes on with that one.
    asks(o, v, i: About, asks: Linux::Asks(own, v), about: o.numbers.about(request(v)) = i,
        waits: o.thing(i).answers = Nil → Stopped(World::ask(o, i, request(v))),
        next: asks.known.call.returns = true → (a, rest) → o.thing(i).answers = Cons(a, rest) → o.numbers.Free(request(v), a) → (u: Spoilt)
            → Proceeds(…, World::ask(o, i, request(v)), behind(v, asks.known.call, a, u))),
}
```

A `World` gives each thing its answers that are left and what it was asked. Points 1 to 4 are as asked: `Eventually` goes in as it is, `Proceeds::then` joins two parts, `Proceeds::allow` weakens `Stopped`, and
`Fills::lay` writes the answer's bytes into the buffer of the call. What is different:

- **What a call is about follows from the call, and is the same for all programs** (point 5). The code still names the thing `i`, but `about` says it too, and they have to agree. Without that, several lists don't become one history. The
  theorem below has a proof for every choice of lists, and each proof could name another thing for the same call: "the first call is about the input if the list of the input is empty, and about the output otherwise". Then no lists fit the run.
- **Each opened file is a thing of its own**, although Linux gives a number again after `close`: `cat a b` reads both files as number 3. So a `World` also knows which file has which number now (`Numbers`), and an answer to `open` changes that. Files are counted as
  they are opened, and `About` is `process`, `disk`, `clock` or `file(n)`, where 0, 1 and 2 are open from the start. An answer to `open` is a number that no open file has (`Free`), and a program may rely on that.
- **`answered` and `waits` are one rule.** Code doesn't know if there is an answer, so its proof always has both parts.
- **`Stopped` is about the world with this call in it**, and not about the view. So it says "all that was asked, the last call included, begins what `main` asks for", and the request needn't be read off the registers again.
- **Only calls that come back need a `next`.** After `exit_group` there is nothing to prove.
- **Bytes that an answer leaves out are 0**, and not what was in the buffer before. In a run nothing is left out: the answer has all bytes of the buffer, also after an error. But then `receive` in Heather needn't know the old buffer.

A rule for each call makes this short: `Proceeds::writes`, `reads`, `opens`, `closes`, `tells` and `exits` in [`SystemCalls`](../../lib/x86/Thread/SystemCalls.hthr) want the registers and the text, or the buffer, and nothing else. After `read`, `Linux::has_read`
says that the first `n` bytes of the buffer are the text that `receive` gave.

**3. A theorem for a run that isn't over.** `Answers` says what holds when a routine comes back, and `main` may never do that. For every `n`: the first `n` calls of the run are those that the meaning makes with the `n`
answers that it got. `calls_so_far` in [`pretend.hthr`](../../lib/std/world/pretend.hthr) shows the lists for one small program.

*The processor's side is built* (2026-12-24), in `lib/x86/Thread`:

| | |
| --- | --- |
| [`SysCallRuns`](../../lib/x86/Thread/SysCallRuns.hthr) | `SYSCALL` on the full model: it ends in the kernel, with all registers but RCX and R11 and all memory as they were, or in a page fault on its own bytes |
| [`Linux`](../../lib/x86/Thread/Linux.hthr) | One table with a line for each call: its number, the bytes that Linux may fill, and whether it comes back |
| [`Proceeds`](../../lib/x86/Thread/Proceeds.hthr) | **What to prove about a program**, as above: for lists of answers, with nothing about runs or the kernel in it |
| [`SystemCalls`](../../lib/x86/Thread/SystemCalls.hthr) | A rule for each call: `writes`, `reads`, `opens`, `closes`, `tells`, `exits` |
| [`WholeRun`](../../lib/x86/Thread/WholeRun.hthr) | **What follows for a run.** `calls_of_a_program`: a program with `Proceeds` for all lists of answers does, at any time of any run, what `Stopped` says for the answers of this run, and gets to its next call. A `World::Plan` says what a program asks of each thing, and which thing comes last |
| [`Image`](../../lib/x86/Thread/Image.hthr), [`Start`](../../lib/x86/Thread/Start.hthr) | What a program has in memory when it starts, and **the theorem from there**: `Process::follows` for any program, and `Process::follows_plan` for one with a plan |
| [`Outside`](../../lib/x86/Thread/Outside.hthr) | The things of `main` as lists of answers: `Out`, `In`. `World::Owes` is what a proof about a program carries from call to call: what it asked of each thing so far, and what is still to come, are its plan |
| [`Talks`](../../lib/x86/Thread/Talks.hthr), [`Conversation`](../../lib/x86/Thread/Conversation.hthr) | The step in between, about calls and answers in one row. Nobody has to use it |
| [`Hello`](../../lib/x86/Thread/Programs/Hello.hthr) | `out.send(b"Hello!\n")` as a whole program, from the function in Heather down to the calls on the full machine. The 33 bytes of code were written by hand, and make the same two calls on a real Linux |
| [`WriteAll`](../../lib/x86/Thread/Programs/WriteAll.hthr) | `File::send_all` as a program: Linux may take a part of the text, be interrupted, or refuse, and what it asks next depends on that. [`SendAll`](../../lib/x86/Thread/SendAll.hthr) says for the function in Heather which calls it makes with which answers |
| [`Yes`](../../lib/x86/Thread/Programs/Yes.hthr) | A program without an end, which writes `y` in a line again and again. However many calls a run has made, the next one comes, and it is that one |
| [`Pass`](../../lib/x86/Thread/Programs/Pass.hthr) | A small `cat`: `read` into a buffer, `write` from it, and again. It has two things with answers of their own, and a buffer that Linux fills |
| [`Tty`](../../lib/x86/Thread/Tty.hthr) | A terminal as Linux has it, one file to read and write. `Tty::in_turn`: the question is asked before the program waits, also if the terminal takes half of it first |
| [`Ticks`](../../lib/x86/Thread/Ticks.hthr) | The clock. `Timing::words`: after `clock_gettime`, the two words in the buffer are the time that `tell` gives |
| [`thing`](../../lib/std/world/thing.hthr) | `Request`, `Reply` and `Thing`. They are in `std`, since the compiler's language has them as values too |

*How several lists become one history.* A run has calls and answers in one row. `Numbers::about` sorts them, so the answers that a thing gave are a list, and with these lists `Proceeds` follows the run up to the call that has no answer yet. There
`Stopped` holds, for the lists of this run and for **any answers after them** of the other things. So what a thread asks for can't depend on an answer that nobody has given yet, and that is as much of the order between two things as the
meaning of `main` has: `Pass` can't write what it hasn't read. Which of two calls came first when neither needs the other isn't said, with one exception: the end.
Without more, a program that ends at once would fit too, since it has asked each thing for the first part of what `main` asks. So a plan names the thing that comes last, and when that is asked, everything else was asked completely. `Pass::not_at_once` is the test of it.

`Proceeds` for the lists of a run, and not `Talks` for all answers at once: with a longer list the proof starts again at the first view, and nothing says that it takes the same way through the views in between.

Nothing here depends on [question 150](../questions.md). A loop needs no condition that lasts for ever. The proof goes by the answers that are left, also for a program without an end: a loop that asks for something in each round soon has no answer left.

*Assumed of the kernel* (`Heeds`, with the table in `Linux`): if a thread is back from a call, it shows its old view but for RAX, RCX, R11, the flags and the bytes that this call may fill. Nobody promises that it comes back.
A call that Linux starts again by itself, as after a stop and `fg`, counts as one. The thread has no handlers for signals.

*What the compiler has to give for this:* `Proceeds` for the code of `main`, for all lists of answers. From it, `Process::follows_plan` gives the calls of every run. `Proceeds::runs` takes what the compiler proves already, `Eventually` up to the next
`SYSCALL`. `Proceeds::then` puts pieces together.

**4. What each operation of the library becomes:**

| In `linux.hthr` | On x86-64 | |
| --- | --- | --- |
| `Send::send(file, t)` | `write` (1) | |
| `Receive::receive(file)` | `read` (0) into a buffer that is used again | The text is the first `n` bytes, if `n` isn't more than there was room for. Otherwise `Error::impossible` |
| `Open::close(disk, file)` | `close` (3) | Never a second time, whatever it answers: the number may belong to another file by then |
| `Open::open(disk, name)` | `openat` (257) with `AT_FDCWD` and `O_RDONLY \| O_CLOEXEC` | The name needs a zero byte at its end. A name with one inside fails without a call |
| `Rename::create(disk, name)` | `openat` with `O_WRONLY \| O_CREAT \| O_EXCL \| O_CLOEXEC` | A new name in the same folder, and another one if it exists |
| `Rename::sync(disk, file)` | `fsync` (74) | |
| `Rename::rename(disk, file, name)` | `close`, then `renameat` (264) | If that fails, `unlinkat` too |
| `Rename::remove(disk, file)` | `close`, then `unlinkat` (263) | |
| `Tell::tell(clock)` | `clock_gettime` (228) with `CLOCK_MONOTONIC` | It fills 16 bytes |
| the answer of `run` | `exit_group` (231) | |

**5. The start. This is built** (2026-12-24), in [`Start`](../../lib/x86/Thread/Start.hthr). `Process(…, program, command)` says that Linux started this program with this command, and a theorem about a program begins there. The one of `Pass` reads:

```heather
theorem on_machine(…, cat: Process(n, cfg, program, command), …, did: cat.Did(calls, u)): cat.Next(World::Planned(plan), calls, u)
```

In words: `cat` is a process of this program, started with any command, and until `u` it `did` these calls. Then it gets to its next call, and all of them together are what the plan says. Registers and memory aren't in it.

*What Linux gives a new program* is one record, `Linux::Begins`, with a line for each point:

| Assumed | Where it is written down |
| --- | --- |
| The first instruction is the one that the file names | ELF gABI, `e_entry` |
| Every byte of the file's parts is in memory at its address. The program may read them, and run or write those of which the file says so | gABI, `PT_LOAD` and `p_flags` |
| The stack is somewhere else, below 2^47, and isn't code. There is as much of it below RSP as the program needs, up to 8 MiB unless Linux is told otherwise | elf(5), `PT_GNU_STACK`; execve(2); getrlimit(2) |
| RSP is a multiple of 16 | System V ABI for AMD64, 3.4.1 |
| RSP points at the number of words of the command. Then come their addresses and a zero, then the addresses of the settings (the environment) and a zero. At each address is the text, with a zero at its end and none inside. All of this is in the stack from RSP on, so nothing that a program writes below RSP changes it | the same, "Initial Process Stack" |
| `SYSCALL` works: EFER.SCE is on, with a proper address in LSTAR, and FRED is off, which would send it elsewhere (`Switches::calls`) | the same, A.2.1 |
| The files 0, 1 and 2 are open. A file that Linux opens later gets a number that no open file has (`Process.numbers`) | what a shell does, dup2(2); open(2) |

*Not said*, so a program can't rely on it: every other register, the stack below RSP, and what comes after the settings. The ABI says a little more: string instructions go forwards, floating point has its usual modes, and RDX may have a function
to call at the end. That can come into the list when a program needs it.

*What follows from the list* and was an assumption before: what the program may do with each byte of its memory (`Image::rights`), that nothing it can write is code, and that it can't write its constants.

*Can all of it be true?* If not, a theorem about a process would say nothing. [`Started`](../../lib/x86/Thread/Programs/Started.hthr) has a memory for `./hello a bc` where all of it holds, whatever is in the other registers. And a program that writes out its own stack
was started 205 times on Linux 6.18, with up to 500 arguments: RSP, the number, the addresses and the texts were as the list says. That was tried by hand and isn't in the suite.

The first word is the name that the program was started with, which `main` doesn't get. Linux adds an empty one if there is none, since version 5.18. `input`, `out` and `errors` are the descriptors 0, 1 and 2. `disk` and `clock` need no register at all.
A write to a pipe that nobody reads any more ends the process with SIGPIPE. For the theorem that is a run that isn't over. If the program should get an error instead, the start has to ignore that signal (`rt_sigaction`, 13).

*From a file on the disk.* `Image` is what a file says: where to start, and the parts with their addresses and bytes. [`Files`](../../lib/x86/Thread/Programs/Files.hthr) joins this to the format that `heather run` uses (`Elf::read_program` in `lib/native/executable`):

- `Image::of` turns what `Elf::read_program` finds in a file into an image, whose parts come one after another (`program_ordered`).
- What `Linux::Begins` says of a new program is everything that `Elf::Started` says of its file (`Started::of`), if the processor has what the compiler's code uses (`Offered`, which is `cmov` today). So there is one list of assumptions about the start of a program, and a proof by registers and memory can use it as well as one by system calls.
- `Hello::file` and the others are the bytes of whole files, and each is a file of its program (`Hello::is_file`). They are the same bytes as the files that were tried on Linux.

**6. What these programs need from the compiler besides:**

- a part of a buffer without a copy: `drop(t, n)`, for the rest after a short write;
- a buffer with room at its end: `Buffered` holds at most 4096 bytes, by `Buffered::fits`;
- memory that grows, for `Lines`, since a line can have any length ([memory](../native/memory-design.md));
- a piece that `read` gave is gone after the next `read`, as its buffer is used again. What a program keeps of it has to be a copy;
- until ownership is there, a check that no old value of a file is used.

**An order of work that shows something early:** `out.send(b"Hello!\n")` as a whole program, then `File::send_all`, which is a loop with short writes and signals, then `run` with `greet`, then `cat`. By hand the first two and `cat` are done. The compiler does the first two, and a `cat` from its input to its output ([a whole program](../native/compiler-design.md#a-whole-program)). Its theorems have the same form.

**The `cat` that was written by hand is gone.** It had 648 bytes with 3,500 lines of proof about them, and showed that a program with files by name, signals, short writes and a status can be followed down to the machine. The compiler makes `cat` from its source now, and its proof covers the same calls. Of [`Pass`](../../lib/x86/Thread/Programs/Pass.hthr), too, only the code by hand is left that isn't needed any more.

**What is left on this side:**

- *`terminal` for a program that Linux starts.* `Tty` is one file with one number. A program that writes to 1 and reads from 0 has two things, and the theorem about a run doesn't say in what order two things were asked. If 0 and 1 are to be one thing,
  `Numbers::start` has to say so for such a program ([question 154](../questions.md)). A run has its calls in one row, so nothing is missing from the assumptions.
- *The other calls of the table in point 4*: `fsync`, `renameat`, `unlinkat` and an `openat` that writes are `Request::other` still, and belong to `process`. `copy` needs them.

## 15. Many requests at once

Minus, 2026-12-24: "How will we handle io_uring in due time, new api?"

Today each call waits for its answer. With `io_uring` a program puts many requests in a queue that it shares with Linux, and takes the answers from a second queue, in whatever order they come. That saves a switch into Linux for each call, and one thread can wait for many things.

There are three levels, and most programs need only the first two. What the manual says here is from `io_uring_setup(2)`, `io_uring_enter(2)` and `io_uring_linked_requests(7)`.

### Programs that do one thing after another keep the API that they have

`Read`, `Write` and `Files` say nothing about how a request gets to Linux. So an instance can use a ring, and what is proved about `cat` with `Files` holds as it is. Three things limit what it can gain:

- **`open` returns the file, so the program waits for it.** To send "open, read, close" in one go, the read has to name a file that isn't open yet. `io_uring` can do that, with a table of files of its own and requests that are linked. But a program that says `disk.open(name)` and then looks at the answer doesn't ask for that. An instance can only guess, and read ahead.
- **Reading ahead can be seen.** For a file on a disk it does no harm. From a terminal or a pipe it takes something that the next program should have got. So only files on a disk may do it.
- **Writes to one file aren't kept in order.** An instance of `Write` has to link them, or have one on the way at a time. A short write breaks the link, and the rest is refused, which is what we want: nothing has a hole in it. That such an error is only known later fits what we have: a write returns nothing, and `finish` says what went wrong.

What does change is the theorem about the machine code, since it speaks of the calls.

### Many files at once: a function, with the theorem of the loop

What most programs want of a ring is this:

```heather
// The same as `Files::found`, with up to `most` files on the way at a time.
fn Ring::found<D: Ring>(disk: &mut D, names: List<Text>, most: Nat) → List<Found>
```

The answers come in any order, and the result is in the order of the names. Its theorem says that it is what one gets one after the other, for every order in which Linux finishes. That is proved once, in the library. `grep -r`, `wc` of many files and a build tool are written with it, and their proofs don't know about the ring.

### Any order: for servers

A program that reacts to whatever comes first needs a new class, since its meaning is another. A sketch:

```heather
// `T` is what the program wants to know again when the answer comes, such as whose request it was.
class Ring<Q, T> {
    // `Some`, if there was no room. Then nothing was sent.
    ask: &mut Q → T → Request → Option<Pair<T, Request>>,
    // One that is finished, whichever it is. `None`, if nothing is on the way.
    next: &mut Q → Option<Pair<T, Reply>>,
}
```

- **`next` says `None` when nothing is on the way.** Without that a program would wait forever, and no theorem would say so. How many are on the way gets less with each `next`, so `for (who, reply) in &mut ring` ends, as `for piece in &mut input` does.
- **`ask` can have no room.** The queue has a fixed length.
- **The program's own `T` comes back, not a number.** `io_uring` carries 64 bits along. The library keeps the table behind them, so that no program can mix up two numbers.
- **Requests and answers hold text and no addresses,** as they do now. A `write` has the text, a `read` says how much, and its answer has what came. Where the bytes lie in the meantime is a matter of the compiled library. There the memory belongs to Linux until the answer is there. That is what [ownership](ownership-k1-design.md) says about a value that was given away. In C this is the usual mistake.
- **Giving up a request is a request too.** Its memory comes back only with the answer. So a ring can't just be dropped: it is closed, and that waits until nothing is on the way.
- **A theorem holds for every order,** as it holds for every answer today. In the model, each thing has its list of answers as now, and one more list says which request is finished next.

### What is assumed of Linux

For each kind of request the same sentence as for the call that waits, and these:

- Each request that was taken is answered once. For reading, writing, opening and closing that is so. It isn't for all: a request can ask for many answers (`multishot`), and sending without a copy (`SEND_ZC`) is answered twice, and only the second gives the memory back. We leave those out until somebody needs them.
- Before its answer is there, Linux writes only to the memory of a request, and reads only that.
- The answer queue changes only while the program waits in a call. That is so with the setting `IORING_SETUP_DEFER_TASKRUN`, since Linux 6.1. The manual calls the setting a hint, so this has to be read in the kernel's source and tried before we assume it.

### What the machine's side needs

**Less than threads.** With the last assumption, and without the setting for a thread of the kernel that polls (`SQPOLL`), Linux looks at the request queue only in `io_uring_enter`, and writes to the answer queue only there. So the queues are plain memory, no store has to be seen in time by anybody else, and one instruction after another is proved as today. Without that assumption it does need what threads need (146 in [the order of work](../infrastructure/parallel-work.md#what-starts-next)).

What is left is the memory of the requests that are on the way. Linux changes it at any time, so the program has no right to it from the call that sends the request to the call that brings the answer. Rights that change at calls are what [the heap needs too](../../issues/heap-asks-linux-to-move-pages.md): [Stretch.hthr](../../lib/x86/Thread/Stretch.hthr) has them for one range that is gone, and shows that everything between two calls is proved as before. For a ring it becomes a list of ranges.

The queues themselves come from `mmap` of the ring, or, since Linux 6.5, lie in memory that the program has already.

**A program always needs the other way as well.** The administrator can switch `io_uring` off (`kernel.io_uring_disabled`), and containers often do. So the first instance of `Ring` is one that does each request at once and with the calls of today. It is also the one for tests, and the first two levels can be built on it before there is any ring.

`async` functions or a small scheduler are ordinary library code on top of this. Whether Heather gets a word for them is a question for then.

## 16. A write says whether it worked

Minus, 2026-12-24: "We don't want panics. Result. Println should give result too." So `write` returns `Result<Unit, Error>`, and so does everything that prints. It is built, in [`std::world`](../../lib/std/world) and all programs of [`examples/world`](../../examples/world). [`write_errors.hthr`](../../examples/compiler-sketch/write_errors.hthr) was the prototype, with `match` where the programs have `?` now.

### What a write promises

```heather
class Writes<W: Write> {
    text: W → Text,
    adds: ∀ w: W, ∀ t: Text, {
        let mut after := w;
        let answer := after.write(t);
        Told(text(after), text(w) ++ t, answer)      // `Ok`: this is all of it. `Err`: a beginning of it
    },
    // Writing nothing always works, and changes nothing.
    nothing: ∀ w: W, W.write(w, b"") = (Ok(()), w),
}
```

- **`Err` says: what is there is a beginning of what should be there.** "It grew by a beginning of `t`" would be more, and false for a buffer. Ten bytes wait there, accepted by an earlier write, and the disk gets full. Then the text is shorter than the program was told.
- **`nothing` is for the good case.** Without it, `cat_joins` needs a condition about `errors`, where nothing is written. A real file keeps this law already: `send_all` makes no call for an empty text.

`Attempt` was the class for writing that may fail. It is `Write` itself now, so one layer is gone, and with it `Careful` and `finish`. They were there to remember a trouble that nobody was told.

**One can't miss an error.** A file wasn't a `Write` for this reason. It is one now, since `out.write(t);` with the answer thrown away is refused today:

```text
error: `write` also gives an answer, which would be lost here. Use it, or write `let _ = …`
```

What still goes through is `let answer := out.write(t);` with nobody looking at `answer` ([the issue](../../issues/defer-and-results-that-nobody-looks-at.md)).

### One theorem is proved, and the others follow

Minus asked whether to split theorems into cases of success and of error, which then compose into a general one. It works better the other way round: the general one is proved, and each case is read off.

| Theorem | It says | Proof |
| --- | --- | --- |
| `cat_gives` | what each output *was given*, and which of the two ended it | along the program |
| `cat_tells` | what each answer means for the texts | read off `cat_gives` |
| `cat_joins` | if all can be read and the output takes it, the texts are there, and the answer is `Ok(true)` | four lines, from `cat_tells` |
| `cat_works` | in that case `errors` is as before, and not only its text | from `cat_gives` |

Whoever calls `cat` doesn't know which case will come. So the proof of a larger program needs all of them, and that is why the general one is the one to prove.

**What programs are put together from is `Given`:**

```heather
// `was` was given `t` in some pieces, and was left alone after the first trouble.
fn Given<W: Write>(was: W, t: Text, out: W, answer: Result<Unit, Error>) → Sort { ∃ pieces: List<Text>, pieces.flatten = t ∧ write_all(was, pieces) = (answer, out) }
```

- `Given::then` puts two parts of a program together, and `Given::stop` leaves out what comes after a trouble. The proof of `cat_gives` is made of these two.
- `Given::tells` says what the text is afterwards, `Given::refused` that an `Err` means there was no room, and `Given::still` that who was given nothing is the same thing as before.
- It needs only `Write`. So it also holds for something whose text nobody can say, such as a buffer that is still open.

A statement about texts alone isn't enough to go on with. After `cat`, a caller who only knows `out.text` can't say whether the next line will fit.

### The `Err` case has to say why

The first sketch said about `Err`: "what arrived is a beginning". A `cat` that does nothing and returns `Err` satisfies that, so nobody can conclude anything for the good case. Now it says that there wasn't room:

```heather
let all := (out: out.text ++ shown, errors: errors.text ++ said);
let room := Takes(out, shown) ∧ Takes(errors, said);

match cat(&mut disk, names, &mut out, &mut errors) {
    Ok(fine) =>
        out.text = all.out
        ∧ errors.text = all.errors
        ∧ fine = files.all(λ file => file.is_whole),
    Err(_) =>
        ¬room
        ∧ Begins(out.text, all.out)
        ∧ Begins(errors.text, all.errors),
}
```

**What does `Takes(out, t)` mean for a real file, where nobody knows beforehand?** It means that writing `t` works, in whatever pieces. No program can compute that, and it isn't there to be computed. What a file will answer is part of its model, so the sentence is true or false.

- *As a condition* it says "if the disk doesn't get full".
- *As `¬Takes(out, t)`* it says: there was a text that it didn't take.
- *In memory it is a theorem* (`in_memory`), for every text. On a concrete example nothing has to be proved, since `Refl()` computes the `Ok`.

It speaks of all ways to cut the text, since a caller doesn't know how `cat` cuts it.

### A buffer tells it later

| | What it returns |
| --- | --- |
| A write that fits into the buffer | `Ok`, though nothing has arrived yet |
| The write that empties it, if that fails | the error, though it may be about an earlier text |
| Every write after that | the same error again. Nothing more is sent |
| `close` | the error, if there was one. `Ok` means that everything arrived |

So the buffer remembers the first trouble, as `bufio.Writer` in Go does. `close` returns the answer *and* what is behind the buffer, since the program goes on with that also after an error.

**`Buffered::given`: nobody outside sees the buffer.** If a program gave `t` to the buffer, then what is behind it was given `t`, with the answer of `close`. And if `close` says `Ok`, no write before it said anything else. With it, what is proved about `cat` for any output holds for the program that `main` runs, too.

**It makes no difference how a program cuts its texts.** A buffer always sends full pages of 4096 bytes. So `write(s ++ t)` is `write(s)` and then `write(t)`: the buffer is the same afterwards, and so is what it sent, call by call (`Buffered::write_append`). A compiled program needs that, since code has no place for a joined text. It has [`Paged`](../../lib/std/world/paged.hthr), a page and how many bytes of it are used, and `Paged::same` says that this is `Buffered`.

There is no theorem about the text of an open buffer any more. What should it be after a failure: what was accepted, or what arrived? It was the first, which is why the failure had to be remembered elsewhere.

### `copy` can fail on two sides

As in the sketch, with `CopyError::reading(why)` and `CopyError::writing(why)`. `cat` has to know which one it was, since it goes on after the first and stops after the second. What the answer means is said once, for everything that reads one thing and writes another:

```heather
fn Outcome<W: Write>(trouble: Option<Error>, shown: Text, was, out: W, answer: Result<Unit, CopyError>) → Sort {
    match answer {
        Ok(_) => trouble = None ∧ Given(was, shown, out, Ok(())),
        Err(CopyError::reading(why)) => trouble = Some(why) ∧ Given(was, shown, out, Ok(())),
        Err(CopyError::writing(why)) => Given(was, shown, out, Err(why)),
    }
}
```

`?` in a function that returns `Error` needs a way from `CopyError` to `Error`. In Rust that is `From`. Here `.map_err(CopyError::error)?` is enough until several programs ask for more.

**Reading** has the same form. A piece is a `Result<Text, Error>`, and after an error nothing comes. So `for piece in &mut file { out.write(piece?)?; }` is the whole loop. `Read::all` is what came out in the end, `Reading { text, trouble }`, and theorems speak of that.

### The second program: `grep`

`copy_lines::tells` is `Outcome(read.trouble, filter(read.lines(), search.fits).flatten(), was, to, copied)`. Its proof was the one of `copy` with an `if` in it, until both became uses of one theorem about loops over an input, `EachPiece::tells`. So the form isn't only for `cat`. Where it gets in the way:

- **A last line that breaks off.** The file gives `or`, and then an error. Is that a line? The statement asks, and without the question one wouldn't have noticed. No, says Minus (question 159), since nobody knows how it would have gone on, and a program that acts on lines would act on half of one. So `Reading::lines` looks at the trouble. A last line without a newline in a file that ends well is a line, as today.
- **`match` in the statement or a name for it?** `cat_tells` is read best with the `match` in it. Three programs with the same three cases are read best with `Outcome`. A name pays off from the second program on.
- **Two outputs make the `Err` case of `cat_gives` long:** one was refused something, and the other was given a beginning. With three outputs it would be three such cases. `cat_tells` doesn't have this problem, since `¬room` doesn't say which one it was. If a program has more than two, one thing that holds them all is better (§5).

### `main`

`main` returns `Result<u8, Error>`. What stands around it:

- **`Ok(status)`:** the output is closed. If that worked, the status is `status`.
- **`Err(why)`, or a trouble that only `close` tells:** `cat: no space left` on `errors`, and the status that the program gives to errors (`failed`, mostly 1). The name is the one that the program was started with (question 158).
- **If `errors` can't be written to either,** the status is all that is left.
- **`cat big | head -1`:** Linux ends `cat` with a signal when nobody reads any more, before `write` can return anything. That stays, since a message there would only be in the way. If whoever started `cat` switched the signal off, `write` returns an error like any other.

**Status 0 says that all of it arrived** (`status_says`), for any program, and so does every other status but `failed`. **The other direction holds too** (`status_is`): if `main` says `Ok(0)` and the output takes what it was given, the status is 0. For `cat` both are proved down to Linux's calls, `cat_on_linux` and `cat_on_linux_works`. Without the second one, a `cat` that always ends with 1 would do.

One difference to GNU's `cat`: if the line on `errors` can't be written, ours stops with `Err`, as in the sketch. GNU's goes on with the other files. Who wants that writes `let _ := errors.write(…);`.

### What came out different

| | |
| --- | --- |
| Gone | `Attempt`, `Attempts`, `Careful`, `finish` |
| Meant to go, and still there | `Fetch` and `Input`: a file says "nothing more" with an empty piece, and `Input` turns that into the end. Programs don't see them, since they ask for a `Read` |
| Another name | `Takes` of Linux is `TakesPart`, since `Takes(out, t)` says now that there is room. The raw call of `Output` is `out.call(t)`, since `out.write(t)` means what it means everywhere |
| New | `Given`, `Began` and `Outcome` for proofs, and `Read::sees_all` for programs that go through an input in pieces: if it doesn't matter where the text is cut, one round is all there is to show. `wc` uses it |

**Around the loops** the work was in three places, and all three are done:

- **`for piece in &mut input` can be left early,** and what wasn't asked for is still in `input` then. Before, a `break` there threw the rest away without a word.
- **`f::loop_eq` is the round of such a loop,** for any input: ask, and go on with what is left. So a theorem about the round is one line (`by ground(copy, copy::loop_eq)`), and an induction over the input has the same cases as the program.
- **The compiler makes code for it.** [`pass.hthr`](../../lib/native/examples/pass.hthr) is the loop above, proved down to the calls of Linux, and `heather build` makes a program of it.

**What is still written by hand:** a name for a loop when it is halfway. `each_file` starts with `fine := true`, and after a bad file the rest runs with `false`. So the induction is about `EachFile::from(fine, …)`, the loop from any `fine` on. That is in the library now, once for all programs that go through files.

### The status for errors

**Question 168: how does a program say which status an error has?** `hgrep` needs it, since 1 means "not found" there, and so do `diff` and `cmp`. *Recommended, and built like this until Minus says otherwise:* a constant beside `main`, and 1 if there is none:

```heather
fn main::failed() → u8 { 2 }
```

It is a name like any other, and in the proofs it is the field `failed` of `Program`. `heather build` looks for it as it looks for `main`. A misspelled `main::fialed() → u8` would silently mean 1, so it is refused, and the message names the one that there is. Functions of `main::` that take something or give another type are the program's own. Two other ways: every error has the status 2 in all programs, but a `cat` says 1 everywhere else. Or `Error` carries a status, and then each place that makes an error has to think of it.

### `hgrep` as a program

`heather build examples/world/hgrep.hthr` makes a file of about 34 KB from the source as it stands, and proves it. It prints what `grep -rF` prints, with the same status, but for three things: a line of more than 16 MiB is an error, `line too long`, names that begin with a dot are left out in folders, and the files come in another order. *Compared:* `lib`, `docs`, `issues` and `crates` for four words, 195,000 lines in all, and these are the same.

- **The page has 16 MiB, and most of it is never touched.** It is memory that Linux gives when it is used, and `LineDisk` asks for at most 64 KiB at a time. So a line may be as long as it likes to be in practice, and an ordinary file takes no more than before.
- **One page is enough** ([`line_disk.hthr`](../../lib/std/world/line_disk.hthr)). The beginning of a line waits at the front of the page, and Linux puts the next bytes behind it: `LinuxDisk::read_into(number, at, most, page)`. So no line is cut, and nothing is joined. *Instead of* a second page for the lines, or memory that grows, which a program that only looks at lines shouldn't need. [`LineDisk::reads`](../../lib/std/world/line_disk_right.hthr) says that nothing is lost: for any answers of Linux, what one reads out of a file is what Linux sent, all of it and in order, or a beginning of it and then a trouble. That is where such code goes wrong, when bytes move inside a buffer.
- **`heather build` lends this disk if `main` asks for `R: WholeLines`.** The program doesn't name it. In the examples the same `main` runs on a list of files.
- **A search is a value in the source, and gone in the program.** The type of what goes through a text carries the search, `Finds(search)`, so that no loop has to keep a function in a register.
- **What calls itself in the library is a loop in the program.** `contains`, `starts_with`, `cut` and `first_line` stand in `std` as one likes to read them. [`native/text.hthr`](../../lib/native/text.hthr) has a loop for each, with the theorem that it is the same, and the reader takes that. `LineSearch::word` finds the word with vector registers first, and then the line around it. That is read as it stands.
- **`match args { [word, name] => … }` is a row of tests** of how many arguments there are. `Form::match_from` says so for whatever is done with a list, and any list that has a length and places will do ([forms.hthr](../../lib/native/forms.hthr)).
- **A line about a file that can't be read, `hgrep: missing: no such file`, needs no place for the text.** `heather build` lends such a `main` an output for errors that gets a text byte by byte, [`InBytes`](../../lib/std/world/in_bytes.hthr). There, to write two joined texts is to write one and then the other, call for call. It's slow, and for a line about an error that's fine.
- **What it prints waits in a page:** 127 calls of Linux for 3 MB, and 6,396 without.

### What is in a folder

`disk.open_folder(name)` gives an input, as `disk.open(name)` does, and it is closed the same way. What comes out of it is a text, too: a row of entries, as Linux writes them. `entries(piece)` goes through that ([folder.hthr](../../lib/std/world/folder.hthr)), and [`ls`](../../examples/world/ls.hthr) prints the names.

- **For a program the call is `read` with another number** (`getdents64`, 217 in place of 0): Linux puts what it has into a buffer and says how many bytes that are. So the compiler's `LinuxCall::fetch` says *what* it fetches, `Contents::data` or `Contents::names`, and one proof covers both, from the registers to the bytes in memory.
- **Signals, errors and the end are those of any input.** `Receive<OpenedFolder>` is all that a folder says about itself.
- **`.` and `..` are among the names.** A program that leaves out hidden names leaves them out, too: `entry.is_hidden()`.

### Folders in folders

`each_path(program, one, disk, paths, out, errors)` does `one` with every file, and goes into every folder ([paths.hthr](../../lib/std/world/paths.hthr)). The paths that wait are one vector of bytes, each with a zero behind it. They are taken from the front, and what is in a folder is added at the end:

```text
lib/·
lib/·lib/a.hthr·lib/std/·lib/c.hthr·
     ↑
```

- **Nothing calls itself, and no folder is open while another one is.** So one page is enough for all of them, and the files in a folder come before those in the folders in it.
- **The loop ends** since the place in the vector only gets larger, and a vector has a largest place. Nothing has to be assumed about the disk, such as that no folder is in itself. Links aren't followed. A path that is too long for Linux gets a line on the errors.
- **A name on the command line may be a file or a folder.** It is taken for a file, and if reading it says "is a directory", it is added once more as a folder. So a file costs nothing more. That also works on disks that don't say what an entry is.
- **What is promised** is [`each_path::gives`](../../lib/std/world/paths_right.hthr). `Paths::found` goes the same way and only looks. The outputs get what the program shows of each file that it finds, in this order, and a line for each file or folder that can't be read. It is a function of the disk, and of what Linux answers when the program asks. If somebody changes the folders in the meantime, it is what the program saw.
- **In a program with a vector, the memory can run out.** Then it says so and has the status 71, and what it printed is a beginning ([program-memory.md](../native/program-memory.md)).

*Not proved:* that a path which is told in a complaint about a folder is the one that was opened. The theorem says that it is what stands at its place in the vector after the entries were added. Nothing writes there, but that isn't a theorem yet.

**A path in a vector is a text without a place.** `paths.path(at, size)` is a list of bytes to a program and to its proofs, and nobody makes that list. No register can hold it either, since a text in a register is an address and a length, and a vector is a block that is only asked for its places. So the compiler has laws for it ([vec_text.hthr](../../lib/native/vec_text.hthr)): how long it is, what stands at `i`, and how it is copied. With these it can be opened, printed, told in a complaint and compared.
The [reader](../../crates/elab-v2-arena/src/tactics/read) takes any text that has such laws. It leaves it as it is written in a `let`, a parameter or a field of a struct. A routine takes texts by their place, so it isn't called with such a one: the function is opened there, and that is code of its own.

**A function that gets a function has a routine for the one that it gets.** `each_path(b"hgrep", search(word, alone), …)` is too large to be written into `start`, and no register can hold `search(word, alone)`. So `heather build` writes a function, an equation and the native code for just this call ([given.rs](../../crates/elab-v2-arena/src/given.rs)):

```heather
fn each_path::for_1(a0: Text, a1_0: Text, a1_1: Text, a2: LineDisk, …) → … { each_path(a0, search(a1_0, a1_1), a2, …) }
theorem each_path::for_1_is(…): each_path(a0, search(a1_0, a1_1), a2, …) = each_path::for_1(a0, a1_0, a1_1, a2, …) { Refl() }
```

*Race* (2026-12-25, best of 15, milliseconds, the four folders above with 6,248 files):

| Word | `hgrep` | `rg -j1` | `rg`, 4 threads | `grep -r` |
| --- | --- | --- | --- | --- |
| `theorem` | 50 | 55 | 25 | 50 |
| `getdents64` | 40 | 44 | 21 | 51 |
| `the ` | 78 | 81 | 27 | 48 |


### The page in front of the output

`fn main(out: &mut impl Write)` gets one, and nothing in the program says so. `heather build` empties it at the end.

- **What is proved for `Buffered` holds for it.** [`Paged::same`](../../lib/std/world/paged.hthr): the same answers and the same calls for what is behind it. `flush_same` says it for the end, and `begins` for the start, since a page of zeros is an empty one.
- **It is two layers.** `Open` has the page, how much of it is used, and what went wrong. The proofs that say something about bytes are about that. `Paged` has only the page, and the two numbers lie behind its first 4,096 bytes. To write is to open it, write and shut it, and `goes_on` says that this makes no difference. *Why:* a program carries what it has in registers through every call and every loop. With five words in place of two, the proof about `hgrep` was too long.
- **`out.write(f"{name}: {n} lines\n")` needs no memory.** For this output, as for the errors, it makes no difference how a text is cut (`Joins` in [parts.hthr](../../lib/std/world/parts.hthr)). So each part goes into the page as it is said, and a number digit by digit.
- **If the page can't be sent at the end,** that is what the program tells, `cat: no space left`, and it has the status for an error, whatever `main` has returned. A `main` without a result can end like that, too. A line about another error can come before it: with a full disk, `cat violets lilies` says first that there are no lilies.
- **`out: &mut Output` has no page.** That is Linux itself, for a program that shows something and waits for an answer.

### What a compiled program has

```heather
fn main(args: List<Text>, out: &mut Output) → Result<Unit, Error> {
    for a in args {
        out.write(a)?;
        out.write(b"\n")?;
    }
    Ok(())
}
```

This is `echo` with one argument on each line, a program of 2883 bytes. With `/dev/full` as its output it writes `echo: no space left` once, and its status is 1. `cat a b c`, with a disk and a line for each file that can't be read, has 4621, and nothing in its source is about machine code. Both are tests in `crates/k1-cli/tests/objects.rs`.

- **There is one way to write,** `out.write(t)`. `Output::call` is the single call of Linux, for whoever wants to see its answer.
- **An `Err` of `main`** is a line on the errors, `cat: no space left`, and the status 1, or what `main::failed()` says. The name is the one that the program was called by, so it is `./cat` if that was typed (question 158).
- **What has no text yet** is written in pieces: `write_number(&mut out, n)` and `write_error(&mut errors, why)` ([`tell`](../../lib/std/world/tell.hthr)). [`writes_number`](../../lib/std/world/tells.hthr) and `writes_error` prove that this gives the output `n.shown` and `why.text`. They hold for any `W: Write`, and `Given::tells` says what is there afterwards.
- **If the memory runs out,** `errors.out_of_memory()` is the ending, with the status 71 (`AllOrOutOfMemory`).
- **One loop can't be left with `return` yet:** one that has an output beside it and [doesn't use it](../../issues/reader-leaves-a-loop-beside-an-output.md).

Is there also a `print`? *Recommended:* only for what isn't a text yet, as `out.print(n)` for a number. For a text it would be a second name for `write`. Minus decides.
