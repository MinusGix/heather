# Programs and the outside world

Status: **agreed in outline with Minus, 2026-12-22**: programs get *things* and not a world, and used-once is a condition of
compiling and not a kernel rule. `main` is generic too, so there is no `Io` type at the bottom (§7). The details are proposals, above all
callbacks (§8) and the meaning of loops without an end (§9). §11 has the open questions.

What is called *proved* is in [`world.hthr`](../../examples/compiler-sketch/world.hthr) or [`in_place.hthr`](../../examples/compiler-sketch/in_place.hthr). Both check without axioms.
Earlier designs ([one `Io` world](effects-capabilities-design.md), [interfaces over it](effects-locality-design.md)) describe the
toolchain before K1.

## 1. In short

**Give a program things, not a world.** A thing is an ordinary value that a function may be lent and may change:

```heather
fn greet<W: Write>(w: &mut W, name: Text) {
    w.write("Hi ");
    w.write(name);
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

`Text` is bytes here, written `Text()` in the sketch, and a literal is `b"Hi "`. Apart from that, the program above checks today. The sketch has it as `greet`.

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
class Write<W> { write: &mut W → Text → Unit }               // 1. what one can do

inst fn in_memory → Write<Text> { … }                        // 2. how this type does it

record Writes<W>(c: Write<W>) {                              // 3. what it means
    text: W → Text,
    adds: ∀ w t. text(c.write(w, t)) == append(text(w), t)
}
```

`write` takes a `W` and returns the new one, so its type is `W → Text → W`. Written without `&mut`, as in `adds`, a call gives that new value.

**A `class` is found, a `record` is given.** That is the only difference between the two words. For `greet(w, name)`, Heather looks
up how a `W` is written to. A record is an ordinary value that you pass yourself. I use a class for operations, since a type has one obvious way. I
use a record for meanings, since one type may have several.

**When compiled, both disappear.** The compiler makes a `greet` for each `W` that is used, as Rust does. The call to `write` then goes straight to that type's
own function, and may be placed inside.

**Most proofs don't need part 3.** I expected each theorem to ask for the laws of `W`. It is simpler to say *what happens*:

```heather
theorem cat_does(…): cat(r, w).snd == each(from.coming(r), w)
```

"`cat` writes each thing that comes, in order." `each` is a loop of `write`. No law about writing is used, and none is mentioned. Then each kind of thing adds
its meaning once, for all programs:

| The thing | What follows for `cat` |
| --- | --- |
| anything with a text | the text grows by all that came (`each_writes`) |
| a buffer in front of it | the same, after a flush (`buffered_cat`) |
| a writer that can fail half way | what came out is a beginning, and all of it if no failure is reported (`try_cat_all`) |
| a log, next to a socket | all of it was logged, and nothing was sent (`cat_into_log`) |

`cat` has one proof. That is what I like most about this design.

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
record Both<A, B> {
    log: A,
    out: B,
    order: List<Did>          // only for proofs
}
```

There are two ways to write to a `Both`: `on_log` and `on_out`. Each writes to its part and notes that in `order`. The functions that do the work know nothing about
it:

```heather
fn serve(b: &mut Both<A, B>, name: Text) {
    note(&mut b, name, to := on_log());
    greet(&mut b, name, to := on_out());
}

theorem log_first(…): let before = b.order; serve(&mut b, name);
    b.order == [sent(name), sent("Hi "), logged(name), logged("got ")] ++ before { Refl() }
```

(Newest first.) The proof is `Refl()`: Heather runs `serve` and looks. With the two calls swapped, it is refused. `server_logs_first` proves it for a server at
every moment.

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

*Not built either: a type with its own rule.* Only a type that keeps something *about* its parts has to say more. `Both` (§5) must note each write in `order`. If one could take `b.out` out and put it back, the note would be missing. So such a type
replaces the usual way for its fields. That is rare, and only its author sees it. Today nothing stops a program from lending `b.out`.

### Keeping the order

**Inside one thing, order is part of the function's value.** `v2` is made from `v1`. A compiler that swaps the two writes computes another value, and can't be proved correct.

**Between two separate things there is no such link.** The function's value is the same in either order, so a proof about the function can't protect it.
`Both` repairs exactly this: the second write needs the `order` that the first one made. The link is there again, although the program never sees it.

So the compiler keeps the order of the source as a matter of habit. If you need a *theorem* about it, hold both.

## 7. What we assume about Linux

**There is no `Io` type, at the bottom either.** `main` is generic like everything else:

```heather
fn main<F: Files, O: Write>(files: &mut F, out: &mut O) { … }
```

The target says what `F` and `O` are and which system calls their operations become. In Heather they stay unknown types. The compiler's theorem, still to be proved, would be:

> Take any run of the bytes in a system for which the assumptions hold. Then there are things, giving the answers that this run got, so that
> the program's system calls are exactly those that `main` makes with them.

A list of calls and answers appears in that statement. It is part of the statement, and nothing that a program can name.

**Assumptions are small and have names.** They don't come as one bundle. Take files:

```heather
class Files<F> { save: …, load: … }                          // says nothing about what a load gives

class Undisturbed<F>(files: Files<F>) {                      // nobody else changes our files
    kept: ∀ f name text. files.load(files.save(f, name, text), name).fst == Some(text)
}
```

`Files` can't promise that a file is unchanged. A theorem that needs it takes `Undisturbed` as an argument, where everyone sees it. **One can't use
it by accident:** `not_everywhere` proves that it can't be proved for all systems, by giving a disk where someone else always writes last. A program
that can't assume it does what programs do, which is to look: `load_or` acts on what was really read.

The standard assumptions for Linux would be the harmless ones, such as "a descriptor that I opened stays mine". `Undisturbed` isn't among them.
`heather check` should list what a theorem assumes, as it does for axioms. The [trust base](../trust-base.md) has to say which ones the tests
compare with a real kernel.

**Opening a file while running** is the same. `open` gives a new thing or nothing. What it will give when read isn't known, and `show_does` needs no more than that.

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
let step = Closure(state = w, call = |w, name| { let w = greet(w, name); MkPair(len(name), w) });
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

**2. How do failures work?** The point is that one can't miss one. There are three parts, all in the sketch:

*A file isn't something you can `Write` to.* It has only `attempt`, which says whether it worked. So `greet(&mut file, name)` doesn't check. You have to say what should happen if it
fails:

| You want | You write | Then |
| --- | --- | --- |
| to know at the end (a report, `cat`) | `Careful(file)` | It is a `Write`. After a failure it writes no more, and remembers |
| to act at once (a database) | `file.attempt(text)` | You get the answer now, and have to look at it |
| not to care (a debug log) | `Ignore(file)` | It says so in the source |

*One can't forget to ask.* A `Careful` can't be lost (§6). The file inside comes back only through `finish`, and that has two cases:

```heather
match finish(out) {
    complete(file, all) => …,             // `all` proves that everything was written
    failed(file, missing, some) => …      // something wasn't
}
```

So "I thought it was written" isn't possible. Whoever wants the proof `all` has to be in the first case.

*One gap:* a loop without an end, such as `yes | head`. The reader goes away, `Careful` remembers it, and the loop goes on forever, writing nothing. So such a loop has to look each round, and
its theorem should be impossible to prove otherwise. I haven't tried that. Reading needs the same care: `None` means "the end" and also "it failed" today. It should be three answers.

**3. What may a program assume about files?** Nothing by default. The list grows only when a theorem needs something (§7).

**4. Callbacks:** §8. One writes the record oneself for now. *Later:* a short form, and how a record says that a lambda can make it. A closure that lends something can't be stored for later, since the loan would never end.

**5. Is a thing without data free?** It should be: its representation is "no registers". It has to be tested inside records, across calls and in generic code.

**6. How do loops without an end compose?** (§9) I'd take `Run` in the type, and decide again when a real program has such a loop inside another one.

**7. Must values for proofs be marked?** I said yes, and **I now think no**. The compiler can see it:

- *Proofs and types* never exist at run time. Their type says so.
- *A reason to stop* stands after `decreases`. That place is only for proofs.
- *A field like `order`* is written, and no program ever reads it. Removing what nobody reads is one of the compiler's usual passes.

A mark would only be a promise: "tell me if some program does read this", since then the list would really be built and grow. That can come later, if somebody misses it.

One thing to fix in the sketch for this: its `cat` walks along the list `coming`, so as written it does look at it. The real one is a `while` with `decreases`.

**8. What is least tested?** Two claims carry the rest. The step of §6 is proved only for code without branches, loops and calls. And the theorem about `main` (§7) hasn't been
tried at all, not even for a tiny program. Both come before more library.

## 12. What to build

1. **String literals.** Done: `"Hi"`, `'é'`, `b"Hi\n"`.
2. **Lending.** Done: `&mut` in parameters, class fields and at calls, in programs and theorems. Callbacks that lend are records one writes. [Elements of a list](../../issues/lending-in-k1.md) are left.
3. **Types that replace the usual way to lend a part** (question 1).
4. **The library**: reading, writing, buffers, failures, `Both`, files.
5. **`Run` as the meaning of a `while` without a reason to end.**
6. **The used-once condition**, first as a small check, then as ownership.
7. **`main` and the compiler's theorem**, with `cat` as the first program and one without an end as the second.
