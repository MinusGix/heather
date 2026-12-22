# Programs and the outside world

Status: **agreed in outline with Minus, 2026-12-22**: programs get *things* and not a world, and used-once is a condition of
compiling and not a kernel rule. The details are proposals, above all that there is no `Io` type at the bottom (§7) and the
meaning of loops without an end (§9). §11 has the open questions.

What is called *proved* is in [`world.hthr`](../../examples/compiler-sketch/world.hthr), which checks without axioms.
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

**The language needs two things for this.** [`&mut`](../../issues/lending-in-k1.md) has to come back. And the compiler has to refuse a program that
copies or loses a file. Everything else is library code.

`Text` is bytes here. The syntax above doesn't check today. The sketch writes `fn greet<W>(inst to: Write<W>, w: W, name: Text) → W`, which means the same.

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
class Write<W> { write: W → Text → W }                       // 1. what one can do

inst fn in_memory → Write<Text> { … }                        // 2. how this type does it

record Writes<W>(c: Write<W>) {                              // 3. what it means
    text: W → Text,
    adds: ∀ w t. text(c.write(w, t)) == append(text(w), t)
}
```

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

**Values that only proofs may use** appear in several places: what is still `coming`, or in which `order` things happened. They have to be marked, so that
the compiler refuses a program that looks at them. The library already has `Erased<A>` for this. The sketch doesn't mark them yet.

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
fn serve(b, name) { greet(note(b, name, to := on_log()), name, to := on_out()) }

theorem log_first(…): serve(b, name).order == [sent(name), sent("Hi "), logged(name), logged("got ")] ++ b.order { Refl() }
```

(Newest first.) The proof is `Refl()`: Heather runs `serve` and looks. With the two calls swapped, it is refused. `server_logs_first` proves it for a server at
every moment.

**So `greet` doesn't change when somebody starts to care about order.** Only the one who cares does. And at run time `order` doesn't exist.

## 6. Used once, without linear types

A program must not write to the same file twice from one old value, or forget that it wrote. **That isn't a rule of the kernel, and values aren't
linear.** A proof may copy a file as often as it likes, since there it is a value like any other.

It is a condition of *compiling*. The compiler changes things in place, and it has to prove:

> If each old value is used at most once, and none is lost, then changing things in place gives the values that the function computes.

Both halves are needed, and both come out of the theorem rather than from taste:

- **Used twice:** `write(w, a)` and `write(w, b)` give two different values. One file can't be both.
- **Lost:** the function writes to `w` and returns nothing. By its meaning nothing happened, but the file has changed.

Ownership proves the condition, automatically where its rules reach, and by your own proof elsewhere ([§13 of the compiler](../native/compiler-design.md#13-ownership)).
It works on the compiler's intermediate code, and is a proved pass like the others. If the fact is missing, the compiler refuses and names the second use. **It never
copies silently.** A copy of a buffer is something you write. So the functional style can't cost you clones that you don't see.

**`&mut` is the part you write.** It says what a call may change, for the reader and the caller's proof. It isn't a reference: it can't be stored or returned, and
nothing in Heather has an address. The compiler may pass a pointer, a register or nothing. [Mutable value semantics](https://arxiv.org/abs/2106.12678) is the
name for this elsewhere.

### Keeping the order

Is order part of what the compiler must preserve? **Inside one thing, it is part of the function's value.** `greet` returns `write(write(w, "Hi "), name)`. The second
write takes the result of the first. A compiler that swaps them computes another value, and can't be proved correct.

**Between two separate things there is no such link.** The function's value is the same in either order, so a proof about the function can't protect it.
`Both` repairs exactly this: the second write needs the `order` that the first one made. The link is there again, although the program never sees it.

So the rule is simple. The compiler keeps the order of the source as a matter of habit. If you need a *theorem* about it, hold both.

## 7. What we assume about Linux

**Proposed: there is no `Io` type, at the bottom either.** `main` is generic like everything else:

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

## 8. Functions that take a function

`map(xs, |x| w.write(x))` changes `w` in each call. As a pure function, the callback takes `w` and gives it back:

```heather
fn map_with<A, B, S>(xs: List<A>, f: S → A → Pair<B, S>) → S → Pair<List<B>, S>
```

`map_with_nothing` proves that the usual `map` is the case where `S` is nothing. So a library needs *one* `map`, and its author needn't think about this. You write the
callback with `w` in it. The elaborator sees that it lends `w`, and takes `S = W`. If it lends several things, `S` is all of them.

While `map` runs, `w` is lent to the callback. So using `w` in another argument of the same call is refused, by the same rule as `f(&mut a, &mut a)`.

*The function is proved. The elaborator's part isn't built.*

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
- **Two languages in one file**: values for programs and values for proofs. That is confusing, unless the second kind is marked clearly.
- **Threads aren't here.** Separate things can go to separate threads, and that is a good start. Sharing needs the memory model, and one thread is all we compile for now.

## 11. The open questions, one by one

**1. How do two things get one history?** Answered by §5. The place needs syntax: `greet(&mut b.out, name)` should use `on_out`, and not take `out` from the record and lose the
order. So a type must be able to say what lending one of its parts means. [Ownership](ownership-design.md) had this as places that a type declares.

**2. Report a failure at once, or keep it?** Both exist in practice, and I'd offer both, with one default:

- *Keep it* (`Careful`): writes read like writes. You ask once, at the end. This suits programs that produce output, and it is the default I'd pick.
- *At once*: `write` returns whether it worked. A database needs that.

Keeping is dangerous in C, since one forgets to ask. Here one can't: a `Careful` can't be lost (§6), so the only way to be rid of it is `finish`, and that gives the answer.
Reading has a gap: `None` means both "the end" and "it failed". There should be three answers.

**3. What may a program assume about files?** Nothing by default. §7 has the form. What is missing is the list. I'd write it while porting `wc` and `grep`, and add an assumption
only when a theorem needs it.

**4. How much can the elaborator find for a callback?** All that the callback lends, since that is written in its body. Hard cases: a callback that is a variable, because then
its type has to say what it lends, and a callback that is stored, which I'd refuse.

**5. Is a thing without data free?** It should be. Its representation is "no registers". It has to be tested inside records, across calls and in generic code, where one
usually pays for a pointer.

**6. How do loops without an end compose?** (§9) I see three ways: `Run` in the type, as proposed. Or allow them only in `main`. Or give every function a `Run`
and find out later which ones end. The last is the most uniform, and the worst to work with.

**7. How are the values for proofs marked?** `Erased<A>` works, but one has to unwrap it. A word at the field, such as `proof order: List<Did>`, would read better.

## 12. What to build

1. **String literals.** Done: `"Hi"`, `'é'`, `b"Hi\n"`.
2. **Lending**: [`&mut`](../../issues/lending-in-k1.md) in parameters and at calls, then callbacks that lend.
3. **Places that a type declares** (question 1), and marked values for proofs (question 7).
4. **The library**: reading, writing, buffers, failures, `Both`, files.
5. **`Run` as the meaning of a `while` without a reason to end.**
6. **The used-once condition**, first as a small check, then as ownership.
7. **`main` and the compiler's theorem**, with `cat` as the first program and one without an end as the second.
