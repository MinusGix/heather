# A small elaborator that does a lot

**Status: proposed, 2026-12-22.** Minus's question: the elaborator does more and more behind the scenes. How does that stay elegant,
powerful and visible, without a second layer that nobody has proved?

## 1. In short

1. **A surface form is a name for something in the library.** The elaborator fills in the arguments. It doesn't invent meaning.
2. **Programs, theorems and proofs go through the same steps.** So a call in a proof means what it means in a program.
3. **What went in comes back out.** Goals and errors are printed in the language you write. A test holds the printer to that.
4. **The compiler reads the elaborated function,** never the source text.

The third is the weak one today, and it is why the machinery shows.

## 2. Can the elaborator be wrong?

It depends on what it does.

| If it gets wrong… | then |
| --- | --- |
| a proof, an instance, a type it guessed | The kernel refuses. Nothing false gets through |
| what a *program* does | The program and its theorems are about the same term. So the theorem still holds of what runs |
| what a *statement* says | **Nothing catches it.** You read one claim and proved another |

The second row holds because of rule 4. If the compiler had its own reading of the source, there would be two meanings of `while`, and nothing would connect them.
That would be the unproven second layer. With one elaborated term there is none, however much the elaborator does.

The third row is what's left. A theorem says `total(xs) <= limit`, and you trust that this is what the kernel saw. Rules 1 and 3 are for this: few and simple steps, and
a way to look at the result.

## 3. One program, step by step

```heather
record App { log: File, out: File }

fn welcome(app: &mut App, names: List<String>) {
    for name in names {
        app.out.write(b"Hi ");
        app.out.write(name.bytes());
    }
    app.log.write(b"done\n");
}
```

(All of these steps are built. With a concrete `File`, `write` has to be a function `File::write` with `self: &mut File`. For a `W` with `W: Write`, the class's own `write` is found.)

| You write | It becomes | Where the meaning is |
| --- | --- | --- |
| `b"Hi "` | a list of `BitVec(8)` | the list itself |
| `app.out.write(x)` | a new `app`: `app with { out = File::write(app.out, x) }` | `File::write`, and the record |
| the two lines in the loop | two names, one after the other: `let app1 = …; let app2 = …` | `let` |
| `for name in names { … }` | `Loop::run(welcome::loop, (names, app))` | [`Loop`](../../lib/std/core/loop.hthr), with its theorems |
| `app: &mut App` | takes an `App`, returns the new one | an ordinary function |

Every line ends in something from the library or in a plain `let`. For the loop, the elaborator also gives you an equation, `welcome::loop_eq`, that says what one
round does. **It is a theorem that the kernel checked,** so it can't misdescribe the loop.

Now a proof about it:

```heather
theorem log_last(app: App, names: List<String>): welcome(&mut app, names); app.log == … 
```

**The proof call is rewritten by the same step as the program's.** `welcome(&mut app, names)` in a statement also means "from here on, `app` is what came back". If you need the
old one, you name it before: `let before = app;`. There is no second set of rules for proofs. If this step is right in programs, it is right in proofs.

This is built, for the statement and for the proof. The steps before the claim don't show up in the goal. What the kernel sees is the claim alone, with every value put in:
`welcome(app, names).log == …`.

## 4. What a new surface form must bring

A form is allowed in if it has all four:

1. **A target in the library**: a definition, not a term that only the elaborator knows how to build.
2. **An equation**, if the target isn't obvious by computing. The kernel checks it.
3. **A way back**: how the printer recognizes the target and writes the form.
4. **A refusal** that names what is missing in the author's words.

| Form | Target | Equation | Way back |
| --- | --- | --- | --- |
| `while`, `for` | `Loop::run` | `f::loop_eq` | partly |
| `decreases` | recursion on a measure | `f_eq` | yes, by name |
| `x := …`, `if` as a statement | `let`, `Bool`'s recursor | computes | **no** |
| `match` | the type's recursor | computes | **no** |
| `s with { a = … }` | the constructor | computes | **no** |
| `"Hi"`, `b"Hi"` | `String`, `List` | computes | **no** |
| a field, `s.a` | the projection | computes | **no** |
| `f(&mut x)` | the plain call `f(x)`; [`Pair`](../../lib/std/core/pair.hthr) if there is an answer too; the record's constructor for a field | computes | yes, as the plain call |
| a closure | nothing: it is a record you write | | as a record |

*`&mut` comes back as the call without it.* A goal shows `greet(w, name)`, which is the same term as the one from `greet(&mut w, name)`, and you can write it back that way. A goal has no
places, only values, so `&mut` would have nothing to name there. The parts of an answer are fields of `Pair`, and those still print badly (§5).

*A closure needs no form at all for now.* One writes the record. If a short way of writing it comes later, it needs these four like any other.

## 5. The way back

Today's goals, from small tests on 2026-12-22:

| What it says | What it should say |
| --- | --- |
| `#2138(twice(a)) == 7` | `twice(a).log == 7` |
| `#2725(MkApp(3, #2725(a))) == …` | `(a with { log = 3 }).out == …` |
| `rec#110(λ…, 2, 1, leb(Succ(n), 3))` | `if n < 3 { 1 } else { 2 }` |
| `rec#348(Nat, λ…, 0, λ…, xs)` | `match xs { Nil => 0, Cons(x, r) => x }` |
| `λ… == λ…` | `\|x\| x + 1 == \|x\| 1 + x` |
| `MkString(Cons(Char, MkChar(72, ()), …` | `"Hi"` |
| `Loop::run(Sigma(Nat, Nat), Sigma(Nat, Nat), sum::loop(n), (t, i))` | `Loop::run(sum::loop(n), (t, i))` |

None of these is a hard problem. The elaborator did sensible things, and the printer knows nothing about them. There are also *two* printers, for the two kinds of term
in the elaborator, so each fix would be needed twice.

**One printer** replaces both. It takes the term as it is and never computes, so what you see is what is there. Where it doesn't recognize something, it shows the plain term and not
a guess.

**The test that keeps it honest:** print a term, elaborate the text again, and compare. It must be the same term. We can run that over every statement in the library.
So a form without a way back is found by a test, and not by a user in the middle of a proof. This also covers most of the third row in §2: if the statement can be shown
and read back as itself, you can see what the kernel saw. `heather show NAME` prints it.

A hidden argument is left out only if the text still elaborates to the same term without it. Otherwise it is shown. That is the usual source of goals like `x == x` that
don't hold, and the test finds those too.

## 6. Where it should live

The elaborator is 13,800 lines of Rust. Roughly, there are three kinds:

- **Finding what was left out**: types, instances, universes. This is the essential part. The kernel checks all of it.
- **Surface forms**: loops, measures, blocks, matches, records, text. This is the part that grows. §4 is for this one.
- **Tactics**: they build proofs, and the kernel checks those. They can be as clever as they like.

**Growth goes into the library.** The loop is the example to follow: `while` used to have its own construction in Rust. Now `Loop` and its theorems are Heather, and Rust only finds
the state and fills in the step.

**Later, forms in Heather.** A form's step from syntax to term could be a Heather function too, as tactics could. Then one could prove things about it. I would wait. It needs
fast compiled Heather first, and the four rules give most of the benefit now.

**Proving the elaborator isn't a goal.** It would need a second definition of what the surface language means, to compare with. That definition is the duplicate layer we don't want. The library
is that definition.

## 7. What to do, in order

1. One printer, with fields, `if`, `match`, lambdas, text and hidden arguments.
2. The test that prints and reads back, first over the library's statements. It starts with a list of known exceptions that may only shrink.
3. `&mut` as the first form that has to bring all four from the start. Done ([lend.rs](../../crates/elab-v2-arena/src/lend.rs)), as far as today's printer goes.
4. `heather show NAME`.
