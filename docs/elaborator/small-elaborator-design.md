# A small elaborator that does a lot

**Status: proposed, 2026-12-22. The way back (§5) is built.** Minus's question: the elaborator does more and more behind the scenes. How does that stay elegant,
powerful and visible, without a second layer that nobody has proved?

## 1. In short

1. **A surface form is a name for something in the library.** The elaborator fills in the arguments. It doesn't invent meaning.
2. **Programs, theorems and proofs go through the same steps.** So a call in a proof means what it means in a program.
3. **What went in comes back out.** Goals and errors are printed in the language you write. A test holds the printer to that.
4. **The compiler reads the elaborated function,** never the source text.

The third was the weak one until 2026-12-22, and it was why the machinery showed.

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
| `while`, `for` | `Loop::run` | `f::loop_eq` | by name: `Loop::run(f::loop(n), …)` |
| `decreases` | recursion on a measure | `f_eq` | yes, by name |
| `x := …`, `if` as a statement | `let`, `Bool`'s recursor | computes | the value that `x` has there, and `if` |
| `match` | the type's recursor | computes | yes, but one level at a time |
| `s with { a = … }` | the constructor | computes | yes |
| `"Hi"`, `b"Hi"` | `String`, `List` | computes | yes, if most of the bytes are text |
| a field, `s.a` | the projection | computes | yes |
| `f(&mut x)` | the plain call `f(x)`; [`Pair`](../../lib/std/core/pair.hthr) if there is an answer too; the record's constructor for a field | computes | yes, as the plain call |
| `x + y`, `x < y`, `x & y`, … | what the instance of `Operator::Add` and so on says: `BitVec::add(x, y)` | computes, or none: it is the same term | yes, by matching what each instance says |
| a number, for a type with `Operator::Literal` | `BitVec::ofNat(1)` | the same term | yes for words, where the text around it gives the type |
| `xs[i]`, `xs[i] := v` | what `Operator::Index` or `Store` says: `at(xs, i, h)` | the same term | `xs[i]`. The call, if `h` is a hypothesis with a name |
| `a && b` in a test, where `b` needs that `a` holds | `Condition::also(a, …)` | `Condition::also_right` | yes |
| `for i in w` over a word | `Loop::count_by` | `f::loop_eq` | by name |
| a closure | nothing: it is a record you write | | as a record |

*`&mut` comes back as the call without it.* A goal shows `greet(w, name)`, which is the same term as the one from `greet(&mut w, name)`, and you can write it back that way. A goal has no
places, only values, so `&mut` would have nothing to name there. The parts of an answer are fields of `Pair`: `next(n).fst`.

*A closure needs no form at all for now.* One writes the record. If a short way of writing it comes later, it needs these four like any other.

## 5. The way back

Built on 2026-12-22, in `crates/elab-v2-arena/src/print.rs`. Before that, goals looked like the left column:

| What it said | What it says |
| --- | --- |
| `#2138(twice(a)) == 7` | `twice(a).log == 7` |
| `#2725(MkApp(3, #2725(a))) == …` | `(a with { log = 3 }).out == …` |
| `rec#110(λ…, 2, 1, leb(Succ(n), 3))` | `if n < 3 { 1 } else { 2 }` |
| `rec#348(Nat, λ…, 0, λ…, xs)` | `match xs { Nil => 0, Cons(x, _) => x }` |
| `λ… == λ…` | `(\|x: Nat\| x + 1) == (\|x\| 1 + x)` |
| `MkString(Cons(Char, MkChar(72, ()), …` | `"Hi"` |
| `Loop::run(Sigma(Nat, Nat), Sigma(Nat, Nat), sum::loop(n), (t, i))` | `Loop::run(sum::loop(n), (t, i))` |

The functions in the fifth row need their brackets: without them, `|x| x + 1 == |x| 1 + x` is *one* function, whose body is an equation. And one side has to say what `x` is.

**One printer** shows both kinds of term in the elaborator. It takes the term as it is and never computes, so what you see is what is there. Where it doesn't recognize something, it shows the plain term and not
a guess. Only the names are a choice: a variable has its name from the source where that is kept, and otherwise one that fits its type (`n` for a number, `h` for a proof).
A long term is cut at its innermost parts, and each cut shows as `…`.

**The test that keeps it honest** prints each statement in the library, elaborates the text again, and asks the kernel whether both say the same. The text also may not bring in a type name in a place where the statement has none. So a form without a way back is found by a test, and not by a user in the middle of a proof.
This also covers most of the third row in §2: if the statement can be shown and read back as itself, you can see what the kernel saw. `heather show NAME` will print it (§7).

Of the 12,746 statements in `lib`, 12,742 read back. The other four are in `crates/k1-modules/tests/read_back.rs` with their reasons: in one, no single arm of a `match` says the whole type, and three show a type name
where the statement has what it stands for ([issue](../../issues/type-names-in-finished-calls.md)). That list may only get shorter.

No statement in the library has a `↔`, an induction hypothesis or an `if h: …`, to name three. Such forms are in a small module inside the test, and a new form belongs there too.

What the test does not see:

- **Names from the source.** A stored statement has none, so the test only covers the names the printer chooses.
- **Proofs and unfinished terms.** It reads statements. A goal in the middle of a proof can hold terms that no statement in the library has.
- **The named arrow next to a constructor called `Pi`.** There `(n: Nat) -> …` can't be read at all ([issue](../../issues/named-arrow-captured-by-pi-constructor.md)). Statements are printed with a header, which avoids it.

**What a type is called.** `Byte` stands for `Bits(8)`, so both name one type. If you use a `Byte` and a `Bits(8)` where a function wants two values of one type, the hidden type argument
is `Bits(8)`, in either order. With two bytes it is `Byte`. In general it is the first thing both names stand for, so you never see a name that nobody wrote there. The rule is in
`crates/elab-v2-arena/src/plainer.rs`. `rw`, `simp`, `grind`, `linarith` and `ring` look through such names, so a fact about `Byte` also rewrites `Bits(8)`.

A hidden argument is left out only if the text around it still gives it. Otherwise it is shown: `Nil<Nat>`, `Category.[u]`. That was the usual source of goals like `x == x` that
don't hold. If two different terms would still print the same, both are printed with all their arguments, as `@f(…)`.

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

1. *Done.* One printer, with fields, `if`, `match`, lambdas, text and hidden arguments.
2. *Done.* The test that prints and reads back, over the library's statements, with a list of known exceptions that may only shrink.
3. *Done.* `&mut` as the first form that has to bring all four from the start ([lend.rs](../../crates/elab-v2-arena/src/lend.rs)).
4. `heather show NAME`.
