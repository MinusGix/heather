---
title: "`f\"cat: {name}: {why}\\n\"`, a text with values in it"
status: open
labels: [syntax, library, ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-sequencing]
---

Minus, 2026-12-24, about `complain` in [cat.hthr](../examples/world/cat.hthr): "makes clear that a proper format string setup may be good, thoughts on that?" **Approved** (question 156): "looks good. I like that you just write the expression you want rather than custom weird syntax."

```heather
// today
errors.write(b"cat: ");
errors.write(name);
errors.write(b": ");
errors.write(why.text);
errors.write(b"\n");

// then
errors.write(f"cat: {name}: {why}\n")?;
```

## Proposal

- **`f"…"` is a `Text`,** and means its parts joined: `b"cat: " ++ name.shown ++ b": " ++ why.shown ++ b"\n"`. So a program and the theorem about it say the same words, and `Refl()` or `ground` sees through it:
  `errors.text = was ++ f"cat: {name}: {why}\n"`.
- **In braces stands any expression.** What can be shown has a class, `class Show<A> { shown: A → Text }`, with instances for texts, numbers, errors, and by `generate` for one's own types.
- **No second language for widths and bases.** Rust has `{n:08x}`. Here it is a function like any other: `{n.hex(8)}`, `{x.digits(3)}`. One can write such a function oneself.
- **A brace is written twice:** `{{` and `}}`.
- **It is checked when compiling.** A type without `Show` is an error at its brace.

## What is built

`import std::text::show;` has all of it, and `std::world` exports it ([guide](../docs/proof-guide.md), [examples and messages](../crates/k1-cli/tests/format.hthr)).

- **It is the term that the parts joined give,** with nothing around it: `f"cat: {name}: {why}\n"` is `b"cat: " ++ name ++ b": " ++ why.text ++ b"\n"`. Empty parts are left out. So every proof about joined texts works for it too.
- **`Show`** has instances for `Text`, `Nat`, words of any size, `Bool` and `Error`. If the instance says it with a function that has a name, that function stands in the term, as `why.text` does.
- **`generate show(Color);`** writes a value as in a program: `Circle(3)`, `Point { x: 1, y: 2 }`. Proofs in a value are left out.
- **Goals print it again:** `was ++ f"cat: {name}: {n}"`. A text before the first words stays outside, since nothing says whether it was in the braces.
- `{n.hex(8)}`, `t.left(10)` and `t.right(10)` are ordinary functions in [show.hthr](../lib/std/text/show.hthr).
- `cat`, `wc`, `timed`, `shop` and `ask` print this way, and their theorems name the same text. `grep` only prints lines and a fixed text.

## What remains

- **No copy** when it is compiled, as below.
- Two texts one after the other are one, but `by ground` needs to be told: `by ground(append_assoc)`.
- `Show` for `Int`, `Rat`, `String`, `Option`, `List` and pairs. What they should look like is easy to say. `List<u8>` is `Text`, so a list of bytes prints as a text and not as numbers.
- `é` in `f"…"` is refused, as in `b"…"`.
- `generate show` for types that are declared together, that have an index, or a function as a field. It refuses them with that reason, like `decidable_eq`.
- The Zed extension doesn't color the braces. The one for VS Code does.

## Without a copy

`out.write(f"…")` should not build a text first. But writing the parts one after the other isn't always the same as writing the whole: something that logs each write sees the difference. In front of the output stands a buffer, and there the text is the same
either way. So either the compiler joins it with the buffer (a rule that is a theorem about `Buffered`), or there is `out.print(f"…")`, which says that it writes the parts. The first is nicer to use.

## Done when

`cat`, `grep` and `wc` print this way, the theorems about them name the same text, and compiled `cat` copies no text twice.
