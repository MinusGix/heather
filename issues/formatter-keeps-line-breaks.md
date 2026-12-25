---
title: The formatter keeps the author's line breaks
status: closed
labels: [tooling,syntax]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-25
---

`heather fmt` used to join every declaration's header and every expression onto
one line, whatever the author wrote. It now keeps the author's breaks, but
nearly all of `lib/` was written by the old one. 18,000 lines in `lib/` without `lib/x86` are
longer than 100 columns.

- [x] Keep a break the author made inside parentheses, a signature or a chain of
  operators, and indent it by depth ([[formatter-indentation]]).
- [x] When a signature is broken, put `{` on its own line.
- [x] Keep one blank line where the author left one or more.
- [x] A trailing comma when there is one item per line, and none otherwise.
- [x] `} out` after a loop stays on one line unless the author broke it.

Decided by Minus on 2026-12-24. The text is enough for all four:

- [x] A comma after the last arm of a `match`. 5,970 have one and 3,351 don't.
- [x] `f(x).left` for `(f(x)).left`, about 650 places.
- [x] `_ = b := h` for `= b := h` in a `calc`, 86 calculations.
- [x] If one branch of an `if` is open, all are. 158 places in 101 files have `if c { x } else {` at the end of a line.
- [x] A long signature is broken by what its parameters are, and never reordered. A trial on the 12,222 theorems in `lib/std` whose header is on one line: 6,309 have a signature
  of more than 120 characters. The rule breaks 3,636 of them, and 3,280 then fit into 120. In the others every parameter is a value, or the trial couldn't read them.

From Minus's reading of [cat.hthr](../examples/world/cat.hthr) on the same day. The text is enough for these two as well:

- [x] If a statement with `∧` has a break at one of its outermost `∧`, it breaks at all of them, and each `∧` starts its line. The same for `∨` and for a chain of `→`. `one_does` there has four
  claims on one line of 113 characters. Whether to break is still up to the author. Later the formatter can do it where such a statement is longer than 120 characters, as for signatures.
- [x] If a signature is broken, the body is on lines of its own. Today `main` there is one line of 184 characters, with `{ if cat(…) { 0 } else { 1 } }` at its end.

  ```heather
  fn main<R: Fetch, D: Files<R>, O: Write, E: Write>(
      args: List<Text>,
      out: &mut O, errors: &mut E, disk: &mut D,
  ) → u8
  {
      if cat(&mut disk, args, &mut out, &mut errors) { 0 } else { 1 }
  }
  ```

  In a function the result says too little about which parameters belong together, so there the author chooses the lines, and the formatter only gives the body its own.

The rule for signatures, from top to bottom. A parameter that something later mentions, or the claim, is a value. Any other is a fact. Values that follow each other share a line. So do facts that mention at
most one value and have no `∀` or `→`, such as `hp: Prime(p), hq: Prime(q)`. Every other fact has a line of its own:

```heather
theorem chinese_unique(
    { m, n: ℕ },
    h: Coprime(m, n),
    { x, y: ℕ },
    left: x % m = y % m,
    right: x % n = y % n,
): x % (m * n) = y % (m * n)
{
```

It is for theorems. In a function the result often mentions no parameter, so the text doesn't say what is a value.

**All of the above is built** in `crates/syntax-v2/src/next.rs`, and waits for a moment to write `lib/` again. [The page](../docs/library/layout-design.md) has eight more rules to choose from, with what each changes.

There is no width limit. `crates/syntax-v2/examples/wrap.rs` tries one, and can
break a file that has no line breaks yet.

Tracked in `docs/library/surface-plan.md`.

## Log

- 2026-12-24: Some breaks are kept with the wrong indentation: [[fmt-moves-lines-to-the-left]].
- 2026-12-25: Closed. Minus chose from the page, and `heather fmt` follows all of it: [the layout](../docs/library/layout-design.md). A head of up to 120 characters is one line, whoever wrote it. In a function each parameter has a line. `{` ends the line of the head, unless what the head claims has several lines.
