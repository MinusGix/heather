---
title: The reader takes a match on the list of arguments, and a text with values in it
status: open
labels: [k1, native, reader]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-25
updated: 2026-12-25
---

For the reader. [`hgrep`](../examples/world/hgrep.hthr) becomes a program if two things in its `main` are written otherwise. Minus likes it as it is, and so should the compiler:

```heather
match args {
    [word, name] => { … errors.write(f"hgrep: {name}: {why}\n")?; … },
    _ => { errors.write(b"usage: hgrep WORD FILE\n")?; … },
}
```

1. **`match args { [word, name] => …, _ => … }`** for `args: List<Text>`. It says today: "`read` can't make code for `match Arguments::count(stack) …`: this is a match on a number, which no word holds (in `List::tabulate`, used by `arguments`)". What works, and means the same: `if two: len(args) = 2 { let word := args[0]; let name := args[1]; … } else { … }`. For any list whose length is a word, `[]` is `len(xs) = 0`, and `[x, ..rest]` is `xs[0]` with the places from 1 on.
2. **`out.write(f"…{name}…{why}…")`** for an output without a page: a call for each part, in order. `write_number` and `write_error` (`std::world::tell`) are what it is for a number and for an `Error`, with the theorems `writes_number` and `writes_error` that the output is the same.

**Under way, 2026-12-25:** the first one, with an equation in place of a rule in the reader. `Arguments::taken_apart` in [arguments.hthr](../lib/native/arguments.hthr) says for any `f` that `f(arguments_from(from, stack, k))` is `if k < count { f([text, ..arguments_from(…, k + 1)]) } else { f([]) }`, and a `match` on the list is such an `f` (`match_in_cases` in `tactics/read/view.rs`). What makes it hard: the elaborator hands an arm the result for the rest of the list, also if nothing uses it, and working that out never ends for a list whose length is known only at run time.

**Two more from the same program,** where there is a way around in the library now:

3. **A loop's state with a value in it that never changes, and that no register holds,** such as a function. `Finds { search, text }` was refused for its `search`, though each round has the same one. Now the search is a parameter of the type.
4. **A function whose only call of itself comes last is a loop.** `first_line` in [search.hthr](../lib/std/text/search.hthr) is one, and [native/text.hthr](../lib/native/text.hthr) has it as a loop with a proof of 15 lines. `Loop::repeat_unique` proves this in general.

**Done when** `heather build examples/world/hgrep.hthr` makes a program, and the test `a_program_finds_the_lines_with_a_word` builds that file and has no source of its own.

Related: [[grep-in-heather]].
