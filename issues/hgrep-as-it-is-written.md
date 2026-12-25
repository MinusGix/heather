---
title: The reader takes a match on the list of arguments, and a text with values in it
status: closed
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

**Done, 2026-12-25.** `heather build examples/world/hgrep.hthr` makes a program of 8,702 bytes, and the test `a_program_finds_the_lines_with_a_word` builds that file.

- **A `match` on the arguments, and on every other list:** the code asks for the length and reads places. One equation about `f(xs)` for any `f` says so, `Form::match_from` in [forms.hthr](../lib/native/forms.hthr), and a match is such an `f` (`by_places` in `tactics/read/view.rs`). So `[45, x] => …` works on bytes as well. The first version had an equation of its own for the arguments of a program.
- **A text with values in it:** for an `errors: &mut E` with `E: Write`, `heather build` lends an output that gets a text byte by byte, [`InBytes`](../lib/std/world/in_bytes.hthr), if the source writes `f"…"`. There, writing `s ++ t` is writing `s` and then `t`, call for call, so no text needs a place. That is about one call of Linux for each byte of an error, and will be `Paged` once a program has a second page. An `out` isn't lent like that, and is refused with an `f"…"` until then.
- An equation can be about a text that has no place now: the reader tries to compute it, and if that fails it leaves it as it is written.

**Left over:** `f"{Error::missing}"`, with an error that is known when the program is made, is refused.

**Two more from the same program,** where there is a way around in the library now:

3. **A loop's state with a value in it that never changes, and that no register holds,** such as a function. `Finds { search, text }` was refused for its `search`, though each round has the same one. Now the search is a parameter of the type.
4. **A function whose only call of itself comes last is a loop.** `first_line` in [search.hthr](../lib/std/text/search.hthr) is one, and [native/text.hthr](../lib/native/text.hthr) has it as a loop with a proof of 15 lines. `Loop::repeat_unique` proves this in general.


Related: [[grep-in-heather]].
