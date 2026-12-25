# The lexer in Heather beside the one in Rust

[The compiled lexer](../../lib/heather/syntax/compiled.hthr) takes **10.6 cycles a byte**, and [the one in Rust](../../crates/syntax-v2/src/lex.rs) that everyone uses 21.2. Both read all of `lib/` as one text: 25.7 MB, 11.1 million pieces, 7.9 million of them tokens. That ours writes the right pieces [is proved](../../lib/heather/syntax/lex_right.hthr) (`lex::is_right`), down to the bytes.

```bash
scripts/lexer-race
```

| | cycles a byte | what it writes |
| --- | --: | --- |
| Heather, one piece after the other | 24.3 | the kind and the place of each piece, 8 bytes, into memory that is there |
| Heather, with runs | 10.6 | the same |
| Rust | 21.2 | the kind and both ends of each token, 12 bytes, into a `Vec` that grows |

One run of 25 December 2026 on an Intel Xeon at 2.1 GHz, the middle of 15 rounds in turns. The machine is shared: whole runs differ by up to a third, and the ratio by less than a tenth.

## Where the time goes

**A piece has only 2.3 bytes on average.** `piece` has a loop over the bytes of one piece, so the processor has to guess after 2.3 bytes whether the loop ends. It is often wrong, and that takes about 15 cycles each time.

**`run` has no such jump.** It takes one step for each byte and goes on from one piece to the next: where a piece ends, the table leads to the state of the piece that begins there. It writes the entry for each byte, and only the count says which entries stay. The two choices in it are `Bool::select`, which never becomes a jump: [with `if` it took 15.5](../../issues/bytes-level-branchless-select.md).
Each step waits for the one before, since the state is the place in the table: 5 cycles for the load and 2 or 3 to put the place together. That is most of the 10.6.

**What is rare is left to `piece`:** characters outside of ASCII, `f"…{`, and pieces whose end is further back, such as `1.` in `1..n`. That is one piece in 27.

## What could still help

- The state as the place of its row, in a table of 16-bit numbers, saves a shift in each step.
- A jump from the start of a comment or a run of spaces to its end, with vector registers.
