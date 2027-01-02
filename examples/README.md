# Examples

## Working with the current checker

[`first-steps`](first-steps) checks with the `heather` in this repository, and
`scripts/test` keeps it that way. [Getting started](../book/src/getting-started.md)
walks through it. Run from the repository root:

```sh
target/release/heather check examples/first-steps/sums.hthr
```

| File | Shows |
|---|---|
| [`add.hthr`](first-steps/add.hthr) | Functions, proof by computation, proof by induction |
| [`omega_broken.hthr`](first-steps/omega_broken.hthr) | A false claim, refused with a counterexample |
| [`omega_fixed.hthr`](first-steps/omega_fixed.hthr) | The same claim with the missing hypothesis |
| [`hole.hthr`](first-steps/hole.hthr) | An unfinished proof, refused with its goal |
| [`sums.hthr`](first-steps/sums.hthr) | 0 + 1 + … + n, with `ring` |
| [`recursion.hthr`](first-steps/recursion.hthr) | Recursion with a measure, and how to prove things about it |
| [`loops.hthr`](first-steps/loops.hthr) | `while` and `for`, and three ways to prove things about them |
| [`records_and_sets.hthr`](first-steps/records_and_sets.hthr) | Records, custom `Order`/`Compare`, `SortedVec`, `BitSet`, `Show`, and `test theorem` |
| [`sum.hthr`](first-steps/sum.hthr), [`main.c`](first-steps/main.c) | A function built to an object and called from C |

[`world`](world) has programs that read files, print and ask. They use [`std::world`](../lib/std/world), which is explained in
[the outside world](../docs/language/outside-world-design.md).

| File | Shows |
|---|---|
| [`cat.hthr`](world/cat.hthr) | Files one after the other, where one may be missing |
| [`file_copy.hthr`](world/file_copy.hthr) | Stream a file into another with `copy(&mut src, &mut dst)` and check the final close. The destination is truncated, so use distinct files |
| [`reverse_files.hthr`](world/reverse_files.hthr) | Open all paths, grow a `RoomVec<ReadFile>`, then print the files in reverse order. `defer disk.close_reads(files)` closes remaining handles on error |
| [`paste_files.hthr`](world/paste_files.hthr) | Interleave lines from independently open files in argument order, including empty columns. Each line must fit the scratch page |
| [`hgrep.hthr`](world/hgrep.hthr) | The lines with a word in them, of a file larger than memory, and what each exit status promises |
| [`hlex.hthr`](world/hlex.hthr) | How many tokens of Heather a file has, of a file larger than memory, proved against [`lib/heather/syntax`](../lib/heather/syntax/lexer.hthr) (nesting, `u64` overflow, and exit status) and compiled to a native binary |
| [`wc.hthr`](world/wc.hthr) | Lines, words and bytes, wherever the input is cut into pieces |
| [`ask.hthr`](world/ask.hthr) | A question that is asked until the answer is a number |
| [`copy.hthr`](world/copy.hthr) | A copy that is never half written, and why writing over the old file is no such copy |
| [`timed.hthr`](world/timed.hthr) | How long the copying took, and that the number is about the copying |
| [`world/shop.hthr`](world/shop.hthr) | Confirms orders, and has each one in its log before |
| [`unheard.hthr`](world/unheard.hthr) | Refused: it writes, and nobody would hear that something went wrong |

To try the streaming copy on x86-64 Linux, run these commands from the repository root.
The new directory keeps both the executable and the copy away from the original.

```sh
d=$(mktemp -d target/copy.XXXXXXXX) && \
  target/release/heather build examples/world/file_copy.hthr --out "$d/file_copy" --cache target/k1-cache && \
  "$d/file_copy" examples/world/file_copy.hthr "$d/example.hthr" && \
  cmp examples/world/file_copy.hthr "$d/example.hthr"
```

`cmp` prints nothing if the bytes match. Opening a destination for writing truncates it.
Use distinct files. A link can point back to the source even when the names differ,
and an error after opening the destination can leave a partial copy.

[`mathematics/matrices.hthr`](mathematics/matrices.hthr) computes with matrices: the prices behind two bills, a parabola through three points,
the weather in the long run, flights, and a puzzle with nine lights. [What the library has](../lib/std/linear/README.md) is listed there.

[`mathematics/numbers.hthr`](mathematics/numbers.hthr) computes with whole numbers: the day of the week and why the 13th is most often a Friday, that a mistyped digit of an ISBN is always noticed,
a secret that any three of five people can read, and the curve of Bitcoin mod a prime of 256 bits.

[`language_tour.hthr`](../book/src/examples/language_tour.hthr) and the
[propositions world](../web/worlds/propositions.hthr) also check.

[`c`](c/README.md) imports existing C code as data. Follow a proof of the
first byte a loop finds, compare four compiled objects or change the callee
of zlib's size calculation while keeping both caller proofs.

[`compiler-sketch`](compiler-sketch/sketch.hthr) is the design of the new native
compiler in 1,400 lines: a small language, a proof that its code finds a byte in a
buffer as a Heather loop does, and optimizations that carry their proofs. [`world.hthr`](compiler-sketch/world.hthr) has
programs that talk to [the outside world](../docs/language/outside-world-design.md) without effects.
[`in_place.hthr`](compiler-sketch/in_place.hthr) is the compiler's step that changes a file instead of making a new value.
[The compiler's design](../docs/native/compiler-design.md) explains the first.

[`tactics-sketch`](tactics-sketch/monoid.hthr) has tactics that are ordinary functions, for equations between products, for membership in lists, and for
all cases of a type. [The design](../docs/metaprogramming/tactics-in-heather-design.md) compares them with other ways to write tactics.

[`loops-sketch`](loops-sketch/loops.hthr) has theorems that carry a fact through a loop, and four programs that are proved with them: `cat`, a sum with
vector registers, binary search and the walk of union-find. The folder [`counting`](loops-sketch/counting/written.hthr) has four ways to say how often a program compares or divides, for merge sort and `gcd` ([the design](../docs/library/counting-design.md)). [The design](../docs/tactics/proofs-that-follow-the-program-design.md) says how such proofs could read.

[`index-sketch`](index-sketch/find.hthr) uses `Index(xs)`, a number that is known to be inside `xs`: [find and change](index-sketch/find.hthr) and [a graph](index-sketch/graph.hthr). [One type for lists, arrays, matrices and maps](index-sketch/every_container.hthr) is a sketch.
[The design](../docs/library/index-design.md) says what happens to a place when the list changes.

## Previous toolchain (`legacy-final-2026-12`)

The pre-K1 examples (`x86-native`, `owned-native`, `utf8`, `sort`, `binary-search`,
`function-ir`, `readme`, and the four older proof-syntax web worlds) are preserved
under the git tag `legacy-final-2026-12`.
