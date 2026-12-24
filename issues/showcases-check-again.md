---
title: The showcase files check again
status: open
labels: [documentation, examples, lost-in-cutover]
area: infrastructure
created: 2026-12-23
updated: 2026-12-23
---

`docs/showcase` holds 33 Heather files that show what the language is good
for: calculators proved right, clients of the reals, fractions, rings and
fields, finite sets with two implementations, interaction trees, a Linux
specification. A test checked all of them on each run.

None of them checks today. They import files that have moved or gone:

```
$ heather check --root lib docs/showcase/calc_parser.hthr
error: cannot import nat (/home/user/heather/lib/nat.hthr): there is no such file
```

They also use names, tactics and notation of the old library. Someone who
reads `docs/showcase/README.md` finds a page of examples that fail.

## What is needed

Go through `docs/showcase/showcases.tsv`. For each file: rewrite it in today's
language, or delete it with its text when it only showed an old tool
(`derive_set_functions*`, `relational_generator_*`, `contextual_rewrite_*`
show commands that no longer exist). Good ones to start with, because the
library parts they use are there:

- `calculator` (`calc_parser`, `calc_text`, `parser_core`, `result_parser`): the
  parser library in `lib/std/parse` has no program that uses it now;
- `rat_client`, `ordered_field_client`, `semiring_client`, `creal_client`;
- `finite_set_client` with its two implementations;
- `itree_client`.

While porting, note what reads worse than before. That is the cheapest list of
what the move lost.

## Done when

Each file in the folder checks, and a test checks them all, like the one for
`examples/first-steps`. The files in `examples/` and on the web page are
[[k1-legacy-examples-and-web]].
