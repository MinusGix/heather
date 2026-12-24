---
title: Examples and showcase programs that don't check any more
status: open
labels: [k1, examples, decision, lost-in-cutover, ask-minus]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-24
---

A visitor who opens an example wants to run it. Only `examples/first-steps` and `examples/compiler-sketch` are for
the current checker:

```text
$ heather check examples/readme/sums.hthr
examples/readme/sums.hthr:1:1: error: cannot import logic (/home/user/heather/lib/logic.hthr): there is no such file
```

- About 80 files in `examples/`. `examples/README.md` lists them by the feature they need, and each directory has a banner.
- All 33 programs in `docs/showcase` (tried on 2026-12-23), among them a calculator's parser, and no test
  looks at them. Documents still link to them as proof of what Heather can do.
- Four of the five web worlds: `web/worlds/natural_numbers.hthr:64:1: expected proof after rewrite`
  ([[web-tutorial-worlds]]).

## To do

- [ ] Port the showcase programs that prove something about ordinary functions. They are the best test of the new
  language on programs of a page or two. Put those that work under a test, and replace old names and imports with
  what `scripts/surface` or the [guide](../docs/proof-guide.md) says.
- [ ] The programs for native code (`x86-native`, `owned-native`, `utf8`, `sort`, `binary-search`, `function-ir`) are the
  list of what the new compiler should reach. As the compiler gets there, each comes back as a program that is checked.
- [ ] Remove from `docs/showcase/showcases.tsv` what doesn't come back.

## For Minus

Move the files that don't check to `examples/legacy/`, or delete them and link to the tag? Deleting is better:
everything is in `git show legacy-final-2026-12:examples/…`, and then a search in the repository finds only what
works. A list of the names and what each one showed stays in `examples/README.md`.
