---
title: Two native CLI statements fail to read back with RawArgs
status: open
labels: [printing,tests]
area: language
created: 2026-12-31
updated: 2026-12-31
---

On 31 December, clean master `99090f71e715fc7d8db78a3b6ccf29738470d160`
read back 9,948 of 9,950 native statements. The same two statements
fail with the C examples and object contracts present (9,954 of 9,956).

```
scripts/test -p heather-k1-modules --test read_back native_reads_back -- --exact
```

The focused master run had 0 passed, 1 failed and 4 filtered out.
Both statements are in [the CLI runner](../lib/native/cli/runner.hthr).
They pass `on_ok` a list of words and arguments whose type depends
on the first parameter type and the tail of the list.

* `Native::Cli::raw_outcome_cons` reads back as `Native::Cli::RawArgs`
  instead of the recursion on the type list with base `Unit` and step
  `RawParsed(x) × A`.
* `Native::Cli::goes_parse_buffer` reads back with a type mismatch.
  It uses `RawArgs([Ty::buffer(w), ..rest])`.

Check the spelling of inferred types next to the two applications of
`on_ok` and compare with the [recursive type in a match](printed-match-inside-a-constructor-argument.md).

## Done when

The test reads back both statements as the same types without
exempting them or relaxing the comparison.
