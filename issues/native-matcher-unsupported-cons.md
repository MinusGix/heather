---
title: native_matcher refuses refname with unsupported constructor Cons
status: open
labels: [native,compiler,dsl]
area: heather-in-heather
milestone: [nh-front]
created: 2026-12-18
updated: 2026-12-18
---

In `perf/bench/regex/routes.hthr`, declaring `refname = "refs/(heads|tags)/[a-z0-9_/]+"` with `native_matcher def` instead of `native_regex def` fails during generation with `unsupported constructor Cons` for `refname_run`. The generic path (`native_regex def` plus `regex_run`) succeeds. The same failure was seen at `cc9d42495737` and `fc19428d3360` (docs/native/regex-benchmarks.md, "ALSO FAILING ON MASTER").

The message comes from `reflect_record_update` in `lib/lang/ownership/owned.hthr`, the last fallback of `reflect_ctor`. One guess, not yet confirmed: `closed_table` returns `None` for `refname::words()` or `refname::classes()`. The read then falls through to the list path, and the literal's `Cons` chain reaches the constructor reflector. `hex`, `ident` and `word` succeed. To find the cause, compare their literals and sizes against refname's, and check `closed_table`'s `HGlobal` and `table_words` conditions on them.

## Done when

`native_matcher def refname = …` generates and certifies `refname_run` and `refname_scan`, or the refusal names the real limit (for example a table size) in a message that says what to change.
