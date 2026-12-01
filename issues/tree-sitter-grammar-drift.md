---
title: tree-sitter grammar does not parse eight library files (export import, list patterns)
status: open
labels: [editor,tooling,syntax]
created: 2026-12-01
updated: 2026-12-01
---

`scripts/check-tree-sitter` fails on master (seen 2026-12-01 while adding
`rewrite_statement`, [[rewrite-conveniences]]): the corpus pass reports
eight library files the compiler accepts but the tree-sitter grammar does
not parse. The set is identical with and without that change.

- `export import m;` (re-export of a whole module,
  docs/language/modules-design.md §3.9): lib/std/tactic/tactics.hthr,
  lib/std/num/numbers.hthr, lib/std/bitvec/words.hthr,
  lib/native/runtime/{runtime,runtime_data,program}.hthr.
- List patterns with a rest / one element as match arms (`[a] => …`,
  `[a, b, ..rest] => …`): lib/_tests/lang/list_pattern_tests.hthr:9.
- lib/native/runtime/rt_lower_defined.hthr:919 (`MISSING identifier` inside
  a record literal `measure: …, bound: Nat`) — not yet diagnosed.

So the editor grammar drifted from three parser features without the check
being run. Fix the productions in tree-sitter-heather/grammar.js, regenerate,
and consider whether `scripts/test --pr` should run the check when
crates/syntax/src/parser.rs changes.
