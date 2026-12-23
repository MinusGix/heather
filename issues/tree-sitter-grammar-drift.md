---
title: Editor colours for today's syntax
status: open
labels: [editor, tooling, syntax, lost-in-cutover]
created: 2026-12-01
updated: 2026-12-23
milestone: [[none]]
---

Neither editor grammar knows the language of today. `lib/` begins 2028 lines with
`namespace`, 740 with `struct` and 143 with `inst`. `tree-sitter-heather/grammar.js` (Zed)
has none of `namespace`, `struct`, `mutual` and `register` as a word, and the TextMate
grammar in `editors/vscode` doesn't have `struct`. Both still have `datarepr` and `meta`, and the TextMate one
`runtime` and `// expect-error`, which are gone.

```heather
namespace Point {
    struct Point { x: Nat, y: Nat }
}
```

The check that should notice, `scripts/check-tree-sitter`, can't pass: it ends with
`cargo test -p heather-syntax`, a crate that is gone, and reads
`docs/showcase/showcases.tsv`, whose files don't parse any more. No suite runs it.

## Wanted

- Both grammars follow `crates/syntax-v2`, and every file in `lib/` parses with the
  Tree-sitter one.
- The words and operators come from one list that `crates/syntax-v2` writes, with the
  strength and side of each operator. A test compares `tree-sitter-heather/syntax-inventory.json`
  and the TextMate file with it. The list says nothing about the grammar itself.
- `scripts/test` notices when a new word is missing from a grammar.

Known from before: `export import m;` and list patterns such as `[a, b, ..rest]` were
missing already in the old grammar.

Notation is changing now ([the plan](../docs/library/surface-plan.md)), so the test is
worth more than one more update by hand.

The text before the move to K1: `git show legacy-final-2026-12:issues/tree-sitter-grammar-drift.md`.

## From merged issues

- [[textmate-vscode-syntax-highlighting]]: The TextMate grammar should have fixtures too, with half-written source among them. Publishing the VS Code extension is a separate decision.
- [[machine-readable-syntax-manifest]]: The list should have a version, the file suffix, reserved and contextual words with their roles, comment and string delimiters, and fixed operators. A test should parse expressions to confirm the exported strengths rather than trust the numbers. Parsing must not become driven by it.
