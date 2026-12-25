---
title: Editor colours for today's syntax
status: open
labels: [editor, tooling, syntax, lost-in-cutover]
area: infrastructure
created: 2026-12-01
updated: 2026-12-23
milestone: [none]
---

Neither editor grammar knows the language of today. `lib/` has 1,013 files, and each of these words is missing from
`tree-sitter-heather/grammar.js`, its `syntax-inventory.json`, and Zed's `highlights.scm`:

| Word | Files in `lib/` that use it |
| --- | --- |
| `namespace` | 602 |
| `Sort` | 423 |
| `generalizing` | 313 |
| `struct` | 247 |
| `inst` | 63 |
| `register` | 57 |
| `implicit`, `laid`, `owned` | 28, 22, 10 |
| `where`, `tactics`, `coinductive`, `var`, `const`, `corec`, `mutual`, `pub`, `derive` | few or none, but `crates/syntax-v2/src/lex.rs` or `parser.rs` has them |

The TextMate grammar in `editors/vscode` lacks all of them too, except that it colours the name after `namespace` in some places.
Zed's `outline.scm` doesn't list `struct`, `coinductive` or `namespace`. Both still have `datarepr` and `meta`, and the TextMate one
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

Signs that came in since: `∣` (as strong as `<`), and `λ => e` without a parameter. The TextMate grammar has the first.
`test P;` as a declaration, and `impl Write` as a type. The TextMate grammar has both.

Notation is changing now ([the plan](../docs/library/surface-plan.md)), so the test is
worth more than one more update by hand.

`scripts/check-tree-sitter-inventory.js` compares the words with the parser. It stops at once, because it opens `crates/syntax/src/parser.rs`. Pointing it to `crates/syntax-v2/src/lex.rs` and `parser.rs` is a small first step, before the list is written by the crate. `editors/zed/extension.toml` also names a commit of the grammar that is months old.

The text before the move to K1: `git show legacy-final-2026-12:issues/tree-sitter-grammar-drift.md`.

## From merged issues

- [[textmate-vscode-syntax-highlighting]]: The TextMate grammar should have fixtures too, with half-written source among them. Publishing the VS Code extension is a separate decision.
- [[machine-readable-syntax-manifest]]: The list should have a version, the file suffix, reserved and contextual words with their roles, comment and string delimiters, and fixed operators. A test should parse expressions to confirm the exported strengths rather than trust the numbers. Parsing must not become driven by it.
