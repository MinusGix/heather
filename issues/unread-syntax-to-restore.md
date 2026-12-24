---
title: Decide which parsed forms that K1 refuses should come back
status: open
labels: [elaborator,syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The parser and the formatter know more forms than K1 has a meaning for. `heather check` and `heather build` now refuse those that nothing
reads, each with what to write instead. [readers.rs](../crates/syntax-v2/src/readers.rs) lists every form and who reads it. Before, many of
them were accepted and dropped, so that a program meant something else than it said.

Each needs a decision: give it a meaning, or remove it from the parser, the formatter and the editor grammars.

| Kind | Refused forms |
|---|---|
| Before a declaration | `partial`, `owned`, `runtime`, `pkg`, `evidence`, `csimp`, `rule`, `meta`, `regex`, `native_regex`, `native_matcher`, `register def`, `laid` and any other word |
| Declarations | `codata`, `datarepr`, `designation … at`, `def x = …` without a type, `depth`, `unfolding`, `varies`, `out`, `fn` as a field, `spec` before a field, `move` before a parameter, `(x: A, y: B)` as a result, `import … as`, `import … for tactics` |
| Statements | `let { … }`, `cases`, `invert`, `suffices`, `require`, `let code`, `invariant` ([[loop-invariant-in-source-k1]]) |
| Patterns | `C { … }`, `[a, ..rest]`, `match h: x as …` (without `as` it works, and that is enough) |
| Expressions | `·`, `decreasing`, `within`, `a[i..]` and `a[..i]`, `⟨x \|⟩`, `.. := x` in an update, `code` ([[match-on-a-name-called-code]]), `$x`, `move x`, `copy x`, `&{…} T`, `all_goals` |

`let { a, b } := x` is the first to consider. Patterns can name their fields now, as in `C(a := x, ..)`, so its meaning is there already.

`spec fn` is accepted, and only `heather build --export` reads it ([[spec-fn-in-compiled-code]]).

Near to this: [[apply-before-parenthesis]].

## Done when

Every row is decided, and the parser reads no form that K1 always refuses.
