---
title: "Regular languages: finitely many derivatives, laws, and lists of rules"
status: open
labels: [stdlib,mathematics,automata,lexer]
area: mathematics
milestone: [math-formal-languages]
created: 2026-11-10
updated: 2026-12-24
---

`lib/std/text/regex` has regular expressions with their meaning, matching by
derivatives with its theorem (`Regex::accepts_iff`), automata, the checked table,
UTF-8 and the longest match (`Dfa::longest_sound`, `longest_maximal`).

## What is left

- **Finitely many derivatives.** Up to the order, grouping and repetition of the
  alternatives, an expression has finitely many derivatives. With that
  theorem the automaton is built for every expression. Today the table is
  checked for the one at hand.
- **The laws of languages** as a file of their own: union, concatenation and star
  up to "the same words". [[kleene-algebra-with-tests]] would use them.
- **A list of rules.** A tokenizer has several expressions, takes the longest
  match and, among equals, the first rule. State that and prove it for the
  table. [[lexical-grammar-as-data]] would use it.

The compiled matcher is [[regex-dfa-compiler]].

## Done when

The first and the third are theorems.

The text before the move to K1: `git show legacy-final-2026-12:issues/regular-languages-by-derivatives.md`.
