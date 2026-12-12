---
title: The regex language's compiler: a DFA, its soundness once, and Compile(name)
status: open
labels: [native,compiler,dsl]
created: 2026-11-01
updated: 2026-12-12
area: heather-in-heather
milestone: [nh-front]
---

The `regex` language (`lib/std/text/regex/regex.hthr`, docs/metaprogramming/value-definitions-design.md §4) has its term type, its meaning (`Regex::accepts`, Brzozowski derivatives), a parser and its `regex def` frontend; it has no compiler. This issue is the compiler half of `docs/compilation-vision.md` §3.3.

## Scope

- `Regex::dfa(r)`: a deterministic automaton for `r` (derivatives up to a similarity that makes the state set finite, or a position automaton), and `Dfa::run`.
- `theorem Regex::dfa_sound(r, s): r.dfa().run(s) = r.matches(s)`, proved once for every term.
- A table-driven runner, compiled natively, with its soundness once (done 2026-12-12 as an `owned fn`, `regex_native.hthr`; see the log), and `regex def` publishing `instance Compile(name)` from the soundness theorem, once the `Compile` class exists ([[compile-typeclass-design]]).

## What it assumes from elsewhere

- [[runtime-fn-default-setup]] owns `Compile` instances for `runtime fn`s; assumed here only that a hand or generated instance has the same statement.
- [[generate-group-internal-references]]: with it, `is_hex` can be defined as `is_hex::term.accepts` instead of inlining the term twice.

## Done when

`regex def is_hex = "[0-9a-f]+";` publishes a `Compile(is_hex)` instance whose code is the DFA runner over `is_hex::term().dfa()`, cited by a `runtime fn` that calls `is_hex`.

## Log

- 2026-11-05: gardener: cites a file it shares with [[facts-on-demand]] (`docs/compilation-vision.md`).
- 2026-11-10: The language theory (denotation, derivatives, the derivative automaton and its language theorem) is now owned by [[regular-languages-by-derivatives]] under `math-formal-languages`; this issue keeps the compiler and `Compile(name)`.
- 2026-12-12: The runner, as an `owned fn` rather than a `runtime fn` (the native direction since this issue was filed), and its soundness once, for every table: `lib/std/text/regex/regex_native.hthr`.

  - **Layout.** A table (`regex_table.hthr`) becomes two word lists: `classes`, each byte's class plus one, and `words`, one row of `width = cuts.len() + 2` words per state, the accepting bit in column 0 and in each class's column the next row's *offset* (state × width), so the walk adds and loads with no multiply. States are clamped to one past the last row, a dead row that never accepts and leads to itself, which is what `Table::next`/`accepting` do past the rows; so the layout is total and needs no check of its own (a table the check refuses still runs as its automaton).
  - **Code.** `owned fn regex_run(classes, words, s: List<u8>) → u64`: one routine for every expression. `compile-owned` places it as 2 routines, 150 bytes, certificate kernel-checked with `EndToEnd`; `regex_run_pres_total` closes its precondition by `auto_spec_total`, so the `.s` says `precondition: closed`.
  - **Theorems.** `Table::run_words`: under `Table::Fits` (the layout's offsets fit a word), `regex_run(T.class_words(), T.words(), s)` is `bit(T.dfa().run(codes(s)))`, for every table. `Regex::native_matches` / `native_accepts`: with `T.check(r) = True` it is `r.matches(codes(s))`, and answers 1 exactly on `r.Denotes(codes(s))`. No axioms (`heather axioms Regex::native_accepts --deny-axioms`).
  - **Customers and tests.** `examples/owned-native/matchers.hthr` (`[0-9a-f]+`, `[a-z_][a-z0-9_]*`: check and size by evaluation, the language theorem at every byte string); `lib/_tests/std/text/regex/regex_native_tests.hthr` (evaluated runs, a refusal, a starved table that runs dead); `crates/cli/tests/native_owned.rs::owned_regex_run_matches_checked_tables_from_c` links the `.s` from C with the layouts `heather eval` prints and checks 100 000 random strings against hand-written C matchers. Off the suite, a 16 MiB scan ran in the same order of time as a hand-written C loop over the bytes (one class load and one row load per byte).
  - **Bytes are the letters.** An expression whose ranges stay in ASCII means the same on UTF-8 text; a range above 127 is matched against single bytes, not decoded scalar values.

  - **Frontend.** `native_regex def name = "…";` (beside `regex_native`, since `regex.hthr` cannot import the compiler half) declares what `regex def` does and `name::table`, `name::checked` (`refl`), `name::fits` (`decide`) and `name::native`, the language theorem at the expression, as source (`AsSource`). A source string that does not parse is refused with the reason (probe in the tests module).

  Not done: the table as constant data inside a native program, so that an `owned fn` can call a matcher by name without its caller passing the lists (what a `Compile(name)` for it would need; `Compile` waits on [[compile-typeclass-design]]); a matcher over decoded UTF-8; longest-match tokenisation over a table ([[regular-languages-by-derivatives]]). Met on the way: [[eval-prints-ofnat-list-out-of-fuel]].
- 2026-12-12: The check row by row. One `refl` on `Table::check` runs out of the kernel's conversion budget at about a dozen states. For example, `fn|theorem|match` has 14 states and 18 classes; it needs about 3.3M steps and would only check with about 8 times the budget. Each row re-derives its expression once per class and compares the result against the target row's expression, so the cost grows with states × classes × expression size.

    - **Staging lemmas** (`regex_table.hthr`). `Table::row_ok_at(k)` checks one row. `Table::rows_ok_from(k)` checks the rows from `k` on (`rows.drop(k).all_bit(row_ok)`). `rows_ok_end` gives the empty tail. `rows_ok_step` gives row `k` plus the rows from `k + 1`. `check_of_rows` gives the first row's expression plus the rows from 0, which is `T.check(r) = True`. All are proved once and have no axioms.
    - **Frontend.** `native_regex def` now runs the search in the generator. It writes the table out as a literal (`Regex::src`, `Row::src`, `Table::src`) and declares `name::rows_n` down to `name::rows_0`, one theorem per row, each `Table::rows_ok_step(T, k, refl, name::rows_{k+1}())`. Then `name::checked` is `check_of_rows(…, refl, name::rows_0())`. Each conversion is now the size of one row. Before declaring anything, the generator scans the table for an entry past the rows (`Table::closed`), which is how a search out of fuel shows up. That refuses it by name, at a small fraction of the full check's cost.
    - **Tested** (`regex_native_tests.hthr`) at ten keywords (42 rows) and a token grammar (keywords, identifiers, hex and decimal literals, two-character operators, punctuation: 35 rows, 48 classes), both well past the old limit, with evaluated runs on each. Plus a starved table whose row 0 fails and which `closed` refuses. The kernel's share is now roughly linear in rows.
    - **The generator's cost** was not the search but the evaluator recomputing `let`-bound values at every use ([[generator-let-recomputed-per-use]]). `Regex::table`'s `let states` was re-explored once per row. Staging it through function parameters (`table_cut` / `table_by` / `table_of`, and deriving by one code per class) cut the token grammar's whole declaration group from about 14 s to under 2 s. The generator likewise passes the table as a parameter (`native_regex_found`).
    - **Still open in this direction:** longest-match tokenising over a table (several accepting labels, maximal munch) and a UTF-8 decoding layer; a checked theorem that a generated layout file is the table's (the layout reaches C via `heather eval` today); constant data inside compiled programs, so the tables need not be passed in.
- 2026-12-12: Self-contained matchers: `native_matcher def name = "…";` declares what `native_regex def` does and also `name::classes()` and `name::words()` (the layout as literal `u64` lists) and `owned fn name_run(s)`, `regex_run`'s walk over those constants. `name::code` (`name_run(s) = regex_run(name::classes(), name::words(), s)`) is `refl`, the two lists equal the checked table's layout by evaluation, so `name::run_native` carries `Regex::native_accepts` over: `name_run(s) = 1` exactly on the strings the expression denotes. Compiled, each `nth(i).unwrap_or(d)` on a constant list is a table laid out in the code ([[rt-fixed-arrays-and-tables]], `Stmt::Table`), so C calls `hex_run(s, len)` with no tables. `examples/owned-native/matchers.hthr` declares `hex` and `ident` that way; `native_owned.rs` links both from C and checks them against hand-written matchers on random strings and every single byte. Certifying `hex_run` with cached images is a few seconds. This needed generated source to hold a prefixed item (`owned fn`): `HostMut::publish_source` now elaborates any prefixed item as a top-level one (design §29 of host-elaboration-interface). Costs left: the class read is guarded (`b.as_u64()` then `i < 256`, as `regex_run` spells it, kept so `name::code` stays `refl`), and the words table is laid out once per read site (twice). Next on this thread: longest-match tokenising, then UTF-8.
