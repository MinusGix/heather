---
title: "`--timings` has no row for a theorem that states `Exists<…>`, nor for some record-valued ones"
status: open
labels: [tooling,performance,diagnostics]
area: infrastructure
created: 2026-12-17
updated: 2026-12-17
---

Found 2026-12-17 while costing the first theorems over the generated x86-64
model (`isa/x86_64/x86isa_tests.hthr`): the two client theorems there, both
stating `Exists<…>(λ t => …)`, have no row in the `--timings` table, so the
table says nothing of what they cost. They are checked: a false variant is
refused.

## Reproduction

```
import logic;
import nat;
import list;

fn pair_of<A>(x: A) → List<A> {
    [x, x]
}

theorem after_plain(n: Nat): pair_of(n).len() = 2 { refl }

theorem with_exists(n: Nat): Exists<Nat>(λ t => t = n ∧ pair_of(t).len() = 2) {
    Exists(n, ⟨refl, after_plain(n)⟩)
}

theorem with_and(n: Nat): n = n ∧ pair_of(n).len() = 2 {
    ⟨refl, after_plain(n)⟩
}
```

`heather check rows.hthr --timings rows.tsv` writes `item` rows for
`after_plain` and `with_and` and none for `with_exists`. A theorem whose
statement is a record applied to values (`theorem with_record(n: Nat):
Both(n)`) gets its row in this file; `x86_add_rr64_straight` in
`isa/x86_64/x86isa_alu.hthr`, which states a generic record
(`X86Straight<A, B, C, D, E>(ops, item)`), does not. `fn` declarations have
no rows in either file.

With `--kernel-workers 1` every declaration of both files has its row,
`fn`s included (`two_adds_run` 26 ms, `two_adds_sq_run` 10 ms). So the rows
are lost at the default gate width, not by the kind of declaration.

## What to settle

- Which declarations are meant to have a row. If `fn`s and data-valued
  theorems are left out on purpose, the table's total under-reports a file
  made of them and `scripts/timings` should say how many declarations it
  did not see.
- Where the row is lost. Item scopes are opened in three places
  (`crates/elab/src/module_pass.rs`, `crates/elab/src/parallel_theorems.rs`);
  since one worker keeps every row, look at what the parallel path does
  with a declaration's scope when its gate work is handed to a worker.
