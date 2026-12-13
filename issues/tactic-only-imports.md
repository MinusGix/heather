---
title: Tactic-only imports: a module uses grind without putting the tactic library in its clients' closure
status: closed
labels: [tactics,modules,design]
area: language
milestone: [tac-general]
created: 2026-11-08
updated: 2026-12-12
---

A module that proves something `by grind()` has to `import grind`. The
import puts grind's whole closure (`char`, `string`, `tactic`, `derive`,
`egraph`, `grind`) into that module's world and into the world of every
module that imports it. The proof terms grind returns do not need any of
that. They cite `trans`, `sym`, `cong` and a few small lemmas of grind's own
(`grind::congr`, `congr_fun`, `exfalso`, `elim_false`, `succ_inj`, `defn`),
which could live in `logic`. The tactic is needed while the module is
elaborated. The declarations are not needed afterwards.

This has decided where grind may be used:

- `grind-library-sweep`'s log (2026-11-02) left `Int::neg_add` and
  `Memory::set_set_comm` by hand even though grind closes them. The reason
  given: importing grind into `int`/`memory` "would put the tactic library
  in every client's closure".
- `docs/tactics/grind-design.md` §14.5–§14.6: the x86 conversions were taken back
  because of the closure's cost on the bundled native path. Importing
  `tactic` into `x86_64_asm_table` also shadowed that module's own `At`
  with `Note`'s. That is a scope leak into the client's names, not only a
  cost.

[[grind-closure-cost]] and [[tier2-constructor-value-cost]] make the
closure cheaper. This issue makes it not the client's: an import whose
names are in scope only for `by` blocks and tactic arguments, and that does
not enter the importing module's exported closure. Lean 4's `meta import`
and Racket's phase-1 `require` are the precedents.

Design questions:

- **Spelling and scope.** `import grind for tactics;` (or `meta import`).
  The imported names resolve only inside `by …` and tactic-argument
  positions, and are never visible to the module's own declarations.
- **The world a proof is checked in.** The returned term is checked against
  the module's ordinary world. A term that cites a tactic-only declaration
  is refused, with a note that names the declaration. So the lemmas a
  tactic's certificate cites must live in an ordinary import (for grind,
  move its six lemmas into `logic`).
- **Images and caches.** The module image records tactic-only imports
  apart from ordinary ones. Clients load only the ordinary ones. The cache
  key still covers the tactic modules, because a different tactic may
  produce a different term (`docs/infrastructure/module-interface-cutoff-design.md` decides
  whether that is an interface change).
- **Cycles.** A tactic-only import of a module above the importer (`nat`
  using grind, which imports `nat`) stays refused. This issue does not open
  `nat`/`list` to grind.

Done when `int.hthr` proves `Int::neg_add`'s `Succ` step by `grind_using`
through a tactic-only import, the module list of a client of `int` gains no
module, and a negative control shows that a tactic-only name used outside a
`by` is unbound.

## What it assumes from elsewhere
- **[[grind-closure-cost]]** owns the cost of the closure itself. Assumed
  here: only that the cost is paid by the importer and not by its clients
  once this lands.

## Log
- 2026-11-08: `char` and `string` are in the common prelude now (Minus:
  "for `import char; import string;` we can put those in prelude";
  `lib/std/core/common.hthr` exports `Char` and `String`), so every module
  after the facade has them and grind's closure adds `tactic`, `derive`,
  `nat_map`, `egraph` and `grind`. grind's certificate also cites
  `grind::congr_dep` now (docs/tactics/grind-design.md §15.1), a seventh lemma to
  move.
- 2026-12-04: Landed `import m for tactics;` (docs/language/modules-design.md §3.10). Names of `m` resolve only while a `by`'s tactic expression is elaborated and its tactic runs (`Elaborator::tactic_scope`); a `by` whose proof cites a declaration only the tactic-only imports reach is refused naming it (`Host::run_by`). The image's scope records them apart (`Scope::tactics`); the semantic session elaborates the importer over its imports' and tactic imports' world together and moves the delta onto its ordinary world (`check_over_tactic_world`), which it is published over and its clients build on; the key covers the tactic world's extra modules. grind's and the blackboard's certificate lemmas moved to `logic` (`eq_congr`, `eq_congr_fun`, `eq_congr_dep`, `eq_of_false`, `eq_succ_fn` (grind's seed atom, cited too), `eq_succ_inj`, `eq_defn`, `eq_rfl` (grind cited `tactic::rfl`), `eq_subst_l`/`_r`; `false_elim` for `elim_false`).

  The done-when's `int` cannot be the site: `int` is in the common prelude's closure since `char`/`string` joined it (2026-11-08 log), and grind, like every module outside that closure, imports `common`, so `int → grind` is an import cycle (the issue's own **Cycles** rule; grind's closure holds `int`). Instead the library's ordinary grind importers that only use it in `by`s now import it for tactics: `round_real`, `parser_diagnostics`, `linux_world_co`, `native_structured_meaning` (and `tactic` too in the first two). Their clients' worlds lose grind, `nat_map`, `egraph`, `derive` (and `tactic` for the first two). Held by `lib/_tests/std/tactic/tactic_import_tests.hthr` (grind proofs through a tactic-only import, plus negative controls: a grind name outside `by` unbound bare and qualified, a `by` citing a grind declaration refused), `tactic_import_client_tests.hthr` (a client: the theorems, no grind name, no `by grind`), and `a_tactic_only_import_is_in_no_world_but_its_importers_elaboration` (crates/cli/tests/semantic.rs: the importer's and client's worlds hold no tactic module; an edit to it rebuilds the importer and replays the client).

  Not done: the process still loads/replays the tactic modules when the importer's image hits (the loader reads import lines before any image lookup).
- 2026-12-12: A limitation shared with [[check-single-item-measurement]] surfaced while adding a tactic-only import. At 6a1feb1da, heather check --cache --only swiss_update_valid lib/std/data/swiss_table.hthr says no module declares the theorem even after a successful whole-file check. In crates/cli/src/semantic.rs, check_over_tactic_world deliberately skips slice replay and does not mark the requested names as met. This affects modules whose tactic imports extend the ordinary dependency closure. The CLI could explain the limitation or support selective elaboration over the extended closure.
