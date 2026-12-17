---
title: The PR lane is red at master 1b52f37: strict loaders refuse the prelude's import cycle, the library gate refuses 36 test modules, and four more tests
status: open
labels: [testing,regression,library]
area: infrastructure
created: 2026-12-17
updated: 2026-12-17
---

`scripts/test --pr` is red at `origin/master` 1b52f37 (2026-12-16): 20
failed tests in 13 targets, 4842 passed. Seen from
`claude/intelligent-gauss-fc85as`, which changes no Rust and, under `lib/`,
only `bv_decide` and `bv_normalize`. Sections 1 to 3 were reproduced with
`lib/` restored to the branch's base; sections 4 and 5 are in modules whose
import closure does not reach either tactic.

## 1. Strict-loader users reject the prelude's import cycle

`lib/std/algebra/ordered_field.hthr` imports `linarith` and
`lib/std/tactic/linarith.hthr` imports `ordered_field`: the two-module SCC
made on purpose by wave F5 of [[theory-modules-after-their-tactics]]
(2026-12-14). `check` loads it through the cycle-tolerant loader. Every
caller of `loader::load_graph` (`allow_cycles: false`) still refuses it,
and since the prelude `common` imports `ordered_field`, that is every
module they load:

```
import cycle: ordered_field -> linarith -> ordered_field
```

Failing for it:

- `crates/core-kernel/tests/library_sweep.rs` (5 tests), `c0_sweep.rs` (2),
  `k0_5_sweep.rs` (1), `bytes_level_sweep.rs` (1), `k0_alg_sweep.rs` (1);
- `crates/cli/tests/probe.rs` (2 tests);
- `crates/cli/tests/web_bundle.rs`: `the_sorting_closure_replays_whole`;
- `crates/elab/tests/frontend_bench_smoke.rs` (2 tests; its corpus fixture
  loads `lib/std/tactic/bitvec_omega.hthr`).

The callers: `crates/cli/src/export_k0.rs`, `probe.rs`, `web_bundle.rs`,
`world.rs`, `main.rs` (one site) and the core-kernel sweeps. So
`heather export k0`, `heather probe` and the web bundle cannot load the
library at all at the moment, and the K0 sweeps check nothing.

Either those callers learn the SCC (as `lib-closures` and
`support::library` did in waves B2 and B3), or the cycle goes back to two
acyclic modules.

## 2. Two elaborator tests

- `crates/elab/tests/lib_std_ordered_field.rs`,
  `nothing_in_the_interface_decides`: expects `unbound name le_dec`, gets
  `no instance for Cmp<A>`.
- `crates/elab/tests/indexed_route_2b_gen.rs`,
  `an_undetermined_instantiation_is_rejected_and_names_both_escapes`: gets
  `cyclic dependency between declarations: count -> a -> count`.

## 3. `perf obj` heatmap text

`crates/cli/tests/perf_obj.rs`,
`perf_obj_decodes_swiss_flat_insert_and_prefetcht0`: a text expectation on
the heatmap.

## How each was checked

On the branch with `git checkout <base> -- lib` (the library as at the
branch's base, no Rust differences from master):

```
scripts/test --fast -p heather-core-kernel --test library_sweep --test c0_sweep --test k0_5_sweep --test bytes_level_sweep --test k0_alg_sweep
scripts/test --fast -p heather-cli --test perf_obj --test probe --test web_bundle
scripts/test --fast -p heather-elab --test family_indexed --test family_library -- <the two test names>
```

2 passed and 10 failed; 9 passed and 4 failed; 0 passed and 2 failed.

## 4. The library gate: folders of `lib/_tests` checked in one run

`crates/cli/tests/library.rs`, `every_library_module_checks`: 36 modules
refused, all under `lib/_tests` (`std/core`, `std/tactic`, `lang`,
`lang/ownership`, `native/runtime`). The commonest errors, by count: 38
`unbound name`, 27 of

```
error[elab/unclassified]: `count_down#obl_1` is a generated name and is not part of the surface — write `count_down::obl_1` (docs/native/repr-access-spellings-design.md §2)
  --> lib/_tests/std/core/early_return_tests.hthr:100:5
```

at a recursive call or a `for` in the module's own source (the elaborator
names its own obligation, then refuses the name), and the rest follow
(`has no member`, tactics that fail on the missing declarations).

It is not stale images. With a new cache directory and no
`--accept-stale-images`:

```
$ HEATHER_KERNEL_WORKERS=1 target/debug/heather check --limits dev,cpu=1800 --cache --cache-dir <empty dir> --expectations lib/_tests/std/core
lib/_tests/std/core: FAILED — 12 errors, 10 warnings
```

and it is the folder: straight after, with the same flags,
`early_return_tests.hthr` alone, `loop_tests.hthr` alone and the two
together each check (`ok (cache)`, their `// expect-error` refusals
matched). Both modules declare a `count_down`. Which other module of the
folder it takes was not narrowed.

35 of the 36 modules cannot see `bv_decide` or `bv_normalize`. The one that
can, `lib/_tests/std/tactic/induct_owned_loop_tests.hthr`, fails on
`a decreases measure is a Nat: unbound name toNat` at a `while`, the same
kind of error as its neighbours.

## 5. The README example

`crates/cli/tests/readme.rs`, `readme_examples_check`:

```
examples/readme/lines.hthr did not check:
error[elab/unclassified]: `runtime fn List::newlines`: the generator failed: runtime: `List::newlines::ext` is not in scope (`import runtime;` and the modules …
  --> examples/readme/lines.hthr:20:1
```

Not reproduced outside the suite: from source the file's closure passes
the 120 CPU-second rail in `rt_reflect::rt_arm_body` before it gets there.

## Why it went unseen

A `--pr` or `--fast` lane replays images for modules whose source did not
change, and the suite's 30-minute ceiling can end a cold run inside the
library gate (it did here, the first time: `INCOMPLETE`, 16 targets
unstarted). The run above had `HEATHER_SUITE_TIMEOUT_SECS=6000`.

## Log

- 2026-12-17: Two additions from the branch that found these (`claude/intelligent-gauss-fc85as`, whose only library change is to `bv_decide`/`bv_normalize`). (1) A from-source check, empty cache, of the 58 library modules whose import closure reaches those two files: 56 ok, 2 refused, neither by the change. `lib/_tests/std/tactic/induct_owned_loop_tests.hthr` is refused at line 127 (``a `decreases` measure is a `Nat`: unbound name `toNat` ``) with the two tactic files at their pre-change contents as well, alone, from an empty cache and again on the second run; so §4's "each module alone checks" does not hold of every one of the 36, only of the two tried there. `lib/_tests/native/data_native_equiv_tests.hthr` is refused inside two of its imports (`eytzinger_native.hthr:33`, `static_btree_native.hthr:42`: `…#State` is a generated name), which do not import either tactic. (2) `examples/owned-native/refinement.hthr` is refused from source with no cache (`60:49`, a type mismatch at `choose(p, cost).correct.left` passed to `refines_of_same`), with the pre-change tactic files as well; `crates/cli/tests/native_owned.rs` checks that file with `--deny-axioms`, and that test was not among the lane's twenty failures, so either the lane did not select it or it is not reached. Not looked into further. (3) A thirty-second case of a verdict that depends on the cache, which may or may not be §4's cause: [[ring-word-difference-refused-over-replayed-imports]].
