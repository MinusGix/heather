---
title: Master red 2026-12-12 — library.rs, native_dropin, native_lift_obj, native_sort (+ native_owned timeout)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-12
updated: 2026-12-12
---

Nightly sentinel on master `8242d5497` (Merge pull request #975).

Suite line: `== suite: INCOMPLETE (4492 passed before death, 7 failed) ==`
(fresh box, exact images). Last green sentinel run: `6ccb4eecf` (2026-12-08,
`== suite: 4400 passed, 0 failed, 5 ignored ==`); 61 first-parent commits
since, most of them direct commits rather than PR merges.

**`scripts/sentinel run` itself crashed after the suite finished**, so there
is no `target/sentinel/report.md` and the built-in bisect did not run:

```
  File "/home/user/heather/scripts/sentinel", line 389, in run
    cpu = target_cpu()
  File "/home/user/heather/scripts/sentinel", line 151, in target_cpu
    return {r[2]: float(r[3]) for r in rows if r[0] == newest}
ValueError: could not convert string to float: ''
```

`target/test-target-timings-full.tsv` has an empty CPU column for the
targets that died or were killed, e.g.
`2026-12-12T09:15:01.318Z	1091.108	crates/cli/tests/library.rs		7373.5` and
the same for `crates/cli/tests/native_owned.rs`. The bisect below was run by
hand by calling the sentinel's own `bisect()` on the three fast targets.

## Failing targets

From `target/sentinel/suite.log`:

```
[done  323/339] crates/cli/tests/library.rs: INCOMPLETE (exit=101, result-lines=0) (1091.11s)
[done  325/339] crates/cli/tests/native_dropin.rs: FAIL (exit=101, 2 failed) (32.76s, 0.1 CPU-s)
[done  326/339] crates/cli/tests/native_lift_obj.rs: FAIL (exit=101, 4 failed) (54.49s, 0.6 CPU-s)
[done  331/339] crates/cli/tests/native_sort.rs: FAIL (exit=101, 1 failed) (12.98s, 0.0 CPU-s)
[suite timeout: exceeded 1800s wall-clock ceiling; 337/339 done, 1 unstarted, killing 1 active: crates/cli/tests/native_owned.rs]
[done  338/339] crates/cli/tests/native_owned.rs: TERMINATED (signal=SIGTERM) (633.37s)
```

### crates/cli/tests/library.rs — `every_library_module_checks`

```
---- every_library_module_checks stdout ----
build: rt_tests (failed):
build: sparse_set (failed):
build: slot_map (failed):
build: swiss_table (failed):
build: bitset (failed):
build: indexing_tests (failed):
build: 1042 modules built ahead, 6 failed
...
thread 'every_library_module_checks' (15232) panicked at crates/cli/tests/library.rs:324:5:
the library does not check:
== lib/_tests/std/tactic (exit status: 1)
...
error: `by auto_induct_with(…)`: a handle is used outside the binder it lives under
  --> /home/user/heather/lib/std/data/bitset.hthr:200:5
    |
200 |     by auto_induct_with(["u64_zero_bit_at", "Bool::or_false_r", "bit_at_bor"], [])
(same error at bitset.hthr:205:5 and :210:5)
error: unbound name `word_at_union_bit`
  --> /home/user/heather/lib/std/data/bitset.hthr:357:5
error: unbound name `word_at_inter_bit`   (bitset.hthr:361:5)
error: unbound name `word_at_minus_bit`   (bitset.hthr:365:5)
error: `BitSet::has_union` is qualified by `BitSet`, which is neither an imported module nor a type or function in scope here with a member by that name
  --> /home/user/heather/lib/std/data/bitset.hthr:378:18
(likewise `BitSet::has_inter` :382:18, `BitSet::has_minus` :386:18, `name_of(BitSet::has_minus)` :434:13)
/home/user/heather/lib/std/data/bitset.hthr: 10 errors
```

The suite log also records `process at 84% of its 300 s CPU rail: 253.4 CPU-s,
heather check --cache-dir …/target/cli-check-images --expectations`, and the
target's output was truncated after 1048576 bytes.

### crates/cli/tests/native_dropin.rs — 2 failed

```
test dropin_objects_link_into_c_behind_libc_signatures ... FAILED <12.681s>
test dropin_spec_has_no_axioms ... FAILED <14.416s>
---- dropin_objects_link_into_c_behind_libc_signatures stdout ----
thread 'dropin_objects_link_into_c_behind_libc_signatures' (16537) panicked at crates/cli/tests/native_dropin.rs:42:5:
memchr8: error: `by grind_using(…)`: the tactic's result is not a term: an argument of type `at(s, toNat(i)) = c` where `at(s, toNat(i)) = ?17` is expected
  --> /home/user/heather/examples/owned-native/dropin.hthr:118:61
    |
118 |             let read: (s.nth(i.toNat()).unwrap_or(0) = c) = by grind_using(["at_is_nth"], []);
    |                                                             ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
error: unbound name `run_spec`
  --> /home/user/heather/examples/owned-native/dropin.hthr:150:26
error: unbound name `run_spec`
  --> /home/user/heather/examples/owned-native/dropin.hthr:155:27
error: unbound name `memchr8_absent`
  --> /home/user/heather/examples/owned-native/dropin.hthr:173:22
...
---- dropin_spec_has_no_axioms stdout ----
thread 'dropin_spec_has_no_axioms' (20933) panicked at crates/cli/tests/native_dropin.rs:60:5:
(same `grind_using` error at dropin.hthr:118:61, then the same unbound names)
```

### crates/cli/tests/native_lift_obj.rs — 4 failed

```
test audit_obj_census_of_gcc_leaf_routines ... FAILED <21.316s>
test audit_obj_separates_lifted_from_proved_and_names_the_gray ... FAILED <21.652s>
test lift_obj_mode1_second_loop_meets_memchr8 ... FAILED <5.024s>
test lift_obj_mode1_third_loop_strlen_by_the_walk_tactic ... FAILED <10.106s>
---- audit_obj_census_of_gcc_leaf_routines stdout ----
thread 'audit_obj_census_of_gcc_leaf_routines' (20803) panicked at crates/cli/tests/native_lift_obj.rs:769:5:
  k_strlen             35  LIFTED (bytes only)     encoder check passed; no functional contract proved; reads memory, branches; proof `c_strlen_refines` refused by the kernel: error: `by grind_using(…)`: the tactic's result is not a term: an argument of type
---- audit_obj_separates_lifted_from_proved_and_names_the_gray stdout ----
thread '…' (20804) panicked at crates/cli/tests/native_lift_obj.rs:632:9:
  first_index     34  LIFTED (bytes only)     encoder check passed; no functional contract proved; branches, reads memory; proof `c_find_refines` refused by the kernel: error: `by grind_using(…)`: the tactic's result is not a term: an argument of type `at(s,
---- lift_obj_mode1_second_loop_meets_memchr8 stdout ----
thread '…' (22700) panicked at crates/cli/tests/native_lift_obj.rs:584:5:
error: `by grind_using(…)`: the tactic's result is not a term: an argument of type `at(s, toNat(i)) = c` where `at(s, toNat(i)) = ?17` is expected
  --> /home/user/heather/examples/owned-native/dropin.hthr:118:61
error: unbound name `run_spec`
  --> /home/user/heather/examples/owned-native/dropin.hthr:150:26
```

### crates/cli/tests/native_sort.rs — 1 failed

```
---- sort_agrees_with_slice_sort stdout ----
thread 'sort_agrees_with_slice_sort' (26900) panicked at crates/cli/tests/native_sort.rs:51:5:
error: `simp_only`: the two sides do not meet
  left:
    with_byte_within(sift(ys ++ Cons(z, rest), n, j, zero_extend(56, b)).after, n, sift(ys ++ Cons(z, rest), n, j, zero_extend(56, b)).value, b)
  right:
    with_byte_within(sift(with_byte_within(ys ++ Cons(z, rest), n, j, unwrap_or(nth(ys, toNat(j - ofNat(1))), ofNat(0))), n, j - ofNat(1), zero_extend(56, b)).after, …
  route: no law fired
  blocked at the normal form:
    `List::sift::False::False`: its side condition `zero_extend(56, byte_within(ys ++ Cons(z, rest), n, j - ofNat(1))) <= zero_extend(56, b) -> False` is not a hypothesis here, and nothing discharged it
    `List::sift::False::True`: its side condition `zero_extend(56, byte_within(ys ++ Cons(z, rest), n, j - ofNat(1))) <= zero_extend(56, b)` is not a hypothesis here, and nothing discharged it
    `List::sift::True`: its side condition `j = ofNat(0)` is not a hypothesis here, and nothing discharged it
  --> /home/user/heather/examples/sort/sort.hthr:128:28
    |
128 |                         := simp_only(List::insert_at, fill, List::sift, read, discharge := bv_omega),
error: unbound name `insert_at_inserts`        (sort.hthr:186:21)
error: unbound name `sort_from_sorts`          (sort.hthr:225:5)
error: unbound name `sort_in_place_sorts`      (sort.hthr:232:9)
```

### crates/cli/tests/native_owned.rs — terminated by the suite ceiling

Not a test failure: the suite's 1800 s wall-clock ceiling killed it at
633 s with 7 of 14 tests reported as "running for over 60 seconds". Not
bisected.

## Bisect (first first-parent commit after `6ccb4eecf` at which the target fails)

| Target | First failing commit | PR |
|---|---|---|
| native_dropin.rs | `c3cd90afe` Retire legacy grind.hthr (~3.4k LOC) onto hgrind facade and enforce interface withholding in tactic Host | none (direct commit) |
| native_lift_obj.rs | `c3cd90afe` (same) | none (direct commit) |
| native_sort.rs | `93a605478` elab, cli, cache: direct kernel emission for omega/bv_omega, linter --fix, and heather probe — **unreliable**, see below | none (direct commit) |
| library.rs | not bisected (one step is ~18 min) | — |
| native_owned.rs | not bisected (timeout, not a failure) | — |

The commit before `c3cd90afe`, `73edf4246`, passed both dropin and lift_obj
(`== suite: 11 passed, 0 failed, 0 ignored ==` in `bisect-73edf4246717.log`).

The native_sort blame is just the first commit in the range, and it does not
show the head's error: at `93a605478`, `3336f267f` and `5c90005c8`
native_sort fails with
``error: `BitVec::toInt_ofInt_of_fits` is qualified by `BitVec`, which is neither an imported module nor a type or function in scope here …``
and no `the two sides do not meet`. The head's `simp_only` error first shows
up in the logs at `b148c7ce3` and `22e9bd7cf`. So master was red for
native_sort for a different reason over part of the range, and the commit
that introduced the current `simp_only` failure has not been pinned down.

## One cause or several

native_dropin and native_lift_obj share one cause: the same `grind_using`
error at `examples/owned-native/dropin.hthr:118:61`, bisected to the same
commit. library.rs (`auto_induct_with` in `lib/std/data/bitset.hthr`) and
native_sort (`simp_only` in `examples/sort/sort.hthr`) fail with different
errors in different files, so the logs point to at least three separate
failures.
