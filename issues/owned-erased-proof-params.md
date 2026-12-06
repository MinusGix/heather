---
title: "owned fn: erased proof parameters (`∥P∥` and `P`) on top-level signatures, their bounds feeding unchecked access"
status: closed
labels: [ownership,native,proofs]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-06
---

A top-level `owned fn` could not take a precondition: `get_unchecked(xs: List<u64>, i: u64, h: ∥i.toNat() < xs.len()∥)` or `h: i.toNat() < xs.len()` was refused with `parameter N has an unsupported type (words, List<T>, and records of them are reflected)`. Only a lifted loop's squashed fact parameters (`__invN_k`, `__freeN_k`, [[owned-loop-invariant-facts]]) were erased, by name. So a kernel whose caller already knows an index is in range (a Briggs–Torczon sparse set's `x < universe`) had to re-test it, or use the total read and pay a length compare and a join.

## Done when
- A parameter whose type is a proposition is erased at reflection: no word in `<name>::schema`/`::ir`, the bytes level, or `compile-owned`'s System V ABI; callers and self calls pass no argument for it.
- The bounds it states (through `∥…∥` and `∧`; `i < xs.len()`, `i.toNat() < xs.len()`, `i < xs.len_u64()`) are known at entry, so `xs.nth(i.toNat()).unwrap_or(d)`, `xs[i.toNat()] := v` reflect to plain loads/stores (`xs.at(…)`/`xs[i]` already were) and `owned::check_ok` holds.
- `compile-owned` certifies (`EndToEnd`) and runs such a function, its code holding no length compare.
- Any other type with no layout is still refused, the parameter named.

## Log

- 2026-12-06: Done. lib/lang/ownership/owned.hthr: `is_proof_ty` (a comparison, an equation, `∧`/`∨`/`¬`/`↔`, `True`/`False` by the type's head; a squash, which the host's view shows no layer of, by proof irrelevance — two assumed inhabitants convert — as `runtime fn`'s `rt_is_proof_ty` reads one) is asked before `intern_ty`; `open_params_go` erases such a parameter, records `keep` (per source parameter) and the bounds `proof_bounds` reads off its type (`Inside` facts over the reflected arguments, known at entry by `REnv::opened`). A squash's carrier and a conjunction the view shows no layer of are read by matching a helper's conclusion (`squash_carrier_of`, `and_parts_of`) and taking the codes back as types (`as_type`). Self calls pick arguments by `REnv.keep` (`keep_args` in `as_self_call_args` and the `ih` call), callers by `CalleeSig.keep` (`open_ty_params` erases the same parameters), and returned views and tuple components are renumbered past the erased ones (`rv_kept`). The refusal now names the parameter: ``parameter 1 (`f`) has an unsupported type (…; a proposition, `∥P∥` or `P`, is erased)``.

  (Showing `Squash` in the tactic host's view as `HGlobal` was tried first and dropped: the `runtime fn` reflector, lib/native/runtime/, relies on a squash viewing as `HOther` to erase it.)

  Tests: lib/_tests/lang/ownership/owned_erased_proof_tests.hthr (squashed and plain bounds, a word bound, an erased parameter between reflected ones, two `&mut` lists under a conjunction and one under half of it, a caller and a self call passing nothing, function- and `Type`-typed parameters still refused). examples/owned-native/erased.hthr (`get_unchecked`, a Briggs–Torczon `sparse_member`, `swap_at`) compiles, certifies and runs in crates/cli/tests/native_owned.rs; `get_unchecked`'s code is `mov rcx, rdx; shl rcx, 3; add rcx, rdi; mov rcx, [rcx]; mov rax, rcx; ret`. The native entry leaves the bound open (`precondition: open` in the `.s` header): the caller meets it.

  Follow-up: `xs[i]`'s `:= infer` does not look through a squashed hypothesis, so under `h: ∥i.toNat() < xs.len()∥` write `xs.nth(i.toNat()).unwrap_or(0)` (plain here) or `xs.at(i.toNat(), h := Squash::recover(h))`; see [[infer-through-squash-hypothesis]].
