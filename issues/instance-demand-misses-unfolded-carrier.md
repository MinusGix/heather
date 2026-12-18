---
title: Under --cache a strict comparison had no Decide instance unless a non-strict one came first
status: closed
labels: [elaboration,traits,cache,decidability]
area: language
created: 2026-12-18
updated: 2026-12-18
---

The same file was accepted by `heather check` and refused by
`heather check --cache` on a warm cache:

```
import bool;
import nat;

fn lt(a, b: Nat) → Bool { a < b }
```

```
error[elab/unclassified]: this is a proposition, but a `Bool` is expected here, and it has no `Decide` instance to read its decision as one
```

With a `fn le(a, b: Nat) → Bool { a <= b }` anywhere before it in the
module, both runs accepted it. Without `--cache`, or with `--cache` on a
cold cache (the imports elaborated in that run), it was accepted.

Found 2026-12-18 while choosing how the copy of Rattle's x86-64 model
([[rattle-x86-model-adoption]]) spells its Boolean comparisons: the model
has 449 of them, and the readable spelling is the comparison itself read
as its decision.

## Cause

`Decide<n < m>` has no instance of its own. `Nat::Lt(n, m)` is
`Nat::Le(n + 1, m)`, and the search meets `Decide<Nat::Le(n, m)>`'s
instance because a candidate's conclusion is compared with the goal by
conversion, which unfolds `Nat::Lt`.

That only happens once the instance is a candidate. When imports are
replayed from the cache, their instances are elaborated on demand, and
`Resolve`'s `demand_instances_for_goal` asks the demand index for the
class at the leaf of the goal's carrier as written (`Decide` at `Lt`). The
index keys an instance by the carrier it is declared at (`Le`), so nothing
was asked for and the search failed, unless an earlier goal written with
`<=` had already brought the instance in. The verdict depended on what
else the module had decided so far, and on whether the cache was warm.

## Fix

After a failed search has nothing to wait for at the carrier as written,
`demand_instances_for_goal` follows the carrier's transparent reducts
(`Unfold::InstanceCarrier`, 8 head steps) and asks the index at each new
head it reaches. It runs only on the failure path of a search in demand
mode, and only moves the demand-driven answer toward the one a full
elaboration of the imports gives.

`lib/_tests/std/core/decide_strict_first_tests.hthr` is the regression
probe: a module whose first decision is a strict comparison, at `Nat` and
at `Int`. An unpatched binary refuses it under `--cache` on a warm cache.

## Not done

A hermetic two-module reproduction for `crates/cli/tests/` (a class with a
value-indexed instance at one defined proposition, asked for at another
that unfolds to it) was tried and did not resolve even without the cache:
the candidate is rejected with "could not infer the implicit argument `m`"
where the library's `Decide<Nat::Le(n, m)>` infers it. That difference was
not run down; it may be a second finding about value-indexed instances at
carriers outside the standard library.

## Log

- 2026-12-18: Fixed as described (crates/elab/src/resolve.rs, `Unfold::InstanceCarrier`). Checked: the probe file under `--cache` on a warm cache with a binary from before the change (refused) and after (accepted); `scripts/test --fast -p heather-cli --test unified_demand_cache --test demand_index --test check_only_demand --test lazy_umbrella`, 34 passed.
