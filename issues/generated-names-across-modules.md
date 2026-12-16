---
title: Checking independent modules together rejects generated helpers with the same local name
status: closed
labels: [frontend,elaboration]
area: language
created: 2026-12-16
updated: 2026-12-16
---

Two independent modules can each check alone and then fail in the
same directory check. Reproduced on the lexer branch after merging
`efc40bcb8` from master. The original grouped core check also failed
on `f598f4873`, before the changes to unifier head reduction.

## Reproduction

Create `target/sync-counter/` with two files, `left.hthr` and `right.hthr`.
Give both exactly this content.

```heather
import logic; import bool; import nat;
fn count_down(n: Nat) → Nat decreases n {
    if n = 0 { return 0; }
    count_down(n - 1)
}
theorem count_down_lit(): count_down(3) = 0 { refl }
```

Check the directory as one target with a single module worker.

```sh
HEATHER_MODULE_WORKERS=1 target/debug/heather check --limits dev --expectations target/sync-counter
```

The recursive call in the second module gets a diagnostic about the
generated name `count_down#obl_1`. Neither file spells a generated name.
Changing only the second function and its uses to `count_again` makes
the directory pass, even with both theorems still called `count_down_lit`.

| Check | Observed |
| --- | --- |
| Directory without caching | Fails |
| Directory with a fresh image store | Fails |
| Each file separately with the same store, then the directory using those images | Passes |

The same experiment with `import list;` added and the `first_big` definition and its three
examples from [early_return_tests](../lib/_tests/std/core/early_return_tests.hthr)
reports `first_big#State`. The larger core check also reports
`Counter::fill_down#obl_1` in [match_motive_checked_tests](../lib/_tests/std/core/match_motive_checked_tests.hthr).

## Investigation and acceptance

Check the ownership and lifetime of aliases and restrictions recorded
in [access.rs](../crates/elab/src/access.rs) against the module context
used during generated declarations and image replay. The cold failure
makes it possible to debug this independently of cached images.

Both module orders should agree with the isolated checks, cold and
warm. Keep the rejection of user-written internal names from
[[unnameable-generated-names]] and the public spelling rules from
[[repr-access-spellings]]. Renaming the library examples would hide
the problem.

## Log

- 2026-12-16: The refusal was keyed by the spelling alone. As soon as one module
  finished its recursive family, its refusal for `count_down#obl_1` also
  applied to references inside another module's family under construction.
  Resolve the declaration first and check its qualified key. Validate a
  re-export against its origin, since the importing scope is still being
  built. Replaying an access event uses the module scope restored by the
  existing image format.

  Aliases also need their declaring module. A nested branch of `Walk`
  and a branch of a method `Walk::Yes` can both be called
  `Walk::Yes::True`, with different minted names. Both qualified spellings
  must work and importing both leaves the bare spelling ambiguous. Conversely,
  an ordinary declaration named `BinNat_spec_rec` cannot inherit the alias
  `BinNat::spec_rec` from an unrelated representation.

  [Image regressions](../crates/elab/tests/semantic_image.rs) exercise both
  module orders, including loading one module from an encoded image and
  elaborating the other from source. [Access controls](../crates/elab/tests/repr_access.rs)
  cover the representation, ordinary names, imports and re-exports.
- 2026-12-16: The tactic host must resolve a public path once. Looking up its qualified internal key again as user input hid induction principles from `induct_grind`. The separate `name_of` string round trip is tracked in [[generated-name-of-roundtrip]].
