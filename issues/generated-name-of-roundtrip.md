---
title: Tactic lookup rejects the name_of result for a generated equation
status: open
labels: [frontend,elaboration]
area: language
created: 2026-12-16
updated: 2026-12-16
---

The [checked names design](../docs/metaprogramming/registered-values-design.md)
says a tactic can pass the result of `name_of` to `lookup`. For a generated
branch equation, `name_of` produces a qualified internal key containing
`#`. The tactic host rejects that string before looking up the declaration.

## Reproduction

Save the following as `target/isolation_name_of.hthr` and run
`target/release/heather check --limits dev --expectations target/isolation_name_of.hthr`.

```heather
import tactic; import nat;
import logic; import bool; import list; import string; import char;
fn pick(b: Bool) → Nat { if b { 1 } else { 2 } }
theorem explicit(b: Bool, h: b = True): pick(b) = 1 { pick::True(b, h) }
theorem by_lookup(): (b: Bool) → b = True → pick(b) = 1 {
    by lookup(name_of(pick::True)).bind(λ c => match c {
        Accepted(g) => Pure(Global(g)),
        Refused(why) => fail(why, Nil),
    })
}
```

On `d73a2b25e` the ordinary proof checks. The tactic fails with
“`isolation_name_of::pick#True` is not a name”. This reproduces before
the host fix for direct lookup of a public alias in
[[generated-names-across-modules]].

## Acceptance

The tactic should recover the same global as `lookup("pick::True")`.
Check that the result round-trips in a second module, including when
two modules export equations with the same public spelling. Preserve the
surface restrictions of [[unnameable-generated-names]]. Accepting arbitrary
strings containing `#` would let a caller name unrelated generated helpers.
