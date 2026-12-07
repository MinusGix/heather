---
title: Judge a checked λ's domain at the code layer (a layer-p type variable in code proves 0 = 1)
status: closed
labels: [kernel,soundness]
area: kernel
created: 2026-12-07
updated: 2026-12-07
---

`Tc::tm_check_lam` (`crates/kernel/src/typing.rs`) skips judging a λ's domain
when it is spelled as the expected Π's domain: the Π is presupposed
well-formed, so its domain "has already been judged". It has, at
`typeof(i)`, outside any `box`. The rule wants the domain at layer `i`, under
this scope's side conditions. The two are the same judgment at p and m. At c
they are not: `typeof(c) = p`, and a layer-p type variable `U` is a type at p
and not at c (the `U^δ` rule demands `i' ≤ i`). Inside a `box` they are not
either: a payload's type is a layer-p type and may hold what code may not.

So `λ(x : U). x` checked against `Π(x : U). U` at layer c was accepted, and
`box (λ(x : U). x)` was code, although the same λ in inference position is
refused with `LayerMismatch`. Code is what the recursors read, and a layer-p
type has more than one spelling up to conversion:

```
D := Λ(U : Typ_p(·, 0)).
       elim^Trm (… ty_nat ↦ 0, ty_el ↦ 1, tm_lam ↦ x_S …) (box (λ(x : U). x))
   : ΠΠ(U : Typ_p(·, 0)). Nat
```

`D @ Nat ⇝ 0` and `D @ El(TmNat) ⇝ 1`, while `Nat ≈ El(TmNat)` at layer p, so
for any `f : ΠΠ(U : Typ_p). Nat` conversion rightly equates `f @ Nat` and
`f @ El(TmNat)`. Then

```
(λ(f : ΠΠ(U : Typ_p(·,0)). Nat). refl(f @ Nat)) D : Id(Nat; 0; 1)
```

a closed layer-m proof of `0 = 1` in the empty Ψ, L and Γ.

Reach: `check_term` on hand-built terms, or anything else that hands the
kernel terms. The elaborator builds neither a `Term::TyLam` nor a layer-p
`GlobalBinding::Ty` today, so no surface program reaches it; module images
encode both.

Fix: the shortcut is taken only where the presupposition is the premise: not
inside a `box`, and at layer c only when Ψ binds no layer-p type variable
(`GlobalCache::binds_prog_type`, one walk of Ψ per cache). Ordinary
definition bodies (layer c, no such binding in Ψ) keep the shortcut; a
checked λ in a box payload judges its domain again. Regression tests:
`crates/kernel/tests/modal_fragment.rs`
(`checked_lambda_judges_its_domain_at_the_code_layer`,
`no_code_recursor_reads_a_layer_p_type`, and the inference-position control).

Other checked rules that read a component off the expected type without
judging it were looked at for the same gap in the review's modal pass (Σ
pairs, `refl`, the recursors' annotations); the λ rule was the only one
found. A second pass over "skipped because presupposed" sites against
`typeof(i) ≠ i` and `under_box` is cheap insurance and has not been done
systematically.

Found by [[kernel-soundness-review]].

## Log

- 2026-12-07: Fixed: `tm_check_lam` takes the spelled-as-expected shortcut only outside a `box` and, at layer c, only when Ψ binds no layer-p type variable (`GlobalCache::binds_prog_type`); regression tests in `crates/kernel/tests/modal_fragment.rs` fail without it.
