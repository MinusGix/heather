---
title: `∀ k < 7, P(k)` can’t be tested
status: open
labels: [elaborator,classes]
area: language
milestone: [math-finite]
created: 2026-12-25
updated: 2026-12-25
---

```heather
theorem small: ∀ k < 7, k * k < 40 { by decide }

fn holds(n: ℕ) → Bool { if ∀ k < n, k * k < 40 { true } else { false } }
```

> this proposition has no `Decide` instance, so it can't be tested: ∀ k < 7, k * k < 40

One can write the instance, and it checks:

```heather
import std::num;
import std::core;

fn all_below<P: ℕ → Sort>(n: ℕ, each: (k: ℕ) → Decide<P(k)>) → Bool { match n { 0 => true, m + 1 => all_below(m, each) && (each(m)).bit } }
theorem all_below_yes<P: ℕ → Sort>(n: ℕ, each: (k: ℕ) → Decide<P(k)>, h: all_below(n, each)): ∀ k < n, P(k) {
    match n {
        0 => λ k low => false_elim(by omega),
        m + 1 with (ih) => {
            let ⟨before, last⟩ := (Bool::and_true_iff(_, _)).mp(h);
            λ k low => if same: k = m {
                rw(same);
                Condition::yes(each(m), last)
            } else { ih(before, k, by omega) }
        },
    }
}
theorem all_below_no<P: ℕ → Sort>(n: ℕ, each: (k: ℕ) → Decide<P(k)>, h: ∀ k < n, P(k)): all_below(n, each) {
    match n {
        0 => Refl(),
        m + 1 with (ih) => (Bool::and_true_iff(_, _)).mpr(⟨ih(λ k low => h(k, by omega)), decide_bit_of(each(m), h(m, by omega))⟩),
    }
}
inst fn Nat::decide_below<P: ℕ → Sort>({ n: ℕ }, inst each: (k: ℕ) → Decide<P(k)>) → Decide<(k: ℕ) → k < n → P(k)> {
    have reflects: Reflects(∀ k < n, P(k), all_below(n, each)) := ⟨λ yes => all_below_yes(n, each, yes), λ no all => impossible_tf(Eq::trans((all_below_no(n, each, all)).symm, no))⟩;
    Decide::mk(dec_of_reflects(all_below(n, each), reflects), all_below(n, each), reflects)
}
```

But the search doesn't find it: `each` is a function that gives an instance for every `k`, and `P(k)` has to be read off from `k * k < 40`. If the search could take such a parameter, by adding `k` to the context and looking for `Decide<k * k < 40>`
there, this and `∀ x ∈ xs, P(x)` could both be tested. The matrices have the same in a form of their own (`all_below_or_not` in [tests_below.hthr](../lib/std/num/tests_below.hthr)).

Found while writing [numbers.hthr](../examples/mathematics/numbers.hthr), for "the 13th is less often any other day of the week than a Friday".

**Done when** `small` checks, and `∀ x ∈ [1, 2, 3], x < 4` with it.
