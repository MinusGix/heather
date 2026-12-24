---
title: At a concrete type, a goal `x ≈ y` doesn't tell a lemma which type it is about
status: open
labels: [elaborator,classes]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::algebra::ring;
import std::num::rat::field;

theorem plain<K: Setoid>({ x, y: K }, h: x ≈ y): x ≈ y { h }

theorem at_rat(x, y: Rat, h: x ≈ y): x ≈ y { plain(?goal) }
```

`?goal` is `?22 ≈ ?23`: nobody knows yet that this is about `Rat`. With `K: CommRing` for `Rat` in `at_rat`, or with `plain(K := Rat, ?goal)`, it is `x ≈ y`.

It matters when the argument says less than `h` does. A test that is proved by computing only has `Refl()`:

```heather
theorem Matrix::by_test<K: Setoid>({ m, n: ℕ }, { A, B: Matrix<m, n, K> }, inst d: DecidableRel<K>(K.same), test: or_bit(Matrix::same_or_not(d, A, B)) = true): A ≈ B

fn half → Matrix<1, 1, Rat> { Matrix { entry: λ _ _ => 1 / 2 } }
fn sum → Matrix<1, 1, Rat> { Matrix { entry: λ _ _ => 1 / 3 + 1 / 6 } }

theorem t: sum ≈ half { Matrix::by_test(Refl()) }
```

This says "there is no instance of `DecidableRel<Nat>(Nat::semiring.same)`". Nothing here is about `Nat`: it was only the type that is taken when nobody says one.

**Cause.** Not confirmed. I suspect that `x ≈ y` in the goal is `rSame(x, y)` already, since the instance is known, and that `rSame(x, y)` isn't compared with `?K.same(?x, ?y)`, because the class isn't known yet.
The types of `x` and `y` would say it.

**Workaround**: `Matrix::by_test(K := Rat, Refl())`. `lib/std/linear/README.md` says so.

## Done when

`t` checks as it stands.

## Log

- 2026-12-24: 2026-12-24: `lib/std/linear` doesn't need the workaround any more. `A ≈ B` is `Matrix::Same(same, A, B)` there, with the relation `same` of the entries as an argument. At `Rat` this is `rSame`, and the instance `DecidableRel<Rat>(rSame)` is found. `Vector::ext(K := Rat, …)` in [4-spaces.hthr](../docs/library/matrices/4-spaces.hthr) still needs it, so the issue stays open.
