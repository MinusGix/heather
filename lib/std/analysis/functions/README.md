# Real numbers and their functions

`import std::analysis::functions;` gives all of it, and each file can be imported alone.

| File | What is there |
| --- | --- |
| [real/field](../real/field.hthr) | the real numbers `CReal` are a complete ordered field |
| [exp](exp.hthr) | `exp`, its sum law and order |
| [log](log.hthr) | `log`, and powers with real exponents, `power(x, r)` |
| [atanh](atanh.hthr) | `atanh`, half the logarithm of `(1 + x) / (1 - x)` |
| [sqrt](sqrt.hthr) | `sqrt` |
| [sin_cos](sin_cos.hthr) | `sin` and `cos` |
| [pi](pi.hthr) | `pi`, and what `sin` and `cos` do there |
| [derivative](derivative.hthr) | derivatives on the whole line, `HasDeriv(f, p)` |
| [approx](approx.hthr) | digits: `approx(x, n)` is a rational number within `1/2^n` of `x` |

The functions exist in every ordered field `K` that is Archimedean and Cauchy complete, and their
laws are proved there. `CReal` is one, and only the digits need it. `x ≈ y` says that two real numbers
are equal, since a number has many sequences that approach it.

[series](series.hthr) has the sums of `c(n) * x^n / n!` that `exp`, `sin` and `cos` come from, and [limit](limit.hthr)
the derivative of a limit. [rational_points](rational_points.hthr), [rounded_series](rounded_series.hthr) and
[rounded_numbers](rounded_numbers.hthr) are for the digits.

## An example of each

**The algebra.** `+ - * / ^`, `<` and `<=` work, and so do the tactics.

```heather
theorem square_of_sum(x, y: CReal): (x + y) ^ 2 ≈ x ^ 2 + 2 * x * y + y ^ 2 { by ring }
theorem middle(x, y: CReal, h: x < y): x < (x + y) / 2 ∧ (x + y) / 2 < y { ⟨by linarith, by linarith⟩ }
theorem still_pos(x: CReal, h: 0 < x): 0 < 1 / x + x ^ 2 { by positivity }
```

**Absolute values.** `|x| <= e` says that `x` is between `-e` and `e`. The size itself is `CReal::abs(x)` (or `x.abs()`).

```heather
theorem triangle({ x, y, a, b: CReal }, hx: |x| <= a, hy: |y| <= b): |x + y| <= a + b { by linarith }
```

**Roots.** `sqrt(x)` needs a proof of `0 <= x`, and `log(x)` one of `0 < x`. `positivity` looks for them.

```heather
theorem means({ x, y: CReal }, hx: 0 <= x, hy: 0 <= y): 2 * (sqrt(x) * sqrt(y)) <= x + y {
    by linarith(OrderedRing::square_nonneg(sqrt(x) - sqrt(y)), sqrt::square(hx), sqrt::square(hy))
}
```

**The exponential function and the logarithm.** Both turn a sum into a product or back.

```heather
theorem twice(x: CReal): exp(2 * x) ≈ exp(x) ^ 2 {
    calc {
        exp(2 * x) ≈ exp(x + x) := exp::congr(by ring),
        _ ≈ exp(x) * exp(x) := exp::add(x, x),
        _ ≈ exp(x) ^ 2 := by ring,
    }
}
theorem log_of_quotient({ x, y: CReal }, hx: 0 < x, hy: 0 < y): log(x / y) ≈ log(x) - log(y) { log::div(hx, hy) }
theorem powers({ x: CReal }, hx: 0 < x, r, s: CReal): power(x, r + s) ≈ power(x, r) * power(x, s) { power::add(hx, r, s) }
```

**Sine and cosine.**

```heather
theorem same_circle(x: CReal): (sin(x) + cos(x)) ^ 2 ≈ 1 + sin(2 * x) { by linarith(sin_sq_add_cos_sq(x), sin::double(x)) }
theorem full_turn(x: CReal): sin(x + 2 * pi<CReal>) ≈ sin(x) { sin::period(x) }
```

**Derivatives.** `HasDeriv(f, p)` says that `p` is the derivative of `f`. Sums, products and compositions follow from
those of their parts.

```heather
theorem bell: HasDeriv<CReal>(λ x => exp(-(x ^ 2)), λ x => exp(-(x ^ 2)) * -(2 * x ^ 1)) { HasDeriv::pow(1).neg.chain(exp::deriv) }
theorem wave(k: CReal): HasDeriv(λ x => sin(k * x), λ x => cos(k * x) * (k * 1)) { HasDeriv::id.scale(k).chain(sin::deriv) }
```

**Digits.** `approx::lt` computes both sides with more and more places, until they tell the numbers apart.

```heather
theorem pi_digits: 314159 / 100000 < pi<CReal> ∧ pi<CReal> < 314160 / 100000 { ⟨approx::lt(Refl()), approx::lt(Refl())⟩ }
theorem interest: exp<CReal>(1 / 20) < 1 + 6 / 100 { approx::lt(Refl()) }
theorem e_or_pi: power<CReal>(pi, exp(1), pi::pos) < exp(pi) { approx::lt(Refl()) }
```

`approx(x, n)` works for whatever is made of rational numbers, `+ - * /`, `exp`, `log`, `sqrt`, `sin`, `cos`,
`pi`, `power`, `max` and `CReal::abs`. Its theorem is `approx::near(x, n): |x - CReal::of_rat(approx(x, n))| <= CReal::of_rat(Rat::inv_pow2(n))`.

A thousand binary places of `pi` are no trouble in a proof, and neither are `exp(100)` and `cos(1000)`.
How far each function gets is in [this issue](../../../../issues/interval-log-and-reduction.md).
