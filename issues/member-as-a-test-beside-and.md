---
title: `n ∈ xs && b` is refused where a `Bool` is wanted
status: open
labels: [elaborator,notation]
area: language
milestone: [math-finite]
created: 2026-12-25
updated: 2026-12-25
---

```heather
import std::data::list::mem;
import std::num;

fn a(n: ℕ, xs: List<ℕ>, b: Bool) → Bool { n ∈ xs && b }      // refused
fn b(n: ℕ, xs: List<ℕ>, b: Bool) → Bool { b && n ∈ xs }      // refused
fn c(n: ℕ, b: Bool) → Bool { n = 0 && b }                    // fine
fn d(n: ℕ, xs: List<ℕ>, b: Bool) → ℕ { if n ∈ xs && b { 1 } else { 0 } }      // fine
```

> error: type mismatch  
> expected: Bool  
> found: Type

`&&` takes `n = 0` as a test and doesn't take `n ∈ xs`, although `if` does, and both have a `Decide`. It works inside of a larger condition, as in `xs.all(λ x => (x ∈ ys || p(x)) && x = 0)`.

Found while writing [certificate.hthr](../lib/std/number/certificate.hthr), which uses `xs.any(λ x => x = n)`.

**Done when** all four check.
