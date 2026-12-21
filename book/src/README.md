# The Heather language

Heather is a low-level, imperative-leaning theorem-prover language. Programs,
specifications, and proofs share one language. Definitions compute; theorems
are opaque after checking; axioms make assumptions explicit.

```heather
fn add(m: Nat, n: Nat) -> Nat {
    match m {
        Zero => n,
        Succ(k) => Succ(add(k, n)),
    }
}

theorem add_zero(n: Nat): add(n, 0) == n {
    match n {
        Zero => Refl(),
        Succ(k) => {
            have step: Succ(add(k, 0)) == Succ(k) = by rw(add_zero(k));
            step
        },
    }
}
```

The trusted kernel checks the elaborated result. Surface conveniences and
tactics may construct proof terms, but none of them add a trusted proof rule.

## How to read this book

[Getting started](getting-started.md) describes the current checker, and a
test runs its commands. The other chapters were written for the toolchain
before the K1 cutover and have not been revised. Each one says so at the
top. They explain ideas that still apply, but expect their examples to need
changes. The [syntax reference](../../crates/syntax-v2/README.md#grammar)
lists what the current parser accepts.
