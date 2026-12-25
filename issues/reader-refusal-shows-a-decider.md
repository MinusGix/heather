---
title: A refusal of the reader shows Nat::le_decide where the source has n < 5
status: closed
labels: [diagnostics,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

A precondition that code can't test is listed with the reason. For this function, where `rank` is defined on `Bool` and has no code (`crates/k1-cli/tests/objects.rs`, `an_import_never_decides_what_is_tested`),

```heather
fn below(n: u64, h: 1 <= rank(n < 5)) → u64 { n }
```

the reason was, before the reader of cb2ea195e:

```text
`read` can't make code for `if arg1 < 5 { 1 } else { 0 }`: no word holds this number … (in `rank`)
```

and now it is:

```text
`read` can't make code for `rank(Nat::le_decide<Succ(arg1.toNat()), BitVec::toNat(BitVec::ofNat<64>(5))>.bit)`: no word holds this number … (in `rank`, used by `Nat::le_decide`)
```

The new one names the function that is in the way, which is better. But nobody wrote `Nat::le_decide`, and `rank` isn't used by it: it is the other way round.

**Done when** the message says `rank(n < 5)`, and `(in `rank`)`.
