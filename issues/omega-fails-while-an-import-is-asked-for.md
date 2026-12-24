---
title: omega fails with "needs a synchronized kernel context" after enough other declarations
status: closed
labels: [elaborator,tactics,modules]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A theorem that `omega` proves in a small file fails in a larger one. In this file the last one fails:

    import std::tactic::bv_decide;
    import native::native;
    import native::forms;
    import native::optimize::reciprocal;
    import native::optimize::rules;
    namespace Native {
        namespace Optimize {
            namespace Standard {
                rule theorem and_or(w: Width, x, y: BitVec(bits(w))): x & (x | y) == x {
                    match w generalizing (x, y) {
                        _ => by bv_decide
                    }
                }
                rule theorem or_and(w: Width, x, y: BitVec(bits(w))): x | (x & y) == x {
                    match w generalizing (x, y) {
                        _ => by bv_decide
                    }
                }
                rule theorem and_low(w: Width, x, c: BitVec(bits(w)), kc: Constant(c), p: (c & (c + 1)) == 0, h: x <= c): x & c == x {
                    match w generalizing (x, c, p, h) {
                        _ => by bv_decide
                    }
                }
                rule theorem clear_bits(w: Width, x, y: BitVec(bits(w))): x - (x & y) == x & BitVec::complement(y) {
                    match w generalizing (x, y) {
                        _ => by bv_decide
                    }
                }
                // ## Shifts
                rule theorem shift_none(w: Width, x: BitVec(bits(w))): x << 0 == x { Refl() }
                rule theorem shift_right_none(w: Width, x: BitVec(bits(w))): x >> 0 == x { Refl() }
                theorem shifted_sum(n: Nat, x, y: BitVec(n), k: Nat): (x + y) << k == (x << k) + (y << k) {
                    let a = mapped(|a: BitVec(n)| a + y * (1 << k), mul_shifted(x, k));
                    let b = mapped(|b: BitVec(n)| (x << k) + b, mul_shifted(y, k));
                    chain(flip(mul_shifted(x + y, k)), chain(BitVec::add_mul_distr(x, y, 1 << k), chain(a, b)))
                }
                theorem middle_low(n: Nat, x, y: BitVec(n), k: Nat, h: x < y): (x + ((y - x) >> k)).toNat() <= y.toNat() { by omega }
            }
        }
    }

    error: tactic needs a synchronized kernel context

It passes as soon as any one of the imports or theorems before it is gone. So what matters is how much came before,
or what was loaded by then. An empty cache makes no difference. It came up in `lib/native/optimize/standard.hthr`.

## What is known

It isn't [[import-order-breaks-tactics]], which has the same message: there the copy for the tactics couldn't be made.
Printing the reason that `with_tactics` drops (`crates/elab-v2-arena/src/omega.rs`) shows nothing here, so it is never
reached. That leaves the returns at the start of `retry_tactics`. The likely one is `self.settled().is_err()`: an import is still asked for, and the
declaration should start again with it ([[declarations-restart-for-imports]]), but the first message is what comes out. This isn't confirmed.

`shifted_low` and `middle_low` stand in `lib/native/optimize/powers.hthr` because of this.

## Log

- 2026-12-24: The example checks. `omega` searched a list of expressions as if it were sorted, and what came before decided their order (1c5793945). `shifted_low` and `middle_low` can go back from `powers.hthr` to `standard.hthr`; not done here.
