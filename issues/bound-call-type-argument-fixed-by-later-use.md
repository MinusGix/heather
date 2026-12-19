---
title: A bound call whose type argument only a later use fixes is refused
status: open
labels: [frontend,elaboration,inference]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A call whose type argument only a later use fixes is refused when the
call is bound with `<-`, whether by name or nested:

```
import option;
import list;
fn empties<A>() → Option<List<A>> { Some(Nil) }
fn take(xs: List<Nat>) → Nat { 0 }
fn nested() → Option<Nat> { Pointed::ret(take(<- empties())) }
fn named() → Option<Nat> { let xs <- empties(); Pointed::ret(take(xs)) }
// error[elab/cannot-infer]: cannot infer the type argument `A` of
//   `empties` here — no argument's type mentions it
fn written() → Option<Nat> { Pointed::ret(take(<- empties<Nat>())) }  // ok
```

`(<- e)` and `let x <- e;` are lowered to `Bind::seq(e, λ x => …)` before
anything is checked, so `e` is elaborated with nothing expected of it, and
an implicit that only the binder's later use fixes is settled at once
instead of being left for the continuation to solve. Lean elaborates `do`
blocks with such metavariables postponed, and the model relies on it
throughout its decoder. The same shape with a value implicit
(`fn rmReg {sz : Size} : DecodeM (Reg sz)`, bound and then passed where a
`Reg sz` is wanted) is refused as "this lambda's binder `#bindN` needs a
type annotation", and a nested action whose type argument the enclosing
constructor's field fixes (`.movmsk .b32 (← form invalid) …`, the field a
`VecForm Empty`) as "argument … was deferred — give the type arguments".

Met in the x86-64 model ([[rattle-x86-model-adoption]]): about 360
bound calls in `Decode/Field`, `Decode/GeneralField` and the opcode maps
(334 value implicits written by name, 29 type arguments). The importer
writes the arguments Lean found, as named arguments for value implicits
and type arguments for type implicits (`Decode_Field_rmReg(sz := sz)`,
`Decode_Field_form<False>(invalid)`), in the seven files marked with this
issue's slug. Where the value names another lifted action
(`reg (← opSizeOrByte)` beside it), that action is bound by name first so
the argument can name it. The importer writes them only where the call's
result goes through an alias; every action of the decoder's does, through
its monad `DecodeM`.

Not the same gap as [[type-function-result-hides-type-argument]]: there
the expected type is known and an alias hides the argument; here there is
no expected type at the call at all.

## Acceptance

- `nested` and `named` check.
- A bound call whose implicit nothing ever fixes is still refused with the
  cannot-infer message, at the call.
