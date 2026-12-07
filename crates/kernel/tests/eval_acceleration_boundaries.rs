//! The evaluator's accelerations against the rewriter
//! (`eval.rs`, `eval/{runs,probe,bits,transduce}.rs`, `value/{algebra,program}.rs`).
//!
//! Every test pits the machine against the rewriter (`reduce.rs`, the
//! specification) on hand-built terms that sit on the boundary of an
//! accelerated class: a step that is affine for some predecessors only, a
//! window one field past the peeled shape, a transducer whose state type
//! depends on an earlier state
//! (`issues/transducer-dependent-state-enumeration.md`).

#![allow(dead_code)]

use heather_kernel::rc::Rc;

use heather_kernel::conv::{self, conv_term, ConvError};
use heather_kernel::eval::nat_value;
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::reduce::{whnf_term, Defs};
use heather_kernel::term::{CtxEntry, GlobalCtx, LocalCtx, LocalVar, Term, Type};
use heather_kernel::typing::check_term;

const FUEL: u64 = 2_000_000;

// ---------------------------------------------------------------------------
// A small term DSL (closed terms, level 0, layer Prog)
// ---------------------------------------------------------------------------

fn rt(t: Term) -> Rc<Term> {
    Rc::new(t)
}

fn rty(t: Type) -> Rc<Type> {
    Rc::new(t)
}

fn v(i: u32) -> Term {
    Term::Var(LocalVar(i))
}

/// A literal: enters the machine as one run.
fn lit(n: u64) -> Term {
    Term::NatLit(n.into())
}

/// Successors written one at a time.
fn unary(n: u64) -> Term {
    let mut t = Term::Zero;
    for _ in 0..n {
        t = Term::Succ(rt(t));
    }
    t
}

fn succ(t: Term) -> Term {
    Term::Succ(rt(t))
}

fn succs(n: u64, mut t: Term) -> Term {
    for _ in 0..n {
        t = succ(t);
    }
    t
}

fn nat() -> Type {
    Type::Nat
}

fn pi(dom: Type, cod: Type) -> Type {
    Type::Pi { dom_level: Level::Zero, cod_level: Level::Zero, dom: rty(dom), cod: rty(cod) }
}

fn sigma(fst: Type, snd: Type) -> Type {
    Type::Sigma { fst_level: Level::Zero, snd_level: Level::Zero, fst: rty(fst), snd: rty(snd) }
}

fn unit() -> Type {
    Type::Unit { level: Level::Zero }
}

fn triv() -> Term {
    Term::Triv { level: Level::Zero }
}

fn sum(lhs: Type, rhs: Type) -> Type {
    Type::Sum { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: rty(lhs), rhs: rty(rhs) }
}

fn inl(lhs: Type, rhs: Type, val: Term) -> Term {
    Term::Inl { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: rty(lhs), rhs: rty(rhs), val: rt(val) }
}

fn inr(lhs: Type, rhs: Type, val: Term) -> Term {
    Term::Inr { lhs_level: Level::Zero, rhs_level: Level::Zero, lhs: rty(lhs), rhs: rty(rhs), val: rt(val) }
}

/// `case(scrut; x. l; y. r)` at a (constant) motive.
fn case(lhs: Type, rhs: Type, motive: Type, l: Term, r: Term, scrut: Term) -> Term {
    Term::Case {
        lhs_level: Level::Zero,
        rhs_level: Level::Zero,
        motive_level: Level::Zero,
        lhs: rty(lhs),
        rhs: rty(rhs),
        motive: rty(motive),
        case_l: rt(l),
        case_r: rt(r),
        scrut: rt(scrut),
    }
}

/// `elim_Nat(x. motive; base; k ih. step; scrut)`: in `step`, `k` is index 1
/// and `ih` is index 0.
fn elim(motive: Type, base: Term, step: Term, scrut: Term) -> Term {
    Term::ElimNat { level: Level::Zero, motive: rty(motive), base: rt(base), step: rt(step), scrut: rt(scrut) }
}

fn lam(dom: Type, body: Term) -> Term {
    Term::Lam { dom_level: Level::Zero, cod_level: Level::Zero, dom: rty(dom), body: rt(body) }
}

fn app(dom: Type, cod: Type, fun: Term, arg: Term) -> Term {
    Term::App {
        fun: rt(fun),
        dom_level: Level::Zero,
        cod_level: Level::Zero,
        dom: rty(dom),
        cod: rty(cod),
        arg: rt(arg),
    }
}

/// `f a` at `Nat → Nat`.
fn app_nn(fun: Term, arg: Term) -> Term {
    app(nat(), nat(), fun, arg)
}

fn pair(fst_ty: Type, snd_ty: Type, fst: Term, snd: Term) -> Term {
    Term::Pair {
        fst_level: Level::Zero,
        snd_level: Level::Zero,
        fst_ty: rty(fst_ty),
        snd_ty: rty(snd_ty),
        fst: rt(fst),
        snd: rt(snd),
    }
}

fn fst(fst_ty: Type, snd_ty: Type, p: Term) -> Term {
    Term::Fst { fst_level: Level::Zero, snd_level: Level::Zero, fst_ty: rty(fst_ty), snd_ty: rty(snd_ty), pair: rt(p) }
}

fn snd(fst_ty: Type, snd_ty: Type, p: Term) -> Term {
    Term::Snd { fst_level: Level::Zero, snd_level: Level::Zero, fst_ty: rty(fst_ty), snd_ty: rty(snd_ty), pair: rt(p) }
}

/// `Nat × Nat` and its three operations.
fn nn() -> Type {
    sigma(nat(), nat())
}

fn pair_nn(a: Term, b: Term) -> Term {
    pair(nat(), nat(), a, b)
}

fn fst_nn(p: Term) -> Term {
    fst(nat(), nat(), p)
}

fn snd_nn(p: Term) -> Term {
    snd(nat(), nat(), p)
}

/// A fold at the constant motive `Nat`.
fn fold_n(base: Term, step: Term, scrut: Term) -> Term {
    elim(nat(), base, step, scrut)
}

/// `pred k` by a fold that ignores its `ih`.
fn pred(k: Term) -> Term {
    fold_n(Term::Zero, v(1), k)
}

/// `is_zero k`: `1` at zero and `0` at a successor.
fn is_zero(k: Term) -> Term {
    fold_n(lit(1), Term::Zero, k)
}

// ---------------------------------------------------------------------------
// The two sides
// ---------------------------------------------------------------------------

fn gamma_with(tys: &[Type]) -> LocalCtx {
    let mut g = LocalCtx::nil();
    for ty in tys {
        g.entries.push(CtxEntry { ty: rty(ty.clone()), level: Level::Zero });
    }
    g
}

fn well_typed(gamma: &LocalCtx, t: &Term, ty: &Type) {
    check_term(&GlobalCtx::default(), 0, Layer::Prog, gamma, t, ty, &Level::Zero, FUEL)
        .unwrap_or_else(|e| panic!("test term is not well typed: {e:?}"));
}

/// The number `t` normalizes to **by the rewriter**: weak head reduction,
/// then the predecessor, as the specification counts.
fn spec_nat(t: &Term) -> u64 {
    let mut cur = t.clone();
    let mut total = 0u64;
    loop {
        let w = whnf_term(&cur, &LocalCtx::nil(), FUEL).expect("the rewriter ran out of fuel");
        match w {
            Term::Zero => return total,
            Term::NatLit(n) => return total + n.as_u64().expect("a small literal"),
            Term::Succ(p) => {
                total += 1;
                cur = (*p).clone();
            }
            other => panic!("the rewriter is stuck on a closed Nat: {other:?}"),
        }
    }
}

/// The number the machine computes.
fn machine_nat(t: &Term) -> u64 {
    nat_value(&rt(t.clone()), &LocalCtx::nil(), Defs::opaque(), FUEL)
        .expect("the machine ran out of fuel")
        .expect("the machine is stuck on a closed Nat")
}

fn machine_conv(gamma: &LocalCtx, a: &Term, b: &Term, ty: &Type) -> Result<(), ConvError> {
    conv_term(&GlobalCtx::default(), gamma, Layer::Prog, a, b, ty, &Level::Zero, FUEL).map(drop)
}

fn spec_conv(gamma: &LocalCtx, a: &Term, b: &Term, ty: &Type) -> Result<(), ConvError> {
    conv::oracle::conv_term(&GlobalCtx::default(), gamma, Layer::Prog, a, b, ty, &Level::Zero, FUEL).map(drop)
}

/// A closed `Nat` term: well typed, and the machine, the rewriter and
/// conversion against the literal all say the same number.
fn agree(name: &str, t: &Term) -> u64 {
    let g = LocalCtx::nil();
    well_typed(&g, t, &nat());
    let spec = spec_nat(t);
    let machine = machine_nat(t);
    assert_eq!(machine, spec, "{name}: the machine computes {machine}, the specification {spec}");
    assert!(
        machine_conv(&g, t, &lit(spec), &nat()).is_ok(),
        "{name}: conversion refuses the true equation with {spec}",
    );
    for wrong in [spec.wrapping_sub(1), spec + 1] {
        if wrong == u64::MAX {
            continue;
        }
        assert!(
            machine_conv(&g, t, &lit(wrong), &nat()).is_err(),
            "{name}: conversion ACCEPTS the false equation with {wrong} (true value {spec})",
        );
        // And with the literal on the left, and spelled in unary.
        assert!(
            machine_conv(&g, &lit(wrong), t, &nat()).is_err(),
            "{name}: conversion ACCEPTS the false equation with {wrong} on the left (true value {spec})",
        );
    }
    spec
}

/// The scrutinee spellings a fold is tried at: a literal (one run), unary
/// successors, a run over unary successors, and unary successors over a run.
fn spellings(n: u64) -> Vec<(&'static str, Term)> {
    let mut out = vec![("literal", lit(n)), ("unary", unary(n))];
    if n >= 2 {
        // `add(lit a, unary b)` by the successor fold: a run on a chain.
        let (a, b) = (n / 2, n - n / 2);
        out.push(("lit+unary", fold_n(unary(b), succ(v(0)), lit(a))));
        out.push(("succ-of-lit", succs(b, lit(a))));
    }
    out
}

/// `fold(n)` agrees for every `n < upto` at every spelling of `n`.
fn fold_agrees(name: &str, upto: u64, fold: impl Fn(Term) -> Term) {
    for n in 0..upto {
        for (spelling, scrut) in spellings(n) {
            agree(&format!("{name} at {n} ({spelling})"), &fold(scrut));
        }
    }
}

// ---------------------------------------------------------------------------
// Lead 1: classification adequacy
// ---------------------------------------------------------------------------

/// Steps that are affine only for *some* `k`, with
/// the dependence on `k` hidden behind a fold, a projection, a case, or a
/// closure that is forced only after the head is read.
#[test]
fn steps_that_look_affine_but_depend_on_the_predecessor() {
    // `ih + is_zero(k)`: `Succ^{is_zero k}(ih)`; uniform probe is stuck on
    // `k`, peeled probe sees `ih` — and the innermost step must still add 1.
    fold_agrees("ih + is_zero k", 9, |n| {
        fold_n(Term::Zero, fold_n(v(0), succ(v(0)), is_zero(v(1))), n)
    });
    // `ih + is_zero(pred k)`: differs at k = 0 *and* k = 1, so even the
    // peeled reading (k := Succ x) is stuck on x.
    fold_agrees("ih + is_zero(pred k)", 9, |n| {
        fold_n(Term::Zero, fold_n(v(0), succ(v(0)), is_zero(pred(v(1)))), n)
    });
    // `ih + k`: triangular numbers.
    fold_agrees("ih + k", 9, |n| fold_n(Term::Zero, fold_n(v(0), succ(v(0)), v(1)), n));
    // `k` under a successor: `Succ(k)`.
    fold_agrees("Succ k", 9, |n| fold_n(lit(7), succ(v(1)), n));
    // `Succ(Succ(… is_zero(k)-dependent tail))`: the dependence sits below
    // two successors the reader strips first.
    fold_agrees("SS(case k)", 9, |n| {
        fold_n(Term::Zero, succ(succ(fold_n(v(0), succ(succ(v(2))), v(1)))), n)
    });
    // The `ih` is matched on (not affine): `is_zero(ih)`.
    fold_agrees("is_zero ih", 9, |n| fold_n(Term::Zero, is_zero(v(0)), n));
    // `ih` doubled by a fold over `ih` itself.
    fold_agrees("ih + ih + 1", 7, |n| fold_n(Term::Zero, succ(fold_n(v(0), succ(v(0)), v(0))), n));
}

/// Pair-valued (window) folds on the affine/peeled
/// boundary.
#[test]
fn windows_on_the_boundary_of_the_affine_class() {
    let window = |step: Term, base: Term| move |n: Term| elim(nn(), base.clone(), step.clone(), n);
    // `half`: ⟨Succ(snd ih), fst ih⟩ … read through both projections.
    let half = window(pair_nn(succ(snd_nn(v(0))), fst_nn(v(0))), pair_nn(Term::Zero, Term::Zero));
    fold_agrees("half.fst", 12, |n| fst_nn(half(n)));
    fold_agrees("half.snd", 12, |n| snd_nn(half(n)));
    // Fibonacci-like: ⟨snd ih, fst ih + snd ih⟩ — not affine (adds two leaves).
    let fib = window(
        pair_nn(snd_nn(v(0)), fold_n(snd_nn(v(0)), succ(v(0)), fst_nn(v(0)))),
        pair_nn(Term::Zero, lit(1)),
    );
    fold_agrees("fib.fst", 10, |n| fst_nn(fib(n)));
    // ⟨k, fst ih⟩: the predecessor copied into the window (not affine).
    let prev = window(pair_nn(v(1), fst_nn(v(0))), pair_nn(lit(5), lit(6)));
    fold_agrees("prev.fst", 8, |n| fst_nn(prev(n)));
    fold_agrees("prev.snd", 8, |n| snd_nn(prev(n)));
    // ⟨3, Succ(fst ih)⟩: a literal leaf feeding a successor leaf.
    let lit_leaf = window(pair_nn(lit(3), succ(fst_nn(v(0)))), pair_nn(lit(10), lit(20)));
    fold_agrees("lit_leaf.fst", 8, |n| fst_nn(lit_leaf(n)));
    fold_agrees("lit_leaf.snd", 8, |n| snd_nn(lit_leaf(n)));
    // A 3-cycle with unequal increments, over nested pairs.
    let nnn = || sigma(nat(), nn());
    let p3 = |a: Term, b: Term, c: Term| pair(nat(), nn(), a, pair_nn(b, c));
    let f3 = |p: Term| fst(nat(), nn(), p);
    let s3 = |p: Term| snd(nat(), nn(), p);
    let cyc = |n: Term| {
        elim(
            nnn(),
            p3(lit(1), lit(20), lit(300)),
            p3(succ(fst_nn(s3(v(0)))), succs(2, snd_nn(s3(v(0)))), f3(v(0))),
            n,
        )
    };
    fold_agrees("cycle3.0", 11, |n| f3(cyc(n)));
    fold_agrees("cycle3.1", 11, |n| fst_nn(s3(cyc(n))));
    fold_agrees("cycle3.2", 11, |n| snd_nn(s3(cyc(n))));
    // Peeled window: ⟨Succ(snd ih), fst ih + is_zero k⟩.
    let peeled = window(
        pair_nn(succ(snd_nn(v(0))), fold_n(fst_nn(v(0)), succ(v(0)), is_zero(v(1)))),
        pair_nn(Term::Zero, Term::Zero),
    );
    fold_agrees("peeled.fst", 10, |n| fst_nn(peeled(n)));
    fold_agrees("peeled.snd", 10, |n| snd_nn(peeled(n)));
}

/// Function-valued folds around the synchronous
/// class (`sub`, `min`, `max`, `leb`-shaped), and ones that are *almost*
/// synchronous.
#[test]
fn function_valued_folds_on_the_boundary_of_the_synchronous_class() {
    let fnat = || pi(nat(), nat());
    // The fold `λn. elim(_. Nat → Nat; base; step; n)` applied to `m`.
    let two = |base: Term, step: Term| {
        move |n: Term, m: Term| app_nn(elim(fnat(), base.clone(), step.clone(), n), m)
    };
    // In a step `λk ih. λm. elim(m; z; x _. s)`, under the inner fold's
    // binders: x = 1, m = 2, ih = 3, k = 4.
    let sync = |zero_case: Term, succ_case: Term| lam(nat(), fold_n(zero_case, succ_case, v(0)));
    let ih_x = || app_nn(v(3), v(1));
    let cases: Vec<(&str, Term, Term)> = vec![
        // sub n m: base λm. 0; step: m = 0 ↦ Succ k, m = S x ↦ ih x.
        ("sub", lam(nat(), Term::Zero), sync(succ(v(2)), ih_x())),
        // min
        ("min", lam(nat(), Term::Zero), sync(Term::Zero, succ(ih_x()))),
        // max
        ("max", lam(nat(), v(0)), sync(succ(v(2)), succ(ih_x()))),
        // two successors per cancelled pair
        ("twice-min", lam(nat(), Term::Zero), sync(lit(1), succs(2, ih_x()))),
        // ALMOST synchronous: `ih (Succ x)` — does not consume the argument.
        ("ih(Sx)", lam(nat(), v(0)), sync(Term::Zero, app_nn(v(3), succ(v(1))))),
        // ALMOST synchronous: `ih (pred x)`.
        ("ih(pred x)", lam(nat(), v(0)), sync(lit(2), succ(app_nn(v(3), pred(v(1)))))),
        // ALMOST synchronous: successors depend on `k`: `Succ^{is_zero k}(ih x)`.
        (
            "is_zero(k)+ih x",
            lam(nat(), v(0)),
            sync(lit(3), fold_n(ih_x(), succ(v(0)), is_zero(v(4)))),
        ),
        // ALMOST synchronous: successors depend on `x`.
        (
            "is_zero(x)+ih x",
            lam(nat(), v(0)),
            sync(lit(3), fold_n(ih_x(), succ(v(0)), is_zero(v(1)))),
        ),
        // `ih` applied twice: `ih (ih x)`.
        ("ih(ih x)", lam(nat(), succ(v(0))), sync(lit(1), app_nn(v(3), ih_x()))),
        // `ih x + k`.
        ("ih x + k", lam(nat(), v(0)), sync(Term::Zero, fold_n(ih_x(), succ(v(0)), v(4)))),
    ];
    for (name, base, step) in cases {
        let f = two(base, step);
        for n in 0..6u64 {
            for m in 0..6u64 {
                for (sn, tn) in spellings(n) {
                    for (sm, tm) in spellings(m) {
                        agree(&format!("{name}({n} [{sn}], {m} [{sm}])"), &f(tn.clone(), tm));
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Lead 4: bit transducers
// ---------------------------------------------------------------------------

/// `Unit + Unit`: the smallest bit type.
fn bit_ty() -> Type {
    sum(unit(), unit())
}

fn bit(b: bool) -> Term {
    if b {
        inr(unit(), unit(), triv())
    } else {
        inl(unit(), unit(), triv())
    }
}

fn vec_b(len: Term) -> Type {
    Type::Vec { level: Level::Zero, elem: rty(bit_ty()), len: rt(len) }
}

/// The record `Σ(_ : Vec(Bit; len)). Unit` — a vector inside a wrapper, as
/// the library's `BitVec` is, so the produced word has a slot to sit in at
/// every length (a bare `Vec` at length zero *is* `Unit`).
fn word_ty(len: Term) -> Type {
    sigma(vec_b(len), unit())
}

/// `L(z) = El(case(z; _. «Unit»; _. «Unit + Unit»))`: one value at `inl`,
/// two at `inr`.
fn dep_l(z: Term) -> Type {
    Type::El {
        level: Level::Zero,
        tm: rt(Term::Case {
            lhs_level: Level::Zero,
            rhs_level: Level::Zero,
            motive_level: Level::succ(Level::Zero),
            lhs: rty(unit()),
            rhs: rty(unit()),
            motive: rty(Type::Ty(Level::Zero)),
            case_l: rt(Term::TmUnit { level: Level::Zero }),
            case_r: rt(Term::TmSum {
                lhs_level: Level::Zero,
                rhs_level: Level::Zero,
                lhs: rt(Term::TmUnit { level: Level::Zero }),
                rhs: rt(Term::TmUnit { level: Level::Zero }),
            }),
            scrut: rt(z),
        }),
    }
}

/// `T(z) = L(z) + Unit`: **two** values at `z = inl ⟨⟩`
/// (`inl ⟨⟩`, `inr ⟨⟩`) and **three** at `z = inr ⟨⟩`
/// (`inl(inl ⟨⟩)`, `inl(inr ⟨⟩)`, `inr ⟨⟩`).
fn dep_t(z: Term) -> Type {
    sum(dep_l(z), unit())
}

/// The fold
///
/// ```text
/// elim_Nat(n. Π(s1 : Bit). Π(s2 : T(s1)). Word(n);
///          λ s1 s2. ⟨⟨⟩, ⟨⟩⟩;
///          k ih. λ s1 s2. ⟨⟨case(s2; _. 0; _. 1), (ih (inl ⟨⟩) (inl ⟨⟩)).fst⟩, ⟨⟩⟩;
///          n) s1 s2
/// ```
///
/// Every output bit after the first is `0` (the state goes to
/// `(inl, inl)`); the first is `1` exactly when `s2` is an `inr`.
fn dependent_state_fold(n: Term, s1: Term, s2: Term) -> Term {
    // n. Π(s1 : Bit). Π(s2 : T(s1)). Word(n)
    let motive = pi(bit_ty(), pi(dep_t(v(0)), word_ty(v(2))));
    let base = lam(
        bit_ty(),
        lam(dep_t(v(0)), pair(vec_b(Term::Zero), unit(), triv(), triv())),
    );
    // In the step's body: s2 = 0, s1 = 1, ih = 2, k = 3.
    let out = case(dep_l(v(1)), unit(), bit_ty(), bit(false), bit(true), v(0));
    let call = app(
        dep_t(bit(false)),
        word_ty(v(4)),
        app(bit_ty(), pi(dep_t(v(0)), word_ty(v(5))), v(2), bit(false)),
        inl(dep_l(bit(false)), unit(), triv()),
    );
    let rest = fst(vec_b(v(3)), unit(), call);
    let cons = pair(bit_ty(), vec_b(v(4)), out, rest);
    let step = lam(
        bit_ty(),
        lam(dep_t(v(0)), pair(vec_b(succ(v(3))), unit(), cons, triv())),
    );
    let fold = elim(motive, base, step, n.clone());
    app(
        dep_t(s1.clone()),
        word_ty(n.clone()),
        app(bit_ty(), pi(dep_t(v(0)), word_ty(n)), fold, s1),
        s2,
    )
}

/// The first bit of a word of length `Succ pred`.
fn first_bit(pred: Term, word: Term) -> Term {
    fst(bit_ty(), vec_b(pred.clone()), fst(vec_b(succ(pred)), unit(), word))
}

/// A transducer's state arguments are tabulated by *position in an
/// enumeration of the argument's type* (`eval/transduce.rs`: `walk_motive`,
/// `probe_word_output`, `state_of_call`, `fire_transducer`). The enumeration
/// stored in the class (`Transducer::state_enums`) is the one of the
/// **representative** walk, in which every earlier state argument takes its
/// first value; each table row is probed at the value in that position of
/// the enumeration of the type *at that row's own earlier arguments*
/// (`values[pick % values.len()]`). When a state argument's type depends on
/// an earlier state argument the two enumerations differ, so a row's walk
/// must agree with the representative's enumerations as well as its modes,
/// and the fold is left to the ordinary machine when it does not.
///
/// Here `s2 : T(s1)` has the values `[inl ⟨⟩, inr ⟨⟩]` at `s1 = inl` (the
/// representative) and `[inl(inl ⟨⟩), inl(inr ⟨⟩), inr ⟨⟩]` at `s1 = inr`.
/// Tabulated by position, the row `(s1, s2) = (1, 1)` is probed at
/// `s2 = inl(inr ⟨⟩)`, where the step's bit is `0`, while at run time the
/// argument `s2 = inr ⟨⟩` is read at position 1 of the *representative*
/// enumeration and looked up in that same row: the machine answered `0` for
/// a fold whose first bit is `1`, and the type checker accepted `refl` as a
/// proof of the false equation.
#[test]
fn transducer_state_enumeration_depends_on_an_earlier_state() {
    let g = LocalCtx::nil();
    let s1 = bit(true);
    let s2 = inr(dep_l(bit(true)), unit(), triv());
    let mut wrong = Vec::new();
    for (spelling, n, pred) in [
        ("literal 1", lit(1), Term::Zero),
        ("unary 1", unary(1), Term::Zero),
        ("literal 3", lit(3), lit(2)),
        ("unary 3", unary(3), unary(2)),
    ] {
        let word = dependent_state_fold(n.clone(), s1.clone(), s2.clone());
        well_typed(&g, &word, &word_ty(n.clone()));
        let t = first_bit(pred, word);
        well_typed(&g, &t, &bit_ty());
        // The specification: the first bit is 1.
        assert!(spec_conv(&g, &t, &bit(true), &bit_ty()).is_ok(), "{spelling}: spec, true equation");
        assert!(spec_conv(&g, &t, &bit(false), &bit_ty()).is_err(), "{spelling}: spec, false equation");
        // The machine.
        let accepts_true = machine_conv(&g, &t, &bit(true), &bit_ty()).is_ok();
        let accepts_false = machine_conv(&g, &t, &bit(false), &bit_ty()).is_ok();
        // And the type checker, on `refl(0) : Id(Bit; t; 0)` — a closed
        // proof of an equation that is false.
        let refl_false = Term::Refl { level: Level::Zero, ty: rty(bit_ty()), tm: rt(bit(false)) };
        let id_false = Type::Id { level: Level::Zero, ty: rty(bit_ty()), lhs: rt(t.clone()), rhs: rt(bit(false)) };
        let checks_false =
            check_term(&GlobalCtx::default(), 0, Layer::Prog, &g, &refl_false, &id_false, &Level::Zero, FUEL).is_ok();
        if !accepts_true || accepts_false || checks_false {
            wrong.push(spelling);
        }
    }
    assert!(wrong.is_empty(), "the machine disagrees with the specification at: {wrong:?}");
}

/// The same fold at the arguments whose enumeration
/// positions do agree with the representative walk, or are not in it at all.
#[test]
fn transducer_dependent_state_controls() {
    let g = LocalCtx::nil();
    let cases: Vec<(&str, Term, Term, bool)> = vec![
        ("inl / inl", bit(false), inl(dep_l(bit(false)), unit(), triv()), false),
        ("inl / inr", bit(false), inr(dep_l(bit(false)), unit(), triv()), true),
        ("inr / inl(inl)", bit(true), inl(dep_l(bit(true)), unit(), bit(false)), false),
        ("inr / inl(inr)", bit(true), inl(dep_l(bit(true)), unit(), bit(true)), false),
    ];
    for (name, s1, s2, expect) in cases {
        for (n, pred) in [(lit(1), Term::Zero), (lit(3), lit(2))] {
            let word = dependent_state_fold(n.clone(), s1.clone(), s2.clone());
            well_typed(&g, &word, &word_ty(n));
            let t = first_bit(pred, word);
            assert!(spec_conv(&g, &t, &bit(expect), &bit_ty()).is_ok(), "{name}: spec");
            assert!(machine_conv(&g, &t, &bit(expect), &bit_ty()).is_ok(), "{name}: machine refuses the true equation");
            assert!(machine_conv(&g, &t, &bit(!expect), &bit_ty()).is_err(), "{name}: machine accepts the false equation");
        }
    }
}
