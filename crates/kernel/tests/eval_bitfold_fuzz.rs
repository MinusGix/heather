//! Random width folds over bit vectors: the machine against an interpreter
//! over bit lists that shares nothing with the kernel
//! (`eval/{bits,transduce}.rs`, `value/transducer.rs`;
//! `issues/kernel-soundness-review.md`, the evaluator pass).
//!
//! A bitvector operation is `elim_Nat` on the width, at a motive that is a
//! function type over vectors, and the machine classifies such a fold as a
//! Mealy machine by evaluating its step at every combination of head bits
//! and states (`eval/transduce.rs`). The classifier's own tests build the
//! library's steps by hand. This file generates steps instead: a random
//! truth table for the output bit and for each next state, over one to three
//! peeled vectors and up to two states of small finite types, producing a
//! word, a finite value or a number — and, on purpose, steps that are *not*
//! Mealy machines although they look like one at a single level:
//!
//! - a bit that depends on the parity of the predecessor width,
//! - a recursive call on permuted, duplicated or constant tails,
//! - a recursive result complemented by a second fold before it is consed,
//! - two recursive calls at different states combined by the step.
//!
//! Each is a well-typed fold with one meaning, which the interpreter computes
//! by recursion on a list of bits. The machine is asked for the same answer
//! through conversion with the true value, which must be accepted, and with
//! a value that differs, which must be refused. Narrow instances are also
//! put to the rewriter (`conv::oracle`), so a disagreement names which of
//! the three is alone.
//!
//! Failures report the seed and the fold in this file's own notation, never
//! a kernel term.

mod common;

use std::rc::Rc as StdRc;

use common::Rng;
use heather_kernel::conv::{self, conv_term, ConvError};
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::term::{GlobalCtx, LocalCtx, LocalVar, Term, Type};
use heather_kernel::typing::check_term;

const FUEL: u64 = 3_000_000;

/// The interpreter's budget, in recursive calls of a fold.
const CALLS: u64 = 200_000;

/// The largest number a `Nat`-valued fold may reach before it is skipped.
const NAT_CAP: u64 = 1 << 40;

// ---------------------------------------------------------------------------
// Term builders, by binder level
// ---------------------------------------------------------------------------
//
// A builder is a function of the binder depth it is placed at, and a
// variable is named by the depth its binder was introduced at. No builder
// here shifts anything: a term placed under more binders is the same
// function asked at a greater depth.

type Tm = StdRc<dyn Fn(u32) -> Rc<Term>>;
type Ty = StdRc<dyn Fn(u32) -> Rc<Type>>;

fn l0() -> Level {
    Level::Zero
}

fn tm(f: impl Fn(u32) -> Term + 'static) -> Tm {
    StdRc::new(move |d| Rc::new(f(d)))
}

fn ty(f: impl Fn(u32) -> Type + 'static) -> Ty {
    StdRc::new(move |d| Rc::new(f(d)))
}

fn closed(t: Term) -> Tm {
    let t = Rc::new(t);
    StdRc::new(move |_| Rc::clone(&t))
}

fn cty(t: Type) -> Ty {
    let t = Rc::new(t);
    StdRc::new(move |_| Rc::clone(&t))
}

fn var(level: u32) -> Tm {
    tm(move |d| Term::Var(LocalVar(d - 1 - level)))
}

fn succ(t: Tm) -> Tm {
    tm(move |d| Term::Succ(t(d)))
}

fn pi(dom: Ty, cod: impl Fn(u32) -> Ty + 'static) -> Ty {
    ty(move |d| Type::Pi { dom_level: l0(), cod_level: l0(), dom: dom(d), cod: cod(d)(d + 1) })
}

fn lam(dom: Ty, body: impl Fn(u32) -> Tm + 'static) -> Tm {
    tm(move |d| Term::Lam { dom_level: l0(), cod_level: l0(), dom: dom(d), body: body(d)(d + 1) })
}

fn app(fun: Tm, dom: Ty, cod: impl Fn(u32) -> Ty + 'static, arg: Tm) -> Tm {
    tm(move |d| Term::App {
        fun: fun(d),
        dom_level: l0(),
        cod_level: l0(),
        dom: dom(d),
        cod: cod(d)(d + 1),
        arg: arg(d),
    })
}

/// A Σ whose second component does not mention the first.
fn sigma(fst: Ty, snd: Ty) -> Ty {
    ty(move |d| Type::Sigma { fst_level: l0(), snd_level: l0(), fst: fst(d), snd: snd(d + 1) })
}

fn pair(fst_ty: Ty, snd_ty: Ty, a: Tm, b: Tm) -> Tm {
    tm(move |d| Term::Pair {
        fst_level: l0(),
        snd_level: l0(),
        fst_ty: fst_ty(d),
        snd_ty: snd_ty(d + 1),
        fst: a(d),
        snd: b(d),
    })
}

fn fst(fst_ty: Ty, snd_ty: Ty, p: Tm) -> Tm {
    tm(move |d| Term::Fst { fst_level: l0(), snd_level: l0(), fst_ty: fst_ty(d), snd_ty: snd_ty(d + 1), pair: p(d) })
}

fn snd(fst_ty: Ty, snd_ty: Ty, p: Tm) -> Tm {
    tm(move |d| Term::Snd { fst_level: l0(), snd_level: l0(), fst_ty: fst_ty(d), snd_ty: snd_ty(d + 1), pair: p(d) })
}

/// `case` at a motive that does not mention the scrutinee; each branch is
/// given the level of the payload it binds.
fn case(
    lhs: Ty,
    rhs: Ty,
    motive: Ty,
    l: impl Fn(u32) -> Tm + 'static,
    r: impl Fn(u32) -> Tm + 'static,
    scrut: Tm,
) -> Tm {
    tm(move |d| Term::Case {
        lhs_level: l0(),
        rhs_level: l0(),
        motive_level: l0(),
        lhs: lhs(d),
        rhs: rhs(d),
        motive: motive(d + 1),
        case_l: l(d)(d + 1),
        case_r: r(d)(d + 1),
        scrut: scrut(d),
    })
}

/// `elim_Nat`: the motive is given the level of the number it binds, the
/// step those of the predecessor and the induction hypothesis.
fn elim_nat(
    motive: impl Fn(u32) -> Ty + 'static,
    base: Tm,
    step: impl Fn(u32, u32) -> Tm + 'static,
    scrut: Tm,
) -> Tm {
    tm(move |d| Term::ElimNat {
        level: l0(),
        motive: motive(d)(d + 1),
        base: base(d),
        step: step(d, d + 1)(d + 2),
        scrut: scrut(d),
    })
}

fn lit(n: u64) -> Term {
    if n == 0 { Term::Zero } else { Term::NatLit(n.into()) }
}

fn unary(n: u64) -> Term {
    let mut t = Term::Zero;
    for _ in 0..n {
        t = Term::Succ(Rc::new(t));
    }
    t
}

fn unit_ty() -> Type {
    Type::Unit { level: l0() }
}

fn triv() -> Term {
    Term::Triv { level: l0() }
}

// ---------------------------------------------------------------------------
// The bit type and the word wrapper
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Wrap {
    /// A word is the vector itself.
    Bare,
    /// `Σ(_ : Vec). Unit`.
    Unit,
    /// `Σ(_ : Tag). Σ(_ : Vec). Unit` — a one-constructor record, as the
    /// library's `BitVec` lowers.
    Tag,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Flavor {
    /// Whether a bit's two halves are `Σ(_ : Tag). Unit` (a declared
    /// two-constructor inductive) or plain `Unit`.
    tagged: bool,
    wrap: Wrap,
}

fn tag_ty() -> Type {
    let k = Rc::new(Term::NatLit(7u64.into()));
    Type::SEq { level: l0(), ty: Rc::new(Type::Nat), lhs: Rc::clone(&k), rhs: k }
}

fn tag_val() -> Term {
    Term::SRefl { level: l0(), ty: Rc::new(Type::Nat), tm: Rc::new(Term::NatLit(7u64.into())) }
}

fn arm_ty(fl: Flavor) -> Type {
    if fl.tagged {
        Type::Sigma { fst_level: l0(), snd_level: l0(), fst: Rc::new(tag_ty()), snd: Rc::new(unit_ty()) }
    } else {
        unit_ty()
    }
}

fn arm_val(fl: Flavor) -> Term {
    if fl.tagged {
        Term::Pair {
            fst_level: l0(),
            snd_level: l0(),
            fst_ty: Rc::new(tag_ty()),
            snd_ty: Rc::new(unit_ty()),
            fst: Rc::new(tag_val()),
            snd: Rc::new(triv()),
        }
    } else {
        triv()
    }
}

fn bit_ty(fl: Flavor) -> Type {
    Type::Sum { lhs_level: l0(), rhs_level: l0(), lhs: Rc::new(arm_ty(fl)), rhs: Rc::new(arm_ty(fl)) }
}

fn bit(fl: Flavor, b: bool) -> Term {
    let (lhs, rhs, val) = (Rc::new(arm_ty(fl)), Rc::new(arm_ty(fl)), Rc::new(arm_val(fl)));
    if b {
        Term::Inr { lhs_level: l0(), rhs_level: l0(), lhs, rhs, val }
    } else {
        Term::Inl { lhs_level: l0(), rhs_level: l0(), lhs, rhs, val }
    }
}

/// `if c { t } else { f }` on a bit, at a closed result type.
fn if_bit(fl: Flavor, result: Ty, c: Tm, f: Tm, t: Tm) -> Tm {
    case(cty(arm_ty(fl)), cty(arm_ty(fl)), result, move |_| f.clone(), move |_| t.clone(), c)
}

fn not_bit(fl: Flavor, b: Tm) -> Tm {
    if_bit(fl, cty(bit_ty(fl)), b, closed(bit(fl, true)), closed(bit(fl, false)))
}

fn vec(fl: Flavor, len: Tm) -> Ty {
    ty(move |d| Type::Vec { level: l0(), elem: Rc::new(bit_ty(fl)), len: len(d) })
}

fn word_ty(fl: Flavor, len: Tm) -> Ty {
    match fl.wrap {
        Wrap::Bare => vec(fl, len),
        Wrap::Unit => sigma(vec(fl, len), cty(unit_ty())),
        Wrap::Tag => sigma(cty(tag_ty()), sigma(vec(fl, len), cty(unit_ty()))),
    }
}

fn wrap(fl: Flavor, len: Tm, bits: Tm) -> Tm {
    match fl.wrap {
        Wrap::Bare => bits,
        Wrap::Unit => pair(vec(fl, len), cty(unit_ty()), bits, closed(triv())),
        Wrap::Tag => pair(
            cty(tag_ty()),
            sigma(vec(fl, len.clone()), cty(unit_ty())),
            closed(tag_val()),
            pair(vec(fl, len), cty(unit_ty()), bits, closed(triv())),
        ),
    }
}

fn unwrap(fl: Flavor, len: Tm, word: Tm) -> Tm {
    match fl.wrap {
        Wrap::Bare => word,
        Wrap::Unit => fst(vec(fl, len), cty(unit_ty()), word),
        Wrap::Tag => fst(
            vec(fl, len.clone()),
            cty(unit_ty()),
            snd(cty(tag_ty()), sigma(vec(fl, len), cty(unit_ty())), word),
        ),
    }
}

/// The parity of `k` as a bit, by a fold on `k`.
fn parity(fl: Flavor, k: Tm) -> Tm {
    elim_nat(move |_| cty(bit_ty(fl)), closed(bit(fl, false)), move |_, ih| not_bit(fl, var(ih)), k)
}

/// The vector of `k` copies of one bit, by a fold on `k`.
fn constant_vec(fl: Flavor, b: bool, k: Tm) -> Tm {
    elim_nat(
        move |n| vec(fl, var(n)),
        closed(triv()),
        move |j, r| pair(cty(bit_ty(fl)), vec(fl, var(j)), closed(bit(fl, b)), var(r)),
        k,
    )
}

/// Every bit of a vector of length `k` complemented, by a fold on `k`.
fn complement(fl: Flavor, k: Tm, v: Tm) -> Tm {
    let fold = elim_nat(
        move |n| pi(vec(fl, var(n)), move |_| vec(fl, var(n))),
        lam(vec(fl, closed(Term::Zero)), |_| closed(triv())),
        move |j, r| {
            lam(vec(fl, succ(var(j))), move |x| {
                let head = fst(cty(bit_ty(fl)), vec(fl, var(j)), var(x));
                let tail = snd(cty(bit_ty(fl)), vec(fl, var(j)), var(x));
                let rest = app(var(r), vec(fl, var(j)), move |_| vec(fl, var(j)), tail);
                pair(cty(bit_ty(fl)), vec(fl, var(j)), not_bit(fl, head), rest)
            })
        },
        k.clone(),
    );
    let k2 = k.clone();
    app(fold, vec(fl, k), move |_| vec(fl, k2.clone()), v)
}

/// A closed vector, as the chain of pairs or (where it fits) with a packed
/// literal for its tail from position `packed_from` on.
fn word_bits(fl: Flavor, bits: &[bool], packed_from: usize) -> Term {
    let n = bits.len();
    let elem = Rc::new(bit_ty(fl));
    let mut acc = triv();
    let mut start = n;
    if packed_from < n && n - packed_from <= 64 {
        let mut word = 0u64;
        for (i, b) in bits[packed_from..].iter().enumerate() {
            word |= u64::from(*b) << i;
        }
        acc = Term::VecLit {
            level: l0(),
            elem: Rc::clone(&elem),
            zero: Rc::new(bit(fl, false)),
            one: Rc::new(bit(fl, true)),
            width: (n - packed_from) as u32,
            bits: word,
        };
        start = packed_from;
    }
    for i in (0..start).rev() {
        let rest = (n - 1 - i) as u64;
        acc = Term::Pair {
            fst_level: l0(),
            snd_level: l0(),
            fst_ty: Rc::clone(&elem),
            snd_ty: Rc::new(Type::Vec { level: l0(), elem: Rc::clone(&elem), len: Rc::new(lit(rest)) }),
            fst: Rc::new(bit(fl, bits[i])),
            snd: Rc::new(acc),
        };
    }
    acc
}

// ---------------------------------------------------------------------------
// Finite types, their values, and expressions over them
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
enum FT {
    Unit,
    /// The vectors' element type.
    Bit,
    Sum(Box<FT>, Box<FT>),
    Prod(Box<FT>, Box<FT>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum FV {
    Triv,
    Bit(bool),
    Inl(Box<FV>),
    Inr(Box<FV>),
    Pair(Box<FV>, Box<FV>),
}

fn ft_ty(fl: Flavor, t: &FT) -> Type {
    match t {
        FT::Unit => unit_ty(),
        FT::Bit => bit_ty(fl),
        FT::Sum(a, b) => {
            Type::Sum { lhs_level: l0(), rhs_level: l0(), lhs: Rc::new(ft_ty(fl, a)), rhs: Rc::new(ft_ty(fl, b)) }
        }
        FT::Prod(a, b) => {
            Type::Sigma { fst_level: l0(), snd_level: l0(), fst: Rc::new(ft_ty(fl, a)), snd: Rc::new(ft_ty(fl, b)) }
        }
    }
}

fn values(t: &FT) -> Vec<FV> {
    match t {
        FT::Unit => vec![FV::Triv],
        FT::Bit => vec![FV::Bit(false), FV::Bit(true)],
        FT::Sum(a, b) => values(a)
            .into_iter()
            .map(|v| FV::Inl(Box::new(v)))
            .chain(values(b).into_iter().map(|v| FV::Inr(Box::new(v))))
            .collect(),
        FT::Prod(a, b) => {
            let (xs, ys) = (values(a), values(b));
            xs.iter()
                .flat_map(|x| ys.iter().map(move |y| FV::Pair(Box::new(x.clone()), Box::new(y.clone()))))
                .collect()
        }
    }
}

fn fv_term(fl: Flavor, t: &FT, v: &FV) -> Term {
    match (t, v) {
        (FT::Unit, FV::Triv) => triv(),
        (FT::Bit, FV::Bit(b)) => bit(fl, *b),
        (FT::Sum(a, b), FV::Inl(x)) => Term::Inl {
            lhs_level: l0(),
            rhs_level: l0(),
            lhs: Rc::new(ft_ty(fl, a)),
            rhs: Rc::new(ft_ty(fl, b)),
            val: Rc::new(fv_term(fl, a, x)),
        },
        (FT::Sum(a, b), FV::Inr(y)) => Term::Inr {
            lhs_level: l0(),
            rhs_level: l0(),
            lhs: Rc::new(ft_ty(fl, a)),
            rhs: Rc::new(ft_ty(fl, b)),
            val: Rc::new(fv_term(fl, b, y)),
        },
        (FT::Prod(a, b), FV::Pair(x, y)) => Term::Pair {
            fst_level: l0(),
            snd_level: l0(),
            fst_ty: Rc::new(ft_ty(fl, a)),
            snd_ty: Rc::new(ft_ty(fl, b)),
            fst: Rc::new(fv_term(fl, a, x)),
            snd: Rc::new(fv_term(fl, b, y)),
        },
        _ => unreachable!("a value of another type"),
    }
}

/// An expression of a finite type. Variables are positions in the
/// expression's own environment, outermost first; `Case` extends it by the
/// payload.
#[derive(Clone, Debug)]
enum FE {
    Var(usize),
    Triv,
    Bit(bool),
    Inl(Box<FE>),
    Inr(Box<FE>),
    Pair(Box<FE>, Box<FE>),
    /// A projection out of an expression of the product type given.
    Fst(Box<FE>, FT),
    Snd(Box<FE>, FT),
    /// `if c { t } else { f }`, written `(c, f, t)`.
    If(Box<FE>, Box<FE>, Box<FE>),
    /// A case split on an expression of the sum type given.
    Case(Box<FE>, FT, Box<FE>, Box<FE>),
    /// One expression at an even predecessor width and another at an odd
    /// one: what a Mealy machine cannot see.
    ParityK(Box<FE>, Box<FE>),
}

fn eval(e: &FE, env: &mut Vec<FV>, k: u64) -> FV {
    match e {
        FE::Var(i) => env[*i].clone(),
        FE::Triv => FV::Triv,
        FE::Bit(b) => FV::Bit(*b),
        FE::Inl(x) => FV::Inl(Box::new(eval(x, env, k))),
        FE::Inr(x) => FV::Inr(Box::new(eval(x, env, k))),
        FE::Pair(x, y) => FV::Pair(Box::new(eval(x, env, k)), Box::new(eval(y, env, k))),
        FE::Fst(p, _) => match eval(p, env, k) {
            FV::Pair(a, _) => *a,
            _ => unreachable!("a projection of a pair"),
        },
        FE::Snd(p, _) => match eval(p, env, k) {
            FV::Pair(_, b) => *b,
            _ => unreachable!("a projection of a pair"),
        },
        FE::If(c, f, t) => match eval(c, env, k) {
            FV::Bit(false) => eval(f, env, k),
            FV::Bit(true) => eval(t, env, k),
            _ => unreachable!("a condition is a bit"),
        },
        FE::Case(s, _, l, r) => {
            let (payload, branch) = match eval(s, env, k) {
                FV::Inl(x) => (*x, l),
                FV::Inr(y) => (*y, r),
                _ => unreachable!("a case split on a sum"),
            };
            env.push(payload);
            let out = eval(branch, env, k);
            env.pop();
            out
        }
        FE::ParityK(even, odd) => eval(if k % 2 == 0 { even } else { odd }, env, k),
    }
}

/// The kernel term of an expression at type `want`, its variables being the
/// terms in `env`; `k` is the predecessor width a `ParityK` reads.
fn tr(fl: Flavor, e: &FE, want: &FT, env: &[(FT, Tm)], k: &Option<Tm>) -> Tm {
    match e {
        FE::Var(i) => env[*i].1.clone(),
        FE::Triv => closed(triv()),
        FE::Bit(b) => closed(bit(fl, *b)),
        FE::Inl(x) | FE::Inr(x) => {
            let FT::Sum(a, b) = want else { unreachable!("an injection at a sum") };
            let right = matches!(e, FE::Inr(_));
            let val = tr(fl, x, if right { b } else { a }, env, k);
            let (lhs, rhs) = (Rc::new(ft_ty(fl, a)), Rc::new(ft_ty(fl, b)));
            tm(move |d| {
                let (lhs, rhs, val) = (Rc::clone(&lhs), Rc::clone(&rhs), val(d));
                if right {
                    Term::Inr { lhs_level: l0(), rhs_level: l0(), lhs, rhs, val }
                } else {
                    Term::Inl { lhs_level: l0(), rhs_level: l0(), lhs, rhs, val }
                }
            })
        }
        FE::Pair(x, y) => {
            let FT::Prod(a, b) = want else { unreachable!("a pair at a product") };
            pair(cty(ft_ty(fl, a)), cty(ft_ty(fl, b)), tr(fl, x, a, env, k), tr(fl, y, b, env, k))
        }
        FE::Fst(p, pt) | FE::Snd(p, pt) => {
            let FT::Prod(a, b) = pt else { unreachable!("a projection of a product") };
            let inner = tr(fl, p, pt, env, k);
            if matches!(e, FE::Fst(..)) {
                fst(cty(ft_ty(fl, a)), cty(ft_ty(fl, b)), inner)
            } else {
                snd(cty(ft_ty(fl, a)), cty(ft_ty(fl, b)), inner)
            }
        }
        FE::If(c, f, t) => if_bit(
            fl,
            cty(ft_ty(fl, want)),
            tr(fl, c, &FT::Bit, env, k),
            tr(fl, f, want, env, k),
            tr(fl, t, want, env, k),
        ),
        FE::Case(s, st, l, r) => {
            let FT::Sum(a, b) = st else { unreachable!("a case split on a sum") };
            let scrut = tr(fl, s, st, env, k);
            let branch = |payload: &FT, body: &FE| {
                let (payload, body, want, env, k) =
                    (payload.clone(), body.clone(), want.clone(), env.to_vec(), k.clone());
                move |level: u32| {
                    let mut env = env.clone();
                    env.push((payload.clone(), var(level)));
                    tr(fl, &body, &want, &env, &k)
                }
            };
            case(cty(ft_ty(fl, a)), cty(ft_ty(fl, b)), cty(ft_ty(fl, want)), branch(a, l), branch(b, r), scrut)
        }
        FE::ParityK(even, odd) => {
            let k = k.clone().expect("a width to read the parity of");
            if_bit(
                fl,
                cty(ft_ty(fl, want)),
                parity(fl, k.clone()),
                tr(fl, even, want, env, &Some(k.clone())),
                tr(fl, odd, want, env, &Some(k)),
            )
        }
    }
}

// ---------------------------------------------------------------------------
// The folds
// ---------------------------------------------------------------------------

/// Which vectors the recursive call is given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tails {
    /// Each argument's own tail: the only choice a Mealy machine makes.
    Own,
    /// The tails in reverse order.
    Reversed,
    /// The first argument's tail for every argument.
    First,
    /// A constant vector for the first argument.
    Constant(bool),
}

#[derive(Clone, Debug)]
enum Body {
    /// `cons(bit, ih(tails, next))`.
    Word { bit: FE, next: Vec<FE> },
    /// `cons(bit, if sel { ih(tails, other) } else { ih(tails, next) })`.
    WordChoice { bit: FE, sel: FE, next: Vec<FE>, other: Vec<FE> },
    /// `cons(bit, complement(ih(tails, next)))`: bit `i` of the result is
    /// complemented `i` times.
    WordPost { bit: FE, next: Vec<FE> },
    /// A value of a finite type, from the heads, the states and the
    /// recursive value (the last variable). `beta` binds the recursive value
    /// by a redex and otherwise it is repeated where it is used.
    Finite { res: FT, base: FE, body: FE, next: Vec<FE>, beta: bool },
    /// As `Finite`, over two recursive values at two states.
    FiniteTwo { res: FT, base: FE, body: FE, next: Vec<FE>, other: Vec<FE> },
    /// `(if bit { one } else { zero }) + mul * ih(tails, next)`.
    Nat { bit: FE, zero: u64, one: u64, mul: u64, base: u64, next: Vec<FE> },
}

/// What the recursive call is given for the carried number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CarriedNext {
    Same,
    Succ,
    Pred,
    Lit(u64),
}

/// A `Nat` argument after the states: one no table can enumerate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Carried {
    next: CarriedNext,
    /// Whether the step's expressions see "the number is zero" as a bit
    /// (their variable after the states).
    read: bool,
    /// Whether the base case's value depends on the number: a `Nat` result
    /// adds it, a finite one sees "it is zero".
    base_reads: bool,
}

#[derive(Clone, Debug)]
struct Fold {
    flavor: Flavor,
    peeled: usize,
    states: Vec<FT>,
    carried: Option<Carried>,
    tails: Tails,
    body: Body,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Res {
    Word(Vec<bool>),
    Fin(FV),
    Nat(u64),
}

impl Fold {
    /// What the fold computes at `xs` (all of one length, heads first) and
    /// the states `st`, by recursion on the length. `None` past the budget.
    fn run(&self, xs: &[Vec<bool>], st: &[FV], c: u64, calls: &mut u64) -> Option<Res> {
        if *calls == 0 {
            return None;
        }
        *calls -= 1;
        let n = xs[0].len();
        if n == 0 {
            return Some(match &self.body {
                Body::Word { .. } | Body::WordChoice { .. } | Body::WordPost { .. } => Res::Word(Vec::new()),
                Body::Finite { base, .. } | Body::FiniteTwo { base, .. } => {
                    let mut env = st.to_vec();
                    if self.carried.is_some_and(|c| c.base_reads) {
                        env.push(FV::Bit(c == 0));
                    }
                    Res::Fin(eval(base, &mut env, 0))
                }
                Body::Nat { base, .. } => {
                    Res::Nat(*base + if self.carried.is_some_and(|c| c.base_reads) { c } else { 0 })
                }
            });
        }
        let k = (n - 1) as u64;
        let mut env: Vec<FV> = xs.iter().map(|x| FV::Bit(x[0])).collect();
        env.extend(st.iter().cloned());
        if self.carried.is_some_and(|c| c.read) {
            env.push(FV::Bit(c == 0));
        }
        let c = match self.carried.map(|c| c.next) {
            None | Some(CarriedNext::Same) => c,
            Some(CarriedNext::Succ) => c + 1,
            Some(CarriedNext::Pred) => c.saturating_sub(1),
            Some(CarriedNext::Lit(v)) => v,
        };
        let own: Vec<Vec<bool>> = xs.iter().map(|x| x[1..].to_vec()).collect();
        let tails: Vec<Vec<bool>> = match self.tails {
            Tails::Own => own,
            Tails::Reversed => own.into_iter().rev().collect(),
            Tails::First => vec![own[0].clone(); own.len()],
            Tails::Constant(b) => {
                let mut t = own;
                t[0] = vec![b; n - 1];
                t
            }
        };
        let states = |list: &[FE], env: &mut Vec<FV>| -> Vec<FV> { list.iter().map(|e| eval(e, env, k)).collect() };
        let as_bit = |v: FV| match v {
            FV::Bit(b) => b,
            _ => unreachable!("a bit"),
        };
        let word = |r: Res| match r {
            Res::Word(w) => w,
            _ => unreachable!("a word"),
        };
        let fin = |r: Res| match r {
            Res::Fin(v) => v,
            _ => unreachable!("a finite value"),
        };
        Some(match &self.body {
            Body::Word { bit, next } => {
                let b = as_bit(eval(bit, &mut env, k));
                let next = states(next, &mut env);
                let mut out = vec![b];
                out.extend(word(self.run(&tails, &next, c, calls)?));
                Res::Word(out)
            }
            Body::WordChoice { bit, sel, next, other } => {
                let b = as_bit(eval(bit, &mut env, k));
                let chosen = if as_bit(eval(sel, &mut env, k)) { other } else { next };
                let chosen = states(chosen, &mut env);
                let mut out = vec![b];
                out.extend(word(self.run(&tails, &chosen, c, calls)?));
                Res::Word(out)
            }
            Body::WordPost { bit, next } => {
                let b = as_bit(eval(bit, &mut env, k));
                let next = states(next, &mut env);
                let mut out = vec![b];
                out.extend(word(self.run(&tails, &next, c, calls)?).into_iter().map(|x| !x));
                Res::Word(out)
            }
            Body::Finite { body, next, .. } => {
                let next = states(next, &mut env);
                let r = fin(self.run(&tails, &next, c, calls)?);
                env.push(r);
                Res::Fin(eval(body, &mut env, k))
            }
            Body::FiniteTwo { body, next, other, .. } => {
                let next = states(next, &mut env);
                let other = states(other, &mut env);
                let r1 = fin(self.run(&tails, &next, c, calls)?);
                let r2 = fin(self.run(&tails, &other, c, calls)?);
                env.push(r1);
                env.push(r2);
                Res::Fin(eval(body, &mut env, k))
            }
            Body::Nat { bit, zero, one, mul, next, .. } => {
                let b = as_bit(eval(bit, &mut env, k));
                let next = states(next, &mut env);
                let Res::Nat(rest) = self.run(&tails, &next, c, calls)? else { unreachable!("a number") };
                let total = rest.checked_mul(*mul)?.checked_add(if b { *one } else { *zero })?;
                if total > NAT_CAP {
                    return None;
                }
                Res::Nat(total)
            }
        })
    }

    fn doms(&self) -> usize {
        self.peeled + self.states.len() + usize::from(self.carried.is_some())
    }

    fn dom_ty(&self, i: usize, n: Tm) -> Ty {
        if i < self.peeled {
            word_ty(self.flavor, n)
        } else if i < self.peeled + self.states.len() {
            cty(ft_ty(self.flavor, &self.states[i - self.peeled]))
        } else {
            cty(Type::Nat)
        }
    }

    /// "The carried number is zero", as a bit.
    fn carried_is_zero(&self, levels: &[u32]) -> Tm {
        let fl = self.flavor;
        elim_nat(
            move |_| cty(bit_ty(fl)),
            closed(bit(fl, true)),
            move |_, _| closed(bit(fl, false)),
            var(*levels.last().expect("a carried argument")),
        )
    }

    fn result_ft(&self) -> Option<&FT> {
        match &self.body {
            Body::Finite { res, .. } | Body::FiniteTwo { res, .. } => Some(res),
            _ => None,
        }
    }

    fn result_ty(&self, n: Tm) -> Ty {
        match &self.body {
            Body::Word { .. } | Body::WordChoice { .. } | Body::WordPost { .. } => word_ty(self.flavor, n),
            Body::Finite { res, .. } | Body::FiniteTwo { res, .. } => cty(ft_ty(self.flavor, res)),
            Body::Nat { .. } => cty(Type::Nat),
        }
    }

    /// `Π doms[from..]. result`, at width `n`.
    fn chain(self: &StdRc<Self>, from: usize, n: Tm) -> Ty {
        if from == self.doms() {
            return self.result_ty(n);
        }
        let this = StdRc::clone(self);
        pi(self.dom_ty(from, n.clone()), move |_| this.chain(from + 1, n.clone()))
    }

    /// `λ doms. body`, at width `n`; the body is given its binders' levels.
    fn lams(self: &StdRc<Self>, from: usize, n: Tm, levels: Vec<u32>, body: StdRc<dyn Fn(&[u32]) -> Tm>) -> Tm {
        if from == self.doms() {
            return body(&levels);
        }
        let this = StdRc::clone(self);
        lam(self.dom_ty(from, n.clone()), move |level| {
            let mut levels = levels.clone();
            levels.push(level);
            this.lams(from + 1, n.clone(), levels, StdRc::clone(&body))
        })
    }

    fn apply(self: &StdRc<Self>, fun: Tm, n: Tm, args: Vec<Tm>) -> Tm {
        let mut out = fun;
        for (i, arg) in args.into_iter().enumerate() {
            let (this, at) = (StdRc::clone(self), n.clone());
            out = app(out, self.dom_ty(i, n.clone()), move |_| this.chain(i + 1, at.clone()), arg);
        }
        out
    }

    fn base(self: &StdRc<Self>) -> Tm {
        let this = StdRc::clone(self);
        self.lams(
            0,
            closed(Term::Zero),
            Vec::new(),
            StdRc::new(move |levels: &[u32]| {
                let fl = this.flavor;
                match &this.body {
                    Body::Word { .. } | Body::WordChoice { .. } | Body::WordPost { .. } => {
                        wrap(fl, closed(Term::Zero), closed(triv()))
                    }
                    Body::Finite { res, base, .. } | Body::FiniteTwo { res, base, .. } => {
                        let mut env: Vec<(FT, Tm)> = this
                            .states
                            .iter()
                            .zip(&levels[this.peeled..])
                            .map(|(t, level)| (t.clone(), var(*level)))
                            .collect();
                        if this.carried.is_some_and(|c| c.base_reads) {
                            env.push((FT::Bit, this.carried_is_zero(levels)));
                        }
                        tr(fl, base, res, &env, &None)
                    }
                    Body::Nat { base, .. } => {
                        if this.carried.is_some_and(|c| c.base_reads) {
                            let mut out = var(*levels.last().expect("a carried argument"));
                            for _ in 0..*base {
                                out = succ(out);
                            }
                            out
                        } else {
                            closed(lit(*base))
                        }
                    }
                }
            }),
        )
    }

    fn step(self: &StdRc<Self>, k: u32, ih: u32) -> Tm {
        let this = StdRc::clone(self);
        let fl = self.flavor;
        let kt = var(k);
        let sk = succ(kt.clone());
        self.lams(
            0,
            sk.clone(),
            Vec::new(),
            StdRc::new(move |levels: &[u32]| {
                let bit_t = || cty(bit_ty(fl));
                let bits: Vec<Tm> =
                    (0..this.peeled).map(|i| unwrap(fl, sk.clone(), var(levels[i]))).collect();
                let heads: Vec<Tm> = bits.iter().map(|b| fst(bit_t(), vec(fl, kt.clone()), b.clone())).collect();
                let own: Vec<Tm> = bits.iter().map(|b| snd(bit_t(), vec(fl, kt.clone()), b.clone())).collect();
                let tails: Vec<Tm> = match this.tails {
                    Tails::Own => own,
                    Tails::Reversed => own.into_iter().rev().collect(),
                    Tails::First => vec![own[0].clone(); own.len()],
                    Tails::Constant(b) => {
                        let mut t = own;
                        t[0] = constant_vec(fl, b, kt.clone());
                        t
                    }
                };
                let mut env: Vec<(FT, Tm)> = heads.into_iter().map(|h| (FT::Bit, h)).collect();
                for (t, level) in this.states.iter().zip(&levels[this.peeled..]) {
                    env.push((t.clone(), var(*level)));
                }
                if this.carried.is_some_and(|c| c.read) {
                    env.push((FT::Bit, this.carried_is_zero(levels)));
                }
                let carried_next: Option<Tm> = this.carried.map(|c| {
                    let own = var(*levels.last().expect("a carried argument"));
                    match c.next {
                        CarriedNext::Same => own,
                        CarriedNext::Succ => succ(own),
                        CarriedNext::Pred => {
                            elim_nat(|_| cty(Type::Nat), closed(Term::Zero), |j, _| var(j), own)
                        }
                        CarriedNext::Lit(v) => closed(lit(v)),
                    }
                });
                let width = Some(kt.clone());
                let call = |next: &[FE]| -> Tm {
                    let mut args: Vec<Tm> = tails.iter().map(|t| wrap(fl, kt.clone(), t.clone())).collect();
                    for (e, t) in next.iter().zip(&this.states) {
                        args.push(tr(fl, e, t, &env, &width));
                    }
                    args.extend(carried_next.clone());
                    this.apply(var(ih), kt.clone(), args)
                };
                let cons = |bit: &FE, rest: Tm| -> Tm {
                    let head = tr(fl, bit, &FT::Bit, &env, &width);
                    wrap(fl, sk.clone(), pair(bit_t(), vec(fl, kt.clone()), head, rest))
                };
                match &this.body {
                    Body::Word { bit, next } => cons(bit, unwrap(fl, kt.clone(), call(next))),
                    Body::WordChoice { bit, sel, next, other } => {
                        let chosen = if_bit(
                            fl,
                            word_ty(fl, kt.clone()),
                            tr(fl, sel, &FT::Bit, &env, &width),
                            call(next),
                            call(other),
                        );
                        cons(bit, unwrap(fl, kt.clone(), chosen))
                    }
                    Body::WordPost { bit, next } => {
                        cons(bit, complement(fl, kt.clone(), unwrap(fl, kt.clone(), call(next))))
                    }
                    Body::Finite { res, body, next, beta, .. } => {
                        let rec = call(next);
                        let res_ty = ft_ty(fl, res);
                        if *beta {
                            let (env, body, res, width) = (env.clone(), body.clone(), res.clone(), width.clone());
                            let inner = res_ty.clone();
                            app(
                                lam(cty(res_ty.clone()), move |r| {
                                    let mut env = env.clone();
                                    env.push((res.clone(), var(r)));
                                    tr(fl, &body, &res, &env, &width)
                                }),
                                cty(res_ty),
                                move |_| cty(inner.clone()),
                                rec,
                            )
                        } else {
                            let mut env = env.clone();
                            env.push((res.clone(), rec));
                            tr(fl, body, res, &env, &width)
                        }
                    }
                    Body::FiniteTwo { res, body, next, other, .. } => {
                        let mut env = env.clone();
                        env.push((res.clone(), call(next)));
                        env.push((res.clone(), call(other)));
                        tr(fl, body, res, &env, &width)
                    }
                    Body::Nat { bit, zero, one, mul, next, .. } => {
                        let mul = *mul;
                        // `mul * rec`, then `value + that`, each a fold whose
                        // step is successors of its induction hypothesis.
                        let scaled = elim_nat(
                            |_| cty(Type::Nat),
                            closed(Term::Zero),
                            move |_, r| {
                                let mut out = var(r);
                                for _ in 0..mul {
                                    out = succ(out);
                                }
                                out
                            },
                            call(next),
                        );
                        let value = if_bit(
                            fl,
                            cty(Type::Nat),
                            tr(fl, bit, &FT::Bit, &env, &width),
                            closed(lit(*zero)),
                            closed(lit(*one)),
                        );
                        elim_nat(|_| cty(Type::Nat), value, |_, r| succ(var(r)), scaled)
                    }
                }
            }),
        )
    }

    /// The fold at width `n`, applied to closed arguments.
    fn applied(self: &StdRc<Self>, n: Term, args: Vec<Term>) -> Term {
        let (m, s) = (StdRc::clone(self), StdRc::clone(self));
        let fold = elim_nat(
            move |n| m.chain(0, var(n)),
            self.base(),
            move |k, ih| s.step(k, ih),
            closed(n.clone()),
        );
        let out = self.apply(fold, closed(n), args.into_iter().map(closed).collect());
        (*out(0)).clone()
    }
}

// ---------------------------------------------------------------------------
// The generator
// ---------------------------------------------------------------------------

struct Gen {
    rng: Rng,
    /// Whether an expression may read the predecessor width's parity.
    parity: bool,
}

impl Gen {
    fn chance(&mut self, one_in: u32) -> bool {
        self.rng.below(one_in) == 0
    }

    fn finite_type(&mut self) -> FT {
        match self.rng.below(10) {
            0..=4 => FT::Bit,
            5 => FT::Sum(Box::new(FT::Bit), Box::new(FT::Unit)),
            6 => FT::Sum(Box::new(FT::Unit), Box::new(FT::Sum(Box::new(FT::Unit), Box::new(FT::Unit)))),
            7 => FT::Prod(Box::new(FT::Bit), Box::new(FT::Bit)),
            8 => FT::Prod(Box::new(FT::Unit), Box::new(FT::Bit)),
            _ => FT::Sum(Box::new(FT::Bit), Box::new(FT::Bit)),
        }
    }

    fn value(&mut self, t: &FT) -> FV {
        let all = values(t);
        all[self.rng.below(all.len() as u32) as usize].clone()
    }

    fn constant(&mut self, t: &FT) -> FE {
        fn of(v: &FV) -> FE {
            match v {
                FV::Triv => FE::Triv,
                FV::Bit(b) => FE::Bit(*b),
                FV::Inl(x) => FE::Inl(Box::new(of(x))),
                FV::Inr(x) => FE::Inr(Box::new(of(x))),
                FV::Pair(x, y) => FE::Pair(Box::new(of(x)), Box::new(of(y))),
            }
        }
        of(&self.value(t))
    }

    fn pick(&mut self, from: &[usize]) -> usize {
        from[self.rng.below(from.len() as u32) as usize]
    }

    /// An expression of type `want` over the variables `ctx`.
    fn expr(&mut self, ctx: &mut Vec<FT>, want: &FT, depth: u32) -> FE {
        let same: Vec<usize> = (0..ctx.len()).filter(|i| ctx[*i] == *want).collect();
        let roll = self.rng.below(100);
        if depth == 0 || roll < 15 {
            return if !same.is_empty() && !self.chance(4) {
                FE::Var(self.pick(&same))
            } else {
                self.constant(want)
            };
        }
        if roll < 35 && !same.is_empty() {
            return FE::Var(self.pick(&same));
        }
        if roll < 65 {
            let c = self.expr(ctx, &FT::Bit, depth - 1);
            let f = self.expr(ctx, want, depth - 1);
            let t = self.expr(ctx, want, depth - 1);
            return FE::If(Box::new(c), Box::new(f), Box::new(t));
        }
        if roll < 75 {
            let sums: Vec<usize> = (0..ctx.len()).filter(|i| matches!(ctx[*i], FT::Sum(..))).collect();
            if !sums.is_empty() {
                let i = self.pick(&sums);
                let st = ctx[i].clone();
                let FT::Sum(a, b) = &st else { unreachable!() };
                ctx.push((**a).clone());
                let l = self.expr(ctx, want, depth - 1);
                ctx.pop();
                ctx.push((**b).clone());
                let r = self.expr(ctx, want, depth - 1);
                ctx.pop();
                return FE::Case(Box::new(FE::Var(i)), st, Box::new(l), Box::new(r));
            }
        }
        if roll < 85 {
            let firsts: Vec<usize> =
                (0..ctx.len()).filter(|i| matches!(&ctx[*i], FT::Prod(a, _) if **a == *want)).collect();
            let seconds: Vec<usize> =
                (0..ctx.len()).filter(|i| matches!(&ctx[*i], FT::Prod(_, b) if **b == *want)).collect();
            if !firsts.is_empty() && (seconds.is_empty() || self.chance(2)) {
                let i = self.pick(&firsts);
                return FE::Fst(Box::new(FE::Var(i)), ctx[i].clone());
            }
            if !seconds.is_empty() {
                let i = self.pick(&seconds);
                return FE::Snd(Box::new(FE::Var(i)), ctx[i].clone());
            }
        }
        if roll < 92 && self.parity {
            let even = self.expr(ctx, want, depth - 1);
            let odd = self.expr(ctx, want, depth - 1);
            return FE::ParityK(Box::new(even), Box::new(odd));
        }
        match want {
            FT::Unit => FE::Triv,
            FT::Bit => {
                // A bit with no variable in it is a constant machine; prefer
                // one that reads something.
                let bits: Vec<usize> = (0..ctx.len()).filter(|i| ctx[*i] == FT::Bit).collect();
                if bits.is_empty() { FE::Bit(self.chance(2)) } else { FE::Var(self.pick(&bits)) }
            }
            FT::Sum(a, b) => {
                if self.chance(2) {
                    FE::Inl(Box::new(self.expr(ctx, a, depth - 1)))
                } else {
                    FE::Inr(Box::new(self.expr(ctx, b, depth - 1)))
                }
            }
            FT::Prod(a, b) => {
                let x = self.expr(ctx, a, depth - 1);
                let y = self.expr(ctx, b, depth - 1);
                FE::Pair(Box::new(x), Box::new(y))
            }
        }
    }

    fn fold(&mut self, depth: u32) -> Fold {
        let flavor = Flavor {
            tagged: self.chance(3),
            wrap: [Wrap::Bare, Wrap::Unit, Wrap::Tag][self.rng.below(3) as usize],
        };
        let peeled = [1, 1, 1, 2, 2, 2, 2, 3][self.rng.below(8) as usize];
        let states: Vec<FT> = (0..[0, 1, 1, 1, 2][self.rng.below(5) as usize]).map(|_| self.finite_type()).collect();
        self.parity = self.chance(8);
        let tails = match self.rng.below(16) {
            0 => Tails::Reversed,
            1 => Tails::First,
            2 => Tails::Constant(self.chance(2)),
            _ => Tails::Own,
        };
        let carried = self.chance(4).then(|| Carried {
            next: match self.rng.below(8) {
                0..=3 => CarriedNext::Same,
                4 => CarriedNext::Succ,
                5 => CarriedNext::Pred,
                _ => CarriedNext::Lit(u64::from(self.rng.below(3))),
            },
            read: self.chance(3),
            base_reads: self.chance(2),
        });
        // The step's variables: the head bits, then the states, then "the
        // carried number is zero" where the step reads it.
        let mut ctx: Vec<FT> = vec![FT::Bit; peeled];
        ctx.extend(states.iter().cloned());
        if carried.is_some_and(|c| c.read) {
            ctx.push(FT::Bit);
        }
        let mut base_ctx = states.clone();
        if carried.is_some_and(|c| c.base_reads) {
            base_ctx.push(FT::Bit);
        }
        let next = |g: &mut Gen, ctx: &mut Vec<FT>| -> Vec<FE> {
            states.iter().map(|t| g.expr(ctx, t, depth)).collect()
        };
        let body = match self.rng.below(20) {
            0..=7 => Body::Word { bit: self.expr(&mut ctx, &FT::Bit, depth), next: next(self, &mut ctx) },
            8..=9 => Body::WordChoice {
                bit: self.expr(&mut ctx, &FT::Bit, depth),
                sel: self.expr(&mut ctx, &FT::Bit, depth),
                next: next(self, &mut ctx),
                other: next(self, &mut ctx),
            },
            10 => Body::WordPost { bit: self.expr(&mut ctx, &FT::Bit, depth), next: next(self, &mut ctx) },
            11..=15 => {
                let res = self.finite_type();
                let parity = std::mem::replace(&mut self.parity, false);
                let base = self.expr(&mut base_ctx.clone(), &res, depth);
                self.parity = parity;
                let next = next(self, &mut ctx);
                ctx.push(res.clone());
                let body = self.expr(&mut ctx, &res, depth + 1);
                Body::Finite { res, base, body, next, beta: self.chance(2) }
            }
            16 => {
                let res = self.finite_type();
                let parity = std::mem::replace(&mut self.parity, false);
                let base = self.expr(&mut base_ctx.clone(), &res, depth);
                self.parity = parity;
                let (next, other) = (next(self, &mut ctx), next(self, &mut ctx));
                ctx.push(res.clone());
                ctx.push(res.clone());
                let body = self.expr(&mut ctx, &res, depth + 1);
                Body::FiniteTwo { res, base, body, next, other }
            }
            _ => Body::Nat {
                bit: self.expr(&mut ctx, &FT::Bit, depth),
                zero: u64::from(self.rng.below(3)),
                one: u64::from(self.rng.below(4)),
                mul: [1, 2, 2, 2, 3][self.rng.below(5) as usize],
                base: u64::from(self.rng.below(3)),
                next: next(self, &mut ctx),
            },
        };
        Fold { flavor, peeled, states, carried, tails, body }
    }

    fn width(&mut self, fold: &Fold) -> usize {
        let wide = !matches!(fold.body, Body::FiniteTwo { .. });
        match self.rng.below(20) {
            0..=9 => self.rng.below(7) as usize,
            10..=14 => 7 + self.rng.below(14) as usize,
            15..=16 if wide => 30 + self.rng.below(20) as usize,
            17..=19 if wide => 60 + self.rng.below(11) as usize,
            _ => self.rng.below(10) as usize,
        }
    }
}

// ---------------------------------------------------------------------------
// The comparison
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Tally {
    ran: u64,
    skipped_interp: u64,
    skipped_fuel: u64,
    spec: u64,
}

fn trace() -> bool {
    std::env::var("BITFOLD_FUZZ_TRACE").is_ok()
}

fn machine(a: &Term, b: &Term, ty: &Type) -> Result<(), ConvError> {
    conv_term(&GlobalCtx::default(), &LocalCtx::nil(), Layer::Prog, a, b, ty, &l0(), FUEL).map(drop)
}

fn spec(a: &Term, b: &Term, ty: &Type) -> Result<(), ConvError> {
    conv::oracle::conv_term(&GlobalCtx::default(), &LocalCtx::nil(), Layer::Prog, a, b, ty, &l0(), FUEL).map(drop)
}

fn one(seed: u64, tally: &mut Tally) {
    let mut g = Gen { rng: Rng::new(seed ^ 0x6269_7466_6f6c_6400), parity: false };
    let depth = 1 + g.rng.below(3);
    let fold = StdRc::new(g.fold(depth));
    let fl = fold.flavor;
    if trace() {
        eprintln!("seed {seed}: {fold:?}");
    }
    for instance in 0..4 {
        let n = g.width(&fold);
        let xs: Vec<Vec<bool>> = (0..fold.peeled).map(|_| (0..n).map(|_| g.chance(2)).collect()).collect();
        let st: Vec<FV> = fold.states.iter().map(|t| g.value(t)).collect();
        let c = if g.chance(3) { u64::from(g.rng.below(200)) } else { u64::from(g.rng.below(4)) };
        let mut calls = CALLS;
        let Some(expected) = fold.run(&xs, &st, c, &mut calls) else {
            tally.skipped_interp += 1;
            continue;
        };
        if trace() {
            eprintln!("  instance {instance}: width {n}, vectors {xs:?}, states {st:?}, carried {c}, expected {expected:?}");
        }
        // The width, spelled as a literal or in unary; the type's own
        // spelling of it follows.
        let width = if g.chance(4) { unary(n as u64) } else { lit(n as u64) };
        let mut args: Vec<Term> = xs
            .iter()
            .map(|x| {
                let packed_from = if g.chance(2) { n } else { g.rng.below(n as u32 + 1) as usize };
                (*wrap(fl, closed(width.clone()), closed(word_bits(fl, x, packed_from)))(0)).clone()
            })
            .collect();
        args.extend(fold.states.iter().zip(&st).map(|(t, v)| fv_term(fl, t, v)));
        if fold.carried.is_some() {
            args.push(if g.chance(3) { unary(c) } else { lit(c) });
        }
        let t = fold.applied(width.clone(), args);
        let result_ty = (*fold.result_ty(closed(width.clone()))(0)).clone();
        check_term(&GlobalCtx::default(), 0, Layer::Prog, &LocalCtx::nil(), &t, &result_ty, &l0(), FUEL)
            .unwrap_or_else(|e| panic!("seed {seed}, instance {instance}: the fold is not well typed: {e:?}\n{fold:?}"));
        let spell = |r: &Res, g: &mut Gen| -> Term {
            match r {
                Res::Word(w) => {
                    let packed_from = if g.chance(2) { n } else { 0 };
                    (*wrap(fl, closed(width.clone()), closed(word_bits(fl, w, packed_from)))(0)).clone()
                }
                Res::Fin(v) => fv_term(fl, fold.result_ft().expect("a finite result"), v),
                Res::Nat(x) => lit(*x),
            }
        };
        let wrong: Option<Res> = match &expected {
            Res::Word(w) if w.is_empty() => None,
            Res::Word(w) => {
                let mut w = w.clone();
                let i = g.rng.below(w.len() as u32) as usize;
                w[i] = !w[i];
                Some(Res::Word(w))
            }
            Res::Fin(v) => {
                let others: Vec<FV> =
                    values(fold.result_ft().expect("a finite result")).into_iter().filter(|o| o != v).collect();
                if others.is_empty() {
                    None
                } else {
                    Some(Res::Fin(others[g.rng.below(others.len() as u32) as usize].clone()))
                }
            }
            Res::Nat(x) => Some(Res::Nat(if *x > 0 && g.chance(2) { x - 1 } else { x + 1 })),
        };
        let truth = spell(&expected, &mut g);
        match machine(&t, &truth, &result_ty) {
            Ok(()) => {}
            Err(ConvError::OutOfFuel) => {
                tally.skipped_fuel += 1;
                continue;
            }
            Err(ConvError::NotConvertible) => panic!(
                "seed {seed}, instance {instance}: conversion REFUSES the fold's value\n\
                 width {n}, vectors {xs:?}, states {st:?}, carried {c}\nexpected {expected:?}\n{fold:?}"
            ),
        }
        if machine(&truth, &t, &result_ty).is_err() {
            panic!("seed {seed}, instance {instance}: conversion refuses the fold's value with the sides exchanged\n{fold:?}");
        }
        if let Some(wrong) = &wrong {
            let lie = spell(wrong, &mut g);
            for (a, b) in [(&t, &lie), (&lie, &t)] {
                if machine(a, b, &result_ty).is_ok() {
                    panic!(
                        "seed {seed}, instance {instance}: conversion ACCEPTS a value the fold does not compute\n\
                         width {n}, vectors {xs:?}, states {st:?}, carried {c}\nexpected {expected:?}\naccepted {wrong:?}\n{fold:?}"
                    );
                }
            }
        }
        // Narrow instances go to the rewriter as well, so a disagreement
        // between this file's interpreter and the kernel's own
        // specification is seen as that.
        if n <= 5 && !matches!(fold.body, Body::FiniteTwo { .. }) {
            match spec(&t, &truth, &result_ty) {
                Ok(()) => tally.spec += 1,
                Err(ConvError::OutOfFuel) => {}
                Err(ConvError::NotConvertible) => panic!(
                    "seed {seed}, instance {instance}: the REWRITER refuses the value this file's interpreter computes\n\
                     width {n}, vectors {xs:?}, states {st:?}, carried {c}\nexpected {expected:?}\n{fold:?}"
                ),
            }
        }
        tally.ran += 1;
    }
}

fn sweep(seeds: std::ops::Range<u64>) -> Tally {
    let mut tally = Tally::default();
    if let Some(seed) = std::env::var("BITFOLD_FUZZ_SEED").ok().and_then(|s| s.parse::<u64>().ok()) {
        one(seed, &mut tally);
        return tally;
    }
    for seed in seeds {
        one(seed, &mut tally);
    }
    tally
}

/// `BITFOLD_FUZZ_SCALE=n` runs `n` times the seeds: a hunt, where the
/// default is a regression gate.
fn scaled(from: u64, count: u64) -> std::ops::Range<u64> {
    let scale = std::env::var("BITFOLD_FUZZ_SCALE").ok().and_then(|s| s.parse::<u64>().ok()).unwrap_or(1);
    from..from + count * scale
}

#[test]
fn width_folds_compute_what_they_say() {
    let t = sweep(scaled(0, 600));
    eprintln!(
        "bit folds: {} compared ({} also by the rewriter), {} past the interpreter's budget, {} past the machine's fuel",
        t.ran, t.spec, t.skipped_interp, t.skipped_fuel
    );
    if std::env::var("BITFOLD_FUZZ_SEED").is_ok() {
        return;
    }
    let total = t.ran + t.skipped_interp + t.skipped_fuel;
    assert!(t.ran * 2 >= total, "most instances were skipped, so the sweep tests little");
}

// ---------------------------------------------------------------------------
// Words read off a number
// ---------------------------------------------------------------------------
//
// `bitvec::ofNat`'s shape: one `Nat` argument `x` and a step that is
// `cons(f(x), ih(g(x)))`. `x` has no table, so the machine reads `f` and `g`
// off the step as arithmetic — folds over `x` whose steps move and increment
// the components of a window (`value/transducer.rs`, `NatRead`) — and
// computes the word from the orbit of `x` under `g`. Here `f` and `g` are
// random chains of such window folds, with the near misses a reading has to
// decline: a step that makes or complements a bit, a base that mentions `x`,
// a bit complemented after it is read.

/// A window's shape: what a fold over a number carries.
#[derive(Clone, PartialEq, Eq, Debug)]
enum WT {
    Nat,
    Bit,
    Pair(Box<WT>, Box<WT>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum WV {
    Nat(u64),
    Bit(bool),
    Pair(Box<WV>, Box<WV>),
}

/// A window fold's base: a value, or — a near miss — the carried number.
#[derive(Clone, Debug)]
enum WB {
    Nat(u64),
    Carried,
    Bit(bool),
    Pair(Box<WB>, Box<WB>),
}

/// One step of a window fold, as a function of the window before it. A path
/// is a list of projections, `true` the second.
#[derive(Clone, Debug)]
enum WE {
    /// The window at `path`, under `inc` successors.
    At { path: Vec<bool>, inc: u64 },
    Lit(u64),
    BitLit(bool),
    /// The complement of the bit at a path.
    NotAt(Vec<bool>),
    Pair(Box<WE>, Box<WE>),
}

fn wt_ty(fl: Flavor, t: &WT) -> Type {
    match t {
        WT::Nat => Type::Nat,
        WT::Bit => bit_ty(fl),
        WT::Pair(a, b) => Type::Sigma {
            fst_level: l0(),
            snd_level: l0(),
            fst: Rc::new(wt_ty(fl, a)),
            snd: Rc::new(wt_ty(fl, b)),
        },
    }
}

fn wv_at<'a>(v: &'a WV, path: &[bool]) -> &'a WV {
    let mut cur = v;
    for step in path {
        let WV::Pair(a, b) = cur else { unreachable!("a path past a leaf") };
        cur = if *step { b } else { a };
    }
    cur
}

/// Every path of `t` at which the window has the shape `want`.
fn paths(t: &WT, want: &WT, at: &mut Vec<bool>, out: &mut Vec<Vec<bool>>) {
    if t == want {
        out.push(at.clone());
    }
    if let WT::Pair(a, b) = t {
        at.push(false);
        paths(a, want, at, out);
        at.pop();
        at.push(true);
        paths(b, want, at, out);
        at.pop();
    }
}

fn paths_of(t: &WT, want: &WT) -> Vec<Vec<bool>> {
    let mut out = Vec::new();
    paths(t, want, &mut Vec::new(), &mut out);
    out
}

/// `w : t` projected along `path`.
fn project(fl: Flavor, t: &WT, path: &[bool], w: Tm) -> Tm {
    let (mut cur, mut out) = (t, w);
    for step in path {
        let WT::Pair(a, b) = cur else { unreachable!("a path past a leaf") };
        let (at, bt) = (cty(wt_ty(fl, a)), cty(wt_ty(fl, b)));
        out = if *step { snd(at, bt, out) } else { fst(at, bt, out) };
        cur = if *step { b } else { a };
    }
    out
}

fn we_term(fl: Flavor, window: &WT, at: &WT, e: &WE, w: &Tm) -> Tm {
    match e {
        WE::At { path, inc } => {
            let mut out = project(fl, window, path, w.clone());
            for _ in 0..*inc {
                out = succ(out);
            }
            out
        }
        WE::Lit(n) => closed(lit(*n)),
        WE::BitLit(b) => closed(bit(fl, *b)),
        WE::NotAt(path) => not_bit(fl, project(fl, window, path, w.clone())),
        WE::Pair(a, b) => {
            let WT::Pair(ta, tb) = at else { unreachable!("a pair at a leaf") };
            pair(
                cty(wt_ty(fl, ta)),
                cty(wt_ty(fl, tb)),
                we_term(fl, window, ta, a, w),
                we_term(fl, window, tb, b, w),
            )
        }
    }
}

fn we_eval(e: &WE, w: &WV) -> Option<WV> {
    Some(match e {
        WE::At { path, inc } => match wv_at(w, path) {
            WV::Nat(n) => {
                let n = n + inc;
                if n > NAT_CAP {
                    return None;
                }
                WV::Nat(n)
            }
            other => other.clone(),
        },
        WE::Lit(n) => WV::Nat(*n),
        WE::BitLit(b) => WV::Bit(*b),
        WE::NotAt(path) => {
            let WV::Bit(b) = wv_at(w, path) else { unreachable!("the complement of a number") };
            WV::Bit(!b)
        }
        WE::Pair(a, b) => WV::Pair(Box::new(we_eval(a, w)?), Box::new(we_eval(b, w)?)),
    })
}

fn wb_term(fl: Flavor, t: &WT, b: &WB, x: &Tm) -> Tm {
    match b {
        WB::Nat(n) => closed(lit(*n)),
        WB::Carried => x.clone(),
        WB::Bit(v) => closed(bit(fl, *v)),
        WB::Pair(l, r) => {
            let WT::Pair(tl, tr) = t else { unreachable!("a pair at a leaf") };
            pair(cty(wt_ty(fl, tl)), cty(wt_ty(fl, tr)), wb_term(fl, tl, l, x), wb_term(fl, tr, r, x))
        }
    }
}

fn wb_value(b: &WB, x: u64) -> WV {
    match b {
        WB::Nat(n) => WV::Nat(*n),
        WB::Carried => WV::Nat(x),
        WB::Bit(v) => WV::Bit(*v),
        WB::Pair(l, r) => WV::Pair(Box::new(wb_value(l, x)), Box::new(wb_value(r, x))),
    }
}

/// `elim_Nat` over a number at a window, and where its result is read.
#[derive(Clone, Debug)]
struct Window {
    ty: WT,
    base: WB,
    step: WE,
    /// The step at a predecessor of zero, where the fold matches on its
    /// counter and that one differs.
    first: Option<WE>,
    path: Vec<bool>,
}

/// A function of the carried number: window folds, each over the number
/// the one before it read, then successors — or, for a bit and as a near
/// miss, a complement.
#[derive(Clone, Debug)]
struct Read {
    folds: Vec<Window>,
    outer: u64,
    not: bool,
}

impl Read {
    fn eval(&self, x: u64, budget: &mut u64) -> Option<WV> {
        let mut out = WV::Nat(x);
        for f in &self.folds {
            let WV::Nat(count) = out else { unreachable!("a fold over a bit") };
            if *budget < count {
                return None;
            }
            *budget -= count;
            let mut w = wb_value(&f.base, x);
            for j in 0..count {
                let e = if j == 0 { f.first.as_ref().unwrap_or(&f.step) } else { &f.step };
                w = we_eval(e, &w)?;
            }
            out = wv_at(&w, &f.path).clone();
        }
        Some(match out {
            WV::Nat(n) => {
                if n + self.outer > NAT_CAP {
                    return None;
                }
                WV::Nat(n + self.outer)
            }
            WV::Bit(b) => WV::Bit(b ^ self.not),
            pair => pair,
        })
    }

    fn term(&self, fl: Flavor, x: Tm) -> Tm {
        let mut out = x.clone();
        for f in &self.folds {
            let f = StdRc::new(f.clone());
            let (at_motive, at_step) = (StdRc::clone(&f), StdRc::clone(&f));
            let fold = elim_nat(
                move |_| cty(wt_ty(fl, &at_motive.ty)),
                wb_term(fl, &f.ty, &f.base, &x),
                move |j, w| {
                    let f = &at_step;
                    let step = we_term(fl, &f.ty, &f.ty, &f.step, &var(w));
                    match &f.first {
                        None => step,
                        Some(first) => {
                            let ty = f.ty.clone();
                            elim_nat(
                                move |_| cty(wt_ty(fl, &ty)),
                                we_term(fl, &f.ty, &f.ty, first, &var(w)),
                                move |_, _| step.clone(),
                                var(j),
                            )
                        }
                    }
                },
                out,
            );
            out = project(fl, &f.ty, &f.path, fold);
        }
        for _ in 0..self.outer {
            out = succ(out);
        }
        if self.not {
            out = not_bit(fl, out);
        }
        out
    }
}

/// `λ n. λ x. …`, the fold on `n` whose step is `cons(bit(x), ih(next(x)))`.
#[derive(Clone, Debug)]
struct NatWord {
    flavor: Flavor,
    bit: Read,
    next: Read,
}

impl NatWord {
    fn run(&self, n: usize, mut x: u64, budget: &mut u64) -> Option<Vec<bool>> {
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let WV::Bit(b) = self.bit.eval(x, budget)? else { unreachable!("a bit that is not one") };
            out.push(b);
            let WV::Nat(next) = self.next.eval(x, budget)? else { unreachable!("a state that is not a number") };
            x = next;
        }
        Some(out)
    }

    fn applied(self: &StdRc<Self>, n: Term, x: Term) -> Tm {
        let fl = self.flavor;
        let this = StdRc::clone(self);
        let fold = elim_nat(
            move |m| pi(cty(Type::Nat), move |_| word_ty(fl, var(m))),
            lam(cty(Type::Nat), move |_| wrap(fl, closed(Term::Zero), closed(triv()))),
            move |k, ih| {
                let this = StdRc::clone(&this);
                lam(cty(Type::Nat), move |x| {
                    let kt = var(k);
                    let head = this.bit.term(fl, var(x));
                    let rest = app(
                        var(ih),
                        cty(Type::Nat),
                        move |_| word_ty(fl, var(k)),
                        this.next.term(fl, var(x)),
                    );
                    wrap(
                        fl,
                        succ(kt.clone()),
                        pair(cty(bit_ty(fl)), vec(fl, kt.clone()), head, unwrap(fl, kt.clone(), rest)),
                    )
                })
            },
            closed(n.clone()),
        );
        app(fold, cty(Type::Nat), move |_| word_ty(fl, closed(n.clone())), closed(x))
    }
}

fn pair_of(a: WT, b: WT) -> WT {
    WT::Pair(Box::new(a), Box::new(b))
}

/// `⟨half n, half (n + 1)⟩`, read at its first component.
fn half_window() -> Window {
    Window {
        ty: pair_of(WT::Nat, WT::Nat),
        base: WB::Pair(Box::new(WB::Nat(0)), Box::new(WB::Nat(0))),
        step: WE::Pair(
            Box::new(WE::At { path: vec![true], inc: 0 }),
            Box::new(WE::At { path: vec![false], inc: 1 }),
        ),
        first: None,
        path: vec![false],
    }
}

/// `⟨pred n, n⟩`, read at its first component.
fn pred_window() -> Window {
    Window {
        ty: pair_of(WT::Nat, WT::Nat),
        base: WB::Pair(Box::new(WB::Nat(0)), Box::new(WB::Nat(0))),
        step: WE::Pair(
            Box::new(WE::At { path: vec![true], inc: 0 }),
            Box::new(WE::At { path: vec![true], inc: 1 }),
        ),
        first: None,
        path: vec![false],
    }
}

/// `⟨odd n, odd (n + 1)⟩`, read at its first component.
fn odd_window() -> Window {
    Window {
        ty: pair_of(WT::Bit, WT::Bit),
        base: WB::Pair(Box::new(WB::Bit(false)), Box::new(WB::Bit(true))),
        step: WE::Pair(
            Box::new(WE::At { path: vec![true], inc: 0 }),
            Box::new(WE::At { path: vec![false], inc: 0 }),
        ),
        first: None,
        path: vec![false],
    }
}

impl Gen {
    fn any<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.rng.below(from.len() as u32) as usize].clone()
    }

    fn window_type(&mut self, depth: u32) -> WT {
        match self.rng.below(if depth == 0 { 2 } else { 6 }) {
            0 => WT::Nat,
            1 => WT::Bit,
            _ => pair_of(self.window_type(depth - 1), self.window_type(depth - 1)),
        }
    }

    /// A window with a component of the shape `need`.
    fn window_with(&mut self, need: &WT) -> WT {
        for _ in 0..8 {
            let t = self.window_type(2);
            if !paths_of(&t, need).is_empty() {
                return t;
            }
        }
        pair_of(need.clone(), need.clone())
    }

    fn window_expr(&mut self, window: &WT, at: &WT, miss: bool) -> WE {
        match at {
            WT::Pair(a, b) => {
                if self.chance(6) {
                    // A component copied whole from wherever it fits.
                    return WE::At { path: self.any(&paths_of(window, at)), inc: 0 };
                }
                WE::Pair(Box::new(self.window_expr(window, a, miss)), Box::new(self.window_expr(window, b, miss)))
            }
            WT::Nat => {
                if self.chance(6) {
                    return WE::Lit(u64::from(self.rng.below(3)));
                }
                WE::At { path: self.any(&paths_of(window, at)), inc: self.any(&[0, 0, 1, 1, 1, 2]) }
            }
            WT::Bit => {
                let path = self.any(&paths_of(window, at));
                if miss && self.chance(3) {
                    return if self.chance(2) { WE::BitLit(self.chance(2)) } else { WE::NotAt(path) };
                }
                WE::At { path, inc: 0 }
            }
        }
    }

    fn window_base(&mut self, t: &WT, miss: bool) -> WB {
        match t {
            WT::Nat if miss && self.chance(3) => WB::Carried,
            WT::Nat => WB::Nat(u64::from(self.rng.below(3))),
            WT::Bit => WB::Bit(self.chance(2)),
            WT::Pair(a, b) => WB::Pair(Box::new(self.window_base(a, miss)), Box::new(self.window_base(b, miss))),
        }
    }

    fn window(&mut self, need: &WT) -> Window {
        let ty = self.window_with(need);
        // One window in six is allowed what an affine reading is not.
        let miss = self.chance(6);
        let base = self.window_base(&ty, miss);
        let step = self.window_expr(&ty, &ty, miss);
        let first = self.chance(4).then(|| self.window_expr(&ty, &ty, miss));
        let path = self.any(&paths_of(&ty, need));
        Window { ty, base, step, first, path }
    }

    fn read(&mut self, want: &WT) -> Read {
        let count = match want {
            WT::Bit => self.any(&[1, 1, 1, 2]),
            _ => self.any(&[0, 1, 1, 1, 1, 2]),
        };
        let folds = (0..count)
            .map(|i| if i + 1 == count { self.window(want) } else { self.window(&WT::Nat) })
            .collect();
        let outer = if *want == WT::Nat { self.any(&[0, 0, 0, 1, 2]) } else { 0 };
        Read { folds, outer, not: *want == WT::Bit && self.chance(12) }
    }

    fn nat_word(&mut self) -> NatWord {
        let flavor = Flavor { tagged: self.chance(2), wrap: self.any(&[Wrap::Bare, Wrap::Unit, Wrap::Tag]) };
        let bit = if self.chance(3) {
            Read { folds: vec![odd_window()], outer: 0, not: false }
        } else {
            self.read(&WT::Bit)
        };
        // A state that shrinks keeps a wide word inside the interpreter's
        // budget, so those are asked for by name as well as met by chance.
        let next = match self.rng.below(6) {
            0 | 1 => Read { folds: vec![half_window()], outer: 0, not: false },
            2 => Read { folds: vec![pred_window()], outer: 0, not: false },
            _ => self.read(&WT::Nat),
        };
        NatWord { flavor, bit, next }
    }
}

/// The interpreter's budget for a word read off a number, in steps of its
/// window folds.
const WINDOW_STEPS: u64 = 400_000;

fn one_nat_word(seed: u64, tally: &mut Tally) {
    let mut g = Gen { rng: Rng::new(seed ^ 0x6e61_7477_6f72_6400), parity: false };
    let fold = StdRc::new(g.nat_word());
    let fl = fold.flavor;
    if trace() {
        eprintln!("seed {seed}: {fold:?}");
    }
    for instance in 0..4 {
        let n = match g.rng.below(20) {
            0..=7 => g.rng.below(7) as usize,
            8..=13 => 7 + g.rng.below(14) as usize,
            14..=16 => 30 + g.rng.below(20) as usize,
            _ => 60 + g.rng.below(11) as usize,
        };
        let x = match g.rng.below(6) {
            0 | 1 => u64::from(g.rng.below(20)),
            2 | 3 => u64::from(g.rng.below(2_000)),
            4 => u64::from(g.rng.below(60_000)),
            _ => (1u64 << g.rng.below(17)) - u64::from(g.rng.below(2)),
        };
        let mut budget = WINDOW_STEPS;
        let Some(expected) = fold.run(n, x, &mut budget) else {
            tally.skipped_interp += 1;
            continue;
        };
        if trace() {
            eprintln!("  instance {instance}: width {n}, number {x}, expected {expected:?}");
        }
        let width = if g.chance(4) { unary(n as u64) } else { lit(n as u64) };
        let number = if x <= 300 && g.chance(3) { unary(x) } else { lit(x) };
        let t = fold.applied(width.clone(), number)(0);
        let result_ty = word_ty(fl, closed(width.clone()))(0);
        check_term(&GlobalCtx::default(), 0, Layer::Prog, &LocalCtx::nil(), &t, &result_ty, &l0(), FUEL)
            .unwrap_or_else(|e| panic!("seed {seed}, instance {instance}: the fold is not well typed: {e:?}\n{fold:?}"));
        let spell = |w: &[bool], g: &mut Gen| -> Rc<Term> {
            let packed_from = if g.chance(2) { n } else { 0 };
            wrap(fl, closed(width.clone()), closed(word_bits(fl, w, packed_from)))(0)
        };
        let truth = spell(&expected, &mut g);
        match machine(&t, &truth, &result_ty) {
            Ok(()) => {}
            Err(ConvError::OutOfFuel) => {
                tally.skipped_fuel += 1;
                continue;
            }
            Err(ConvError::NotConvertible) => panic!(
                "seed {seed}, instance {instance}: conversion REFUSES the word's value\n\
                 width {n}, number {x}\nexpected {expected:?}\n{fold:?}"
            ),
        }
        if machine(&truth, &t, &result_ty).is_err() {
            panic!("seed {seed}, instance {instance}: conversion refuses the word's value with the sides exchanged\n{fold:?}");
        }
        if n > 0 {
            let mut wrong = expected.clone();
            let i = g.rng.below(n as u32) as usize;
            wrong[i] = !wrong[i];
            let lie = spell(&wrong, &mut g);
            for (a, b) in [(&t, &lie), (&lie, &t)] {
                if machine(a, b, &result_ty).is_ok() {
                    panic!(
                        "seed {seed}, instance {instance}: conversion ACCEPTS a word the fold does not compute\n\
                         width {n}, number {x}\nexpected {expected:?}\naccepted {wrong:?}\n{fold:?}"
                    );
                }
            }
        }
        if n <= 5 && x <= 40 {
            match spec(&t, &truth, &result_ty) {
                Ok(()) => tally.spec += 1,
                Err(ConvError::OutOfFuel) => {}
                Err(ConvError::NotConvertible) => panic!(
                    "seed {seed}, instance {instance}: the REWRITER refuses the word this file's interpreter computes\n\
                     width {n}, number {x}\nexpected {expected:?}\n{fold:?}"
                ),
            }
        }
        tally.ran += 1;
    }
}

#[test]
fn words_read_off_a_number_are_what_they_say() {
    let mut t = Tally::default();
    if let Some(seed) = std::env::var("BITFOLD_FUZZ_SEED").ok().and_then(|s| s.parse::<u64>().ok()) {
        one_nat_word(seed, &mut t);
        return;
    }
    for seed in scaled(0, 600) {
        one_nat_word(seed, &mut t);
    }
    eprintln!(
        "words off a number: {} compared ({} also by the rewriter), {} past the interpreter's budget, {} past the machine's fuel",
        t.ran, t.spec, t.skipped_interp, t.skipped_fuel
    );
    let total = t.ran + t.skipped_interp + t.skipped_fuel;
    assert!(t.ran * 2 >= total, "most instances were skipped, so the sweep tests little");
}

/// The machine steps conversion spends accepting a fold's value at width
/// `n`, its vectors and its result all packed literals.
fn steps_at(fold: &StdRc<Fold>, n: usize, rng: &mut Rng) -> u64 {
    let fl = fold.flavor;
    let xs: Vec<Vec<bool>> = (0..fold.peeled).map(|_| (0..n).map(|_| rng.below(2) == 0).collect()).collect();
    let st: Vec<FV> = fold.states.iter().map(|t| values(t)[0].clone()).collect();
    let expected = fold.run(&xs, &st, 0, &mut { CALLS }).expect("inside the budget");
    let width = lit(n as u64);
    let word = |w: &[bool]| (*wrap(fl, closed(width.clone()), closed(word_bits(fl, w, 0)))(0)).clone();
    let mut args: Vec<Term> = xs.iter().map(|x| word(x)).collect();
    args.extend(fold.states.iter().zip(&st).map(|(t, v)| fv_term(fl, t, v)));
    let t = fold.applied(width.clone(), args);
    let result_ty = (*fold.result_ty(closed(width.clone()))(0)).clone();
    let truth = match &expected {
        Res::Word(w) => word(w),
        Res::Fin(v) => fv_term(fl, fold.result_ft().expect("a finite result"), v),
        Res::Nat(x) => lit(*x),
    };
    let before = heather_kernel::stats::snapshot().eval_steps;
    machine(&t, &truth, &result_ty).expect("the fold's value is accepted");
    heather_kernel::stats::snapshot().eval_steps - before
}

/// The same for a word read off the number `x`.
fn nat_steps_at(fold: &StdRc<NatWord>, n: usize, x: u64) -> u64 {
    let fl = fold.flavor;
    let expected = fold.run(n, x, &mut { WINDOW_STEPS * 100 }).expect("inside the budget");
    let width = lit(n as u64);
    let t = fold.applied(width.clone(), lit(x))(0);
    let result_ty = word_ty(fl, closed(width.clone()))(0);
    let truth = wrap(fl, closed(width.clone()), closed(word_bits(fl, &expected, 0)))(0);
    let before = heather_kernel::stats::snapshot().eval_steps;
    machine(&t, &truth, &result_ty).expect("the word's value is accepted");
    heather_kernel::stats::snapshot().eval_steps - before
}

/// The sweeps above say nothing about the classifier unless the folds they
/// generate are ones it takes. This is that check, by cost: a fold the
/// machine runs as a table does not pay per bit what the same fold pays when
/// a near miss makes it decline. Were the classifier to stop firing on this
/// file's spelling of a word, the two costs would meet and this would fail,
/// where the sweeps would go on passing for the wrong reason.
#[test]
fn the_generated_shapes_reach_the_classifier() {
    let mut rng = Rng::new(7);
    let x = || Box::new(FE::Var(0));
    let y = || Box::new(FE::Var(1));
    let not = |e: Box<FE>| Box::new(FE::If(e, Box::new(FE::Bit(true)), Box::new(FE::Bit(false))));
    let fold = |flavor, peeled, tails, body| {
        StdRc::new(Fold { flavor, peeled, states: vec![], carried: None, tails, body })
    };
    for wrap in [Wrap::Bare, Wrap::Unit, Wrap::Tag] {
        for tagged in [false, true] {
            let flavor = Flavor { tagged, wrap };
            // A consumer's cost does not depend on the width at all.
            let to_nat = fold(
                flavor,
                1,
                Tails::Own,
                Body::Nat { bit: FE::Var(0), zero: 0, one: 1, mul: 2, base: 0, next: vec![] },
            );
            let any = fold(
                flavor,
                1,
                Tails::Own,
                Body::Finite {
                    res: FT::Bit,
                    base: FE::Bit(false),
                    body: FE::If(x(), Box::new(FE::Var(1)), Box::new(FE::Bit(true))),
                    next: vec![],
                    beta: false,
                },
            );
            for (name, consumer) in [("to_nat", &to_nat), ("any", &any)] {
                let (narrow, wide) = (steps_at(consumer, 8, &mut rng), steps_at(consumer, 32, &mut rng));
                assert_eq!(narrow, wide, "{wrap:?}, tagged {tagged}: `{name}` pays for its width");
            }
            // A producer still pays conversion's walk over the word it made,
            // but less than a step per bit would cost. A bare vector has no
            // wrapper to find a slot in, so only wrapped words are classified.
            if wrap == Wrap::Bare {
                continue;
            }
            let xor = FE::If(x(), y(), not(y()));
            let slope = |f: &dyn Fn(usize) -> u64| f(32) - f(16);
            let own = fold(flavor, 2, Tails::Own, Body::Word { bit: xor.clone(), next: vec![] });
            let reversed = fold(flavor, 2, Tails::Reversed, Body::Word { bit: xor.clone(), next: vec![] });
            let (taken, declined) = (
                slope(&|n| steps_at(&own, n, &mut Rng::new(n as u64))),
                slope(&|n| steps_at(&reversed, n, &mut Rng::new(n as u64))),
            );
            assert!(taken * 2 < declined, "{wrap:?}, tagged {tagged}: `xor` is walked bit by bit ({taken} against {declined})");
            let plain = |w: Window| Read { folds: vec![w], outer: 0, not: false };
            let of_nat = StdRc::new(NatWord { flavor, bit: plain(odd_window()), next: plain(half_window()) });
            let complemented = StdRc::new(NatWord {
                flavor,
                bit: Read { folds: vec![odd_window()], outer: 0, not: true },
                next: plain(half_window()),
            });
            let (taken, declined) = (
                slope(&|n| nat_steps_at(&of_nat, n, 40_503)),
                slope(&|n| nat_steps_at(&complemented, n, 40_503)),
            );
            assert!(taken * 2 < declined, "{wrap:?}, tagged {tagged}: `ofNat` is walked bit by bit ({taken} against {declined})");
        }
    }
}
