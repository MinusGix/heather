//! Random `Nat` fold programs: the machine against an interpreter that
//! shares nothing with the kernel
//! (`eval.rs`, `eval/{runs,probe}.rs`, `value/{algebra,program}.rs`;
//! `issues/kernel-soundness-review.md`, the evaluator pass).
//!
//! `eval_acceleration_boundaries.rs` builds, by hand, the terms that sit on
//! the boundary of each accelerated class. This file is the other half: a
//! generator over a small typed language (naturals, pairs of naturals,
//! functions on naturals, and `elim_Nat` at each of those as a constant
//! motive), whose programs are classified however they happen to be — as an
//! affine tree, a window, a synchronous algebra, or nothing — and an
//! interpreter over machine integers that says what number each computes.
//! The interpreter is a loop per fold and reads no kernel code, so an
//! agreement is not the machine agreeing with itself.
//!
//! Each program is asked three ways: the number the machine reads
//! (`eval::nat_value`), conversion with the literal of the true value, and
//! conversion with the literals one off, which must be refused in both
//! orders. A program the interpreter cannot finish inside its budget, or
//! the machine inside its fuel, is skipped and counted; a run that skips
//! most of its programs fails, so the generator cannot rot into testing
//! nothing.
//!
//! Failures report the seed and the program in this file's own notation,
//! never a kernel term.

mod common;

use std::rc::Rc as StdRc;

use common::Rng;
use heather_kernel::conv::conv_term;
use heather_kernel::eval::nat_value;
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::reduce::Defs;
use heather_kernel::term::{GlobalBinding, GlobalCtx, GlobalVar, LocalCtx, LocalSubst, LocalVar, SubstTail, Term, Type};
use heather_kernel::typing::check_term;

const FUEL: u64 = 400_000;

// ---------------------------------------------------------------------------
// The language
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    /// `Nat`
    N,
    /// `Σ(_ : Nat). Nat`
    P,
    /// `Π(_ : Nat). Nat`
    F,
}

/// A program. Variables are de Bruijn indices; a fold's step binds the
/// predecessor (index 1) and the induction hypothesis (index 0), a λ binds
/// its argument.
#[derive(Clone, Debug)]
enum E {
    Var(usize),
    /// A literal: one run.
    Lit(u64),
    /// Successors written out over `Zero`.
    Unary(u64),
    Succ(Box<E>),
    Fold { motive: Ty, base: Box<E>, step: Box<E>, scrut: Box<E> },
    Pair(Box<E>, Box<E>),
    Fst(Box<E>),
    Snd(Box<E>),
    Lam(Box<E>),
    App(Box<E>, Box<E>),
    /// A closed program held as the `i`th definition of Ψ.
    Def(usize),
}

// ---------------------------------------------------------------------------
// The interpreter
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum V {
    N(u64),
    P(u64, u64),
    F(StdRc<Vec<V>>, StdRc<E>),
}

/// Numbers past this are not worth a test: the machine would be compared
/// against a loop of that many iterations.
const NAT_CAP: u64 = 1 << 40;

struct Interp<'a> {
    budget: u64,
    /// Live frames of [`Interp::eval`]: a function-valued fold builds a
    /// closure per iteration and applying the last one nests that deep.
    depth: u32,
    closures: u32,
    defs: &'a [(Ty, E)],
}

/// Frames the interpreter may nest, and closures one program may make (each
/// can hold the one before it, and the chain is dropped link by link): both
/// far inside the test thread's stack.
const INTERP_DEPTH: u32 = 600;
const CLOSURES: u32 = 8000;

impl Interp<'_> {
    fn tick(&mut self, by: u64) -> Option<()> {
        self.budget = self.budget.checked_sub(by)?;
        Some(())
    }

    fn eval(&mut self, e: &E, env: &StdRc<Vec<V>>) -> Option<V> {
        if self.depth >= INTERP_DEPTH {
            return None;
        }
        self.depth += 1;
        let out = self.eval_in(e, env);
        self.depth -= 1;
        out
    }

    fn eval_in(&mut self, e: &E, env: &StdRc<Vec<V>>) -> Option<V> {
        self.tick(1)?;
        Some(match e {
            E::Var(i) => env[env.len() - 1 - i].clone(),
            E::Lit(n) | E::Unary(n) => V::N(*n),
            E::Succ(t) => match self.eval(t, env)? {
                V::N(n) if n < NAT_CAP => V::N(n + 1),
                _ => return None,
            },
            E::Fold { motive, base, step, scrut } => {
                let V::N(n) = self.eval(scrut, env)? else { unreachable!("a scrutinee is a number") };
                let _ = motive;
                let mut acc = self.eval(base, env)?;
                for k in 0..n {
                    let mut inner = (**env).clone();
                    inner.push(V::N(k));
                    inner.push(acc);
                    acc = self.eval(step, &StdRc::new(inner))?;
                }
                acc
            }
            E::Pair(a, b) => match (self.eval(a, env)?, self.eval(b, env)?) {
                (V::N(a), V::N(b)) => V::P(a, b),
                _ => unreachable!("a pair of numbers"),
            },
            E::Fst(p) => match self.eval(p, env)? {
                V::P(a, _) => V::N(a),
                _ => unreachable!("a pair"),
            },
            E::Snd(p) => match self.eval(p, env)? {
                V::P(_, b) => V::N(b),
                _ => unreachable!("a pair"),
            },
            E::Lam(body) => {
                self.closures += 1;
                if self.closures > CLOSURES {
                    return None;
                }
                V::F(StdRc::clone(env), StdRc::new((**body).clone()))
            }
            E::App(f, a) => {
                let V::F(cenv, body) = self.eval(f, env)? else { unreachable!("a function") };
                let a = self.eval(a, env)?;
                let mut inner = (*cenv).clone();
                inner.push(a);
                self.eval(&body, &StdRc::new(inner))?
            }
            E::Def(i) => {
                let body = self.defs[*i].1.clone();
                self.eval(&body, &StdRc::new(Vec::new()))?
            }
        })
    }
}

// ---------------------------------------------------------------------------
// The generator
// ---------------------------------------------------------------------------

struct Gen<'a> {
    rng: Rng,
    defs: &'a [(Ty, E)],
    /// Whether literals may be large (a run the unary fold could not walk).
    big: bool,
}

impl Gen<'_> {
    fn pick(&mut self, n: u32) -> u32 {
        self.rng.below(n)
    }

    fn small(&mut self) -> u64 {
        match self.pick(8) {
            0 => 0,
            1 => 1,
            2 => 2,
            _ => self.pick(9) as u64,
        }
    }

    fn number(&mut self) -> E {
        match self.pick(10) {
            0..=4 => E::Lit(self.small()),
            5..=6 => E::Unary(self.small()),
            7 => E::Succ(Box::new(E::Lit(self.small()))),
            8 if self.big => E::Lit(64 + self.pick(5000) as u64),
            _ => E::Lit(9 + self.pick(40) as u64),
        }
    }

    fn var_of(&mut self, ctx: &[Ty], want: Ty) -> Option<E> {
        let hits: Vec<usize> = (0..ctx.len()).filter(|i| ctx[ctx.len() - 1 - i] == want).collect();
        if hits.is_empty() {
            return None;
        }
        Some(E::Var(hits[self.pick(hits.len() as u32) as usize]))
    }

    fn def_of(&mut self, want: Ty) -> Option<E> {
        let hits: Vec<usize> = (0..self.defs.len()).filter(|i| self.defs[*i].0 == want).collect();
        if hits.is_empty() {
            return None;
        }
        Some(E::Def(hits[self.pick(hits.len() as u32) as usize]))
    }

    fn fold(&mut self, ctx: &mut Vec<Ty>, motive: Ty, depth: u32) -> E {
        let base = self.program(ctx, motive, depth.saturating_sub(1));
        // The scrutinee leans on variables and literals: a fold on the
        // predecessor or on a state is what a classified step is made of.
        let scrut = match self.pick(6) {
            0..=2 => self.var_of(ctx, Ty::N).unwrap_or_else(|| self.number()),
            3 => self.number(),
            _ => self.program(ctx, Ty::N, depth.saturating_sub(1)),
        };
        ctx.push(Ty::N);
        ctx.push(motive);
        let step = self.program(ctx, motive, depth.saturating_sub(1));
        ctx.pop();
        ctx.pop();
        E::Fold { motive, base: Box::new(base), step: Box::new(step), scrut: Box::new(scrut) }
    }

    fn program(&mut self, ctx: &mut Vec<Ty>, want: Ty, depth: u32) -> E {
        // A variable, most of the time when there is one: programs that use
        // their binders are the ones with something to classify.
        if self.pick(3) != 0 || depth == 0 {
            if let Some(v) = self.var_of(ctx, want) {
                if depth == 0 || self.pick(2) == 0 {
                    return v;
                }
            }
        }
        if self.pick(12) == 0 {
            if let Some(d) = self.def_of(want) {
                return d;
            }
        }
        if depth == 0 {
            return match want {
                Ty::N => self.number(),
                Ty::P => E::Pair(Box::new(self.number()), Box::new(self.number())),
                Ty::F => {
                    ctx.push(Ty::N);
                    let body = self.program(ctx, Ty::N, 0);
                    ctx.pop();
                    E::Lam(Box::new(body))
                }
            };
        }
        let d = depth - 1;
        match want {
            Ty::N => match self.pick(12) {
                0 => self.number(),
                1..=3 => E::Succ(Box::new(self.program(ctx, Ty::N, d))),
                4..=5 => self.fold(ctx, Ty::N, depth),
                6 => E::Fst(Box::new(self.program(ctx, Ty::P, d))),
                7 => E::Snd(Box::new(self.program(ctx, Ty::P, d))),
                8..=9 => E::App(Box::new(self.program(ctx, Ty::F, d)), Box::new(self.program(ctx, Ty::N, d))),
                _ => match self.var_of(ctx, Ty::N) {
                    Some(v) => v,
                    None => self.number(),
                },
            },
            Ty::P => match self.pick(4) {
                0..=1 => E::Pair(Box::new(self.program(ctx, Ty::N, d)), Box::new(self.program(ctx, Ty::N, d))),
                2 => self.fold(ctx, Ty::P, depth),
                _ => match self.var_of(ctx, Ty::P) {
                    // A window: the hypothesis's fields, moved.
                    Some(v) => match self.pick(3) {
                        0 => E::Pair(Box::new(E::Snd(Box::new(v.clone()))), Box::new(E::Fst(Box::new(v)))),
                        1 => E::Pair(
                            Box::new(E::Snd(Box::new(v.clone()))),
                            Box::new(E::Succ(Box::new(E::Fst(Box::new(v))))),
                        ),
                        _ => v,
                    },
                    None => E::Pair(Box::new(self.number()), Box::new(self.number())),
                },
            },
            Ty::F => match self.pick(4) {
                0..=1 => {
                    ctx.push(Ty::N);
                    let body = self.program(ctx, Ty::N, d);
                    ctx.pop();
                    E::Lam(Box::new(body))
                }
                2 => self.fold(ctx, Ty::F, depth),
                _ => match self.var_of(ctx, Ty::F) {
                    Some(v) => v,
                    None => {
                        ctx.push(Ty::N);
                        let body = self.program(ctx, Ty::N, d);
                        ctx.pop();
                        E::Lam(Box::new(body))
                    }
                },
            },
        }
    }
}

// ---------------------------------------------------------------------------
// Into the kernel
// ---------------------------------------------------------------------------

fn rt(t: Term) -> Rc<Term> {
    Rc::new(t)
}

fn rty(t: Type) -> Rc<Type> {
    Rc::new(t)
}

fn ty(t: Ty) -> Type {
    match t {
        Ty::N => Type::Nat,
        Ty::P => Type::Sigma {
            fst_level: Level::Zero,
            snd_level: Level::Zero,
            fst: rty(Type::Nat),
            snd: rty(Type::Nat),
        },
        Ty::F => Type::Pi {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: rty(Type::Nat),
            cod: rty(Type::Nat),
        },
    }
}

/// The kernel term of a program. `spell` chooses, per node, between the
/// annotated formers and the checked spellings (`fst@`, `snd@`, `app@`),
/// which the machine reads through different arms.
fn term(e: &E, spell: &mut Rng) -> Term {
    match e {
        E::Var(i) => Term::Var(LocalVar(*i as u32)),
        E::Lit(n) => Term::NatLit((*n).into()),
        E::Unary(n) => (0..*n).fold(Term::Zero, |t, _| Term::Succ(rt(t))),
        E::Succ(t) => Term::Succ(rt(term(t, spell))),
        E::Fold { motive, base, step, scrut } => Term::ElimNat {
            level: Level::Zero,
            motive: rty(ty(*motive)),
            base: rt(term(base, spell)),
            step: rt(term(step, spell)),
            scrut: rt(term(scrut, spell)),
        },
        E::Pair(a, b) => Term::Pair {
            fst_level: Level::Zero,
            snd_level: Level::Zero,
            fst_ty: rty(Type::Nat),
            snd_ty: rty(Type::Nat),
            fst: rt(term(a, spell)),
            snd: rt(term(b, spell)),
        },
        E::Fst(p) => {
            let pair = rt(term(p, spell));
            if spell.below(3) == 0 {
                Term::FstAt { pair }
            } else {
                Term::Fst {
                    fst_level: Level::Zero,
                    snd_level: Level::Zero,
                    fst_ty: rty(Type::Nat),
                    snd_ty: rty(Type::Nat),
                    pair,
                }
            }
        }
        E::Snd(p) => {
            let pair = rt(term(p, spell));
            if spell.below(3) == 0 {
                Term::SndAt { pair }
            } else {
                Term::Snd {
                    fst_level: Level::Zero,
                    snd_level: Level::Zero,
                    fst_ty: rty(Type::Nat),
                    snd_ty: rty(Type::Nat),
                    pair,
                }
            }
        }
        E::Lam(body) => Term::Lam {
            dom_level: Level::Zero,
            cod_level: Level::Zero,
            dom: rty(Type::Nat),
            body: rt(term(body, spell)),
        },
        E::App(f, a) => {
            let (fun, arg) = (rt(term(f, spell)), rt(term(a, spell)));
            // `app@` wants a head that infers; a λ head is a β-redex, which
            // the elaborator keeps as `App` too.
            if spell.below(3) == 0 && !matches!(**f, E::Lam(_)) {
                Term::AppAt { fun, arg }
            } else {
                Term::App {
                    fun,
                    dom_level: Level::Zero,
                    cod_level: Level::Zero,
                    dom: rty(Type::Nat),
                    cod: rty(Type::Nat),
                    arg,
                }
            }
        }
        E::Def(i) => Term::GlobalTm {
            var: GlobalVar::constant(*i as u32),
            subst: LocalSubst { tail: SubstTail::Empty, terms: Vec::new() },
        },
    }
}

fn lit(n: u64) -> Term {
    Term::NatLit(n.into())
}

/// Ψ holding each definition as a constant, each checked in the ones before.
fn world(defs: &[(Ty, E)], spell: &mut Rng) -> GlobalCtx {
    let mut psi = GlobalCtx::default();
    for (t, e) in defs {
        let (t, body) = (ty(*t), term(e, spell));
        check_term(&psi, 0, Layer::Code, &LocalCtx::nil(), &body, &t, &Level::Zero, FUEL)
            .unwrap_or_else(|err| panic!("a generated definition is not well typed: {err:?}\n{e:?}"));
        psi.commit(GlobalBinding::defined_tm(LocalCtx::nil(), Layer::Code, rty(t), Level::Zero, rt(body)));
    }
    psi
}

// ---------------------------------------------------------------------------
// The comparison
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Tally {
    ran: u32,
    skipped_interp: u32,
    skipped_fuel: u32,
}

/// One program: the machine's number and conversion's verdicts against the
/// interpreter's number.
fn one(seed: u64, psi: &GlobalCtx, defs: &[(Ty, E)], e: &E, spell: &mut Rng, tally: &mut Tally) {
    let trace = std::env::var_os("FOLD_FUZZ_TRACE").is_some();
    let mut interp = Interp { budget: 3_000_000, depth: 0, closures: 0, defs };
    let Some(V::N(want)) = interp.eval(e, &StdRc::new(Vec::new())) else {
        tally.skipped_interp += 1;
        return;
    };
    if trace {
        eprintln!("  computes {want}");
    }
    let t = term(e, spell);
    let g = LocalCtx::nil();
    check_term(psi, 0, Layer::Prog, &g, &t, &Type::Nat, &Level::Zero, FUEL)
        .unwrap_or_else(|err| panic!("seed {seed}: a generated program is not well typed: {err:?}\n{e:?}"));
    if trace {
        eprintln!("  typed");
    }
    let defs_view = if psi.bindings.is_empty() { Defs::opaque() } else { Defs::transparent(psi) };
    let got = match nat_value(&rt(t.clone()), &g, defs_view, FUEL) {
        Err(_) => {
            tally.skipped_fuel += 1;
            return;
        }
        Ok(v) => v,
    };
    if trace {
        eprintln!("  read {got:?}");
    }
    assert_eq!(
        got,
        Some(want),
        "seed {seed}: the machine reads {got:?} where the program computes {want}\n{e:?}"
    );
    let conv = |a: &Term, b: &Term| conv_term(psi, &g, Layer::Prog, a, b, &Type::Nat, &Level::Zero, FUEL);
    match conv(&t, &lit(want)) {
        Ok(_) => {}
        Err(heather_kernel::conv::ConvError::OutOfFuel) => {
            tally.skipped_fuel += 1;
            return;
        }
        Err(err) => panic!("seed {seed}: conversion refuses the true value {want}: {err:?}\n{e:?}"),
    }
    for wrong in [want.wrapping_sub(1), want + 1] {
        if wrong == u64::MAX {
            continue;
        }
        assert!(
            !matches!(conv(&t, &lit(wrong)), Ok(_)),
            "seed {seed}: conversion ACCEPTS the false value {wrong} (true value {want})\n{e:?}"
        );
        assert!(
            !matches!(conv(&lit(wrong), &t), Ok(_)),
            "seed {seed}: conversion ACCEPTS the false value {wrong} on the left (true value {want})\n{e:?}"
        );
    }
    tally.ran += 1;
}

fn sweep(seeds: std::ops::Range<u64>, depth: u32, big: bool, with_defs: bool) -> Tally {
    let mut tally = Tally::default();
    let trace = std::env::var_os("FOLD_FUZZ_TRACE").is_some();
    for seed in seeds {
        if trace {
            eprintln!("seed {seed}");
        }
        // The definitions: closed programs of each type, the later ones free
        // to call the earlier.
        let mut defs: Vec<(Ty, E)> = Vec::new();
        if with_defs {
            let mut rng = Rng::new(seed ^ 0x5eed_def5);
            for i in 0..4 {
                let want = [Ty::F, Ty::N, Ty::P, Ty::F][i];
                let body = {
                    let mut g = Gen { rng: Rng::new(rng.next()), defs: &defs, big };
                    g.program(&mut Vec::new(), want, depth.min(3))
                };
                // A definition the interpreter cannot finish is left out: a
                // number past the cap is every caller's skip.
                if trace {
                    eprintln!("  candidate {want:?} {body:?}");
                }
                let mut interp = Interp { budget: 200_000, depth: 0, closures: 0, defs: &defs };
                if interp.eval(&body, &StdRc::new(Vec::new())).is_some() {
                    defs.push((want, body));
                }
            }
        }
        let mut spell = Rng::new(seed.wrapping_mul(0x9e37_79b9).wrapping_add(7));
        if trace {
            eprintln!("  checking the definitions");
        }
        let psi = world(&defs, &mut spell);
        let mut g = Gen { rng: Rng::new(seed), defs: &defs, big };
        let e = g.program(&mut Vec::new(), Ty::N, depth);
        if trace {
            eprintln!("  defs {defs:?}\n  program {e:?}");
        }
        one(seed, &psi, &defs, &e, &mut spell, &mut tally);
    }
    tally
}

/// One seed of a sweep, named in the environment: `FOLD_FUZZ_SEED=8589934600
/// FOLD_FUZZ_TRACE=1` prints the program and how far each question got.
#[test]
fn one_seed_from_the_environment() {
    let Some(seed) = std::env::var("FOLD_FUZZ_SEED").ok().and_then(|s| s.parse::<u64>().ok()) else {
        return;
    };
    let (depth, big, with_defs) = match seed >> 32 {
        0 => (3, false, false),
        1 => (5, false, false),
        2 => (4, true, false),
        3 => (4, true, true),
        4 => {
            open_sweep(seed..seed + 1, 3);
            return;
        }
        _ => {
            open_sweep(seed..seed + 1, 5);
            return;
        }
    };
    sweep(seed..seed + 1, depth, big, with_defs);
}

// ---------------------------------------------------------------------------
// Open programs: what conversion accepts must be extensionally equal
// ---------------------------------------------------------------------------
//
// A closed program has one question, its value. An open one has the
// question the kernel is for: are these two convertible? There is no second
// decision procedure to ask, but there is a necessary condition an
// interpreter can check. Two programs over `x : Nat, p : Nat × Nat,
// f : Nat → Nat` that conversion accepts must compute the same thing at
// every instance, so at the instances sampled here. The second program is
// the first with a few rewrites applied at random nodes, some of which
// preserve the meaning (η, β, a literal respelled, an identity fold) and
// some of which do not (a literal one off, a projection swapped, a
// variable for another), so accepted pairs that are not one syntax are
// common and near-misses are what is mostly refused.

/// `e` with its free variables at or past `cutoff` moved up by one.
fn shift(e: &E, cutoff: usize) -> E {
    let b = |e: &E, c: usize| Box::new(shift(e, c));
    match e {
        E::Var(i) => E::Var(if *i >= cutoff { i + 1 } else { *i }),
        E::Lit(_) | E::Unary(_) | E::Def(_) => e.clone(),
        E::Succ(t) => E::Succ(b(t, cutoff)),
        E::Fold { motive, base, step, scrut } => E::Fold {
            motive: *motive,
            base: b(base, cutoff),
            step: b(step, cutoff + 2),
            scrut: b(scrut, cutoff),
        },
        E::Pair(x, y) => E::Pair(b(x, cutoff), b(y, cutoff)),
        E::Fst(t) => E::Fst(b(t, cutoff)),
        E::Snd(t) => E::Snd(b(t, cutoff)),
        E::Lam(t) => E::Lam(b(t, cutoff + 1)),
        E::App(f, a) => E::App(b(f, cutoff), b(a, cutoff)),
    }
}

fn size(e: &E) -> u32 {
    1 + match e {
        E::Var(_) | E::Lit(_) | E::Unary(_) | E::Def(_) => 0,
        E::Succ(t) | E::Fst(t) | E::Snd(t) | E::Lam(t) => size(t),
        E::Fold { base, step, scrut, .. } => size(base) + size(step) + size(scrut),
        E::Pair(x, y) | E::App(x, y) => size(x) + size(y),
    }
}

/// One rewrite of the node `e : want` in `ctx`.
fn rewrite_here(e: &E, want: Ty, ctx: &[Ty], rng: &mut Rng) -> E {
    let other_var = |rng: &mut Rng, avoid: Option<usize>| -> Option<E> {
        let hits: Vec<usize> =
            (0..ctx.len()).filter(|i| ctx[ctx.len() - 1 - i] == want && Some(*i) != avoid).collect();
        (!hits.is_empty()).then(|| E::Var(hits[rng.below(hits.len() as u32) as usize]))
    };
    let bx = |e: &E| Box::new(e.clone());
    // The rewrites any type has: η, an identity fold, another variable.
    match (want, rng.below(10)) {
        (Ty::P, 0..=1) => return E::Pair(Box::new(E::Fst(bx(e))), Box::new(E::Snd(bx(e)))),
        (Ty::P, 2) => return E::Pair(Box::new(E::Snd(bx(e))), Box::new(E::Fst(bx(e)))),
        (Ty::F, 0..=1) => return E::Lam(Box::new(E::App(Box::new(shift(e, 0)), Box::new(E::Var(0))))),
        (Ty::F, 2) => {
            return E::Lam(Box::new(E::Succ(Box::new(E::App(Box::new(shift(e, 0)), Box::new(E::Var(0)))))))
        }
        (_, 3) => {
            // A fold whose step returns its hypothesis is its base.
            let n = rng.below(4) as u64;
            return E::Fold {
                motive: want,
                base: bx(e),
                step: Box::new(E::Var(0)),
                scrut: Box::new(if rng.below(2) == 0 { E::Lit(n) } else { E::Unary(n) }),
            };
        }
        (_, 4) => {
            if let Some(v) = other_var(rng, if let E::Var(i) = e { Some(*i) } else { None }) {
                return v;
            }
        }
        _ => {}
    }
    match (e, want) {
        (E::Lit(n), _) | (E::Unary(n), _) => match rng.below(5) {
            0 => E::Lit(n + 1),
            1 if *n > 0 => E::Lit(n - 1),
            2 if *n > 0 => E::Succ(Box::new(E::Lit(n - 1))),
            3 => E::Unary(*n),
            _ => E::Lit(*n),
        },
        (E::Succ(t), _) => match rng.below(3) {
            0 => (**t).clone(),
            1 => E::Succ(Box::new(E::Succ(t.clone()))),
            // `succ t` as a fold over a one: `t + 1`.
            _ => E::Fold {
                motive: Ty::N,
                base: t.clone(),
                step: Box::new(E::Succ(Box::new(E::Var(0)))),
                scrut: Box::new(E::Lit(1)),
            },
        },
        (E::Fst(t), _) if rng.below(2) == 0 => E::Snd(t.clone()),
        (E::Snd(t), _) if rng.below(2) == 0 => E::Fst(t.clone()),
        (E::Pair(x, y), _) if rng.below(2) == 0 => E::Pair(y.clone(), x.clone()),
        (E::Fold { motive, base, step, scrut }, _) => match rng.below(4) {
            // One more turn at the scrutinee, and the step applied once more
            // by hand at predecessor zero: the same when the step does not
            // read its predecessor, and not otherwise.
            0 => E::Fold { motive: *motive, base: base.clone(), step: step.clone(), scrut: Box::new(E::Succ(scrut.clone())) },
            1 => E::Fold { motive: *motive, base: bx(e), step: step.clone(), scrut: Box::new(E::Lit(1)) },
            2 => (**base).clone(),
            _ => E::Fold { motive: *motive, base: base.clone(), step: step.clone(), scrut: Box::new(E::Lit(rng.below(6) as u64)) },
        },
        (_, Ty::N) => match rng.below(4) {
            0 => E::Succ(bx(e)),
            1 => E::App(Box::new(E::Lam(Box::new(E::Var(0)))), bx(e)),
            2 => E::Fst(Box::new(E::Pair(bx(e), Box::new(E::Lit(rng.below(3) as u64))))),
            // `e + 0`, recursing on the zero and on `e`.
            _ => E::Fold {
                motive: Ty::N,
                base: Box::new(E::Lit(0)),
                step: Box::new(E::Succ(Box::new(E::Var(0)))),
                scrut: bx(e),
            },
        },
        _ => e.clone(),
    }
}

/// `e` with one rewrite at its `target`th node, counted in preorder.
fn rewrite_at(e: &E, want: Ty, ctx: &mut Vec<Ty>, target: &mut i64, rng: &mut Rng) -> E {
    if *target == 0 {
        *target = -1;
        return rewrite_here(e, want, ctx, rng);
    }
    if *target > 0 {
        *target -= 1;
    }
    let mut go = |e: &E, want: Ty, ctx: &mut Vec<Ty>, rng: &mut Rng| Box::new(rewrite_at(e, want, ctx, target, rng));
    match e {
        E::Var(_) | E::Lit(_) | E::Unary(_) | E::Def(_) => e.clone(),
        E::Succ(t) => E::Succ(go(t, Ty::N, ctx, rng)),
        E::Fold { motive, base, step, scrut } => {
            let base = go(base, *motive, ctx, rng);
            ctx.push(Ty::N);
            ctx.push(*motive);
            let step = go(step, *motive, ctx, rng);
            ctx.pop();
            ctx.pop();
            let scrut = go(scrut, Ty::N, ctx, rng);
            E::Fold { motive: *motive, base, step, scrut }
        }
        E::Pair(x, y) => {
            let x = go(x, Ty::N, ctx, rng);
            E::Pair(x, go(y, Ty::N, ctx, rng))
        }
        E::Fst(t) => E::Fst(go(t, Ty::P, ctx, rng)),
        E::Snd(t) => E::Snd(go(t, Ty::P, ctx, rng)),
        E::Lam(t) => {
            ctx.push(Ty::N);
            let t = go(t, Ty::N, ctx, rng);
            ctx.pop();
            E::Lam(t)
        }
        E::App(f, a) => {
            let f = go(f, Ty::F, ctx, rng);
            E::App(f, go(a, Ty::N, ctx, rng))
        }
    }
}

/// The instances an accepted pair is compared at: `x`, `p`, `f`.
fn instances() -> Vec<StdRc<Vec<V>>> {
    let closed = |body: E| V::F(StdRc::new(Vec::new()), StdRc::new(body));
    let funs = [
        closed(E::Var(0)),
        closed(E::Lit(0)),
        closed(E::Succ(Box::new(E::Var(0)))),
        closed(E::Lit(3)),
        // The predecessor, and "is zero".
        closed(E::Fold { motive: Ty::N, base: Box::new(E::Lit(0)), step: Box::new(E::Var(1)), scrut: Box::new(E::Var(0)) }),
        closed(E::Fold { motive: Ty::N, base: Box::new(E::Lit(1)), step: Box::new(E::Lit(0)), scrut: Box::new(E::Var(0)) }),
    ];
    let mut out = Vec::new();
    for x in [0u64, 1, 2, 3, 5, 8] {
        for (a, b) in [(0u64, 0u64), (0, 1), (1, 0), (2, 5), (4, 3)] {
            for f in &funs {
                out.push(StdRc::new(vec![V::N(x), V::P(a, b), f.clone()]));
            }
        }
    }
    out
}

/// What a value is observed as: a number, a pair, or a function's values
/// at a few arguments. `None` past the interpreter's budget.
fn observe(interp: &mut Interp<'_>, v: V) -> Option<Vec<u64>> {
    Some(match v {
        V::N(n) => vec![n],
        V::P(a, b) => vec![a, b],
        V::F(env, body) => {
            let mut out = Vec::new();
            for arg in [0u64, 1, 2, 3, 6] {
                let mut inner = (*env).clone();
                inner.push(V::N(arg));
                match interp.eval(&body, &StdRc::new(inner))? {
                    V::N(n) => out.push(n),
                    _ => unreachable!("a function into numbers"),
                }
            }
            out
        }
    })
}

#[derive(Default)]
struct OpenTally {
    pairs: u32,
    accepted: u32,
    accepted_distinct: u32,
    refused_equal: u32,
}

fn open_sweep(seeds: std::ops::Range<u64>, depth: u32) -> OpenTally {
    let trace = std::env::var_os("FOLD_FUZZ_TRACE").is_some();
    let ctx = vec![Ty::N, Ty::P, Ty::F];
    let mut gamma = LocalCtx::nil();
    for t in &ctx {
        gamma.entries.push(heather_kernel::term::CtxEntry { ty: rty(ty(*t)), level: Level::Zero });
    }
    let psi = GlobalCtx::default();
    let samples = instances();
    let mut tally = OpenTally::default();
    for seed in seeds {
        if trace {
            eprintln!("seed {seed}");
        }
        let mut g = Gen { rng: Rng::new(seed), defs: &[], big: seed % 4 == 0 };
        let want = [Ty::N, Ty::N, Ty::P, Ty::F][g.pick(4) as usize];
        let a = g.program(&mut ctx.clone(), want, depth);
        let mut b = a.clone();
        let mut rng = Rng::new(seed ^ 0x0b5e_55ed);
        for _ in 0..1 + rng.below(3) {
            let mut target = rng.below(size(&b)) as i64;
            b = rewrite_at(&b, want, &mut ctx.clone(), &mut target, &mut rng);
        }
        if trace {
            eprintln!("  at {want:?}\n  left  {a:?}\n  right {b:?}");
        }
        let mut spell = Rng::new(seed.wrapping_mul(0x9e37_79b9).wrapping_add(11));
        let (ta, tb, tty) = (term(&a, &mut spell), term(&b, &mut spell), ty(want));
        for (side, t, e) in [("left", &ta, &a), ("right", &tb, &b)] {
            check_term(&psi, 0, Layer::Prog, &gamma, t, &tty, &Level::Zero, FUEL).unwrap_or_else(|err| {
                panic!("seed {seed}: the {side} program is not well typed: {err:?}\n{e:?}")
            });
        }
        let verdict = conv_term(&psi, &gamma, Layer::Prog, &ta, &tb, &tty, &Level::Zero, FUEL);
        let verdict = match verdict {
            Err(heather_kernel::conv::ConvError::OutOfFuel) => continue,
            v => v.is_ok(),
        };
        // The same question the other way round must get the same answer.
        match conv_term(&psi, &gamma, Layer::Prog, &tb, &ta, &tty, &Level::Zero, FUEL) {
            Err(heather_kernel::conv::ConvError::OutOfFuel) => continue,
            v => assert_eq!(
                v.is_ok(),
                verdict,
                "seed {seed}: conversion answers differently with the sides exchanged\n{a:?}\n{b:?}"
            ),
        }
        tally.pairs += 1;
        let mut differ = None;
        for env in &samples {
            let mut interp = Interp { budget: 300_000, depth: 0, closures: 0, defs: &[] };
            let Some(va) = interp.eval(&a, env) else { continue };
            let Some(vb) = interp.eval(&b, env) else { continue };
            let (Some(oa), Some(ob)) = (observe(&mut interp, va), observe(&mut interp, vb)) else { continue };
            if oa != ob {
                differ = Some((oa, ob));
                break;
            }
        }
        if verdict {
            tally.accepted += 1;
            if size(&a) != size(&b) {
                tally.accepted_distinct += 1;
            }
            if let Some((oa, ob)) = differ {
                panic!(
                    "seed {seed}: conversion ACCEPTS two programs that compute {oa:?} and {ob:?} at one instance\n{a:?}\n{b:?}"
                );
            }
        } else if differ.is_none() {
            tally.refused_equal += 1;
        }
    }
    tally
}

fn open_report(name: &str, t: &OpenTally) {
    eprintln!(
        "{name}: {} pairs, {} accepted ({} of them two syntaxes), {} refused that agree at every instance",
        t.pairs, t.accepted, t.accepted_distinct, t.refused_equal
    );
    assert!(t.accepted_distinct * 20 >= t.pairs, "{name}: too few accepted pairs to test acceptance");
    assert!((t.pairs - t.accepted) * 20 >= t.pairs, "{name}: too few refused pairs to test refusal");
}

#[test]
fn accepted_open_programs_agree_at_every_instance() {
    open_report("open", &open_sweep(scaled(4 << 32, 3000), 3));
}

#[test]
fn accepted_nested_open_programs_agree_at_every_instance() {
    open_report("open nested", &open_sweep(scaled(5 << 32, 1500), 5));
}

/// `FOLD_FUZZ_SCALE=n` runs `n` times the seeds of each sweep: a hunt, where
/// the default is a regression gate.
fn scaled(from: u64, count: u64) -> std::ops::Range<u64> {
    let scale = std::env::var("FOLD_FUZZ_SCALE").ok().and_then(|s| s.parse::<u64>().ok()).unwrap_or(1);
    from..from + count * scale
}

fn report(name: &str, t: &Tally) {
    let total = t.ran + t.skipped_interp + t.skipped_fuel;
    eprintln!(
        "{name}: {} compared, {} past the interpreter's budget, {} past the machine's fuel",
        t.ran, t.skipped_interp, t.skipped_fuel
    );
    assert!(t.ran * 2 >= total, "{name}: most programs were skipped, so the sweep tests little");
}

#[test]
fn small_fold_programs_compute_what_they_say() {
    report("small", &sweep(scaled(0, 3000), 3, false, false));
}

#[test]
fn nested_fold_programs_compute_what_they_say() {
    report("nested", &sweep(scaled(1 << 32, 2000), 5, false, false));
}

#[test]
fn fold_programs_over_long_runs_compute_what_they_say() {
    report("runs", &sweep(scaled(2 << 32, 2000), 4, true, false));
}

#[test]
fn fold_programs_over_definitions_compute_what_they_say() {
    report("definitions", &sweep(scaled(3 << 32, 2000), 4, true, true));
}
