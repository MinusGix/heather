#![forbid(unsafe_code)]
//! Random terms, types and files, given to both kernels. They may stop at
//! different limits, and must agree on everything else.
//!
//! `HEATHER_ROUNDS=100` runs a hundred times as many, and `HEATHER_SEED=7`
//! others. A failure prints the round, which repeats with the same two.
mod build;
use build::*;
use k1::{CoIndDecl, CtorDecl, Decl, Env, Expr, FieldDecl, IndBlock, IndDecl, LevelExpr as L, Node, Node::*, wire};
use k1_arena::Arena;
use std::ops::Range;

fn setting(name: &str, usual: u64) -> u64 { std::env::var(name).map_or(usual, |x| x.parse().unwrap()) }
fn rounds(usual: usize) -> usize { usual * setting("HEATHER_ROUNDS", 1) as usize }

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Rng(0x9e37_79b9_7f4a_7c15 ^ seed << 32 ^ setting("HEATHER_SEED", 1)) }
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
    fn one_in(&mut self, n: usize) -> bool { self.below(n) == 0 }
}

struct Both { small: Env, fast: Arena }
impl Both {
    fn new() -> Self {
        let mut fast = Arena::new(true);
        fast.doubts = Some(Default::default());
        Both { small: Env::default(), fast }
    }
    /// Whether both take the declaration, or `None` if one hits a limit.
    #[track_caller]
    fn add(&mut self, d: &Decl) -> Option<Range<u32>> {
        let before = self.small.len();
        // The small kernel shows whether it's right without keeping it, so
        // that a limit in only one of them doesn't pull the two apart.
        let mut copy = self.small.clone();
        let small = copy.add(d, GAS);
        if limited(&small) { return None }
        let mut trial = self.fast.copy();
        let fast = insert(&mut trial, d, GAS);
        if limited(&fast) { return None }
        assert_eq!(small.as_ref().ok(), fast.as_ref().ok(), "small {small:?}, fast {fast:?}: {d:?}");
        let ids = small.ok()?;
        for id in ids.clone() {
            let ty = trial.export(trial.decl_type(id).unwrap()).unwrap();
            assert_eq!(ty, copy.decl(id).unwrap().ty, "type of {id} after {d:?}");
        }
        assert_eq!(ids.start as usize, before);
        (self.small, self.fast) = (copy, trial);
        Some(ids)
    }
    #[track_caller]
    fn same(&mut self, a: &Expr, b: &Expr) -> Option<bool> { self.same_at(0, a, b) }
    /// The same for terms with universe parameters.
    #[track_caller]
    fn same_at(&mut self, params: u16, a: &Expr, b: &Expr) -> Option<bool> {
        let small = self.small.def_eq(params, a, b, GAS);
        let (x, y) = (self.fast.import(a).unwrap(), self.fast.import(b).unwrap());
        let fast = self.fast.def_eq(params, x, y, GAS);
        if limited(&small) || limited(&fast) { return None }
        assert_eq!(small.as_ref().ok(), fast.as_ref().ok(), "small {small:?}, fast {fast:?}: {a:?} =? {b:?}");
        small.ok()
    }
    /// Evaluate in both. The answers may be written differently, so the small
    /// kernel compares them.
    #[track_caller]
    fn head(&mut self, e: &Expr) {
        let small = self.small.whnf(0, e, GAS);
        let id = self.fast.import(e).unwrap();
        let fast = self.fast.whnf(0, id, GAS);
        if limited(&small) || limited(&fast) { return }
        assert_eq!(small.is_ok(), fast.is_ok(), "small {small:?}, fast {fast:?}: {e:?}");
        if let (Ok(x), Ok(y)) = (small, fast) {
            assert!(!matches!(self.small.def_eq(0, &x, &y, GAS), Ok(false) | Err(k1::Error::Mismatch)), "{e:?} is {x:?} and {y:?}");
            let shape = |x: &Expr| match &**x {
                Zero | NatLit(_) | NatBig(_) | Succ(_) => 100,
                x => u32::from(matches!(x, Lam(..))) + 2 * u32::from(matches!(x, Pair(..))) + 4 * u32::from(matches!(x, MkSquash(..))),
            };
            assert_eq!(shape(&x), shape(&y), "{e:?} is {x:?} and {y:?}");
        }
    }
}

/// Types without variables, so that terms need no shifting.
#[derive(Clone, PartialEq, Debug)]
enum Ty { Nat, Bit, Unit, Any, Half, Stream, Fun(Box<Ty>, Box<Ty>), Prod(Box<Ty>, Box<Ty>), Squash(Box<Ty>) }
struct World {
    both: Both,
    halving: Halving,
    any: u32,
    list: u32,
    stream: u32,
    /// Constants by type.
    known: Vec<(Ty, Expr)>,
    rng: Rng,
}
fn fun(a: Ty, b: Ty) -> Ty { Ty::Fun(Box::new(a), Box::new(b)) }
fn rec_nat(motive: Expr, base: Expr, step: Expr, n: Expr) -> Expr { ElimNat(lam(nat(), motive), base, step, n).expr() }

impl World {
    fn new(seed: u64) -> Self {
        let mut both = Both::new();
        let mut add = |d: Decl| both.add(&d).unwrap().start;
        let bit = add(bits());
        let halves = vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(bit))];
        let halving = Halving { bit, pair: add(block(true, vec![], vec![(halves, vec![])])) };
        let any = add(axiom(Sort(L::zero()).expr()));
        let (x, y, g) = (add(axiom(con(any))), add(axiom(con(any))), add(axiom(pi(nat(), con(any)))));
        let n = add(axiom(nat()));
        let opaque = add(theorem(nat(), lit(3)));
        let hidden = add(axiom(pi(nat(), nat())));
        let list = add(block(false, vec![], vec![(vec![], vec![]),
            (vec![FieldDecl::Plain(nat()), FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] }], vec![])]));
        // A stream of numbers: `head` and `tail` are projections 1 and 2.
        let stream = add(Decl::CoInd(CoIndDecl { univ_params: 0, params: vec![], indices: vec![], sort: L::zero(),
            fields: vec![FieldDecl::Plain(nat()), FieldDecl::Rec { member: 0, tele: vec![], indices: vec![] }] }));
        let s = add(axiom(con(stream)));
        let two = |body: Expr| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), body)));
        let next = lam(nat(), lam(nat(), succ(v(0))));
        let plus = |a: Expr, b: Expr| rec_nat(nat(), b, next.clone(), a);
        let sum = add(two(plus(v(1), v(0))));
        let times = add(two(rec_nat(nat(), lit(0), lam(nat(), lam(nat(), plus(v(2), v(0)))), v(1))));
        let times_two = |r: Expr| con(times).apps([r, v(3)]);
        let power = add(two(rec_nat(nat(), lit(1), lam(nat(), lam(nat(), times_two(v(0)))), v(0))));
        // sub 0 m = 0, sub (Succ k) 0 = Succ k, and sub (Succ k) (Succ j) = sub k j.
        let row = pi(nat(), nat());
        let down = lam(nat(), lam(row.clone(), lam(nat(),
            rec_nat(nat(), succ(v(2)), lam(nat(), lam(nat(), v(3).app(v(1)))), v(0)))));
        let sub = add(two(rec_nat(row, lam(nat(), lit(0)), down, v(1)).app(v(0))));
        let digit = add(halving.digit(halving.make(lit(0), 0)));
        let more = add(def(Pi(Sort(L::zero()).expr(), pi(v(0), v(1))).expr(), Lam(Sort(L::zero()).expr(), lam(v(0), v(0))).expr()));
        let binary = || fun(Ty::Nat, fun(Ty::Nat, Ty::Nat));
        assert!([times, power, digit].iter().all(|&f| both.fast.shortcut(f)));
        let known = vec![(Ty::Any, con(x)), (Ty::Any, con(y)), (fun(Ty::Nat, Ty::Any), con(g)), (Ty::Nat, con(n)),
            (Ty::Nat, con(opaque)), (fun(Ty::Nat, Ty::Nat), con(hidden)), (Ty::Stream, con(s)), (binary(), con(sum)),
            (binary(), con(times)), (binary(), con(power)), (binary(), con(sub)), (fun(Ty::Nat, Ty::Half), con(digit)),
            (fun(Ty::Nat, Ty::Nat), con(more).app(nat())), (fun(Ty::Any, Ty::Any), con(more).app(con(any)))];
        World { both, halving, any, list, stream, known, rng: Rng::new(seed) }
    }
    fn expr(&self, t: &Ty) -> Expr {
        match t {
            Ty::Nat => nat(),
            Ty::Bit => con(self.halving.bit),
            Ty::Unit => Unit(L::zero()).expr(),
            Ty::Any => con(self.any),
            Ty::Half => con(self.halving.pair),
            Ty::Stream => con(self.stream),
            Ty::Fun(a, b) => pi(self.expr(a), self.expr(b)),
            Ty::Prod(a, b) => Sigma(self.expr(a), self.expr(b)).expr(),
            Ty::Squash(a) => Squash(self.expr(a)).expr(),
        }
    }
    fn ty(&mut self, size: usize) -> Ty {
        if size > 0 && self.rng.one_in(2) {
            let a = Box::new(self.ty(size - 1));
            return match self.rng.below(5) {
                0 | 1 => Ty::Fun(a, Box::new(self.ty(size - 1))),
                2 | 3 => Ty::Prod(a, Box::new(self.ty(size - 1))),
                _ => Ty::Squash(a),
            };
        }
        [Ty::Nat, Ty::Nat, Ty::Nat, Ty::Bit, Ty::Unit, Ty::Any, Ty::Half, Ty::Stream][self.rng.below(8)].clone()
    }
    /// A term of type `t`. The last of `ctx` is variable 0.
    fn term(&mut self, t: &Ty, ctx: &mut Vec<Ty>, size: usize) -> Expr {
        let stop = size == 0;
        if self.rng.one_in(if stop { 2 } else { 5 }) {
            let mut ready: Vec<Expr> = ctx.iter().rev().enumerate().filter(|(_, x)| *x == t).map(|(i, _)| v(i as u32)).collect();
            ready.extend(self.known.iter().filter(|x| x.0 == *t).map(|x| x.1.clone()));
            if !ready.is_empty() { return ready.swap_remove(self.rng.below(ready.len())) }
        }
        if stop || self.rng.one_in(3) { return self.made(t, ctx, size.saturating_sub(1)) }
        self.used(t, ctx, size - 1)
    }
    fn under(&mut self, bound: &[&Ty], t: &Ty, ctx: &mut Vec<Ty>, size: usize) -> Expr {
        ctx.extend(bound.iter().map(|&x| x.clone()));
        let body = self.term(t, ctx, size);
        ctx.truncate(ctx.len() - bound.len());
        bound.iter().rev().fold(body, |b, x| lam(self.expr(x), b))
    }
    /// Something written with the constructor of `t`.
    fn made(&mut self, t: &Ty, ctx: &mut Vec<Ty>, size: usize) -> Expr {
        match t {
            Ty::Nat => match self.rng.below(8) {
                0 => Zero.expr(),
                1 => succ(self.term(t, ctx, size)),
                2 => NatBig(vec![self.rng.below(2) as u64, 1]).expr(),
                3 => lit(u64::MAX - self.rng.below(2) as u64),
                _ => lit(self.rng.below(5) as u64),
            },
            Ty::Bit => con(self.halving.bit + 1 + self.rng.below(2) as u32),
            Ty::Unit => Triv(L::zero()).expr(),
            Ty::Any => self.known[self.rng.below(2)].1.clone(),
            Ty::Half => { let q = self.term(&Ty::Nat, ctx, size); let b = self.term(&Ty::Bit, ctx, size); con(self.halving.pair + 1).apps([q, b]) }
            Ty::Stream => {
                // Unfold a number: its head, and the next number.
                let state = Ty::Nat;
                let head = self.under(&[&state], &Ty::Nat, ctx, size);
                let tail = self.under(&[&state], &state, ctx, size);
                let seed = self.term(&state, ctx, size);
                Const(self.stream + 3, vec![L::zero()]).expr().apps([nat(), head, tail, seed])
            }
            Ty::Fun(a, b) => self.under(&[a], b, ctx, size),
            Ty::Prod(a, b) => Pair(self.expr(t), self.term(a, ctx, size), self.term(b, ctx, size)).expr(),
            Ty::Squash(a) => MkSquash(self.expr(a), self.term(a, ctx, size)).expr(),
        }
    }
    /// Something of type `t` that takes a value of another type apart.
    fn used(&mut self, t: &Ty, ctx: &mut Vec<Ty>, size: usize) -> Expr {
        let h = (self.halving.bit, self.halving.pair);
        let result = self.expr(t);
        match self.rng.below(12) {
            0 => { let a = self.ty(1); self.term(&Ty::Prod(Box::new(t.clone()), Box::new(a)), ctx, size) }.fst(),
            1 => { let a = self.ty(1); Snd(self.term(&Ty::Prod(Box::new(a), Box::new(t.clone())), ctx, size)).expr() }
            2 => {
                let (base, n) = (self.term(t, ctx, size), self.term(&Ty::Nat, ctx, size));
                let step = self.under(&[&Ty::Nat, t], t, ctx, size);
                rec_nat(result, base, step, n)
            }
            3 => {
                let (a, b, x) = (self.term(t, ctx, size), self.term(t, ctx, size), self.term(&Ty::Bit, ctx, size));
                Const(h.0 + 3, vec![L::zero()]).expr().apps([lam(con(h.0), result), a, b, x])
            }
            // A path from a term to itself, with a family that ignores it.
            4 => {
                let (x, base) = (self.term(&Ty::Nat, ctx, size), self.term(t, ctx, size));
                let family = lam(nat(), Lam(Id(nat(), shift(&x), v(0)).expr(), result).expr());
                J(family, base, Refl(nat(), x).expr()).expr()
            }
            5 if *t == Ty::Nat => con(h.1 + 2).app(self.term(&Ty::Half, ctx, size)),
            5 if *t == Ty::Bit => con(h.1 + 3).app(self.term(&Ty::Half, ctx, size)),
            6 if *t == Ty::Nat => con(self.stream + 1).app(self.term(&Ty::Stream, ctx, size)),
            6 if *t == Ty::Stream => con(self.stream + 2).app(self.term(&Ty::Stream, ctx, size)),
            7 if matches!(t, Ty::Squash(_)) => {
                let Ty::Squash(b) = t else { unreachable!() };
                let a = self.ty(1);
                let (branch, p) = (self.under(&[&a], t, ctx, size), self.term(&Ty::Squash(Box::new(a.clone())), ctx, size));
                ElimSquash(lam(self.expr(&Ty::Squash(Box::new(a))), self.expr(b)), branch, p).expr()
            }
            8 | 9 => {
                // The length or sum of a short list, or the like.
                let mut list = con(self.list + 1);
                for _ in 0..self.rng.below(3) { list = con(self.list + 2).apps([self.term(&Ty::Nat, ctx, 0), list]); }
                let base = self.term(t, ctx, size);
                // The recursion also gets the tail, whose type isn't one of `Ty`.
                ctx.extend([Ty::Nat, Ty::Squash(Box::new(Ty::Unit)), t.clone()]);
                let body = self.term(t, ctx, size);
                ctx.truncate(ctx.len() - 3);
                if mentions(&body, 1) { return base }
                let step = lam(nat(), lam(con(self.list), lam(result.clone(), body)));
                Const(self.list + 3, vec![L::zero()]).expr().apps([lam(con(self.list), result), base, step, list])
            }
            _ => {
                let a = self.ty(1);
                let f = self.term(&fun(a.clone(), t.clone()), ctx, size);
                f.app(self.term(&a, ctx, size))
            }
        }
    }
    /// The same value of type `t`, written another way in one place.
    fn respell(&mut self, e: &Expr, t: &Ty) -> Expr {
        let ty = self.expr(t);
        match (t, self.rng.below(4)) {
            (Ty::Fun(a, _), 0 | 1) => Lam(self.expr(a), shift(e).app(v(0))).expr(),
            (Ty::Prod(..), 0 | 1) => Pair(ty, e.fst(), Snd(e.clone()).expr()).expr(),
            (Ty::Half, 0 | 1) => { let p = self.halving.pair; con(p + 1).apps([con(p + 2).app(e.clone()), con(p + 3).app(e.clone())]) }
            (Ty::Unit, 0) => Triv(L::zero()).expr(),
            (_, 2) => Lam(ty, v(0)).expr().app(e.clone()),
            (_, 3) => { let s = Pair(Sigma(nat(), ty).expr(), lit(1), e.clone()).expr(); Snd(s).expr() }
            _ => self.both.small.whnf(0, e, GAS).unwrap_or_else(|_| e.clone()),
        }
    }
}
trait Short { fn fst(&self) -> Expr; }
impl Short for Expr { fn fst(&self) -> Expr { Fst(self.clone()).expr() } }
fn shift(e: &Expr) -> Expr { k1::Fuel::new(GAS).shift(e, 1, 0).unwrap() }
fn mentions(e: &Expr, i: u32) -> bool {
    if let Var(j) = **e { return i == j }
    let mut found = false;
    e.map(&mut found, |found, x, by| { *found |= mentions(x, i + by); Ok(x.clone()) }, |_, l| Ok(l.clone())).unwrap();
    found
}

fn children(e: &Expr) -> Vec<Expr> {
    let mut out = vec![];
    e.map(&mut out, |out, x, _| { out.push(x.clone()); Ok(x.clone()) }, |_, l| Ok(l.clone())).unwrap();
    out
}
fn replace(e: &Expr, at: usize, new: &Expr) -> Expr {
    let mut i = 0;
    e.map(&mut i, |i, x, _| { *i += 1; Ok(if *i == at + 1 { new.clone() } else { x.clone() }) }, |_, l| Ok(l.clone())).unwrap().expr()
}
/// Change one place, which often breaks the type or the value.
fn damage(e: &Expr, rng: &mut Rng) -> Expr {
    let xs = children(e);
    if !xs.is_empty() && !rng.one_in(6) {
        let i = rng.below(xs.len());
        return replace(e, i, &damage(&xs[i], rng));
    }
    match (&**e as &Node, rng.below(4)) {
        (Var(i), 0 | 1) => v(i + 1),
        (Var(i), 2) => v(i.saturating_sub(1)),
        (NatLit(n), 0 | 1) => lit(n.wrapping_add(1)),
        (NatLit(0) | Zero, _) => lit(1),
        (Const(c, ls), 0) => Const(c + 1, ls.clone()).expr(),
        (Const(c, ls), 1) => Const(c.saturating_sub(1), ls.clone()).expr(),
        (Lam(a, b), 0) => pi(a.clone(), b.clone()),
        (Pi(a, b), 0) => Sigma(a.clone(), b.clone()).expr(),
        (Sort(_), _) => Sort(L::constant(1)).expr(),
        (_, 1) if !xs.is_empty() => xs[rng.below(xs.len())].clone(),
        (_, 2) if xs.len() > 1 => {
            let (i, j) = (rng.below(xs.len()), rng.below(xs.len()));
            replace(&replace(e, i, &xs[j]), j, &xs[i])
        }
        _ => lit(rng.below(3) as u64),
    }
}

#[test]
fn a_known_constructor_needs_only_one_arm() {
    let mut both = Both::new();
    assert_eq!(both.add(&bits()), Some(0..4));
    // Returning x after n steps is cheap to state and slow to compute.
    let tail = def(
        pi(nat(), pi(nat(), nat())),
        lam(nat(), lam(nat(), ElimNat(
            lam(nat(), pi(nat(), nat())), lam(nat(), v(0)),
            lam(nat(), lam(pi(nat(), nat()), lam(nat(), v(1).app(v(0))))), v(1),
        ).expr().app(v(0)))),
    );
    assert_eq!(both.add(&tail), Some(4..5));
    let burn = |x| con(4).apps([lit(65536), x]);
    let case = |b, l, r| Const(3, vec![L::zero()]).expr().apps([lam(con(0), nat()), l, r, con(b)]);
    for b in [1, 2] {
        let pick = |x, y| if b == 1 { case(b, x, y) } else { case(b, y, x) };
        // Ignore both an expensive comparison in the other arm and
        // a shared computation that is the selected result.
        for (x, y) in [
            (pick(lit(7), burn(v(1))), pick(lit(7), burn(v(0)))),
            (pick(burn(v(1)), v(0)), pick(burn(v(1)), lit(1))),
        ] {
            let claim = pi(nat(), pi(nat(), Id(nat(), x.clone(), y).expr()));
            let proof = lam(nat(), lam(nat(), Refl(nat(), x).expr()));
            let before = both.fast.steps;
            assert!(both.add(&theorem(claim, proof)).is_some());
            let steps = both.fast.steps - before;
            assert!(steps < 2000, "constructor {b} took {steps} steps");
        }
        assert_eq!(both.same(&pick(lit(1), lit(2)), &lit(1)), Some(true));
        assert_eq!(both.same(&pick(lit(1), lit(2)), &pick(lit(3), lit(2))), Some(false));
    }
    assert_eq!(both.same(&case(1, lit(3), lit(4)), &case(2, lit(3), lit(4))), Some(false));
}

#[test]
fn fields_precede_arguments_after_the_match() {
    let mut both = Both::new();
    // Slot(A, n) with empty : Slot(A, 0) and two(x : A, y : Nat) : Slot(A, y).
    let slot = IndBlock {
        eta: false, univ_params: 0, params: vec![Sort(L::zero()).expr()],
        members: vec![IndDecl {
            indices: vec![nat()], sort: L::zero(),
            ctors: vec![
                CtorDecl { fields: vec![], result_indices: vec![lit(0)] },
                CtorDecl {
                    fields: vec![FieldDecl::Plain(v(0)), FieldDecl::Plain(nat())],
                    result_indices: vec![v(0)],
                },
            ],
        }],
    };
    assert_eq!(both.add(&Decl::IndBlock(slot)), Some(0..4));
    // The second arm receives x, y from the constructor and z from
    // applying the result. Ask for each, then vary the selected input.
    for i in 0..3 {
        let pick = |[x, y, z]: [u64; 3]| Const(3, vec![L::zero()]).expr().apps([
            nat(), lam(nat(), lam(con(0).apps([nat(), v(0)]), pi(nat(), nat()))),
            lam(nat(), lit(0)),
            lam(nat(), lam(nat(), lam(nat(), v(i)))),
            lit(y), con(2).apps([nat(), lit(x), lit(y)]), lit(z),
        ]);
        let mut args = [5, 11, 23];
        let x = pick(args);
        let at = (2 - i) as usize;
        assert_eq!(both.same(&x, &lit(args[at])), Some(true));
        args[at] += 1;
        assert_eq!(both.same(&x, &pick(args)), Some(false));
    }
}

/// Terms that have a type by construction, ones that are equal by
/// construction, and the same with damage.
#[test]
fn random_terms() {
    let mut w = World::new(0);
    let (mut equal, mut unequal, mut refused, mut right, mut limits) = (0, 0, 0, 0, 0);
    for round in 0..rounds(500) {
        // What was declared before is there to be used, but not without end.
        if round % 250 == 249 { w = World::new(round as u64); }
        let state = w.rng.0;
        let t = w.ty(2);
        let a = w.term(&t, &mut vec![], 5);
        let ty = w.expr(&t);
        // The generator is right, so a refusal by both is a finding as well.
        match w.both.same(&a, &a) {
            Some(ok) => { assert!(ok, "round {round} ({state:#x}): {a:?}"); right += 1 }
            None => {
                assert!(limited(&w.both.small.infer(0, &a, GAS)) || limited(&w.both.small.def_eq(0, &a, &a, GAS)), "round {round}: {a:?}");
                limits += 1;
                continue
            }
        }
        w.both.head(&a);
        let b = (0..1 + w.rng.below(3)).fold(a.clone(), |b, _| w.respell(&b, &t));
        assert_ne!(w.both.same(&a, &b), Some(false), "round {round}: {a:?} and {b:?}");
        let other = w.term(&t, &mut vec![], 4);
        for (x, y) in [(&a, &other), (&b, &damage(&a, &mut w.rng)), (&a, &damage(&b, &mut w.rng))] {
            match w.both.same(x, y) { Some(true) => equal += 1, Some(false) => unequal += 1, None => refused += 1 }
        }
        // The same as declarations. Both kernels go on with those they take.
        w.both.add(&def(ty.clone(), damage(&a, &mut w.rng)));
        if round % 8 == 0 && let Some(id) = w.both.add(&def(ty.clone(), a.clone())) { w.known.push((t.clone(), con(id.start))); }
        let claim = Id(ty.clone(), a.clone(), damage(&b, &mut w.rng)).expr();
        w.both.add(&theorem(claim, Refl(ty, a).expr()));
        if w.known.len() > 60 { w.known.remove(14); }
    }
    eprintln!("{right} right, {limits} at a limit; compared: {equal} equal, {unequal} not, {refused} refused");
    assert!(right > limits * 5 && equal > right / 8 && unequal > right / 8 && refused > right / 8);
}

/// A block that is mostly right. Terms in it see the parameters, and then
/// indices or fields.
struct Blocks { rng: Rng, bit: u32, any: u32 }
impl Blocks {
    /// A type among `depth` variables, the outermost `params` of which are types.
    fn ty(&mut self, depth: usize, params: usize) -> Expr {
        match self.rng.below(9) {
            0..=2 => nat(),
            3 => con(self.bit),
            4 => con(self.any),
            5 | 6 if params > 0 => v((depth - 1 - self.rng.below(params)) as u32),
            7 => { let a = self.ty(depth, params); let b = self.ty(depth + 1, params); pi(a, b) }
            8 => Sort(L::constant(self.rng.below(2) as u64)).expr(),
            _ => Id(nat(), lit(1), lit(1)).expr(),
        }
    }
    /// A number, most often one of the fields before that are numbers.
    fn index(&mut self, depth: usize, numbers: &[usize]) -> Expr {
        let x = if numbers.is_empty() || self.rng.one_in(3) { lit(self.rng.below(3) as u64) }
            else { v((depth - 1 - numbers[self.rng.below(numbers.len())]) as u32) };
        if self.rng.one_in(3) { succ(x) } else { x }
    }
    fn sort(&mut self) -> L { L::constant([0, 1, 1, 2, 2, 2][self.rng.below(6)]) }
    fn fields(&mut self, params: usize, indices: &[usize], numbers: &mut Vec<usize>, depth: &mut usize) -> Vec<FieldDecl> {
        (0..self.rng.below(4)).map(|_| {
            let field = if self.rng.one_in(2) {
                let ty = self.ty(*depth, params);
                if matches!(*ty, Nat) { numbers.push(*depth) }
                FieldDecl::Plain(ty)
            } else {
                let member = self.rng.below(indices.len());
                let tele: Vec<_> = (0..self.rng.below(3) / 2).map(|i| self.ty(*depth + i, params)).collect();
                let under = *depth + tele.len();
                let indices = (0..indices[member]).map(|_| self.index(under, numbers)).collect();
                FieldDecl::Rec { member: member as u16, tele, indices }
            };
            *depth += 1;
            field
        }).collect()
    }
    fn block(&mut self) -> Decl {
        let count = self.rng.below(3);
        let params: Vec<_> = (0..count).map(|_| Sort(L::zero()).expr()).collect();
        if self.rng.one_in(4) {
            let indices = self.rng.below(2);
            // What a stream shows can mention its indices.
            let mut numbers: Vec<_> = (count..count + indices).collect();
            let fields = self.fields(count, &[indices], &mut numbers, &mut (count + indices));
            return Decl::CoInd(CoIndDecl { univ_params: 0, params, indices: vec![nat(); indices], sort: self.sort(), fields });
        }
        let members = if self.rng.one_in(3) { 2 } else { 1 };
        let indices: Vec<_> = (0..members).map(|_| self.rng.below(2)).collect();
        let sort = self.sort();
        let eta = self.rng.one_in(5);
        let members = indices.iter().map(|&n| IndDecl {
            indices: vec![nat(); n],
            sort: sort.clone(),
            ctors: (0..if eta { 1 } else { self.rng.below(4) }).map(|_| {
                let (mut numbers, mut depth) = (vec![], count);
                let fields = self.fields(count, &indices, &mut numbers, &mut depth);
                CtorDecl { fields, result_indices: (0..n).map(|_| self.index(depth, &numbers)).collect() }
            }).collect(),
        }).collect();
        Decl::IndBlock(IndBlock { eta, univ_params: 0, params, members })
    }
    /// Change a number or a term of a block.
    fn damage(&mut self, d: &Decl) -> Decl {
        let mut d = d.clone();
        let Decl::IndBlock(b) = &mut d else { return d };
        let m = self.rng.below(b.members.len());
        let m = &mut b.members[m];
        match self.rng.below(5) {
            0 => m.sort = L::constant(0),
            1 => m.indices.push(nat()),
            2 => b.params.push(nat()),
            _ => {
                if m.ctors.is_empty() { return d }
                let c = self.rng.below(m.ctors.len());
                let c = &mut m.ctors[c];
                if c.fields.is_empty() || self.rng.one_in(4) { c.result_indices.pop(); return d }
                let i = self.rng.below(c.fields.len());
                match &mut c.fields[i] {
                    FieldDecl::Plain(t) => *t = damage(t, &mut self.rng),
                    FieldDecl::Rec { member, tele, indices } => match self.rng.below(3) {
                        0 => *member += 1,
                        1 => tele.push(nat()),
                        _ if indices.is_empty() => indices.push(lit(0)),
                        _ => indices[0] = damage(&indices[0], &mut self.rng),
                    },
                }
            }
        }
        d
    }
}
fn telescope(mut ty: Expr) -> (Vec<Expr>, Expr) {
    let mut out = vec![];
    while let Pi(a, b) = &*ty.clone() { out.push(a.clone()); ty = b.clone(); }
    (out, ty)
}
/// `rec(params, motives, cases, indices, ctor(params, fields))`, where all but
/// the indices are variables, and the telescope of those.
fn step(both: &Both, rec: u32, ctor: u32, params: usize, indices: usize) -> (Vec<Expr>, Expr) {
    let (mut ctx, _) = telescope(both.small.decl(rec).unwrap().ty.clone());
    let (fields, made) = telescope(both.small.decl(ctor).unwrap().ty.clone());
    ctx.truncate(ctx.len() - indices - 1);
    let (outer, fields) = (ctx.len(), &fields[params..]);
    let mut fuel = k1::Fuel::new(GAS);
    // The constructor's own terms see its parameters and fields only.
    let mut move_up = |e: &Expr, i: usize| fuel.shift(e, outer - params, i).unwrap();
    for (i, t) in fields.iter().enumerate() { ctx.push(move_up(t, i)); }
    let depth = ctx.len();
    let vars = |from: usize, to: usize| (from..to).map(move |i| v((depth - 1 - i) as u32));
    let target = con(ctor).apps(vars(0, params).chain(vars(outer, depth)));
    let (_, args) = made.spine();
    let at: Vec<_> = args[params..].iter().map(|x| move_up(x, fields.len())).collect();
    let e = Const(rec, vec![L::param(0)]).expr().apps(vars(0, outer).chain(at)).app(target);
    (ctx, e)
}

#[test]
fn random_blocks() {
    let mut both = Both::new();
    let bit = both.add(&bits()).unwrap().start;
    let any = both.add(&axiom(Sort(L::zero()).expr())).unwrap().start;
    let mut blocks = Blocks { rng: Rng::new(2), bit, any };
    let base = (both.small.clone(), both.fast.copy());
    let (mut taken, mut refused, mut steps) = (0, 0, 0);
    for round in 0..rounds(4000) {
        let mut d = blocks.block();
        if blocks.rng.one_in(3) { d = blocks.damage(&d); }
        let Some(ids) = both.add(&d) else { refused += 1; continue };
        taken += 1;
        if let Decl::IndBlock(b) = &d && !b.eta {
            let mut ctor = ids.start + b.members.len() as u32;
            let first = ids.end - b.members.len() as u32;
            for (m, member) in b.members.iter().enumerate() {
                for _ in &member.ctors {
                    let (ctx, e) = step(&both, first + m as u32, ctor, b.params.len(), member.indices.len());
                    ctor += 1;
                    steps += 1;
                    let value = both.small.whnf_in(1, &ctx, &e, GAS).unwrap_or_else(|x| panic!("round {round}: {x:?} for {e:?} of {d:?}"));
                    let id = both.fast.import(&e).unwrap();
                    let tele: Vec<_> = ctx.iter().map(|t| both.fast.import(t).unwrap()).collect();
                    let other = both.fast.whnf_in(1, &tele, id, GAS).unwrap();
                    // The case for this constructor, on its fields.
                    assert!(matches!(**value.spine().0, Var(_)) && value.spine().0 == other.spine().0, "{value:?} and {other:?}");
                    let close = |e: Expr| ctx.iter().rev().fold(e, |e, t| lam(t.clone(), e));
                    let (value, other) = (close(value), close(other));
                    assert_eq!(both.same_at(1, &value, &other), Some(true), "round {round}: {d:?}");
                    assert_eq!(both.same_at(1, &close(e), &value), Some(true), "round {round}: {d:?}");
                }
            }
        }
        (both.small, both.fast) = (base.0.clone(), base.1.copy());
    }
    eprintln!("{taken} taken, {refused} refused, {steps} cases");
    assert!(taken > refused / 4 && refused > taken / 4 && steps > taken / 2);
}

/// Files with a few bytes changed. Both must read the same declarations from
/// them, and never panic.
#[test]
fn random_bytes() {
    let mut rng = Rng::new(3);
    let mut blocks = Blocks { rng: Rng::new(4), bit: 0, any: 4 };
    let limits = || wire::Limits { fuel: GAS, ..wire::Limits::default() };
    let (mut taken, mut refused) = (0, 0);
    while taken + refused < rounds(300) {
        let mut decls = vec![bits(), axiom(Sort(L::zero()).expr())];
        decls.extend([blocks.block(), theorem(Id(nat(), succ(lit(1)), lit(2)).expr(), Refl(nat(), lit(2)).expr()),
            def(nat(), NatBig(vec![5, 1]).expr())]);
        let Ok(bytes) = wire::encode(&decls) else { continue };
        for _ in 0..30 {
            let mut bytes = bytes.clone();
            for _ in 0..rng.below(3) {
                let i = rng.below(bytes.len());
                match rng.below(4) {
                    0 => bytes[i] = rng.below(256) as u8,
                    1 => bytes[i] ^= 1 << rng.below(8),
                    2 => { bytes.remove(i); }
                    _ => bytes.insert(i, rng.below(4) as u8),
                }
            }
            let small = wire::replay(&bytes, limits()).map(|env| env.len());
            let fast = k1_arena::replay_with_interning(&bytes, limits(), true).map(|x| x.0);
            if limited(&small) || limited(&fast) { continue }
            assert_eq!(small.as_ref().ok(), fast.as_ref().ok(), "small {small:?}, fast {fast:?}: {bytes:?}");
            if small.is_ok() { taken += 1 } else { refused += 1 }
        }
    }
    eprintln!("{taken} taken, {refused} refused");
    assert!(taken > 20 && refused > 100);
}

/// Nodes that no declaration refers to are read by both kernels in the same way,
/// except for a variable that the fast one has no room for.
#[test]
fn unused_nodes() {
    let bytes = wire::encode(&[axiom(nat())]).unwrap();
    let words = |n: &[u64]| [vec![30], (n.len() as u32).to_le_bytes().to_vec(), n.iter().flat_map(|n| n.to_le_bytes()).collect()].concat();
    let var = |i: u32| [vec![0], i.to_le_bytes().to_vec()].concat();
    for (node, good) in [
        (vec![26], true), (vec![31], false), (vec![27, 0, 0, 0, 0], true), (vec![27, 1, 0, 0, 0], false),
        (var(7), true), (var(u32::MAX - 1), true), (var(u32::MAX), true),
        (words(&[5, 1]), true), (words(&[]), false), (words(&[1]), false), (words(&[5, 0]), false), (words(&[0, 0, 1]), true),
    ] {
        let mut more = bytes.clone();
        // One node comes first, and takes one byte.
        more[4] = 2;
        more.splice(9..9, node.iter().copied());
        let small = wire::replay(&more, wire::Limits::default()).map(|env| env.len());
        let fast = k1_arena::replay_with_interning(&more, wire::Limits::default(), true).map(|x| x.0);
        let room = node != var(u32::MAX);
        assert_eq!([small.is_ok(), fast.is_ok()], [good, good && room], "{node:?}: small {small:?}, fast {fast:?}");
    }
}
