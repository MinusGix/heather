// K1 drops opaque bodies on insertion. To keep extend_with replayable, run
// omega's law builder against a recording Env, forwarding every add to K1.
// This adapter can go away once omega exposes install_with or declarations.

use heather_k1::{self as k1, Decl, Expr, LevelExpr, Node::*};
type Result<T> = k1::Result<T>;
#[allow(dead_code, non_upper_case_globals)]
const Overflow: k1::Error = k1::Error::Fuel;
#[allow(dead_code)]
#[path = "../../k1-omega/src/laws.rs"]
mod laws;

struct Env<'a>(&'a mut k1::Env, Vec<Decl>);
impl Env<'_> {
    fn add(&mut self, d: &Decl, fuel: u64) -> k1::Result<std::ops::Range<u32>> {
        let ids = self.0.add(d, fuel)?;
        self.1.push(d.clone());
        Ok(ids)
    }
    fn decl(&self, id: u32) -> k1::Result<&k1::Entry> {
        self.0.decl(id)
    }
}

fn n() -> Expr { Nat.expr() }
fn z() -> Expr { Zero.expr() }
fn s(x: Expr) -> Expr { Succ(x).expr() }
fn v(i: u32) -> Expr { Var(i).expr() }
fn c(i: u32) -> Expr { Const(i, vec![]).expr() }
fn bot() -> Expr { Empty(LevelExpr::zero()).expr() }
fn eq(x: Expr, y: Expr) -> Expr { Id(n(), x, y).expr() }
fn refl(x: Expr) -> Expr { Refl(n(), x).expr() }
fn pi(a: Expr, b: Expr) -> Expr { Pi(a, b).expr() }
fn lam(a: Expr, b: Expr) -> Expr { Lam(a, b).expr() }
fn bind(ctx: &[Expr], body: Expr, f: fn(Expr, Expr) -> Expr) -> Expr {
    ctx.iter().rev().fold(body, |b, t| f(t.clone(), b))
}

pub(super) fn install(env: &mut k1::Env) -> k1::Result<(heather_k1_omega::NatArithLemmas, Vec<Decl>)> {
    let mut dst = Env(env, Vec::new());
    let laws::NatArithLemmas {
        add, mul, le, lt, sym, trans, add_cong, mul_cong, succ_cong, assoc, swap,
        add_succ, add_zero, mul_comm, nonneg, of_eq, sum, cast, weaken, absurd, total, antisymm,
    } = laws::NatArithLemmas::install(&mut dst)?;
    Ok((heather_k1_omega::NatArithLemmas {
        add, mul, le, lt, sym, trans, add_cong, mul_cong, succ_cong, assoc, swap,
        add_succ, add_zero, mul_comm, nonneg, of_eq, sum, cast, weaken, absurd, total, antisymm,
    }, dst.1))
}
