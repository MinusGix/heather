//! NatOrder::install keeps its declaration block private. Run the same
//! installer against a recording sink to recover the opaque bodies for
//! extend_with. Both the staged and final environments check every definition.
//! Remove this adapter when NatOrder exposes install_with_decls like omega.
use heather_k1 as k1;
use k1::{Decl, Error, Expr, Fuel, Node::*, Result};
use heather_k1_tactics::{CalcRel, NatOrder, cong, refl};

#[allow(dead_code)]
#[path = "../../k1-tactics/src/order.rs"]
mod producer;

const FUEL: u64 = super::WORK;

fn lift(e: &Expr, n: usize) -> Result<Expr> {
    Fuel::new(FUEL).shift(e, n, 0)
}

fn bind(ctx: &[Expr], ctor: fn(Expr, Expr) -> k1::Node, body: Expr) -> Expr {
    ctx.iter().rev().fold(body, |b, t| ctor(t.clone(), b).expr())
}

struct Env<'a> {
    checked: &'a k1::Env,
    start: u32,
    block: Vec<Decl>,
}

impl Env<'_> {
    fn add(&mut self, d: &Decl, _: u64) -> Result<std::ops::Range<u32>> {
        let id = self.start + self.block.len() as u32;
        self.block.push(d.clone());
        Ok(id..id+1)
    }

    fn decl(&self, id: u32) -> Result<&k1::Entry> { self.checked.decl(id) }
}

pub(super) struct Order {
    pub start: u32,
    pub laws: NatOrder,
    pub ops: [u32; 4],
}

impl std::fmt::Debug for Order {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("NatOrder").field(&self.start).finish()
    }
}

pub(super) fn install(env: &mut k1::Env) -> Result<(Order, Vec<Decl>)> {
    let start = env.len() as u32;
    let laws = NatOrder::install(env)?;
    let mut sink = Env { checked: env, start, block: vec![] };
    producer::NatOrder::install(&mut sink)?.verify(&sink)?;
    let z = Zero.expr();
    let head = |t| super::constant(&t).ok_or(Error::Mismatch);
    let ops = [
        head(laws.add(z.clone(),z.clone()))?, head(laws.mul(z.clone(),z.clone()))?,
        head(laws.le(z.clone(),z.clone()))?, head(laws.lt(z.clone(),z))?,
    ];
    Ok((Order { start, laws, ops }, sink.block))
}
