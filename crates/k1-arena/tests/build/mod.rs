//! Short terms and declarations, and both kernels side by side.
#![allow(dead_code)]
use k1::{CoIndDecl, CtorDecl, Decl, Error, Expr, FieldDecl, IndBlock, IndDecl, LevelExpr as L, Node::*, Result};
use k1_arena::{Arena, ExprId, check::{self as flat, Decl as Flat}};
use std::ops::Range;

pub const GAS: u64 = 1_000_000;

pub fn nat() -> Expr { Nat.expr() }
pub fn v(i: u32) -> Expr { Var(i).expr() }
pub fn con(i: u32) -> Expr { Const(i, vec![]).expr() }
pub fn lit(n: u64) -> Expr { NatLit(n).expr() }
pub fn succ(x: Expr) -> Expr { Succ(x).expr() }
pub fn lam(t: Expr, b: Expr) -> Expr { Lam(t, b).expr() }
pub fn pi(t: Expr, b: Expr) -> Expr { Pi(t, b).expr() }
pub fn def(ty: Expr, body: Expr) -> Decl { Decl::Def { univ_params: 0, ty, body, reducible: true } }
pub fn theorem(ty: Expr, body: Expr) -> Decl { Decl::Def { univ_params: 0, ty, body, reducible: false } }
pub fn axiom(ty: Expr) -> Decl { Decl::Axiom { univ_params: 0, ty } }

/// One inductive type without parameters. A constructor has fields and indices.
pub fn block(eta: bool, indices: Vec<Expr>, ctors: Vec<(Vec<FieldDecl>, Vec<Expr>)>) -> Decl {
    let ctors = ctors.into_iter().map(|(fields, result_indices)| CtorDecl { fields, result_indices }).collect();
    Decl::IndBlock(IndBlock { eta, univ_params: 0, params: vec![], members: vec![IndDecl { indices, sort: L::zero(), ctors }] })
}
/// Two constructors without fields.
pub fn bits() -> Decl { block(false, vec![], vec![(vec![], vec![]), (vec![], vec![])]) }

fn terms(db: &mut Arena, xs: &[Expr]) -> Result<Vec<ExprId>> { xs.iter().map(|x| db.import(x)).collect() }
fn fields(db: &mut Arena, xs: &[FieldDecl]) -> Result<Vec<flat::FieldDecl>> {
    xs.iter().map(|x| Ok(match x {
        FieldDecl::Plain(t) => flat::FieldDecl::Plain(db.import(t)?),
        FieldDecl::Rec { member, tele, indices } =>
            flat::FieldDecl::Rec { member: *member, tele: terms(db, tele)?, indices: terms(db, indices)? },
    })).collect()
}
/// Add a declaration of the small kernel to the fast one.
pub fn insert(db: &mut Arena, d: &Decl, gas: u64) -> Result<Range<u32>> {
    match d {
        Decl::Axiom { univ_params, ty } => {
            let ty = db.import(ty)?;
            db.add(*univ_params, Flat::Axiom(ty), gas).map(|i| i..i + 1)
        }
        Decl::Def { univ_params, ty, body, reducible } => {
            let (ty, body) = (db.import(ty)?, db.import(body)?);
            db.add(*univ_params, if *reducible { Flat::Def(ty, body) } else { Flat::Theorem(ty, body) }, gas).map(|i| i..i + 1)
        }
        Decl::IndBlock(b) => {
            let params = terms(db, &b.params)?;
            let members = b.members.iter().map(|m| Ok(flat::IndDecl {
                indices: terms(db, &m.indices)?,
                sort: m.sort.clone(),
                ctors: m.ctors.iter().map(|c| Ok(flat::CtorDecl {
                    fields: fields(db, &c.fields)?, result_indices: terms(db, &c.result_indices)?,
                })).collect::<Result<_>>()?,
            })).collect::<Result<_>>()?;
            db.add_ind(&flat::IndBlock { eta: b.eta, univ_params: b.univ_params, params, members }, gas)
        }
        Decl::CoInd(b) => {
            let CoIndDecl { univ_params, sort, .. } = b;
            let b = flat::CoIndDecl {
                univ_params: *univ_params, sort: sort.clone(),
                params: terms(db, &b.params)?, indices: terms(db, &b.indices)?, fields: fields(db, &b.fields)?,
            };
            db.add_coind(&b, gas)
        }
    }
}
pub fn same(db: &mut Arena, a: &Expr, b: &Expr) -> Result<bool> {
    let (a, b) = (db.import(a)?, db.import(b)?);
    db.def_eq(0, a, b, GAS)
}

/// Whether a kernel stopped at one of its limits, which the two needn't do together.
pub fn limited<T>(r: &Result<T>) -> bool { matches!(r, Err(Error::Fuel | Error::Depth | Error::Overflow)) }

/// Numbers halved with a remainder, as a recursion that gets a shortcut.
pub struct Halving { pub bit: u32, pub pair: u32 }
impl Halving {
    pub fn new(db: &mut Arena) -> Self {
        let bit = insert(db, &bits(), GAS).unwrap().start;
        let fields = vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(bit))];
        let pair = insert(db, &block(true, vec![], vec![(fields, vec![])]), GAS).unwrap().start;
        Halving { bit, pair }
    }
    pub fn make(&self, q: Expr, b: u32) -> Expr { con(self.pair + 1).app(q).app(con(self.bit + 1 + b)) }
    /// `digit(0) = base`, which must be `(0, no)`.
    pub fn digit(&self, base: Expr) -> Decl {
        let pair = || con(self.pair);
        let (half, odd) = (con(self.pair + 2).app(v(0)), con(self.pair + 3).app(v(0)));
        let step = Const(self.bit + 3, vec![L::zero()]).expr().apps([lam(con(self.bit), pair()),
            self.make(half.clone(), 1), self.make(succ(half), 0), odd]);
        def(pi(nat(), pair()), lam(nat(), ElimNat(lam(nat(), pair()), base, lam(nat(), lam(pair(), step)), v(0)).expr()))
    }
}
