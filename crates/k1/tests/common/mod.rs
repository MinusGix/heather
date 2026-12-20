use k1::{CtorDecl, Decl, Expr, FieldDecl, IndBlock, IndDecl, LevelExpr, Node::*, wire};

fn lam(t: Expr, body: Expr) -> Expr {
    Lam(t, body).expr()
}

fn proof(t: Expr, x: Expr, y: Expr) -> Decl {
    Decl::Def {
        univ_params: 0,
        ty: Id(t.clone(), x.clone(), y).expr(),
        body: Refl(t, x).expr(),
        reducible: false,
    }
}

// binary.hthr's independent count: bump End = One End,
// bump (One x) = Two x, bump (Two x) = One (bump x).
pub fn binary(digits: u32) -> Vec<u8> {
    let ctor = |fields| CtorDecl {
        fields,
        result_indices: vec![],
    };
    let child = FieldDecl::Rec {
        member: 0,
        tele: vec![],
        indices: vec![],
    };
    let bits = Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: LevelExpr::zero(),
            ctors: vec![ctor(vec![]), ctor(vec![child.clone()]), ctor(vec![child])],
        }],
    });
    let [t, end, one, two] = [0, 1, 2, 3].map(|i| Const(i, vec![]).expr());
    let branch = |body| lam(t.clone(), lam(t.clone(), body));
    let bump = Const(4, vec![LevelExpr::zero()]).expr().apps([
        lam(t.clone(), t.clone()),
        one.app(end.clone()),
        branch(two.app(Var(1).expr())),
        branch(one.app(Var(0).expr())),
        Var(0).expr(),
    ]);
    let n = NatLit((1 << digits) - 1).expr();
    let count = ElimNat(
        lam(Nat.expr(), t.clone()),
        end.clone(),
        lam(Nat.expr(), lam(t.clone(), bump)),
        n,
    )
    .expr();
    let expected = (0..digits).fold(end, |x, _| one.app(x));
    wire::encode(&[bits, proof(t, count, expected)]).unwrap()
}

// Small syntax generating either a long Succ comparison or one suspended
// Nat eliminator per iteration, forcing the IH before returning zero.
pub fn fold(n: u64, strict: bool) -> Vec<u8> {
    let motive = lam(Nat.expr(), Nat.expr());
    let step = |body| lam(Nat.expr(), lam(Nat.expr(), body));
    let ih = Var(0).expr();
    let body = if strict {
        ElimNat(motive.clone(), Zero.expr(), step(Zero.expr()), ih).expr()
    } else {
        Succ(ih).expr()
    };
    let x = ElimNat(motive, Zero.expr(), step(body), NatLit(n).expr()).expr();
    wire::encode(&[proof(
        Nat.expr(),
        x,
        NatLit(if strict { 0 } else { n }).expr(),
    )])
    .unwrap()
}
