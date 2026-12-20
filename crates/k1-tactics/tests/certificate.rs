use heather_k1_tactics::{
    NatOrder, Simp,
    live::{Host, Procedure, TacRunner},
};
use k1::{Decl, Env, Expr, LevelExpr, Node::*};

struct Module {
    env: Env,
    ctx: Vec<Expr>,
    cert: Decl,
}

impl Host for Module {
    type Mark = ();
    fn global(&self, _: &str) -> Option<u32> {
        None
    }
    fn context(&self) -> (&Env, u16, &[Expr]) {
        (&self.env, 0, &self.ctx)
    }
    fn reduce(&mut self, t: &Expr, f: u64) -> k1::Result<Expr> {
        self.env.whnf_in(0, &self.ctx, t, f)
    }
    fn mark(&self) {}
    fn restore(&mut self, _: ()) {}
    fn assign(&mut self, _: u32, _: Expr) -> bool {
        false
    }
    fn get(&self, _: u32) -> Option<&Expr> {
        None
    }
    fn quote(&mut self, t: Expr) -> k1::Result<Expr> {
        Ok(t)
    }
    fn cutsat_certificate(&self, _: &Expr, _: &[Expr], _: u64) -> Option<k1::Result<Decl>> {
        Some(Ok(self.cert.clone()))
    }
}

#[test]
fn live_arithmetic_checks_goal_and_replays() {
    let mut env = Env::default();
    let (o, mut ds) = NatOrder::install_with_decls(&mut env).unwrap();
    let v = |i| Var(i).expr();
    let ctx = vec![Nat.expr(), Nat.expr(), o.lt(v(1), v(0)), o.le(v(1), v(2))];
    let p = Simp::in_context(&env, 0, &ctx)
        .linarith_chain(&o, [(1, v(1)), (1, v(0))])
        .unwrap();
    let goal = Empty(LevelExpr::zero()).expr();
    let close = |ctx: &[Expr], p| Decl::Def {
        univ_params: 0,
        reducible: false,
        ty: ctx
            .iter()
            .rev()
            .fold(goal.clone(), |b, t| Pi(t.clone(), b).expr()),
        body: ctx.iter().rev().fold(p, |b, t| Lam(t.clone(), b).expr()),
    };
    let cert = close(&ctx, p);
    let mut host = Module { env, ctx, cert };
    let runner = TacRunner {
        name: "cutsat",
        procedure: Procedure::CutSat,
        steps: 64,
        fuel: 1_000_000,
    };
    let proof = runner.run(&mut host, &goal, &[]).unwrap();
    ds.push(close(&host.ctx, proof));
    k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
    assert!(runner.run(&mut host, &Nat.expr(), &[]).is_err());
    host.cert = Decl::Axiom {
        univ_params: 0,
        ty: goal.clone(),
    };
    assert!(runner.run(&mut host, &goal, &[]).is_err());
}
