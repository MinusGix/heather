use heather_k1_tactics::{
    KernelEnv, Simp,
    live::{Host, Procedure, TacRunner},
};
use k1::{Decl, Draft, Expr, LevelExpr, Node::*};

struct Module {
    env: Draft,
    ctx: Vec<Expr>,
    cert: Decl,
    names: Vec<&'static str>,
}

impl Host for Module {
    type Mark = ();
    fn global(&self, name: &str) -> Option<u32> {
        self.names.iter().position(|&n| n == name).map(|i| i as u32)
    }
    fn context(&self) -> (&dyn KernelEnv, u16, &[Expr]) {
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
    let env = Draft::default();
    let mut ds = vec![];
    let v = |i| Var(i).expr();
    let ctx = vec![
        Nat.expr(),
        Nat.expr(),
        Id(Nat.expr(), v(1), v(0)).expr(),
        Pi(Id(Nat.expr(), v(2), v(1)).expr(), Empty(LevelExpr::zero()).expr()).expr(),
    ];
    let p = v(0).app(v(1));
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
    let mut host = Module {
        env,
        ctx,
        cert,
        names: vec![],
    };
    let runner = TacRunner {
        name: "cutsat",
        procedure: Procedure::CutSat,
        steps: 64,
        fuel: 1_000_000,
    };
    let proof = runner.run(&mut host, &goal, &[]).unwrap();
    let _ = Simp::in_context(&host.env, 0, &host.ctx);
    ds.push(close(&host.ctx, proof));
    k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
    assert!(runner.run(&mut host, &Nat.expr(), &[]).is_err());
    host.cert = Decl::Axiom {
        univ_params: 0,
        ty: goal.clone(),
    };
    assert!(runner.run(&mut host, &goal, &[]).is_err());
}

#[test]
fn large_convertible_formulas_need_no_table_or_solver() {
    // A minimal definitional model for this dispatch test. The conjunction
    // projects its second input, and no table checker or SAT globals exist.
    let def = |ty, body| Decl::Def {
        univ_params: 0,
        ty,
        body,
        reducible: true,
    };
    let n = Nat.expr();
    let v = |i| Var(i).expr();
    let mut ds = vec![
        def(Sort(LevelExpr::zero()).expr(), n.clone()),
        def(
            Pi(n.clone(), Pi(n.clone(), n.clone()).expr()).expr(),
            Lam(n.clone(), Lam(n.clone(), v(0)).expr()).expr(),
        ),
        def(Pi(n.clone(), n.clone()).expr(), Lam(n.clone(), v(0)).expr()),
    ];
    ds.push(ds[1].clone());
    let mut host = Module {
        env: k1::Draft::default(),
        ctx: vec![n; 16],
        cert: ds[0].clone(),
        names: vec!["Bool", "Bool::and", "BAtom", "BAnd"],
    };
    for d in &ds {
        host.env.add(d, 100_000).unwrap();
    }
    let atoms: Vec<_> = (0..16).map(v).collect();
    let both = Const(1, vec![]).expr();
    let lhs = (1..16).fold(v(0), |e, i| both.apps([v(i), e]));
    let goal = Id(Const(0, vec![]).expr(), lhs.clone(), v(0)).expr();
    let runner = TacRunner {
        name: "bool_taut",
        procedure: Procedure::BoolTaut,
        steps: 64,
        fuel: 1_000_000,
    };
    let proof = runner.run(&mut host, &goal, &atoms).unwrap();
    assert!(runner.run(&mut host, &goal, &atoms[..15]).is_err());
    let wrong = Id(Const(0, vec![]).expr(), lhs, v(1)).expr();
    assert!(
        runner
            .run(&mut host, &wrong, &atoms)
            .unwrap_err()
            .contains("cd_search")
    );
    ds.push(def(
        host.ctx
            .iter()
            .rev()
            .fold(goal, |e, t| Pi(t.clone(), e).expr()),
        host.ctx
            .iter()
            .rev()
            .fold(proof, |e, t| Lam(t.clone(), e).expr()),
    ));
    k1::wire::replay(&k1::wire::encode(&ds).unwrap(), Default::default()).unwrap();
}
