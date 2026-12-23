//! Surface desugaring for `fn f(x: ...) -> B decreases m { body }` via
//! standard K1 `Acc` + `nat_lt_wf` over `NatArithLemmas::lt` / `omega()`.
//! Zero new kernel rules, zero axioms, zero funext, zero UIP.
use super::{
    Checked, CheckedTerm, Decl, E, Elab, Error, GAS, IndBlock, Index, Label, Mode, Module, Names,
    Parameter, Pattern, Result, Scratch, Span, SymId, X, ensure, k, omega, s,
};
mod equation;
use heather_k1_omega::NatArithLemmas;
use k::{Expr as KE, LevelExpr as KL, Node::*};

#[derive(Clone, Copy)]
pub(super) struct Support {
    pub acc: u32,
    pub rec: u32,
    pub nat_lt_wf: u32,
}

pub(super) fn has_decreases(ast: &s::Ast<'_>) -> bool {
    ast.syntax.iter().any(|x| matches!(x, s::Surface::Decreases(..) | s::Surface::LoopMeasure(..)))
}

pub(super) fn measure_for(ast: &s::Ast<'_>, root: s::DeclId) -> Option<Index> {
    ast.syntax.iter().find_map(|x| match *x {
        s::Surface::Decreases(id, expr) if id == root => Some(expr),
        _ => None,
    })
}

pub(super) fn loop_measure(ast: &s::Ast<'_>, id: s::StmtId) -> Option<Index> {
    ast.syntax.iter().find_map(|item| match *item {
        s::Surface::LoopMeasure(st,m) if id == st => Some(m),
        _ => None,
    })
}

pub(super) fn wrapper(sup: Support, lt: u32, ret_level_k: KL, doms_k: &[KE],
    ret_k: &KE, measure_k: &KE, step: KE) -> Result<(KE,KE)> {
    let k = doms_k.len();
    // Construct public f using Acc::rec + nat_lt_wf(m(x)):
    //   P(z, _) = (x_0: A_0, ..., x_{k-1}: A_{k-1}) -> Id(Nat, m(x), z) -> B(x)
    let eq_mz = Id(Nat.expr(), measure_k.clone(), kv(k + 1)).expr();
    let p_body = kbind(doms_k, Pi(eq_mz, kshift(ret_k, 1)?).expr(), false);
    let acc_z = kacc(sup.acc, lt, kv(0));
    let motive = Lam(Nat.expr(), Lam(acc_z, p_body).expr()).expr();

    // Inside minor body: [z, inv, ih, x_0..x_{k-1}, h_eq] (len = k + 4)
    // Inside rec_arg:    [z, inv, ih, x_0..x_{k-1}, h_eq, y_0..y_{k-1}, h_lt] (len = 2k + 5)
    let m_x_in_rec_arg_dom = kshift(measure_k, k + 1)?;
    let h_lt_dom = kapp2(lt, measure_k.clone(), m_x_in_rec_arg_dom);
    let m_y_in_rec_body = kshift(measure_k, 1)?;
    let m_x_in_rec_body = kshift(measure_k, k + 2)?;
    let j_motive = Lam(
        Nat.expr(),
        Lam(
            Id(Nat.expr(), kshift(&m_x_in_rec_body, 1)?, kv(0)).expr(),
            kapp2(lt, kshift(&m_y_in_rec_body, 2)?, kv(1)),
        )
        .expr(),
    )
    .expr();
    let h_lt_z = J(j_motive, kv(0), kv(k + 1)).expr();
    let mut ih_args = Vec::with_capacity(k + 3);
    ih_args.push(m_y_in_rec_body.clone());
    ih_args.push(h_lt_z);
    for i in 0..k {
        ih_args.push(kv(k - i));
    }
    ih_args.push(Refl(Nat.expr(), m_y_in_rec_body).expr());
    let rec_body = kv(2 * k + 2).apps(ih_args);
    let rec_arg = kbind(doms_k, Lam(h_lt_dom, rec_body).expr(), true);

    let mut step_args = Vec::with_capacity(k + 1);
    for i in 0..k {
        step_args.push(kv(k - i));
    }
    step_args.push(rec_arg);
    let minor_body = step.apps(step_args);
    let eq_mx_z = Id(Nat.expr(), measure_k.clone(), kv(k + 2)).expr();
    let minor_inner = kbind(doms_k, Lam(eq_mx_z, minor_body).expr(), true);

    let inv_ty = Pi(Nat.expr(), Pi(kapp2(lt, kv(0), kv(1)), kacc(sup.acc, lt, kv(1))).expr()).expr();
    let ih_inner_p = kbind(
        doms_k,
        Pi(Id(Nat.expr(), measure_k.clone(), kv(k + 1)).expr(), kshift(ret_k, 1)?).expr(),
        false,
    );
    let ih_ty = Pi(Nat.expr(), Pi(kapp2(lt, kv(0), kv(2)), ih_inner_p).expr()).expr();
    let minor = Lam(Nat.expr(), Lam(inv_ty, Lam(ih_ty, minor_inner).expr()).expr()).expr();

    // Public f body under [x_0..x_{k-1}]:
    let rec_const = Const(sup.rec, vec![ret_level_k]).expr();
    let run = rec_const.apps([Nat.expr(), kc(lt), motive, minor]);
    let mut rec_args = vec![
        measure_k.clone(),
        kc(sup.nat_lt_wf).app(measure_k.clone()),
    ];
    for i in 0..k {
        rec_args.push(kv(k - 1 - i));
    }
    rec_args.push(Refl(Nat.expr(), measure_k.clone()).expr());
    let fn_body_k = run.apps(rec_args);

    Ok((fn_body_k,run))
}

pub(super) fn callback_ty(doms: &[KE], ret: &KE, m: &KE, lt: u32) -> Result<KE> {
    let decrease = kapp2(lt,m.clone(),kshift(m,doms.len())?);
    Ok(kbind(doms,Pi(decrease,kshift(ret,1)?).expr(),false))
}

fn kv(i: usize) -> KE {
    Var(i as u32).expr()
}
fn kc(id: u32) -> KE {
    Const(id, vec![]).expr()
}
fn kbind(doms: &[KE], body: KE, lambda: bool) -> KE {
    let ctor = if lambda { Lam } else { Pi };
    doms.iter().rev().fold(body, |b, a| ctor(a.clone(), b).expr())
}
fn kshift(e: &KE, by: usize) -> Result<KE> {
    if by == 0 {
        return Ok(e.clone());
    }
    Ok(k::Fuel::new(GAS).shift(e, by, 0)?)
}
fn kapp2(head: u32, a: KE, b: KE) -> KE {
    kc(head).apps([a, b])
}
fn kacc(acc: u32, lt: u32, a: KE) -> KE {
    kc(acc).apps([Nat.expr(), kc(lt), a])
}

/// Standard K1 accessibility inductive:
/// `inductive Acc(A: Sort(0), R: A -> A -> Sort(0)): A -> Sort(0) {`
/// `    Intro(x: A, inv: (y: A) -> R(y, x) -> Acc(A, R, y)): Acc(A, R, x)`
/// `}`
pub(super) fn acc_decl() -> k::Decl {
    let s0 = KL::zero();
    let rel_ty = Pi(kv(0), Pi(kv(1), Sort(s0.clone()).expr()).expr()).expr();
    let ctor = k::CtorDecl {
        fields: vec![
            k::FieldDecl::Plain(kv(1)),
            k::FieldDecl::Rec {
                member: 0,
                tele: vec![kv(2), kv(2).apps([kv(0), kv(1)])],
                indices: vec![kv(1)],
            },
        ],
        result_indices: vec![kv(1)],
    };
    k::Decl::IndBlock(k::IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![Sort(s0.clone()).expr(), rel_ty],
        members: vec![k::IndDecl {
            indices: vec![kv(1)],
            sort: s0,
            ctors: vec![ctor],
        }],
    })
}

pub(super) fn install_support(state: &mut omega::State, laws: &NatArithLemmas) -> Result<Support> {
    let acc_d = acc_decl();
    let acc_range = state.env.add(&acc_d, GAS)?;
    if acc_range.len() != 3 {
        return Err("unexpected Acc block layout".into());
    }
    let acc = acc_range.start;
    let intro = acc + 1;
    let rec = acc + 2;
    state.pending.push(acc_d);

    let lt = laws.lt;
    let le = laws.le;
    let s0 = KL::zero();
    let empty = Empty(s0.clone()).expr();

    // lt_zero_absurd: (z y: Nat) -> Lt(z, y) -> Le(y, 0) -> Empty
    let abs_ctx = [Nat.expr(), Nat.expr(), kapp2(lt, kv(1), kv(0)), kapp2(le, kv(1), Zero.expr())];
    let abs_decl = laws
        .prove(&abs_ctx, &empty, GAS)
        .map_err(|e| Box::new(Error { message: format!("decreases prelude lt_zero_absurd failed: {e:?}"), .."decreases prelude failed".into() }))?;
    let lt_zero_absurd = state.env.add(&abs_decl, GAS)?.start;
    state.pending.push(abs_decl);

    // lt_succ_step: (z y k: Nat) -> Lt(z, y) -> Le(y, Succ(k)) -> Le(z, k)
    let step_ctx = [
        Nat.expr(),
        Nat.expr(),
        Nat.expr(),
        kapp2(lt, kv(2), kv(1)),
        kapp2(le, kv(2), Succ(kv(1)).expr()),
    ];
    let step_goal = kapp2(le, kv(4), kv(2));
    let step_decl = laws
        .prove(&step_ctx, &step_goal, GAS)
        .map_err(|e| Box::new(Error { message: format!("decreases prelude lt_succ_step failed: {e:?}"), .."decreases prelude failed".into() }))?;
    let lt_succ_step = state.env.add(&step_decl, GAS)?.start;
    state.pending.push(step_decl);

    // nat_wf_all: (n: Nat) -> (y: Nat) -> Le(y, n) -> Acc(Nat, Lt, y)
    let wf_motive = Lam(
        Nat.expr(),
        Pi(Nat.expr(), Pi(kapp2(le, kv(0), kv(1)), kacc(acc, lt, kv(1))).expr()).expr(),
    )
    .expr();
    let base_inv = Lam(
        Nat.expr(),
        Lam(
            kapp2(lt, kv(0), kv(2)),
            ElimEmpty(
                Lam(empty.clone(), kacc(acc, lt, kv(2))).expr(),
                kc(lt_zero_absurd).apps([kv(1), kv(3), kv(0), kv(2)]),
            )
            .expr(),
        )
        .expr(),
    )
    .expr();
    let wf_base = Lam(
        Nat.expr(),
        Lam(
            kapp2(le, kv(0), Zero.expr()),
            kc(intro).apps([Nat.expr(), kc(lt), kv(1), base_inv]),
        )
        .expr(),
    )
    .expr();
    let step_inv = Lam(
        Nat.expr(),
        Lam(
            kapp2(lt, kv(0), kv(2)),
            kv(4).apps([kv(1), kc(lt_succ_step).apps([kv(1), kv(3), kv(5), kv(0), kv(2)])]),
        )
        .expr(),
    )
    .expr();
    let wf_step = Lam(
        Nat.expr(),
        Lam(
            Pi(Nat.expr(), Pi(kapp2(le, kv(0), kv(1)), kacc(acc, lt, kv(1))).expr()).expr(),
            Lam(
                Nat.expr(),
                Lam(
                    kapp2(le, kv(0), Succ(kv(2)).expr()),
                    kc(intro).apps([Nat.expr(), kc(lt), kv(1), step_inv]),
                )
                .expr(),
            )
            .expr(),
        )
        .expr(),
    )
    .expr();
    let wf_ty = Pi(
        Nat.expr(),
        Pi(Nat.expr(), Pi(kapp2(le, kv(0), kv(1)), kacc(acc, lt, kv(1))).expr()).expr(),
    )
    .expr();
    let wf_body = Lam(Nat.expr(), ElimNat(wf_motive, wf_base, wf_step, kv(0)).expr()).expr();
    let wf_decl = k::Decl::Def {
        univ_params: 0,
        ty: wf_ty,
        body: wf_body,
        reducible: true,
    };
    let nat_wf_all = state.env.add(&wf_decl, GAS)?.start;
    state.pending.push(wf_decl);

    // nat_lt_wf: (n: Nat) -> Acc(Nat, Lt, n)
    let lt_wf_ty = Pi(Nat.expr(), kacc(acc, lt, kv(0))).expr();
    let lt_wf_body = Lam(
        Nat.expr(),
        kc(nat_wf_all).apps([
            kv(0),
            kv(0),
            kc(laws.of_eq).apps([kv(0), kv(0), Refl(Nat.expr(), kv(0)).expr()]),
        ]),
    )
    .expr();
    let lt_wf_decl = k::Decl::Def {
        univ_params: 0,
        ty: lt_wf_ty,
        body: lt_wf_body,
        reducible: true,
    };
    let nat_lt_wf = state.env.add(&lt_wf_decl, GAS)?.start;
    state.pending.push(lt_wf_decl);

    Ok(Support { acc, rec, nat_lt_wf })
}

fn err_at(span: Span, message: impl Into<String>) -> Box<Error> {
    Box::new(Error { span, message: message.into(), resource: false, shown: None })
}

/// Clone `ast` and rewrite recursive self-calls `f(args...)` in `body` to
/// `#decreases_rec(args..., omega())`, attaching `#decreases_rec` to
/// generalizing `match` nodes in check position so `omega()` sees refined
/// branch values (e.g. `n = Succ(Succ(k))`).
fn rewrite_ast<'s>(
    src: &s::Ast<'s>,
    body: Index,
    fn_name: SymId,
    fn_str: &str,
    shadowed: bool,
) -> Result<(s::Ast<'s>, Index, SymId)> {
    let mut ast = s::Ast {
        roots: src.roots.clone(),
        errors: vec![],
        symbols: src.symbols.clone(),
        tokens: vec![],
        decls: vec![],
        exprs: src.exprs.iter().map(|n| s::Node { span: n.span, kind: clone_expr(&n.kind) }).collect(),
        defaults: src.defaults.clone(),
        selections: vec![],
        syntax: src.syntax.iter().filter_map(|item| match *item {
            s::Surface::LoopMeasure(id,m) => Some(s::Surface::LoopMeasure(id,m)),
            _ => None,
        }).collect(),
        stmts: src.stmts.iter().map(|n| s::Node { span: n.span, kind: clone_stmt(&n.kind) }).collect(),
        patterns: src.patterns.iter().map(|n| s::Node { span: n.span, kind: clone_pat(&n.kind) }).collect(),
        shared: src.shared.clone(),
    };
    let rec_sym = s::SymId(ast.symbols.len() as u32);
    ast.symbols.push("#decreases_rec");
    let omega_sym = if let Some(i) = ast.symbols.iter().position(|&x| x == "omega") {
        s::SymId(i as u32)
    } else {
        let i = s::SymId(ast.symbols.len() as u32);
        ast.symbols.push("omega");
        i
    };
    let new_body = rewrite_expr(&mut ast, body, fn_name, fn_str, rec_sym, omega_sym, true, shadowed)?;
    Ok((ast, new_body, rec_sym))
}

fn clone_expr(e: &X) -> X {
    match e {
        X::Path(p) => X::Path(p.clone()),
        X::Nat(s) => X::Nat(*s),
        X::Str(s) => X::Str(*s),
        X::Hole(n) => X::Hole(*n),
        X::InferredSort => X::InferredSort,
        X::Sort(o) => X::Sort(*o),
        X::Group(x) => X::Group(*x),
        X::Tuple(xs) => X::Tuple(xs.clone()),
        X::Lambda(ps, b) => X::Lambda(ps.iter().map(|n| s::Node { span: n.span, kind: clone_param(&n.kind) }).collect(), *b),
        X::Unary(u, x) => X::Unary(*u, *x),
        X::Binary(op, a, b) => X::Binary(*op, *a, *b),
        X::Generic(f, ts, sc) => X::Generic(*f, ts.clone(), *sc),
        X::Call(f, args) => X::Call(*f, args.clone()),
        X::Universes(f, us) => X::Universes(*f, us.clone()),
        X::Project(a, n) => X::Project(*a, *n),
        X::Try(x) => X::Try(*x),
        X::If { cond, capture, yes, no } => X::If { cond: *cond, capture: *capture, yes: *yes, no: *no },
        X::Match(scrut, names, motive, arms) => X::Match(
            *scrut,
            names.clone(),
            *motive,
            arms.iter().map(|a| s::Node {
                span: a.span,
                kind: s::Arm { pat: a.kind.pat, ih: a.kind.ih.clone(), body: a.kind.body },
            }).collect(),
        ),
        X::Corec { target, init, fields } => X::Corec {
            target: target.clone(),
            init: *init,
            fields: fields.iter().map(|f| s::Node { span: f.span, kind: s::Field { name: f.kind.name, value: f.kind.value } }).collect(),
        },
        X::Block(ss, tail) => X::Block(ss.clone(), *tail),
        X::By(x) => X::By(*x),
    }
}

fn clone_param(p: &s::Param) -> s::Param {
    s::Param { generic: p.generic, braced: p.braced, mode: p.mode, name: p.name, ty: p.ty }
}

fn clone_stmt(st: &s::Stmt) -> s::Stmt {
    match st {
        s::Stmt::Bind { binding, name, ty, value } => s::Stmt::Bind { binding: *binding, name: *name, ty: *ty, value: *value },
        s::Stmt::Assign(a, b) => s::Stmt::Assign(*a, *b),
        s::Stmt::While(a, b) => s::Stmt::While(*a, *b),
        s::Stmt::For { iter, capture, body } => s::Stmt::For { iter: *iter, capture: *capture, body: *body },
        s::Stmt::Return(o) => s::Stmt::Return(*o),
        s::Stmt::Eval(x) => s::Stmt::Eval(*x),
    }
}

fn clone_pat(p: &Pattern) -> Pattern {
    match p {
        Pattern::Wild => Pattern::Wild,
        Pattern::Nat(s) => Pattern::Nat(*s),
        Pattern::Path(path, args) => Pattern::Path(path.clone(), args.clone()),
        Pattern::Tuple(ps) => Pattern::Tuple(ps.clone()),
    }
}

fn push_expr(ast: &mut s::Ast<'_>, span: Span, kind: X) -> Index {
    let id = Index(ast.exprs.len() as u32);
    ast.exprs.push(s::Node { span, kind });
    id
}

fn pat_binds(ast: &s::Ast<'_>, pat: s::PatId, sym: SymId) -> bool {
    match &ast[pat].kind {
        Pattern::Path(path, None) if path.len() == 1 => path[0].kind == sym,
        Pattern::Path(_, Some(ps)) | Pattern::Tuple(ps) => ps.iter().any(|&p| pat_binds(ast, p, sym)),
        _ => false,
    }
}

fn expr_mentions_call(ast: &s::Ast<'_>, id: Index, fn_name: SymId, shadowed: bool) -> bool {
    if shadowed {
        return false;
    }
    match &ast[id].kind {
        X::Call(h, args) => {
            if let X::Path(p) = &ast[*h].kind && p.len() == 1 && p[0].kind == fn_name {
                return true;
            }
            expr_mentions_call(ast, *h, fn_name, false)
                || args.iter().any(|a| expr_mentions_call(ast, a.kind.value, fn_name, false))
        }
        X::Group(x) | X::Unary(_, x) | X::Project(x, _) | X::Try(x) | X::By(x) => {
            expr_mentions_call(ast, *x, fn_name, false)
        }
        X::Binary(_, a, b) => {
            expr_mentions_call(ast, *a, fn_name, false) || expr_mentions_call(ast, *b, fn_name, false)
        }
        X::Tuple(xs) => xs.iter().any(|&x| expr_mentions_call(ast, x, fn_name, false)),
        X::Lambda(ps, b) => {
            let s = ps.iter().any(|p| p.kind.name.kind == fn_name);
            expr_mentions_call(ast, *b, fn_name, s)
        }
        X::Match(sc, _, m, arms) => {
            expr_mentions_call(ast, *sc, fn_name, false)
                || m.is_some_and(|x| expr_mentions_call(ast, x, fn_name, false))
                || arms.iter().any(|a| {
                    let s = pat_binds(ast, a.kind.pat, fn_name)
                        || a.kind.ih.as_deref().is_some_and(|hs| hs.iter().any(|&p| pat_binds(ast, p, fn_name)));
                    expr_mentions_call(ast, a.kind.body, fn_name, s)
                })
        }
        X::If { cond, capture, yes, no } => {
            expr_mentions_call(ast, *cond, fn_name, false)
                || expr_mentions_call(ast, *yes, fn_name, capture.is_some_and(|c| c.kind == fn_name))
                || expr_mentions_call(ast, *no, fn_name, false)
        }
        X::Block(ss, tail) => {
            let mut s = false;
            for &st in ss {
                match &ast[st].kind {
                    s::Stmt::Bind { name, value, .. } => {
                        if expr_mentions_call(ast, *value, fn_name, s) { return true; }
                        if name.kind == fn_name { s = true; }
                    }
                    s::Stmt::Assign(a, b) => {
                        if expr_mentions_call(ast, *a, fn_name, s) || expr_mentions_call(ast, *b, fn_name, s) {
                            return true;
                        }
                    }
                    s::Stmt::Eval(x) => if expr_mentions_call(ast, *x, fn_name, s) { return true; },
                    s::Stmt::While(a, b) => {
                        if expr_mentions_call(ast, *a, fn_name, s) || expr_mentions_call(ast, *b, fn_name, s)
                            || loop_measure(ast, st).is_some_and(|m| expr_mentions_call(ast, m, fn_name, s))
                        {
                            return true;
                        }
                    }
                    s::Stmt::For { iter, capture, body } => {
                        if expr_mentions_call(ast, *iter, fn_name, s)
                            || expr_mentions_call(ast, *body, fn_name, s || capture.kind == fn_name)
                        {
                            return true;
                        }
                    }
                    s::Stmt::Return(Some(x)) => if expr_mentions_call(ast, *x, fn_name, s) { return true; },
                    s::Stmt::Return(None) => {}
                }
            }
            tail.is_some_and(|t| expr_mentions_call(ast, t, fn_name, s))
        }
        X::Generic(f, ts, _) => {
            expr_mentions_call(ast, *f, fn_name, false)
                || ts.iter().any(|a| expr_mentions_call(ast, a.kind.value, fn_name, false))
        }
        X::Universes(f, us) => {
            expr_mentions_call(ast, *f, fn_name, false)
                || us.iter().any(|&u| expr_mentions_call(ast, u, fn_name, false))
        }
        X::Corec { init, fields, .. } => {
            expr_mentions_call(ast, *init, fn_name, false)
                || fields.iter().any(|f| expr_mentions_call(ast, f.kind.value, fn_name, false))
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_expr(
    ast: &mut s::Ast<'_>,
    id: Index,
    fn_name: SymId,
    fn_str: &str,
    rec_sym: SymId,
    omega_sym: SymId,
    in_check: bool,
    shadowed: bool,
) -> Result<Index> {
    let span = ast[id].span;
    let kind = clone_expr(&ast[id].kind);
    let new_kind = match kind {
        X::Path(ref p) if !shadowed && p.len() == 1 && p[0].kind == fn_name => {
            return Err(err_at(span, format!("recursive reference to `{fn_str}` must be directly called")));
        }
        X::Call(head, args) => {
            let is_self = !shadowed
                && matches!(&ast[head].kind, X::Path(p) if p.len() == 1 && p[0].kind == fn_name);
            if is_self {
                let mut new_args = Vec::with_capacity(args.len() + 1);
                for a in args {
                    if a.kind.name.is_some() {
                        return Err(err_at(a.span, "named arguments on recursive call with decreases are not supported"));
                    }
                    let v = rewrite_expr(ast, a.kind.value, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
                    new_args.push(s::Node { span: a.span, kind: s::Arg { name: None, value: v } });
                }
                let omega_head = push_expr(ast, span, X::Path(vec![s::Node { span, kind: omega_sym }]));
                let omega_call = push_expr(ast, span, X::Call(omega_head, vec![]));
                new_args.push(s::Node { span, kind: s::Arg { name: None, value: omega_call } });
                let rec_head = push_expr(ast, span, X::Path(vec![s::Node { span, kind: rec_sym }]));
                X::Call(rec_head, new_args)
            } else {
                let h = rewrite_expr(ast, head, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
                let mut new_args = Vec::with_capacity(args.len());
                for a in args {
                    let v = rewrite_expr(ast, a.kind.value, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
                    new_args.push(s::Node { span: a.span, kind: s::Arg { name: a.kind.name, value: v } });
                }
                X::Call(h, new_args)
            }
        }
        X::Match(scrut, mut names, motive, mut arms) => {
            let should_gen = in_check
                && motive.is_none()
                && !names.iter().any(|n| n.kind == rec_sym)
                && matches!(&ast[scrut].kind, X::Path(p) if p.len() == 1 && p[0].kind != rec_sym)
                && arms.iter().any(|a| {
                    let s = shadowed
                        || pat_binds(ast, a.kind.pat, fn_name)
                        || a.kind.ih.as_deref().is_some_and(|hs| hs.iter().any(|&p| pat_binds(ast, p, fn_name)));
                    expr_mentions_call(ast, a.kind.body, fn_name, s)
                });
            let sc = rewrite_expr(ast, scrut, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
            let mo = motive
                .map(|m| rewrite_expr(ast, m, fn_name, fn_str, rec_sym, omega_sym, false, shadowed))
                .transpose()?;
            if should_gen {
                names.push(s::Node { span: ast[scrut].span, kind: rec_sym });
            }
            for a in &mut arms {
                let arm_shadowed = shadowed
                    || pat_binds(ast, a.kind.pat, fn_name)
                    || a.kind.ih.as_deref().is_some_and(|hs| hs.iter().any(|&p| pat_binds(ast, p, fn_name)));
                a.kind.body = rewrite_expr(
                    ast, a.kind.body, fn_name, fn_str, rec_sym, omega_sym, in_check, arm_shadowed,
                )?;
            }
            X::Match(sc, names, mo, arms)
        }
        X::Group(x) => X::Group(rewrite_expr(ast, x, fn_name, fn_str, rec_sym, omega_sym, in_check, shadowed)?),
        X::Block(ss, tail) => {
            let mut s = shadowed;
            let mut new_ss = Vec::with_capacity(ss.len());
            for st_id in ss {
                let st_span = ast[st_id].span;
                let st = clone_stmt(&ast[st_id].kind);
                let new_st = match st {
                    s::Stmt::Bind { binding, name, ty, value } => {
                        let v = rewrite_expr(ast, value, fn_name, fn_str, rec_sym, omega_sym, false, s)?;
                        if name.kind == fn_name { s = true; }
                        s::Stmt::Bind { binding, name, ty, value: v }
                    }
                    s::Stmt::Assign(a, b) => s::Stmt::Assign(
                        rewrite_expr(ast, a, fn_name, fn_str, rec_sym, omega_sym, false, s)?,
                        rewrite_expr(ast, b, fn_name, fn_str, rec_sym, omega_sym, false, s)?,
                    ),
                    s::Stmt::Eval(x) => s::Stmt::Eval(rewrite_expr(ast, x, fn_name, fn_str, rec_sym, omega_sym, false, s)?),
                    s::Stmt::While(cond, body) => s::Stmt::While(
                        rewrite_expr(ast, cond, fn_name, fn_str, rec_sym, omega_sym, false, s)?,
                        rewrite_expr(ast, body, fn_name, fn_str, rec_sym, omega_sym, false, s)?,
                    ),
                    s::Stmt::For { iter, capture, body } => s::Stmt::For {
                        iter: rewrite_expr(ast, iter, fn_name, fn_str, rec_sym, omega_sym, false, s)?,
                        capture,
                        body: rewrite_expr(ast, body, fn_name, fn_str, rec_sym, omega_sym, false,
                            s || capture.kind == fn_name)?,
                    },
                    s::Stmt::Return(value) => s::Stmt::Return(value.map(|x|
                        rewrite_expr(ast, x, fn_name, fn_str, rec_sym, omega_sym, false, s)).transpose()?),
                };
                let nid = s::StmtId(ast.stmts.len() as u32);
                ast.stmts.push(s::Node { span: st_span, kind: new_st });
                if let Some(m) = loop_measure(ast,st_id) {
                    let m = rewrite_expr(ast, m, fn_name, fn_str, rec_sym, omega_sym, false, s)?;
                    ast.syntax.push(s::Surface::LoopMeasure(nid,m));
                }
                new_ss.push(nid);
            }
            let new_tail = tail
                .map(|t| rewrite_expr(ast, t, fn_name, fn_str, rec_sym, omega_sym, in_check, s))
                .transpose()?;
            X::Block(new_ss, new_tail)
        }
        X::Lambda(ps, b) => {
            let lam_shadowed = shadowed || ps.iter().any(|p| p.kind.name.kind == fn_name);
            X::Lambda(ps, rewrite_expr(ast, b, fn_name, fn_str, rec_sym, omega_sym, false, lam_shadowed)?)
        }
        X::If { cond, capture, yes, no } => X::If {
            cond: rewrite_expr(ast, cond, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?,
            capture,
            yes: rewrite_expr(ast, yes, fn_name, fn_str, rec_sym, omega_sym, in_check, shadowed || capture.is_some_and(|c| c.kind == fn_name))?,
            no: rewrite_expr(ast, no, fn_name, fn_str, rec_sym, omega_sym, in_check, shadowed)?,
        },
        X::Binary(op, a, b) => X::Binary(
            op,
            rewrite_expr(ast, a, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?,
            rewrite_expr(ast, b, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?,
        ),
        X::Unary(u, x) => X::Unary(u, rewrite_expr(ast, x, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?),
        X::Tuple(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(rewrite_expr(ast, x, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?);
            }
            X::Tuple(out)
        }
        X::Project(a, n) => X::Project(rewrite_expr(ast, a, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?, n),
        X::Try(x) => X::Try(rewrite_expr(ast, x, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?),
        X::Generic(f, ts, sc) => {
            let h = rewrite_expr(ast, f, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
            let mut out = Vec::with_capacity(ts.len());
            for a in ts {
                let v = rewrite_expr(ast, a.kind.value, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
                out.push(s::Node { span: a.span, kind: s::Arg { name: a.kind.name, value: v } });
            }
            X::Generic(h, out, sc)
        }
        X::Universes(f, us) => {
            let h = rewrite_expr(ast, f, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
            let mut out = Vec::with_capacity(us.len());
            for u in us {
                out.push(rewrite_expr(ast, u, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?);
            }
            X::Universes(h, out)
        }
        X::Corec { target, init, fields } => {
            let i = rewrite_expr(ast, init, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
            let mut out = Vec::with_capacity(fields.len());
            for f in fields {
                let v = rewrite_expr(ast, f.kind.value, fn_name, fn_str, rec_sym, omega_sym, false, shadowed)?;
                out.push(s::Node { span: f.span, kind: s::Field { name: f.kind.name, value: v } });
            }
            X::Corec { target, init: i, fields: out }
        }
        other => other,
    };
    Ok(push_expr(ast, span, new_kind))
}

impl Module {
    #[cold]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn decreases_fn(
        &mut self,
        ast: &s::Ast<'_>,
        root: s::DeclId,
        h: &s::Header,
        ret_expr: Index,
        body_expr: Index,
        measure_expr: Index,
        accept: &mut impl FnMut(Checked),
        scratch: &mut Scratch,
    ) -> Result<()> {
        ensure(!ast[root].kind.instance, "instance decreases is not supported")?;
        ensure(!h.params.is_empty(), "decreases requires at least one parameter")
            .map_err(|e| e.at(h.name.span))?;
        ensure(h.universes.is_empty(), "universe-polymorphic decreases is not supported yet")
            .map_err(|e| e.at(h.name.span))?;
        for p in &h.params {
            ensure(p.kind.mode != Mode::Mut, "mut parameter with decreases is not supported yet")
                .map_err(|e| e.at(p.span))?;
        }
        let name = self.qualified(ast[h.name.kind]).into_owned();
        self.fresh(&name).map_err(|e| e.at(h.name.span))?;
        let eq_name = format!("{name}_eq");
        self.fresh(&eq_name).map_err(|mut e| {
            e.message = format!("`{name}` uses `decreases`, which generates the equation `{eq_name}`, \
                but this module already declares that name");
            e.at(h.name.span)
        })?;
        let step_name = format!("{name}#step");
        self.fresh(&step_name).map_err(|e| e.at(h.name.span))?;

        let fn_str = ast[h.name.kind];
        let shadowed = h.params.iter().any(|p| p.kind.name.kind == h.name.kind);
        let (rewritten_ast, new_body, rec_sym) = rewrite_ast(ast, body_expr, h.name.kind, fn_str, shadowed)?;

        // Stage NatArithLemmas + Acc/nat_lt_wf support atomically.
        let mut state = self.tactics.take().unwrap_or_default();
        let new_omega = state.omega.is_none();
        let new_decreases = state.decreases.is_none();
        state.dispatching = true;
        let prepared = (|| -> Result<(NatArithLemmas, Support)> {
            self.sync_tactics_env(&mut state)?;
            if new_omega {
                let (laws, block) = NatArithLemmas::install_with_decls(&mut state.env)?;
                state.pending.extend(block);
                state.omega = Some(laws);
            }
            let laws = state.omega.clone().unwrap();
            if new_decreases {
                let sup = install_support(&mut state, &laws)?;
                state.decreases = Some(sup);
            }
            let sup = state.decreases.unwrap();
            Ok((laws, sup))
        })();
        self.tactics = Some(state);

        let result = prepared.and_then(|(laws, sup)| {
            let batch = self.elaborate_decreases(
                &rewritten_ast, h, ret_expr, new_body, measure_expr, rec_sym, fn_str,
                &laws, sup, scratch,
            )?;
            // Arena rejection must take the same rollback path as K1
            // rejection, before any declaration reaches the callback.
            let mut db = k1_arena::Arena::new(self.intern);
            let mut id = 0;
            while id < self.count as u32 {
                id = omega::replay(&mut db, &self.entry(id)?)?;
            }
            for decl in &self.tactics.as_ref().unwrap().pending {
                omega::replay(&mut db, decl)?;
            }
            omega::replay(&mut db, &batch.0)?;
            omega::replay(&mut db, &batch.1)?;
            omega::replay(&mut db, &batch.2).map_err(|e|
                err_at(ast[body_expr].span, format!("arena rejected {eq_name}: {e:?}")))?;
            Ok(batch)
        });

        let state = self.tactics.as_mut().unwrap();
        state.dispatching = false;
        let (step_decl, fn_decl, eq_decl, step_id, fn_id, modes) = match result {
            Ok(ok) => ok,
            Err(e) => {
                // Full atomic rollback so failed decreases decls never leak
                // into state.env, state.pending, or self.db.get_mut().
                state.env = k::Env::default();
                state.pending.clear();
                if new_omega { state.omega = None; }
                if new_decreases { state.decreases = None; }
                return Err(e);
            }
        };

        let pending = std::mem::take(&mut state.pending);
        // Commit pending prelude (including Acc IndBlock) into self.db.get_mut().
        for d in &pending {
            match d {
                k::Decl::IndBlock(b) => {
                    let block = import_ind_block(self.db.get_mut(), b)?;
                    let range = self.db.get_mut().add_ind(&block, GAS)
                        .map_err(|e| Error::kernel(e, "K1 rejected Acc block"))?;
                    self.count = range.end as usize;
                    accept(Checked::Block(block));
                }
                k::Decl::Axiom { univ_params, ty } => {
                    let t = self.db.get_mut().import(ty).map_err(|e| Error::kernel(e, "K1 rejected prelude axiom"))?;
                    let id = self.db.get_mut().add(*univ_params, Decl::Axiom(t), GAS)
                        .map_err(|e| Error::kernel(e, "K1 rejected prelude axiom"))?;
                    self.count = id as usize + 1;
                    accept(Checked::Term(CheckedTerm { decl: Decl::Axiom(t), univ_params: *univ_params }));
                }
                k::Decl::Def { univ_params, ty, body, reducible } => {
                    let t = self.db.get_mut().import(ty).map_err(|e| Error::kernel(e, "K1 rejected prelude def"))?;
                    let b = self.db.get_mut().import(body).map_err(|e| Error::kernel(e, "K1 rejected prelude def"))?;
                    let decl = if *reducible { Decl::Def(t, b) } else { Decl::Theorem(t, b) };
                    let id = self.db.get_mut().add(*univ_params, decl, GAS)
                        .map_err(|e| Error::kernel(e, "K1 rejected prelude def"))?;
                    self.count = id as usize + 1;
                    if let Decl::Def(_, body) = decl {
                        self.definitions.resize(id as usize, None);
                        self.definitions.push(Some(body));
                    }
                    accept(Checked::Term(CheckedTerm { decl, univ_params: *univ_params }));
                }
                k::Decl::CoInd(_) => return Err("unexpected CoInd in decreases prelude".into()),
            }
        }

        // The generated equation is checked above in the open owner view.
        // Rebuild tactic conversion from the same sealed entries as the arena.
        let sealed = self.importing && matches!(Self::modifier(ast, root), Some("interface" | "priv"));
        if sealed { state.env = k::Env::default(); }

        // Commit f#step, f and the opaque unfolding theorem.
        for (decl, expected_id) in [(&step_decl, step_id), (&fn_decl, fn_id), (&eq_decl, fn_id + 1)] {
            let k::Decl::Def { ty, body, .. } = decl else { unreachable!() };
            let t = self.db.get_mut().import(ty).map_err(|e| Error::kernel(e, "K1 rejected decreases decl"))?;
            let b = self.db.get_mut().import(body).map_err(|e| Error::kernel(e, "K1 rejected decreases decl"))?;
            let d = match (sealed, expected_id == fn_id + 1) {
                (true, true) => Decl::Axiom(t),
                (true, false) | (false, true) => Decl::Theorem(t, b),
                (false, false) => Decl::Def(t, b),
            };
            let id = self.db.get_mut().add(0, d, GAS)
                .map_err(|e| Error::kernel(e, "K1 rejected decreases decl"))?;
            debug_assert_eq!(id, expected_id);
            self.count = id as usize + 1;
            self.definitions.resize(id as usize, None);
            self.definitions.push(matches!(d, Decl::Def(..)).then_some(b));
            accept(Checked::Term(CheckedTerm { decl: d, univ_params: 0 }));
        }

        self.register(&step_name, step_id, vec![]);
        self.register(&eq_name, fn_id + 1, modes.clone());
        self.register(&name, fn_id, modes);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn elaborate_decreases(
        &mut self,
        ast: &s::Ast<'_>,
        h: &s::Header,
        ret_expr: Index,
        body_expr: Index,
        measure_expr: Index,
        rec_sym: SymId,
        fn_str: &str,
        laws: &NatArithLemmas,
        sup: Support,
        scratch: &mut Scratch,
    ) -> Result<(k::Decl, k::Decl, k::Decl, u32, u32, Vec<Parameter>)> {
        let Scratch { arena, ctx, memo, children } = scratch;
        arena.reset();
        ctx.clear();
        memo.clear();
        children.clear();
        arena.levels.bind(ast, h)?;

        let mut el = Elab {
            ast,
            module: self,
            function: None,
            deep: false,
            recursive_defaults: &[],
            recursive_parent: None,
            late: vec![],
            unfilled: vec![],
            open_holes: false,
            guessing: false,
            aim: None,
            children,
            a: arena,
            ctx,
            lets: vec![],
            pending: vec![],
            inferred: vec![],
            locals: vec![],
        };

        let _ = el.header(h, false)?;
        let k = h.params.len();
        let (ret_ty, ret_level) = el.ty(ret_expr, 0)?;
        let measure_ty = el.check(measure_expr, E::NAT, 0).map_err(|e| {
            Box::new(Error {
                span: if e.span.end == 0 { ast[measure_expr].span } else { e.span },
                message: format!("decreases measure must have type Nat: {}", e.message),
                resource: e.resource, shown: None,
            })
        })?;
        el.resolve()?;
        el.all_filled()?;

        // Export params, ret, measure into k::Expr to construct rec_ty, step, and f.
        let mut doms_k = Vec::with_capacity(k);
        for i in 0..k {
            let z = el.a.zonk(el.ctx[i].1)?;
            doms_k.push(el.a.kernel_expr(z, &mut Default::default(), 0)?);
        }
        let ret_z = el.a.zonk(ret_ty)?;
        let ret_k = el.a.kernel_expr(ret_z, &mut Default::default(), 0)?;
        let measure_z = el.a.zonk(measure_ty)?;
        let measure_k = el.a.kernel_expr(measure_z, &mut Default::default(), 0)?;
        let ret_level_k = el.a.levels.tactic_level(ret_level)?;

        let rec_ty_k = callback_ty(&doms_k,&ret_k,&measure_k,laws.lt)?;

        // Import rec_ty into arena and push onto Elab context before checking body.
        let rec_ty_e = el.a.proof(self, &rec_ty_k, &mut Default::default(), 0)?;
        el.ctx.push((Some(rec_sym), rec_ty_e));
        let expected_step_ret = el.a.shift(ret_ty, 1)?;
        let step_body_e = el.check_at(body_expr, expected_step_ret, 0, true).map_err(|mut e| {
            if e.message.starts_with("omega:") {
                e.message = format!("decreases proof failed for `{fn_str}`: {}", e.message);
            }
            e
        })?;
        el.resolve()?;
        el.all_filled()?;
        let step_body_z = el.a.zonk(step_body_e)?;
        let step_body_k = el.a.kernel_expr(step_body_z, &mut Default::default(), 0)?;

        // Build f#step declaration and check it in state.env.
        let mut step_doms = doms_k.clone();
        step_doms.push(rec_ty_k.clone());
        let step_ret_k = kshift(&ret_k, 1)?;
        let step_decl = k::Decl::Def {
            univ_params: 0,
            ty: kbind(&step_doms, step_ret_k, false),
            body: kbind(&step_doms, step_body_k.clone(), true),
            reducible: true,
        };
        let step_id = self.tactics.as_mut().unwrap().env.add(&step_decl, GAS)
            .map_err(|e| Error::kernel(e, "K1 rejected decreases step definition").at(ast[body_expr].span))?
            .start;

        let (fn_body_k,run) = wrapper(sup,laws.lt,ret_level_k.clone(),&doms_k,&ret_k,&measure_k,kc(step_id))?;
        let fn_decl = k::Decl::Def {
            univ_params: 0,
            ty: kbind(&doms_k, ret_k.clone(), false),
            body: kbind(&doms_k, fn_body_k, true),
            reducible: true,
        };
        let fn_id = self.tactics.as_mut().unwrap().env.add(&fn_decl, GAS)
            .map_err(|e| Error::kernel(e, "K1 rejected decreases wrapper definition").at(ast[body_expr].span))?
            .start;

        let eq_decl = (|| -> Result<_> {
            let eq = equation::Equation { sup, lt: laws.lt, level: ret_level_k, doms: &doms_k,
                ret: &ret_k, measure: &measure_k, rec: &rec_ty_k, body: &step_body_k,
                run, step: step_id, function: fn_id }.build()?;
            self.tactics.as_mut().unwrap().env.add(&eq, GAS)?;
            Ok(eq)
        })().map_err(|mut e| {
            e.message = format!("cannot prove {fn_str}_eq: {}", e.message);
            e.at(ast[body_expr].span)
        })?;

        let modes: Vec<_> = if h.params.iter().any(|p| p.kind.mode != Mode::Explicit) {
            h.params
                .iter()
                .map(|p| {
                    let mode = p.kind.mode.calling();
                    let nm = ast[p.kind.name.kind];
                    Parameter {
                        mode,
                        name: Some(Names::inline(nm).map_or_else(|| Label::Long(nm.into()), Label::Inline)),
                    }
                })
                .collect()
        } else {
            vec![]
        };

        Ok((step_decl, fn_decl, eq_decl, step_id, fn_id, modes))
    }
}

pub(super) fn import_ind_block(db: &mut k1_arena::Arena, b: &k::IndBlock) -> Result<IndBlock> {
    use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};
    let list = |db: &mut k1_arena::Arena, xs: &[KE]| -> Result<Vec<k1_arena::ExprId>> {
        xs.iter().map(|x| db.import(x).map_err(|e| Error::kernel(e, "Acc import"))).collect()
    };
    let params = list(db, &b.params)?;
    let mut members = Vec::with_capacity(b.members.len());
    for m in &b.members {
        let indices = list(db, &m.indices)?;
        let mut ctors = Vec::with_capacity(m.ctors.len());
        for c in &m.ctors {
            let mut fields = Vec::with_capacity(c.fields.len());
            for f in &c.fields {
                fields.push(match f {
                    k::FieldDecl::Plain(t) => FieldDecl::Plain(db.import(t).map_err(|e| Error::kernel(e, "Acc import"))?),
                    k::FieldDecl::Rec { member, tele, indices } => FieldDecl::Rec {
                        member: *member,
                        tele: list(db, tele)?,
                        indices: list(db, indices)?,
                    },
                });
            }
            ctors.push(CtorDecl { fields, result_indices: list(db, &c.result_indices)? });
        }
        members.push(IndDecl { indices, sort: m.sort.clone(), ctors });
    }
    Ok(IndBlock { eta: b.eta, univ_params: b.univ_params, params, members })
}
