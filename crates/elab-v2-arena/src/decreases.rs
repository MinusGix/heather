//! Surface desugaring for `fn f(x: ...) -> B decreases m { body }` via
//! standard K1 `Acc` + `nat_lt_wf` over `NatPrelude::lt` / `omega()`.
//! Zero new kernel rules, zero axioms, zero funext, zero UIP.
use super::{HashMap, loops, print::Itself,
    Checked, CheckedTerm, Decl, E, Elab, Error, GAS, IndBlock, Index, Mode, Module,
    Lends, Parameter, Result, Scratch, Span, ensure, k, omega, s,
};
mod call;
pub(super) use call::Measured;
mod group;
pub(super) use group::NO_MEASURE;
mod order;
pub(super) use order::By;
use order::{Falling, Order};
mod parts;
mod equation;
mod walk;
use heather_k1_nat::NatPrelude;
use super::solve::Node as S;
use k::{Expr as KE, LevelExpr as KL, Node::*};

#[derive(Clone, Copy)]
pub(super) struct Support {
    pub acc: u32,
    pub rec: u32,
    pub nat_lt_wf: u32,
}

/// How the error starts if a measure is no number.
pub(super) const NO_NUMBER: &str = "this can't be what gets smaller";
/// The measure works, and nothing was to be declared.
pub(super) const DRY: &str = "a measure was found";
/// How the error starts if a measure isn't known to get smaller.
pub(super) const NOT_SMALLER: &str = "decreases proof failed";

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

/// The function by recursion along the proof that every way down from its measure
/// ends, and that recursion alone.
fn wrapper(order: &Order, ret_level_k: KL, doms_k: &[KE],
    ret_k: &KE, measure_k: &KE, step: KE) -> Result<(KE,KE)> {
    let k = doms_k.len();
    let of = || order.of.clone();
    // Construct public f using the recursion over ends(m(x)):
    //   P(z, _) = (x_0: A_0, ..., x_{k-1}: A_{k-1}) -> Id(I, m(x), z) -> B(x)
    let eq_mz = Id(of(), measure_k.clone(), kv(k + 1)).expr();
    let p_body = kbind(doms_k, Pi(eq_mz, kshift(ret_k, 1)?).expr(), false);
    let acc_z = order.acc(kv(0));
    let motive = Lam(of(), Lam(acc_z, p_body).expr()).expr();

    // Inside minor body: [z, inv, ih, x_0..x_{k-1}, h_eq] (len = k + 4)
    // Inside rec_arg:    [z, inv, ih, x_0..x_{k-1}, h_eq, y_0..y_{k-1}, h_lt] (len = 2k + 5)
    let m_x_in_rec_arg_dom = kshift(measure_k, k + 1)?;
    let h_lt_dom = order.less(measure_k.clone(), m_x_in_rec_arg_dom);
    let m_y_in_rec_body = kshift(measure_k, 1)?;
    let m_x_in_rec_body = kshift(measure_k, k + 2)?;
    let j_motive = Lam(
        of(),
        Lam(
            Id(of(), kshift(&m_x_in_rec_body, 1)?, kv(0)).expr(),
            order.less(kshift(&m_y_in_rec_body, 2)?, kv(1)),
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
    ih_args.push(Refl(of(), m_y_in_rec_body).expr());
    let rec_body = kv(2 * k + 2).apps(ih_args);
    let rec_arg = kbind(doms_k, Lam(h_lt_dom, rec_body).expr(), true);

    let mut step_args = Vec::with_capacity(k + 1);
    for i in 0..k {
        step_args.push(kv(k - i));
    }
    step_args.push(rec_arg);
    let minor_body = step.apps(step_args);
    let eq_mx_z = Id(of(), measure_k.clone(), kv(k + 2)).expr();
    let minor_inner = kbind(doms_k, Lam(eq_mx_z, minor_body).expr(), true);

    let inv_ty = Pi(of(), Pi(order.less(kv(0), kv(1)), order.acc(kv(1))).expr()).expr();
    let ih_inner_p = kbind(
        doms_k,
        Pi(Id(of(), measure_k.clone(), kv(k + 1)).expr(), kshift(ret_k, 1)?).expr(),
        false,
    );
    let ih_ty = Pi(of(), Pi(order.less(kv(0), kv(2)), ih_inner_p).expr()).expr();
    let minor = Lam(of(), Lam(inv_ty, Lam(ih_ty, minor_inner).expr()).expr()).expr();

    // Public f body under [x_0..x_{k-1}]:
    let run = order.rec(ret_level_k, motive, minor);
    let mut rec_args = vec![
        measure_k.clone(),
        order.ends(measure_k.clone()),
    ];
    for i in 0..k {
        rec_args.push(kv(k - 1 - i));
    }
    rec_args.push(Refl(of(), measure_k.clone()).expr());
    let fn_body_k = run.apps(rec_args);

    Ok((fn_body_k,run))
}

/// The universe of a type in this context.
fn sort_of(env: &k::Draft, universes: u16, ctx: &[KE], ty: &KE) -> Result<KL> {
    let mut sort = env.infer(universes, &kbind(ctx, ty.clone(), true), GAS)?;
    for _ in ctx {
        let Pi(_, b) = &*sort else { return Err("expected a sort".into()) };
        let next = b.clone();
        sort = next;
    }
    match &*walk::head_beta(&sort)? { Sort(l) => Ok(l.clone()), _ => Err("expected a sort".into()) }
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

fn relocate_support_expr(
    t: &KE,
    nat_base: u32,
    acc_base: u32,
    memo: &mut HashMap<*const k::Node, KE>,
) -> k::Result<KE> {
    let nat_len = heather_k1_nat::BLOCK_LEN as u32;
    if nat_base == 0 && acc_base == nat_len {
        return Ok(t.clone());
    }
    let key = &**t as *const k::Node;
    if let Some(hit) = memo.get(&key) {
        return Ok(hit.clone());
    }
    let out = match &**t {
        Const(i, ls) => {
            let mapped = if *i < nat_len {
                nat_base.checked_add(*i)
            } else {
                acc_base.checked_add(*i - nat_len)
            }.ok_or(k::Error::Overflow)?;
            Const(mapped, ls.clone()).expr()
        }
        _ => {
            let mut changed = false;
            let mapped = t.map(
                &mut (&mut *memo, &mut changed),
                |(memo, changed), e, _| {
                    let r = relocate_support_expr(e, nat_base, acc_base, memo)?;
                    if !std::ptr::eq(&*r, &**e) {
                        **changed = true;
                    }
                    Ok(r)
                },
                |_, l| Ok(l.clone()),
            )?;
            if changed { mapped.expr() } else { t.clone() }
        }
    };
    memo.insert(key, out.clone());
    Ok(out)
}

fn relocate_support_decl(
    d: &k::Decl,
    nat_base: u32,
    acc_base: u32,
    memo: &mut HashMap<*const k::Node, KE>,
) -> k::Result<k::Decl> {
    match d {
        k::Decl::IndBlock(_) => Ok(d.clone()),
        k::Decl::Def { univ_params, ty, body, reducible } => Ok(k::Decl::Def {
            univ_params: *univ_params,
            ty: relocate_support_expr(ty, nat_base, acc_base, memo)?,
            body: relocate_support_expr(body, nat_base, acc_base, memo)?,
            reducible: *reducible,
        }),
        k::Decl::Axiom { univ_params, ty } => Ok(k::Decl::Axiom {
            univ_params: *univ_params,
            ty: relocate_support_expr(ty, nat_base, acc_base, memo)?,
        }),
        _ => Err(k::Error::InvalidBlock),
    }
}

/// Canonical `#acc/0` support declarations (`Acc` IndBlock + 4 helper defs/theorems)
/// built once per process with `NatPrelude` at `0..60` and `Acc` at `60..67`.
pub(super) fn support_base_decls() -> &'static [k::Decl] {
    static TEMPLATE: std::sync::OnceLock<Vec<k::Decl>> = std::sync::OnceLock::new();
    TEMPLATE.get_or_init(|| {
        let mut state = omega::State::default();
        let (laws, _) = NatPrelude::install_with_decls(&mut state.env)
            .expect("base NatPrelude for decreases support");
        let sup = install_support_fresh(&mut state, &laws)
            .expect("base decreases support template");
        debug_assert_eq!(sup.acc, heather_k1_nat::BLOCK_LEN as u32);
        debug_assert_eq!(sup.rec, sup.acc + 2);
        debug_assert_eq!(sup.nat_lt_wf, sup.acc + 6);
        debug_assert_eq!(state.pending.len(), 5);
        state.pending
    })
}

/// Total kernel slot count occupied by `#acc/0` (`Acc`, `Intro`, `rec`, plus 4 defs).
pub(super) const SUPPORT_SLOTS: usize = 7;

/// Install the 7 `#acc/0` slots into `env` starting at `acc_base` (`env.len() == acc_base`).
pub(super) fn assume_support_into_draft(env: &mut k::Draft, nat_base: u32, acc_base: u32) -> Result<()> {
    let base = support_base_decls();
    let acc_range = env.add(&base[0], GAS)?;
    if acc_range.start != acc_base || acc_range.len() != 3 {
        return Err("unexpected Acc block layout".into());
    }
    let mut memo = HashMap::default();
    for (i, d) in base[1..].iter().enumerate() {
        let id = acc_base.checked_add(3 + i as u32).ok_or(k::Error::Overflow)?;
        env.assume(id, relocate_support_decl(d, nat_base, acc_base, &mut memo)?)?;
    }
    Ok(())
}

pub(super) fn install_support(state: &mut omega::State, laws: &NatPrelude) -> Result<Support> {
    let acc_base = u32::try_from(state.env.len()).map_err(|_| k::Error::Overflow)?;
    let base = support_base_decls();
    let acc_d = base[0].clone();
    let acc_range = state.env.add(&acc_d, GAS)?;
    if acc_range.start != acc_base || acc_range.len() != 3 {
        return Err("unexpected Acc block layout".into());
    }
    state.pending.push(acc_d);
    let mut memo = HashMap::default();
    for (i, d) in base[1..].iter().enumerate() {
        let relocated = relocate_support_decl(d, laws.add, acc_base, &mut memo)?;
        let id = acc_base.checked_add(3 + i as u32).ok_or(k::Error::Overflow)?;
        state.env.assume(id, relocated.clone())?;
        state.pending.push(relocated);
    }
    Ok(Support { acc: acc_base, rec: acc_base + 2, nat_lt_wf: acc_base + 6 })
}

fn install_support_fresh(state: &mut omega::State, laws: &NatPrelude) -> Result<Support> {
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
    let abs_decl = heather_k1_omega::prove(laws, &abs_ctx, &empty, GAS)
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
    let step_decl = heather_k1_omega::prove(laws, &step_ctx, &step_goal, GAS)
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

/// What a definition by a measure declares.
struct Batch {
    /// Each loop in a function and its equation, then what [Definition::declare]
    /// makes, and then the members of a group.
    decls: Vec<k::Decl>,
    first: u32,
    universes: u16,
    loops: Vec<loops::Named>,
    /// The equations and theorems, by their place in `decls`, with the body that
    /// each is about. A theorem has no name here: its proof is what was written.
    about: Vec<(usize, Option<String>, Span)>,
}

/// A function of a measure. Everything is under its parameters.
struct Definition<'a> {
    name: &'a str,
    universes: u16,
    doms: Vec<KE>,
    ret: KE,
    /// The type of the callback, and the body under it.
    callback: KE,
    body: KE,
    /// Nothing unfolds a proof, so it is one declaration with no equation.
    theorem: bool,
}

/// What makes the recursion along a measure work.
#[derive(Clone)]
struct Means {
    laws: NatPrelude,
    sup: Support,
}

fn err_at(span: Span, message: impl Into<String>) -> Box<Error> {
    Box::new(Error { span, message: message.into(), resource: false, shown: None, stating: false })
}

/// This declaration, with its own universes.
fn own(id: u32, universes: u16) -> KE { Const(id, (0..universes).map(KL::param).collect()).expr() }

impl Definition<'_> {
    /// Declare `f#step`, `f`, `f#agrees` and `f_eq`, or only `f` for a theorem.
    /// The view for tactics gets them too.
    fn declare(&self, module: &mut Module, order: &Order, measure: &KE, at: Span) -> Result<Vec<k::Decl>> {
        let &Self { universes, ref doms, ref ret, ref callback, ref body, .. } = self;
        let env = &mut module.tactics.as_mut().unwrap().env;
        // The universes of a result, and of a result for any arguments.
        let level = sort_of(env, universes, doms, ret)?;
        let whole = sort_of(env, universes, &[], &kbind(doms, ret.clone(), false))?;
        let mut step_doms = doms.clone();
        step_doms.push(callback.clone());
        let step = kbind(&step_doms, body.clone(), true);
        let ty = kbind(doms, ret.clone(), false);
        if self.theorem {
            let (body, _) = wrapper(order, whole, doms, ret, measure, step)?;
            return Ok(vec![k::Decl::Def { univ_params: universes, ty, body: kbind(doms, body, true), reducible: false }])
        }
        let step_ty = kbind(&step_doms, kshift(ret, 1)?, false);
        let step_decl = k::Decl::Def { univ_params: universes, ty: step_ty, body: step, reducible: true };
        // The arena checks the step before anything is published. Tactics can
        // work without its body if their kernel can't compute that far.
        let step_id = match env.add(&step_decl, crate::VIEW_GAS) {
            Err(k::Error::Fuel | k::Error::Depth) if let k::Decl::Def { ty, .. } = &step_decl => {
                let id = env.len() as u32;
                let view = k::Decl::Axiom { univ_params: universes, ty: ty.clone() };
                match env.add(&view, crate::VIEW_GAS) {
                    Ok(added) => Ok(added.start),
                    Err(k::Error::Fuel | k::Error::Depth) => env.assume(id, view).map(|()| id),
                    Err(e) => Err(e),
                }
            }
            added => added.map(|a| a.start),
        }.map_err(|e| Error::kernel(e, "K1 rejected decreases step definition").at(at))?;

        let (body, run) = wrapper(order, whole.clone(), doms, ret, measure, own(step_id, universes))?;
        let decl = k::Decl::Def { univ_params: universes, ty, body: kbind(doms, body, true), reducible: true };
        let id = env.add(&decl, GAS).map_err(|e| Error::kernel(e, "K1 rejected decreases wrapper definition").at(at))?.start;

        let equations = (|| -> Result<_> {
            let equations = equation::Equation { env, universes, order, level, whole, doms, ret, measure,
                rec: callback, body: &self.body, run, step: own(step_id, universes), function: own(id, universes),
                agrees: own(id + 1, universes) }.build()?;
            // The arena checks the proofs before anything is published.
            for eq in &equations {
                let k::Decl::Def { univ_params, ty, .. } = eq else { unreachable!() };
                let view = k::Decl::Axiom { univ_params: *univ_params, ty: ty.clone() };
                match env.add(&view, crate::VIEW_GAS) {
                    Ok(_) => {}
                    Err(k::Error::Fuel | k::Error::Depth) => env.assume(env.len() as u32, view)?,
                    Err(e) => return Err(e.into()),
                }
            }
            Ok(equations)
        })().map_err(|mut e| {
            e.message = format!("cannot prove {}_eq: {}", self.name, e.message);
            e.at(at)
        })?;
        let mut decls = vec![step_decl, decl];
        decls.extend(equations);
        Ok(decls)
    }

    /// The same for a function that something else computes than a measure. The
    /// body is under the parameters, as are the right side of the equation and
    /// its proof.
    fn declare_computed(&self, module: &mut Module, run: KE, equation: Option<[KE; 2]>, at: Span) -> Result<Vec<k::Decl>> {
        let &Self { universes, ref doms, ref ret, ref callback, ref body, .. } = self;
        let env = &mut module.tactics.as_mut().unwrap().env;
        let def = |ty: KE, body: KE, reducible| k::Decl::Def { univ_params: universes, ty: kbind(doms, ty, false), body: kbind(doms, body, true), reducible };
        let whole = def(ret.clone(), run, !self.theorem);
        let Some([right, proof]) = equation else { return Ok(vec![whole]) };
        let first = env.len() as u32;
        let given: Vec<_> = (0..doms.len()).rev().map(kv).collect();
        let step = def(Pi(callback.clone(), kshift(ret, 1)?).expr(), Lam(callback.clone(), body.clone()).expr(), true);
        let function = own(first + 1, universes);
        let once = own(first, universes).apps(given.iter().cloned()).app(function.clone());
        let agrees = def(Id(ret.clone(), once, right.clone()).expr(), Refl(ret.clone(), right.clone()).expr(), false);
        let equation = def(Id(ret.clone(), function.apps(given), right).expr(), proof, false);
        let decls = vec![step, whole, agrees, equation];
        for decl in &decls {
            // The arena checks the proofs before anything is published.
            let k::Decl::Def { ty, reducible, .. } = decl else { unreachable!() };
            let view = if *reducible { decl.clone() } else { k::Decl::Axiom { univ_params: universes, ty: ty.clone() } };
            env.add(&view, GAS).map_err(|e| Error::kernel(e, crate::REJECTED).at(at))?;
        }
        Ok(decls)
    }
}

/// How to call a declaration, and the names of its parameters. What `apply`
/// leaves of a call is named after them.
pub(super) fn modes(ast: &s::Ast<'_>, h: &s::Header) -> Vec<Parameter> {
    h.params.iter().map(|p| Parameter::named(p.kind.mode.calling(), ast[p.kind.name.kind])).collect()
}

impl Module {
    /// The name of a definition by a measure, if that and what comes with it are free.
    fn measured_name(&self, ast: &s::Ast<'_>, h: &s::Header, theorem: bool) -> Result<String> {
        ensure(!h.params.is_empty(), "decreases requires at least one parameter").map_err(|e| e.at(h.name.span))?;
        let name = self.qualified(ast[h.name.kind]).into_owned();
        self.fresh(&name).map_err(|e| e.at(h.name.span))?;
        let eq = format!("{name}_eq");
        if !theorem { self.fresh(&eq).map_err(|mut e| {
            e.message = format!("the recursion of `{name}` ends because a number gets smaller, and such a function comes with the equation `{eq}`. \
                This module already declares that name");
            e.at(h.name.span)
        })?; }
        Ok(name)
    }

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
        let theorem = matches!(ast[root].kind.item, s::Item::Theorem(..));
        let name = self.measured_name(ast, h, theorem)?;
        let step_name = format!("{name}#step");
        if !theorem { self.fresh(&step_name).map_err(|e| e.at(h.name.span))?; }

        let Batch { first, universes, loops, .. } = self.publish_measured(accept, true, |module, means| {
            module.elaborate_decreases(ast, h, theorem, ret_expr, body_expr, measure_expr, means.unwrap(), scratch)
        })?;
        let modes = modes(ast, h);
        if theorem {
            self.record_params(first..first + 1, universes);
            let ty = self.db.borrow().decl_type(first).map_err(|_| "missing theorem")?;
            self.grind.publish(self.db.get_mut(), first, ty);
            self.register(&name, first, modes);
            return self.declare_notation(ast, h, first)
        }
        let step_id = first + 2 * loops.len() as u32;
        let fn_id = step_id + 1;
        self.record_params(step_id..fn_id + 3, universes);
        self.register_loops(step_id, universes, loops);
        self.register(&step_name, step_id, vec![]);
        self.register(&format!("{name}#agrees"), fn_id + 1, vec![]);
        self.register(&format!("{name}_eq"), fn_id + 2, modes.clone());
        self.register(&name, fn_id, modes);
        self.equations.insert(fn_id, fn_id + 2);
        if let Some(lends) = Lends::of(ast, &h.params, ret_expr) { self.lends.insert(fn_id, lends); }
        self.called.insert(fn_id, crate::Called::of(ast, h));
        self.declare_notation(ast, h, fn_id)
    }

    /// Publish what `build` makes. If there is a measure, install what recursion
    /// along it needs first. If anything fails, nothing is left behind.
    fn publish_measured(&mut self, accept: &mut impl FnMut(Checked), measured: bool,
        build: impl FnOnce(&mut Self, Option<&Means>) -> Result<Batch>) -> Result<Batch>
    {
        // Stage NatPrelude + Acc/nat_lt_wf support atomically.
        let mut state = self.tactics.take().unwrap_or_default();
        let new_omega = state.omega.is_none();
        let new_decreases = state.decreases.is_none();
        state.dispatching = true;
        let prepared = (|| -> Result<Option<Means>> {
            self.sync_tactics_env(&mut state)?;
            if !measured { return Ok(None) }
            if new_omega {
                let (laws, block) = NatPrelude::install_with_decls(&mut state.env)?;
                state.pending.extend(block);
                state.omega = Some(laws);
            }
            let laws = state.omega.clone().unwrap();
            if new_decreases {
                let sup = install_support(&mut state, &laws)?;
                state.decreases = Some(sup);
            }
            Ok(Some(Means { laws, sup: state.decreases.unwrap() }))
        })();
        self.tactics = Some(state);

        let result = prepared.and_then(|means| {
            let batch = build(self, means.as_ref())?;
            // Arena rejection must take the same rollback path as K1
            // rejection, before any declaration reaches the callback.
            self.settled()?;
            let mut db = self.replica()?;
            for decl in &self.tactics.as_ref().unwrap().pending {
                omega::replay(&mut db, decl, crate::CERTIFICATE_GAS)?;
            }
            for (i, decl) in batch.decls.iter().enumerate() {
                omega::replay(&mut db, decl, crate::CERTIFICATE_GAS).map_err(|e| match batch.about.iter().find(|a| a.0 == i) {
                    Some((_, None, at)) => Error::kernel(e, crate::REJECTED).at(*at),
                    Some((_, Some(name), at)) => err_at(*at, format!("arena rejected {name}: {e:?}")),
                    None => e.into(),
                })?;
            }
            ensure(!self.dry, DRY)?;
            Ok(batch)
        });

        let state = self.tactics.as_mut().unwrap();
        state.dispatching = false;
        let batch = match result {
            Ok(ok) => ok,
            Err(e) => {
                // Full atomic rollback so failed decreases decls never leak
                // into state.env, state.pending, or self.db.get_mut().
                state.env.truncate(self.count);
                state.pending.clear();
                if new_omega { state.omega = None; }
                if new_decreases { state.decreases = None; }
                return Err(e);
            }
        };

        let pending = std::mem::take(&mut state.pending);
        self.along_measures = state.decreases.map(|d| d.rec);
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
                k::Decl::Def { .. } => { self.commit_definition(d, "K1 rejected prelude def", accept)?; }
                k::Decl::CoInd(_) => return Err("unexpected CoInd in decreases prelude".into()),
            }
        }
        for (decl, expected) in batch.decls.iter().zip(batch.first..) {
            let id = self.commit_definition(decl, "K1 rejected decreases decl", accept)?;
            debug_assert_eq!(id, expected);
        }
        Ok(batch)
    }

    fn commit_definition(&mut self, decl: &k::Decl, rejected: &'static str, accept: &mut impl FnMut(Checked)) -> Result<u32> {
        let k::Decl::Def { univ_params, ty, body, reducible } = decl else { return Err("expected a definition".into()) };
        let failed = |e| Error::kernel(e, rejected);
        let t = self.db.get_mut().import(ty).map_err(failed)?;
        let b = self.db.get_mut().import(body).map_err(failed)?;
        let decl = if *reducible { Decl::Def(t, b) } else { Decl::Theorem(t, b) };
        let id = self.db.get_mut().add(*univ_params, decl, GAS).map_err(failed)?;
        self.count = id as usize + 1;
        if *reducible { self.unfolds(id, b); }
        accept(Checked::Term(CheckedTerm { decl, univ_params: *univ_params }));
        Ok(id)
    }

    #[allow(clippy::too_many_arguments)]
    fn elaborate_decreases(
        &mut self,
        ast: &s::Ast<'_>,
        h: &s::Header,
        theorem: bool,
        ret_expr: Index,
        body_expr: Index,
        measure_expr: Index,
        means: &Means,
        scratch: &mut Scratch,
    ) -> Result<Batch> {
        let Scratch { arena, ctx, memo, children } = scratch;
        arena.reset();
        ctx.clear();
        memo.clear();
        children.clear();
        arena.levels.bind(ast, &[h])?;

        let mut el = Elab::new(ast, self, arena, ctx, children);
        let (ret, measure, by, callback, body) = el.run_and_harvest(|el| {
            let (ret, measure, lends) = el.measured_header(h, theorem, ret_expr, Some(measure_expr))?;
            if theorem { el.module.stating(|| el.a.levels.generalize())?; }
            let (measure, by) = measure.ok_or(NO_MEASURE)?;
            if el.module.record_info { el.note_header(h, ret); }
            let k = h.params.len();

            // In the body the function is a callback, which also takes a proof
            // that the measure goes down.
            let lt = match by { Some(by) => by.less, None => el.a.put(S::Global(means.laws.lt, 0))? };
            let here = el.a.shift(measure, k as u32)?;
            let less = el.a.apply(lt, &[measure, here])?;
            let out = el.a.shift(ret, 1)?;
            let mut callback = el.a.put(S::Pi(less, out))?;
            for i in (0..k).rev() {
                let dom = el.ctx[i].1;
                callback = el.a.put(S::Pi(dom, callback))?;
            }
            el.a.itself = Some(Itself { names: vec![(ast[h.name.kind].to_owned(), k)], together: None });
            let body = el.measured_body(Measured { header: h, measure: Some(measure), by, group: None }, callback, theorem, ret, body_expr, lends.as_ref())?;
            Ok((ret, measure, by, callback, body))
        })?;
        let k = h.params.len();

        let universes = el.a.levels.generalize()?;
        if theorem { el.a.settle_proof(ret)?; }
        let mut found = std::mem::take(&mut el.loops);
        let loops = if theorem { vec![] } else { el.module.named_loops(ast, h, &el.module.qualified(ast[h.name.kind]), body_expr, &mut found, el.a)? };
        // From here on each loop is its name.
        let mut names = HashMap::default();
        let mut export = |x: E, names: &mut HashMap<E, KE>| -> Result<KE> {
            let x = el.a.zonk(x)?;
            el.a.kernel_expr(x, names, 0)
        };
        let mut decls = vec![];
        let first = self.tactics.as_ref().unwrap().env.len() as u32;
        for (loops::Named { found, .. }, id) in loops.iter().zip((first..).step_by(2)) {
            let [ty, body, eq, proof] = [found.ty, found.term, found.equation.1, found.equation.0];
            let (ty, body) = (export(ty, &mut names)?, export(body, &mut names)?);
            names.insert(found.term, own(id, universes));
            let (eq, proof) = (export(eq, &mut names)?, export(proof, &mut names)?);
            decls.extend([k::Decl::Def { univ_params: universes, ty, body, reducible: true },
                k::Decl::Def { univ_params: universes, ty: eq, body: proof, reducible: false }]);
        }
        let [body, callback, ret, measure] = {
            let mut export = |x| export(x, &mut names);
            [export(body)?, export(callback)?, export(ret)?, export(measure)?]
        };
        let order = by.map(|by| by.order(|x| export(x, &mut Default::default()))).transpose()?.unwrap_or_else(|| Order::on_numbers(means));
        let doms = el.ctx[..k].iter().map(|c| c.1).collect::<Vec<_>>().into_iter()
            .map(|t| export(t, &mut Default::default())).collect::<Result<Vec<_>>>()?;

        let at = ast[body_expr].span;
        for decl in &decls {
            // The view for tactics needs only what an equation says.
            let view = match decl {
                k::Decl::Def { univ_params, ty, reducible: false, .. } => k::Decl::Axiom { univ_params: *univ_params, ty: ty.clone() },
                decl => decl.clone(),
            };
            self.tactics.as_mut().unwrap().env.add(&view, GAS)
                .map_err(|e| Error::kernel(e, "K1 rejected a loop").at(at))?;
        }
        let name = ast[h.name.kind];
        decls.extend(Definition { name, universes, doms, ret, callback, body, theorem }.declare(self, &order, &measure, at)?);
        let about = vec![(decls.len() - 1, (!theorem).then(|| format!("{name}_eq")), at)];
        Ok(Batch { decls, first, universes, loops, about })
    }
}

impl<'a> Elab<'a, '_> {
    /// The parameters, the result and any measure.
    fn measured_header(&mut self, h: &'a s::Header, theorem: bool, ret_expr: Index, measure_expr: Option<Index>) -> Result<(E, Option<Falling>, Option<Lends>)> {
        let module = self.module;
        module.stating(|| {
            self.naming = Some((h.name.kind, "declaration"));
            let _ = self.header(h, !theorem)?;
            let mut ret = if theorem { self.claimed(ret_expr, &h.params)? } else { self.ty(ret_expr, 0)?.0 };
            let lends = if theorem { None } else { Lends::of(self.ast, &h.params, ret_expr) };
            if let Some(lends) = &lends { ret = self.returned(ret, lends.answers(), &self.lent_params(&h.params))?; }
            let measure = measure_expr.map(|x| self.falling(x, 0).map_err(|e| {
                Box::new(Error {
                    span: if e.span.end == 0 { self.ast[x].span } else { e.span },
                    message: format!("{NO_NUMBER}: {}", e.message),
                    resource: e.resource, shown: None, stating: false,
                })
            })).transpose()?;
            self.resolve()?;
            self.all_filled()?;
            if theorem {
                self.a.finish_statement(module)?;
                self.link_universes()?;
            }
            let measure = match measure { Some((x, Some(by))) => Some((x, Some(self.closed_order(by)?))), measure => measure };
            Ok((ret, measure, lends))
        })
    }

    /// The body, under the callback, which has this type. The context has the parameters.
    fn measured_body(&mut self, measured: Measured<'a>, callback: E, theorem: bool, ret: E, body: Index, lends: Option<&Lends>) -> Result<E> {
        let (h, k) = (measured.header, self.ctx.len());
        let name = h.name.kind;
        // A parameter with the function's own name hides it.
        let hidden = h.params.iter().any(|p| p.kind.name.kind == name);
        self.measured = Some(measured);
        self.naming = Some((name, if theorem { "theorem" } else { "function" }));
        self.own = lends.map(|lends| (name, lends.clone()));
        self.proving = theorem;
        self.facts.push(k);
        self.ctx.push(((!hidden).then_some(name), callback));
        let expected = self.a.shift(ret, 1)?;
        let changing = if theorem { self.changing_proof(body, expected, &h.params)? } else { None };
        let body = match changing { Some(x) => x, None => self.check_body(body, expected, &h.params, lends)? };
        self.resolve()?;
        self.all_filled()?;
        self.link_universes()?;
        ensure(!self.module.has_holes(), crate::HAS_HOLE)?;
        Ok(body)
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
