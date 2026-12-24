//! Surface desugaring for `fn f(x: ...) -> B decreases m { body }` via
//! standard K1 `Acc` + `nat_lt_wf` over `NatArithLemmas::lt` / `omega()`.
//! Zero new kernel rules, zero axioms, zero funext, zero UIP.
use super::{HashMap, loops,
    Checked, CheckedTerm, Decl, E, Elab, Error, GAS, IndBlock, Index, Mode, Module,
    Lends, Parameter, Result, Scratch, Span, ensure, k, omega, s,
};
mod call;
pub(super) use call::Measured;
mod equation;
mod walk;
use heather_k1_omega::NatArithLemmas;
use super::solve::Node as S;
use k::{Expr as KE, LevelExpr as KL, Node::*};

#[derive(Clone, Copy)]
pub(super) struct Support {
    pub acc: u32,
    pub rec: u32,
    pub nat_lt_wf: u32,
}

/// How the error starts if a measure is no number.
pub(super) const NO_NUMBER: &str = "decreases measure must have type Nat";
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

/// The universe of a type in this context.
fn sort_of(env: &k::Env, universes: u16, ctx: &[KE], ty: &KE) -> Result<KL> {
    let mut sort = env.infer(universes, &kbind(ctx, ty.clone(), true), GAS)?;
    for _ in ctx {
        let Pi(_, b) = &*sort else { return Err("expected a sort".into()) };
        let next = b.clone();
        sort = next;
    }
    match &*sort { Sort(l) => Ok(l.clone()), _ => Err("expected a sort".into()) }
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

/// What a function with a measure declares.
struct Batch {
    /// Each loop in it and its equation, then f#step, f, f#agrees and f_eq.
    decls: Vec<k::Decl>,
    first: u32,
    universes: u16,
    modes: Vec<Parameter>,
    loops: Vec<loops::Named>,
}

fn err_at(span: Span, message: impl Into<String>) -> Box<Error> {
    Box::new(Error { span, message: message.into(), resource: false, shown: None })
}

impl Module {
    /// Whether this is the recursor of `Acc`, which functions with a measure use.
    pub(super) fn recurses_along_proof(&self, id: u32) -> bool {
        self.tactics.as_ref().and_then(|s| s.decreases).is_some_and(|d| d.rec == id)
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
        ensure(!h.params.is_empty(), "decreases requires at least one parameter")
            .map_err(|e| e.at(h.name.span))?;
        let theorem = matches!(ast[root].kind.item, s::Item::Theorem(..));
        let name = self.qualified(ast[h.name.kind]).into_owned();
        self.fresh(&name).map_err(|e| e.at(h.name.span))?;
        let eq_name = format!("{name}_eq");
        if !theorem { self.fresh(&eq_name).map_err(|mut e| {
            e.message = format!("the recursion of `{name}` ends because a number gets smaller, and such a function comes with the equation `{eq_name}`. \
                This module already declares that name");
            e.at(h.name.span)
        })?; }
        let step_name = format!("{name}#step");
        if !theorem { self.fresh(&step_name).map_err(|e| e.at(h.name.span))?; }

        let fn_str = ast[h.name.kind];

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
                ast, h, theorem, ret_expr, body_expr, measure_expr, fn_str,
                &laws, sup, scratch,
            )?;
            // Arena rejection must take the same rollback path as K1
            // rejection, before any declaration reaches the callback.
            self.settled()?;
            let mut db = self.replica()?;
            for decl in &self.tactics.as_ref().unwrap().pending {
                omega::replay(&mut db, decl, crate::CERTIFICATE_GAS)?;
            }
            let (eq, others) = batch.decls.split_last().unwrap();
            for decl in others { omega::replay(&mut db, decl, crate::CERTIFICATE_GAS)?; }
            omega::replay(&mut db, eq, crate::CERTIFICATE_GAS).map_err(|e| if theorem { Error::kernel(e, crate::REJECTED).at(ast[body_expr].span) } else {
                err_at(ast[body_expr].span, format!("arena rejected {eq_name}: {e:?}")) })?;
            ensure(!self.dry, DRY)?;
            Ok(batch)
        });

        let state = self.tactics.as_mut().unwrap();
        state.dispatching = false;
        let Batch { decls, first, universes, modes, loops } = match result {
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
                    if let Decl::Def(_, body) = decl { self.unfolds(id, body); }
                    accept(Checked::Term(CheckedTerm { decl, univ_params: *univ_params }));
                }
                k::Decl::CoInd(_) => return Err("unexpected CoInd in decreases prelude".into()),
            }
        }

        // Commit the loops, f#step, f, f#agrees and the opaque equations.
        for (decl, expected_id) in decls.iter().zip(first..) {
            let k::Decl::Def { ty, body, reducible, .. } = decl else { unreachable!() };
            let t = self.db.get_mut().import(ty).map_err(|e| Error::kernel(e, "K1 rejected decreases decl"))?;
            let b = self.db.get_mut().import(body).map_err(|e| Error::kernel(e, "K1 rejected decreases decl"))?;
            let d = if *reducible { Decl::Def(t, b) } else { Decl::Theorem(t, b) };
            let id = self.db.get_mut().add(universes, d, GAS)
                .map_err(|e| Error::kernel(e, "K1 rejected decreases decl"))?;
            debug_assert_eq!(id, expected_id);
            self.count = id as usize + 1;
            if let Decl::Def(..) = d { self.unfolds(id, b); }
            accept(Checked::Term(CheckedTerm { decl: d, univ_params: universes }));
        }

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
        self.register(&eq_name, fn_id + 2, modes.clone());
        self.register(&name, fn_id, modes);
        if let Some(lends) = Lends::of(ast, &h.params, ret_expr) { self.lends.insert(fn_id, lends); }
        self.declare_notation(ast, h, fn_id)?;
        Ok(())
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
        fn_str: &str,
        laws: &NatArithLemmas,
        sup: Support,
        scratch: &mut Scratch,
    ) -> Result<Batch> {
        let Scratch { arena, ctx, memo, children } = scratch;
        arena.reset();
        ctx.clear();
        memo.clear();
        children.clear();
        arena.levels.bind(ast, h)?;

        let mut el = Elab::new(ast, self, arena, ctx, children);
        el.naming = Some((h.name.kind, "declaration"));

        let _ = el.header(h, !theorem)?;
        let k = h.params.len();
        let mut ret_ty = if theorem { el.claimed(ret_expr, &h.params)? } else { el.ty(ret_expr, 0)?.0 };
        let lends = if theorem { None } else { Lends::of(ast, &h.params, ret_expr) };
        if let Some(lends) = &lends {
            ret_ty = el.returned(ret_ty, lends.answers(), &el.lent_params(&h.params))?;
            el.own = Some((h.name.kind, lends.clone()));
        }
        let measure_ty = el.measure(measure_expr, 0).map_err(|e| {
            Box::new(Error {
                span: if e.span.end == 0 { ast[measure_expr].span } else { e.span },
                message: format!("{NO_NUMBER}: {}", e.message),
                resource: e.resource, shown: None,
            })
        })?;
        el.resolve()?;
        el.all_filled()?;

        // In the body the function is a callback, which also takes a proof
        // that the measure goes down.
        let lt = el.a.put(S::Global(laws.lt, 0))?;
        let here = el.a.shift(measure_ty, k as u32)?;
        let less = el.a.apply(lt, &[measure_ty, here])?;
        let out = el.a.shift(ret_ty, 1)?;
        let mut callback = el.a.put(S::Pi(less, out))?;
        for i in (0..k).rev() {
            let dom = el.ctx[i].1;
            callback = el.a.put(S::Pi(dom, callback))?;
        }
        // A parameter with the function's own name hides it.
        let name = h.name.kind;
        let hidden = h.params.iter().any(|p| p.kind.name.kind == name);
        el.measured = Some(Measured { header: h, measure: measure_ty });
        el.naming = Some((h.name.kind, if theorem { "theorem" } else { "function" }));
        el.a.itself = Some((ast[name].to_owned(), k));
        el.proving = theorem;
        el.facts.push(k);
        el.ctx.push(((!hidden).then_some(name), callback));
        let expected = el.a.shift(ret_ty, 1)?;
        let changing = if theorem { el.changing_proof(body_expr, expected, &h.params)? } else { None };
        let body = match changing { Some(x) => x, None => el.check_body(body_expr, expected, &h.params, lends.as_ref())? };
        el.resolve()?;
        el.all_filled()?;
        ensure(!el.module.has_holes(), crate::HAS_HOLE)?;

        let universes = el.a.levels.generalize()?;
        let mut found = std::mem::take(&mut el.loops);
        let loops = if theorem { vec![] } else { el.module.named_loops(ast, h, &el.module.qualified(fn_str), body_expr, &mut found, el.a)? };
        // From here on each loop is its name.
        let mut names = HashMap::default();
        let mut export = |x: E, names: &mut HashMap<E, KE>| -> Result<KE> {
            let x = el.a.zonk(x)?;
            el.a.kernel_expr(x, names, 0)
        };
        let mut named = vec![];
        let first = self.tactics.as_ref().unwrap().env.len() as u32;
        for (loops::Named { found, .. }, id) in loops.iter().zip((first..).step_by(2)) {
            let [ty, body, eq, proof] = [found.ty, found.term, found.equation.1, found.equation.0];
            let (ty, body) = (export(ty, &mut names)?, export(body, &mut names)?);
            names.insert(found.term, Const(id, (0..universes).map(KL::param).collect()).expr());
            let (eq, proof) = (export(eq, &mut names)?, export(proof, &mut names)?);
            named.extend([k::Decl::Def { univ_params: universes, ty, body, reducible: true },
                k::Decl::Def { univ_params: universes, ty: eq, body: proof, reducible: false }]);
        }
        let mut export = |x| export(x, &mut names);
        let step_body_k = export(body)?;
        let rec_ty_k = export(callback)?;
        let ret_k = export(ret_ty)?;
        let measure_k = export(measure_ty)?;
        let doms: Vec<_> = el.ctx[..k].iter().map(|c| c.1).collect();
        let doms_k = doms.into_iter().map(|t| {
            let t = el.a.zonk(t)?;
            el.a.kernel_expr(t, &mut Default::default(), 0)
        }).collect::<Result<Vec<_>>>()?;
        // The universes of a result, and of a result for any arguments.
        let env = &self.tactics.as_ref().unwrap().env;
        let ret_level_k = sort_of(env, universes, &doms_k, &ret_k)?;
        let whole = sort_of(env, universes, &[], &kbind(&doms_k, ret_k.clone(), false))?;
        let own = |id| Const(id, (0..universes).map(KL::param).collect()).expr();

        for decl in &named {
            // The view for tactics needs only what an equation says.
            let view = match decl {
                k::Decl::Def { univ_params, ty, reducible: false, .. } => k::Decl::Axiom { univ_params: *univ_params, ty: ty.clone() },
                decl => decl.clone(),
            };
            self.tactics.as_mut().unwrap().env.add(&view, GAS)
                .map_err(|e| Error::kernel(e, "K1 rejected a loop").at(ast[body_expr].span))?;
        }

        // Build f#step declaration and check it in state.env.
        let mut step_doms = doms_k.clone();
        step_doms.push(rec_ty_k.clone());
        if theorem {
            // Nothing unfolds a proof, so it is one declaration with no equation.
            let step = kbind(&step_doms, step_body_k, true);
            let (body, _) = wrapper(sup, laws.lt, whole, &doms_k, &ret_k, &measure_k, step)?;
            let decl = k::Decl::Def { univ_params: universes, ty: kbind(&doms_k, ret_k, false), body: kbind(&doms_k, body, true), reducible: false };
            let modes = h.params.iter().map(|p| Parameter::named(p.kind.mode.calling(), ast[p.kind.name.kind])).collect();
            return Ok(Batch { decls: vec![decl], first, universes, modes, loops })
        }
        let step_ret_k = kshift(&ret_k, 1)?;
        let step_decl = k::Decl::Def {
            univ_params: universes,
            ty: kbind(&step_doms, step_ret_k, false),
            body: kbind(&step_doms, step_body_k.clone(), true),
            reducible: true,
        };
        // The arena checks the step before anything is published. Tactics can
        // work without its body if their kernel can't compute that far.
        let view = &mut self.tactics.as_mut().unwrap().env;
        let step_id = match view.add(&step_decl, crate::VIEW_GAS) {
            Err(k::Error::Fuel | k::Error::Depth) if let k::Decl::Def { ty, .. } = &step_decl =>
                view.add(&k::Decl::Axiom { univ_params: universes, ty: ty.clone() }, GAS),
            added => added,
        }.map_err(|e| Error::kernel(e, "K1 rejected decreases step definition").at(ast[body_expr].span))?
            .start;

        let (fn_body_k,run) = wrapper(sup,laws.lt,whole.clone(),&doms_k,&ret_k,&measure_k,own(step_id))?;
        let fn_decl = k::Decl::Def {
            univ_params: universes,
            ty: kbind(&doms_k, ret_k.clone(), false),
            body: kbind(&doms_k, fn_body_k, true),
            reducible: true,
        };
        let fn_id = self.tactics.as_mut().unwrap().env.add(&fn_decl, GAS)
            .map_err(|e| Error::kernel(e, "K1 rejected decreases wrapper definition").at(ast[body_expr].span))?
            .start;

        let equations = (|| -> Result<_> {
            let equations = equation::Equation { env: &self.tactics.as_ref().unwrap().env, universes,
                sup, lt: laws.lt, level: ret_level_k, whole, doms: &doms_k,
                ret: &ret_k, measure: &measure_k, rec: &rec_ty_k, body: &step_body_k,
                run, step: own(step_id), function: own(fn_id),
                agrees: own(fn_id + 1) }.build()?;
            // The arena checks the proofs before anything is published.
            for eq in &equations {
                let k::Decl::Def { univ_params, ty, .. } = eq else { unreachable!() };
                let stated = k::Decl::Axiom { univ_params: *univ_params, ty: ty.clone() };
                self.tactics.as_mut().unwrap().env.add(&stated, GAS)?;
            }
            Ok(equations)
        })().map_err(|mut e| {
            e.message = format!("cannot prove {fn_str}_eq: {}", e.message);
            e.at(ast[body_expr].span)
        })?;

        let modes: Vec<_> = if h.params.iter().any(|p| p.kind.mode != Mode::Explicit) {
            h.params
                .iter()
                .map(|p| Parameter::named(p.kind.mode.calling(), ast[p.kind.name.kind]))
                .collect()
        } else {
            vec![]
        };

        let mut decls = named;
        decls.extend([step_decl, fn_decl]);
        decls.extend(equations);
        Ok(Batch { decls, first, universes, modes, loops })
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
