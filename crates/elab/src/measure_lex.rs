//! Lexicographic measures, `decreases (a₁, …, aₙ)`: the recursion family and
//! its unfolding companions (docs/language/recursion/termination-measures-design.md §9,
//! docs/language/recursion/decreases-unfolding-design.md §9).
//!
//! The family, for components `a₁ … aₙ` of the parameters `x̄`:
//!
//! ```text
//! f#body(x̄, g : (ȳ) → Lex(a(ȳ), a(x̄)) → T(ȳ)) : T = body[ f(ȳ) ↦ g(ȳ, obligation) ]
//! f#lexcall_i(k̄, īh, c̄, h̄, ȳ, l₁ … l_{i-1}, o, d) : T(ȳ)        -- the decision at component i
//! f#rec_i(k₁, ih₁, …, k_{i-1}, ih_{i-1}, z) : (x̄) → a₁ < Succ k₁ → … → aᵢ < z → T
//! f#gc(x̄, ȳ, o) = f#lexcall_1(canonical bounds at x̄, ā(x̄), lt_succ_self…, ȳ, o, le_dec(…))
//! f(x̄) = f#rec(Succ(a₁), x̄, lt_succ_self(a₁))
//! ```
//!
//! `ihᵢ` is `f` at any argument whose components before `i` are within
//! their bounds and whose `i`th is below `kᵢ`; `f#lexcall_i` decides
//! `aᵢ(ȳ) < cᵢ` and calls `ihᵢ`, or takes the `<=` of component `i` from the
//! obligation and decides at `i + 1`. Every decision is `Nat::le_dec`, which
//! computes, so closed arguments evaluate.
//!
//! `f#body` takes the recursion as **one function** of the arguments and the
//! obligation, so that its extensionality (`f#ext`) has no bounds in it and
//! the body walk of `measure::Respell` proves it as it proves a `Nat`
//! measure's; the bounds' irrelevance is proved separately, level by level
//! (`f#rel_i`), and `f#irr_i` closes `f#gc(x̄, ȳ, o) = f(ȳ)`, the leaf of
//! `f_unfold`'s walk.

use heather_syntax::{Arm, Block, Decl, Expr, ExprKind, MatchForm, Param, Pat, Span, Stmt, Ty, TyKind};

use super::{
    G1, G2, HG, Lowered, Obligations, app, arrow, block, body_name, companion, companion_ref, eq_ty, ext_name, lam,
    lex_ty, lt_ty, of_expr, param, pi, pi_over, rec_name, subst, subst_surface_ty, succ, ty_lit, var, value_params,
};

/// The recursion `f#body` takes: the body's self-calls are its applications.
pub(crate) const G: &str = "__dec_g";
/// `f#body`'s hypothesis that its arguments' components are within `c̄`.
pub(crate) const HC: &str = "__dec_hc";

/// `f#body`'s bound components on `f#ext`'s two sides.
pub(crate) fn ca(i: usize) -> String {
    format!("__dec_ca{i}")
}
pub(crate) fn cb(i: usize) -> String {
    format!("__dec_cb{i}")
}
pub(crate) fn mono_name(name: &str, i: usize) -> String {
    format!("{name}#mono{i}")
}

fn k(i: usize) -> String {
    format!("__dec_k{i}")
}
fn ih(i: usize) -> String {
    format!("__dec_ih{i}")
}
fn kp(i: usize) -> String {
    format!("__dec_kp{i}")
}
fn ihp(i: usize) -> String {
    format!("__dec_ihp{i}")
}
pub(crate) fn c(i: usize) -> String {
    format!("__dec_c{i}")
}
fn h(i: usize) -> String {
    format!("__dec_h{i}")
}
fn hp(i: usize) -> String {
    format!("__dec_hp{i}")
}
fn l(i: usize) -> String {
    format!("__dec_l{i}")
}
fn lp(i: usize) -> String {
    format!("__dec_lp{i}")
}
fn e(i: usize) -> String {
    format!("__dec_e{i}")
}

pub(crate) fn lexcall_name(name: &str, i: usize) -> String {
    format!("{name}#lexcall{i}")
}
pub(crate) fn gc_name(name: &str) -> String {
    format!("{name}#gc")
}
pub(crate) fn rel_name(name: &str, i: usize) -> String {
    format!("{name}#rel{i}")
}
pub(crate) fn lexext_name(name: &str, i: usize) -> String {
    format!("{name}#lexext{i}")
}
pub(crate) fn irr_name(name: &str, i: usize) -> String {
    format!("{name}#irr{i}")
}

/// One lexicographic declaration's spelling context.
pub(crate) struct Lex<'a> {
    decl: &'a Decl,
    /// The components, over the parameters' own names.
    xs: Vec<Expr>,
    params: Vec<Param>,
    span: Span,
}

impl<'a> Lex<'a> {
    pub(crate) fn new(decl: &'a Decl, xs: &[Expr]) -> Self {
        Lex { decl, xs: xs.to_vec(), params: value_params(decl), span: xs[0].span }
    }

    fn n(&self) -> usize {
        self.xs.len()
    }

    fn v(&self, name: &str) -> Expr {
        var(name, self.span)
    }

    fn app(&self, head: Expr, args: Vec<Expr>) -> Expr {
        app(head, args, self.span)
    }

    fn cref(&self, name: &str) -> Expr {
        companion_ref(self.decl, name, self.span)
    }

    fn nat(&self) -> Ty {
        Ty { kind: TyKind::Nat, span: self.span }
    }

    fn lt(&self, a: Expr, b: Expr) -> Ty {
        lt_ty(a, b, self.span)
    }

    fn le(&self, a: Expr, b: Expr) -> Ty {
        of_expr(self.app(self.v("nat::Nat::Le"), vec![a, b]))
    }

    /// The parameters renamed with `prefix`, each type over the renamed
    /// earlier ones: a second copy of `x̄` beside the first.
    fn renamed(&self, prefix: &str) -> Vec<Param> {
        let mut out: Vec<Param> = Vec::new();
        for p in &self.params {
            let ty = self.params.iter().zip(&out).fold(p.ty.clone(), |t, (q, r)| {
                subst_surface_ty(&t, &q.name, &self.v(&r.name))
            });
            out.push(Param { name: format!("{prefix}{}", p.name), ty, ..p.clone() });
        }
        out
    }

    fn names(ps: &[Param]) -> Vec<String> {
        ps.iter().map(|p| p.name.clone()).collect()
    }

    fn vars(&self, ps: &[Param]) -> Vec<Expr> {
        ps.iter().map(|p| self.v(&p.name)).collect()
    }

    /// The components at the arguments `args`.
    fn at(&self, args: &[Expr]) -> Vec<Expr> {
        let map: Vec<(&str, &Expr)> = self.params.iter().map(|p| p.name.as_str()).zip(args).collect();
        self.xs.iter().map(|x| subst(x, &map, &mut Vec::new())).collect()
    }

    /// The result type at the arguments `args`.
    fn result_at(&self, args: &[Expr]) -> Ty {
        self.params.iter().zip(args).fold(self.decl.result.clone(), |t, (p, a)| subst_surface_ty(&t, &p.name, a))
    }

    /// `aⱼ < Succ kⱼ` for `j < i`, then `aᵢ < kᵢ`, at `ys`: what `ihᵢ` takes
    /// after its arguments.
    fn ih_hyps(&self, i: usize, ys: &[Expr], ks: &[Expr]) -> Vec<Ty> {
        let a = self.at(ys);
        let mut out: Vec<Ty> = (1..i).map(|j| self.lt(a[j - 1].clone(), succ(ks[j - 1].clone(), self.span))).collect();
        out.push(self.lt(a[i - 1].clone(), ks[i - 1].clone()));
        out
    }

    /// `ihᵢ`'s type over the bound variables `ks`: `(x̄) → … → T`.
    fn ih_ty(&self, i: usize, ks: &[Expr]) -> Ty {
        let ys = self.vars(&self.params);
        let mut cod = self.decl.result.clone();
        for t in self.ih_hyps(i, &ys, ks).into_iter().rev() {
            cod = arrow(None, t, cod, self.span);
        }
        pi_over(&self.params, cod, self.span)
    }

    /// `Succ(aᵢ(ȳ)) <= cᵢ ∨ ¬(Succ(aᵢ(ȳ)) <= cᵢ)`, `Nat::le_dec`'s answer.
    fn dec_ty(&self, a: Expr, cbound: Expr) -> Ty {
        let le = self.le(succ(a, self.span), cbound);
        let not = of_expr(self.app(self.v("logic::Not"), vec![ty_lit(le.clone(), self.span)]));
        Ty { kind: TyKind::Named { name: "logic::Or".into(), args: vec![le, not] }, span: self.span }
    }

    fn le_dec(&self, a: Expr, cbound: Expr) -> Expr {
        self.app(self.v("nat::Nat::le_dec"), vec![succ(a, self.span), cbound])
    }

    fn le_trans(&self, a: Expr, b: Expr, cc: Expr, p: Expr, q: Expr) -> Expr {
        self.app(self.v("nat::Nat::le_trans"), vec![a, b, cc, p, q])
    }

    fn lt_succ_self(&self, a: Expr) -> Expr {
        self.app(self.v("nat::Nat::lt_succ_self"), vec![a])
    }

    fn mtch(&self, scrut: Expr, motive: Option<Expr>, arms: Vec<Arm>) -> Expr {
        Expr {
            kind: ExprKind::Match {
                form: MatchForm::Match,
                generated: true,
                scrut: Box::new(scrut),
                eqbind: None,
                motive: motive.map(Box::new),
                arms,
                test: None,
            },
            span: self.span,
        }
    }

    fn arm(&self, ctor: &str, binders: &[&str], body: Expr) -> Arm {
        Arm {
            ctor: ctor.into(),
            default: false,
            binders: binders.iter().map(|b| Pat::Var { name: b.to_string(), span: self.span }).collect(),
            body,
            span: self.span,
        }
    }

    fn absurd(&self, h: &str) -> Expr {
        self.mtch(self.v(h), None, Vec::new())
    }

    fn let_in(&self, name: &str, ty: Ty, value: Expr, rest: Expr) -> Expr {
        Expr {
            kind: ExprKind::Block(Box::new(Block {
                stmts: vec![Stmt::Let { name: name.into(), ty: Some(ty), expr: value, span: self.span, opaque: false }],
                result: Box::new(rest),
                ons: Vec::new(),
                span: self.span,
            })),
            span: self.span,
        }
    }

    fn field(&self, recv: Expr, name: &str) -> Expr {
        Expr {
            kind: ExprKind::Dot { recv: Box::new(recv), name: name.into(), tyargs: Vec::new(), args: None, named: Vec::new() },
            span: self.span,
        }
    }

    /// `{ let r: And<aᵢ(ȳ) <= cᵢ, rest> = match o { Inl(x) => match nl(x) {}, Inr(p) => p }; k(r) }`:
    /// the obligation's right side, where the decision at `i` said no.
    fn rest_then(&self, i: usize, a: &[Expr], cs: &[Expr], o: Expr, nl: &str, then: impl FnOnce(Expr, Expr) -> Expr) -> Expr {
        self.rest_then_as(&format!("__dec_r{i}"), i, a, cs, o, nl, then)
    }

    #[allow(clippy::too_many_arguments)]
    fn rest_then_as(&self, r: &str, i: usize, a: &[Expr], cs: &[Expr], o: Expr, nl: &str, then: impl FnOnce(Expr, Expr) -> Expr) -> Expr {
        let r = r.to_string();
        let ty = Ty {
            kind: TyKind::Named {
                name: "logic::And".into(),
                args: vec![self.le(a[i - 1].clone(), cs[i - 1].clone()), lex_ty(&a[i..], &cs[i..], self.span)],
            },
            span: self.span,
        };
        let refuted = self.mtch(self.app(self.v(nl), vec![self.v("__dec_x")]), None, Vec::new());
        let value = self.mtch(o, None, vec![self.arm("Inl", &["__dec_x"], refuted), self.arm("Inr", &["__dec_p"], self.v("__dec_p"))]);
        let rest = then(self.field(self.v(&r), "left"), self.field(self.v(&r), "right"));
        self.let_in(&r, ty, value, rest)
    }

    fn ks(&self, f: fn(usize) -> String) -> Vec<Expr> {
        (1..=self.n()).map(|i| self.v(&f(i))).collect()
    }

    /// `k₁, ih₁, …, kᵢ, ihᵢ` as parameters, under names `kn`/`ihn`.
    fn bound_params(&self, upto: usize, kn: fn(usize) -> String, ihn: fn(usize) -> String) -> Vec<Param> {
        let ks = self.ks(kn);
        (1..=upto)
            .flat_map(|i| [param(&kn(i), self.nat(), self.span), param(&ihn(i), self.ih_ty(i, &ks), self.span)])
            .collect()
    }

    fn bound_args(&self, upto: usize, kn: fn(usize) -> String, ihn: fn(usize) -> String) -> Vec<Expr> {
        (1..=upto).flat_map(|i| [self.v(&kn(i)), self.v(&ihn(i))]).collect()
    }

    // -- the family ---------------------------------------------------------

    /// `[f#lexcall_n … f#lexcall_1, f#body, f#rec_n … f#rec_1, f#gc, f]`.
    pub(crate) fn family(&self, body: Block, sites: Obligations) -> Vec<Lowered> {
        let mut out = Vec::new();
        for i in (1..=self.n()).rev() {
            out.push(Lowered { decl: self.mono(i), obligations: Obligations { sites: Vec::new() } });
        }
        for i in (1..=self.n()).rev() {
            out.push(Lowered { decl: self.lexcall(i), obligations: Obligations { sites: Vec::new() } });
        }
        // f#body(c̄, g, x̄, hc)
        let cs: Vec<Expr> = (1..=self.n()).map(|i| self.v(&c(i))).collect();
        let mut body_params: Vec<Param> = (1..=self.n()).map(|i| param(&c(i), self.nat(), self.span)).collect();
        body_params.push(param(G, self.g_ty(&cs), self.span));
        body_params.extend(self.params.iter().cloned());
        body_params.push(param(HC, self.conj_ty(&self.xs, &cs), self.span));
        out.push(Lowered { decl: companion(self.decl, body_name(&self.decl.name), body_params, self.decl.result.clone(), body), obligations: sites });
        for i in (1..=self.n()).rev() {
            out.push(Lowered { decl: self.rec(i), obligations: Obligations { sites: Vec::new() } });
        }
        out.push(Lowered { decl: self.gc(), obligations: Obligations { sites: Vec::new() } });
        let mut args = vec![succ(self.xs[0].clone(), self.span)];
        args.extend(self.decl.params.iter().map(|p| self.v(&p.name)));
        args.push(self.lt_succ_self(self.xs[0].clone()));
        out.push(Lowered {
            decl: Decl {
                decreases: None,
                depth: None,
                unfolding: Vec::new(),
                body: block(self.app(self.cref(&rec_name(&self.decl.name)), args), self.decl.body.span),
                ..self.decl.clone()
            },
            obligations: Obligations { sites: Vec::new() },
        });
        out
    }

    /// `g`'s type at bound components `cs`: `(ȳ) → Lex(a(ȳ), c̄) → T(ȳ)`.
    pub(crate) fn g_ty(&self, cs: &[Expr]) -> Ty {
        let ys = self.renamed("__dec_y_");
        let yv = self.vars(&ys);
        let cod = arrow(None, lex_ty(&self.at(&yv), cs, self.span), self.result_at(&yv), self.span);
        pi_over(&ys, cod, self.span)
    }

    /// `q₁ <= c₁ ∧ (… ∧ qₙ <= cₙ)`.
    pub(crate) fn conj_ty(&self, q: &[Expr], cs: &[Expr]) -> Ty {
        let le = self.le(q[0].clone(), cs[0].clone());
        if q.len() == 1 {
            return le;
        }
        Ty { kind: TyKind::Named { name: "logic::And".into(), args: vec![le, self.conj_ty(&q[1..], &cs[1..])] }, span: self.span }
    }

    /// `le_refl(q₁) ∧ …`: the components within themselves.
    pub(crate) fn refl_conj(&self, q: &[Expr]) -> Expr {
        let r = self.app(self.v("nat::Nat::le_refl"), vec![q[0].clone()]);
        if q.len() == 1 {
            return r;
        }
        self.app(self.v("logic::And"), vec![r, self.refl_conj(&q[1..])])
    }

    /// `f#mono_1(p̄, q̄, c̄, o, h)`: `Lex(p̄, q̄)` and `q̄ <= c̄` give `Lex(p̄, c̄)`
    /// — the leaf's obligation, from the measure at the call's caller to the
    /// bound `f#body` is given.
    pub(crate) fn mono_call(&self, p: &[Expr], q: &[Expr], cs: &[Expr], o: Expr, hc: Expr) -> Expr {
        let mut args: Vec<Expr> = p.to_vec();
        args.extend(q.iter().cloned());
        args.extend(cs.iter().cloned());
        args.push(o);
        args.push(hc);
        self.app(self.cref(&mono_name(&self.decl.name, 1)), args)
    }

    fn mono(&self, i: usize) -> Decl {
        let n = self.n();
        let names = |stem: &str| -> Vec<String> { (i..=n).map(|j| format!("__dec_{stem}{j}")).collect() };
        let (pn, qn, cn) = (names("mp"), names("mq"), names("mc"));
        let pv: Vec<Expr> = pn.iter().map(|x| self.v(x)).collect();
        let qv: Vec<Expr> = qn.iter().map(|x| self.v(x)).collect();
        let cv: Vec<Expr> = cn.iter().map(|x| self.v(x)).collect();
        let mut ps: Vec<Param> = pn.iter().chain(&qn).chain(&cn).map(|x| param(x, self.nat(), self.span)).collect();
        ps.push(param("__dec_o", lex_ty(&pv, &qv, self.span), self.span));
        ps.push(param("__dec_hc", self.conj_ty(&qv, &cv), self.span));
        let lt_le = |lt: Expr, le: Expr| self.le_trans(succ(pv[0].clone(), self.span), qv[0].clone(), cv[0].clone(), lt, le);
        let body = if i == n {
            lt_le(self.v("__dec_o"), self.v("__dec_hc"))
        } else {
            let hl = self.field(self.v("__dec_hc"), "left");
            let hr = self.field(self.v("__dec_hc"), "right");
            let yes = self.app(self.v("logic::Inl"), vec![lt_le(self.v("__dec_lt"), hl.clone())]);
            let pl = self.field(self.v("__dec_p"), "left");
            let pr = self.field(self.v("__dec_p"), "right");
            let mut rest_args: Vec<Expr> = pv[1..].to_vec();
            rest_args.extend(qv[1..].iter().cloned());
            rest_args.extend(cv[1..].iter().cloned());
            rest_args.push(pr);
            rest_args.push(hr);
            let rest = self.app(self.cref(&mono_name(&self.decl.name, i + 1)), rest_args);
            let no = self.app(
                self.v("logic::Inr"),
                vec![self.app(self.v("logic::And"), vec![self.le_trans(pv[0].clone(), qv[0].clone(), cv[0].clone(), pl, hl), rest])],
            );
            self.mtch(self.v("__dec_o"), None, vec![self.arm("Inl", &["__dec_lt"], yes), self.arm("Inr", &["__dec_p"], no)])
        };
        Decl {
            kind: heather_syntax::DeclKind::Theorem,
            ..companion(self.decl, mono_name(&self.decl.name, i), ps, lex_ty(&pv, &cv, self.span), block(body, self.decl.body.span))
        }
    }

    /// The parameters every `f#lexcall_i` shares: `k̄, īh, c̄, h̄` (bounds,
    /// their ihs, the caller's components, `cⱼ < Succ kⱼ`), then `ȳ`.
    fn call_params(&self, kn: fn(usize) -> String, ihn: fn(usize) -> String, hn: fn(usize) -> String) -> Vec<Param> {
        let n = self.n();
        let ks = self.ks(kn);
        let mut ps = self.bound_params(n, kn, ihn);
        ps.extend((1..=n).map(|i| param(&c(i), self.nat(), self.span)));
        ps.extend((1..=n).map(|i| param(&hn(i), self.lt(self.v(&c(i)), succ(ks[i - 1].clone(), self.span)), self.span)));
        ps
    }

    /// `lⱼ : aⱼ(ȳ) < Succ kⱼ` for `j < i`, under names `ln`.
    fn l_params(&self, i: usize, ln: fn(usize) -> String, kn: fn(usize) -> String) -> Vec<Param> {
        let a = self.at(&self.vars(&self.params));
        (1..i).map(|j| param(&ln(j), self.lt(a[j - 1].clone(), succ(self.v(&kn(j)), self.span)), self.span)).collect()
    }

    /// `f#lexcall_i(k̄, īh, c̄, h̄, ȳ, l₁ … l_{i-1}, o, d)` (no `d` at `n`).
    fn lexcall(&self, i: usize) -> Decl {
        let n = self.n();
        let ys = self.vars(&self.params);
        let a = self.at(&ys);
        let cs: Vec<Expr> = (1..=n).map(|j| self.v(&c(j))).collect();
        let mut ps = self.call_params(k, ih, h);
        ps.extend(self.params.iter().cloned());
        ps.extend(self.l_params(i, l, k));
        ps.push(param("__dec_o", lex_ty(&a[i - 1..], &cs[i - 1..], self.span), self.span));
        if i < n {
            ps.push(param("__dec_d", self.dec_ty(a[i - 1].clone(), cs[i - 1].clone()), self.span));
        }
        let ls: Vec<Expr> = (1..i).map(|j| self.v(&l(j))).collect();
        // `ihᵢ(ȳ, l̄, le_trans(Succ aᵢ(ȳ), cᵢ, kᵢ, lt, hᵢ))`
        let call = |lt: Expr| {
            let mut args = ys.clone();
            args.extend(ls.iter().cloned());
            args.push(self.le_trans(succ(a[i - 1].clone(), self.span), cs[i - 1].clone(), self.v(&k(i)), lt, self.v(&h(i))));
            self.app(self.v(&ih(i)), args)
        };
        let body = if i == n {
            call(self.v("__dec_o"))
        } else {
            let no = self.rest_then(i, &a, &cs, self.v("__dec_o"), "__dec_nl", |left, right| {
                let mut args = self.bound_args(n, k, ih);
                args.extend(cs.iter().cloned());
                args.extend((1..=n).map(|j| self.v(&h(j))));
                args.extend(ys.iter().cloned());
                args.extend(ls.iter().cloned());
                args.push(self.le_trans(a[i - 1].clone(), cs[i - 1].clone(), self.v(&k(i)), left, self.v(&h(i))));
                args.push(right);
                if i + 1 < n {
                    args.push(self.le_dec(a[i].clone(), cs[i].clone()));
                }
                self.app(self.cref(&lexcall_name(&self.decl.name, i + 1)), args)
            });
            self.mtch(self.v("__dec_d"), None, vec![self.arm("Inl", &["__dec_lt"], call(self.v("__dec_lt"))), self.arm("Inr", &["__dec_nl"], no)])
        };
        companion(self.decl, lexcall_name(&self.decl.name, i), ps, self.decl.result.clone(), block(body, self.decl.body.span))
    }

    /// `f#lexcall_1(k̄, īh, c̄, h̄, ȳ, o, le_dec(Succ a₁(ȳ), c₁))`, the
    /// recursion `f#body` is given, as a `λ ȳ o`.
    fn g_at(&self, bounds: Vec<Expr>, cs: Vec<Expr>, hs: Vec<Expr>) -> Expr {
        let ys = self.renamed("__dec_y_");
        let yv = self.vars(&ys);
        let mut args = bounds;
        args.extend(cs.iter().cloned());
        args.extend(hs);
        args.extend(yv.iter().cloned());
        args.push(self.v("__dec_o"));
        if self.n() > 1 {
            args.push(self.le_dec(self.at(&yv)[0].clone(), cs[0].clone()));
        }
        let mut binders: Vec<String> = Self::names(&ys);
        binders.push("__dec_o".into());
        let refs: Vec<&str> = binders.iter().map(String::as_str).collect();
        lam(&refs, self.app(self.cref(&lexcall_name(&self.decl.name, 1)), args), self.span)
    }

    /// `f#rec_i(k₁, ih₁, …, k_{i-1}, ih_{i-1}, z)`, by `match z`; its last
    /// level's arm is `f#body(x̄, g)`.
    fn rec(&self, i: usize) -> Decl {
        let n = self.n();
        let z = format!("__dec_z{i}");
        let xv = self.vars(&self.params);
        let a = self.at(&xv);
        let ks = self.ks(k);
        let motive_ty = |zz: Expr| {
            let mut kz = ks.clone();
            kz[i - 1] = zz;
            let mut cod = self.decl.result.clone();
            for t in self.ih_hyps(i, &xv, &kz).into_iter().rev() {
                cod = arrow(None, t, cod, self.span);
            }
            pi_over(&self.params, cod, self.span)
        };
        let hs: Vec<String> = (1..=i).map(h).collect();
        let binders: Vec<String> = Self::names(&self.params).into_iter().chain(hs.iter().cloned()).collect();
        let lam_x = |body: Expr| {
            let refs: Vec<&str> = binders.iter().map(String::as_str).collect();
            lam(&refs, body, self.span)
        };
        let next = if i < n {
            let mut args = self.bound_args(i, k, ih);
            args.push(succ(a[i].clone(), self.span));
            args.extend(xv.iter().cloned());
            args.extend(hs.iter().map(|x| self.v(x)));
            args.push(self.lt_succ_self(a[i].clone()));
            self.app(self.cref(&super::lex_rec_name(&self.decl.name, i + 1)), args)
        } else {
            let g = self.g_at(self.bound_args(n, k, ih), a.clone(), hs.iter().map(|x| self.v(x)).collect());
            let mut args = a.clone();
            args.push(g);
            args.extend(xv.iter().cloned());
            args.push(self.refl_conj(&a));
            self.app(self.cref(&body_name(&self.decl.name)), args)
        };
        let motive = lam(&["__dec_zz"], ty_lit(motive_ty(self.v("__dec_zz")), self.span), self.span);
        let elim = self.mtch(
            self.v(&z),
            Some(motive),
            vec![
                self.arm("Zero", &[], lam_x(self.absurd(&h(i)))),
                Arm { span: self.decl.body.span, ..self.arm("Succ", &[&k(i), &ih(i)], lam_x(next)) },
            ],
        );
        let mut ps = self.bound_params(i - 1, k, ih);
        ps.push(param(&z, self.nat(), self.span));
        companion(self.decl, super::lex_rec_name(&self.decl.name, i), ps, motive_ty(self.v(&z)), block(elim, self.decl.body.span))
    }

    /// The canonical bounds at `args`, `[k₁, ih₁, …, kᵢ, ihᵢ]`: `kⱼ = aⱼ(args)`
    /// and `ihⱼ = f#rec_j(…, aⱼ(args))` — what `f(args)` reduces to.
    fn canon(&self, args: &[Expr], upto: usize) -> Vec<Expr> {
        let a = self.at(args);
        let mut out: Vec<Expr> = Vec::new();
        for j in 1..=upto {
            let mut rargs = out.clone();
            rargs.push(a[j - 1].clone());
            let rec = self.app(self.cref(&super::lex_rec_name(&self.decl.name, j)), rargs);
            out.push(a[j - 1].clone());
            out.push(rec);
        }
        out
    }

    fn lss(&self, a: &[Expr]) -> Vec<Expr> {
        a.iter().map(|x| self.lt_succ_self(x.clone())).collect()
    }

    /// `f#gc(x̄, ȳ, o)`: the recursion `f(x̄)` gives its body, by name.
    fn gc(&self) -> Decl {
        let xv = self.vars(&self.params);
        let a = self.at(&xv);
        let g = self.g_at(self.canon(&xv, self.n()), a.clone(), self.lss(&a));
        let ExprKind::Lam { body, .. } = g.kind else { unreachable!("g_at builds a λ") };
        let ys = self.renamed("__dec_y_");
        let yv = self.vars(&ys);
        let mut ps = self.params.clone();
        ps.extend(ys.iter().cloned());
        ps.push(param("__dec_o", lex_ty(&self.at(&yv), &a, self.span), self.span));
        companion(self.decl, gc_name(&self.decl.name), ps, self.result_at(&yv), block(*body, self.decl.body.span))
    }
}

impl Lex<'_> {
    // -- the companions (decreases-unfolding design §9) ----------------------

    fn theorem(&self, name: String, params: Vec<Param>, result: Ty, body: Expr) -> Decl {
        Decl {
            kind: heather_syntax::DeclKind::Theorem,
            ..companion(self.decl, name, params, result, block(body, self.decl.body.span))
        }
    }

    fn lam_s(&self, binders: &[String], body: Expr) -> Expr {
        let refs: Vec<&str> = binders.iter().map(String::as_str).collect();
        lam(&refs, body, self.span)
    }

    /// `f#ext(c̄a, c̄b, g1, g2, hg, x̄, h1, h2) : f#body(c̄a, g1, x̄, h1) = f#body(c̄b, g2, x̄, h2)`,
    /// `hg` saying the two recursions agree everywhere. The proof is the
    /// body walk's.
    pub(crate) fn ext(&self, body: Block) -> Decl {
        let n = self.n();
        let xv = self.vars(&self.params);
        let cav: Vec<Expr> = (1..=n).map(|i| self.v(&ca(i))).collect();
        let cbv: Vec<Expr> = (1..=n).map(|i| self.v(&cb(i))).collect();
        let ys = self.renamed("__dec_y_");
        let yv = self.vars(&ys);
        let ay = self.at(&yv);
        let mut hg_binders: Vec<(&str, Ty)> = ys.iter().map(|p| (p.name.as_str(), p.ty.clone())).collect();
        hg_binders.push(("__dec_p1", lex_ty(&ay, &cav, self.span)));
        hg_binders.push(("__dec_q1", lex_ty(&ay, &cbv, self.span)));
        let mut lp = yv.clone();
        lp.push(self.v("__dec_p1"));
        let mut rq = yv;
        rq.push(self.v("__dec_q1"));
        let hg_ty = pi(hg_binders, eq_ty(self.app(self.v(G1), lp), self.app(self.v(G2), rq), self.span), self.span);
        let mut ps: Vec<Param> = (1..=n).map(|i| param(&ca(i), self.nat(), self.span)).collect();
        ps.extend((1..=n).map(|i| param(&cb(i), self.nat(), self.span)));
        ps.push(param(G1, self.g_ty(&cav), self.span));
        ps.push(param(G2, self.g_ty(&cbv), self.span));
        ps.push(param(HG, hg_ty, self.span));
        ps.extend(self.params.iter().cloned());
        ps.push(param(super::H1, self.conj_ty(&self.xs, &cav), self.span));
        ps.push(param(super::H2, self.conj_ty(&self.xs, &cbv), self.span));
        let side = |cs: &[Expr], g: &str, hyp: &str| {
            let mut args = cs.to_vec();
            args.push(self.v(g));
            args.extend(xv.iter().cloned());
            args.push(self.v(hyp));
            self.app(self.cref(&body_name(&self.decl.name)), args)
        };
        Decl {
            kind: heather_syntax::DeclKind::Theorem,
            ..companion(
                self.decl,
                ext_name(&self.decl.name),
                ps,
                eq_ty(side(&cav, G1, super::H1), side(&cbv, G2, super::H2), self.span),
                body,
            )
        }
    }

    /// `E_j`'s type: `ihⱼ` and `ih'ⱼ` agree at every argument, whatever
    /// within-bounds hypotheses each is given.
    fn e_ty(&self, j: usize) -> Ty {
        let ys = self.renamed("__dec_ey_");
        let yv = self.vars(&ys);
        let left = self.ih_hyps(j, &yv, &self.ks(k));
        let right = self.ih_hyps(j, &yv, &self.ks(kp));
        let ss: Vec<String> = (1..=j).map(|m| format!("__dec_s{m}")).collect();
        let sps: Vec<String> = (1..=j).map(|m| format!("__dec_sp{m}")).collect();
        let mut binders: Vec<(&str, Ty)> = ys.iter().map(|p| (p.name.as_str(), p.ty.clone())).collect();
        binders.extend(ss.iter().map(String::as_str).zip(left));
        binders.extend(sps.iter().map(String::as_str).zip(right));
        let mut l_args = yv.clone();
        l_args.extend(ss.iter().map(|x| self.v(x)));
        let mut r_args = yv;
        r_args.extend(sps.iter().map(|x| self.v(x)));
        pi(binders, eq_ty(self.app(self.v(&ih(j)), l_args), self.app(self.v(&ihp(j)), r_args), self.span), self.span)
    }

    /// `f#lexext_n … f#lexext_1`, `f#rel_n … f#rel_1`, `f#irr_n … f#irr_1`.
    pub(crate) fn lemmas(&self) -> Vec<Lowered> {
        let n = self.n();
        let mut out = Vec::new();
        let none = || Obligations { sites: Vec::new() };
        for i in (1..=n).rev() {
            out.push(Lowered { decl: self.lexext(i), obligations: none() });
        }
        for i in (1..=n).rev() {
            out.push(Lowered { decl: self.rel(i), obligations: none() });
        }
        for i in (1..=n).rev() {
            out.push(Lowered { decl: self.irr(i), obligations: none() });
        }
        out
    }

    /// `f#lexext_i`: `f#lexcall_i` at two sets of bounds whose ihs agree
    /// (`E₁ … Eₙ`) is one value, by the same decisions.
    fn lexext(&self, i: usize) -> Decl {
        let n = self.n();
        let ys = self.vars(&self.params);
        let a = self.at(&ys);
        let cs: Vec<Expr> = (1..=n).map(|j| self.v(&c(j))).collect();
        let mut ps = self.bound_params(n, k, ih);
        ps.extend(self.bound_params(n, kp, ihp));
        ps.extend((1..=n).map(|j| param(&e(j), self.e_ty(j), self.span)));
        ps.extend((1..=n).map(|j| param(&c(j), self.nat(), self.span)));
        ps.extend((1..=n).map(|j| param(&h(j), self.lt(self.v(&c(j)), succ(self.v(&k(j)), self.span)), self.span)));
        ps.extend((1..=n).map(|j| param(&hp(j), self.lt(self.v(&c(j)), succ(self.v(&kp(j)), self.span)), self.span)));
        ps.extend(self.params.iter().cloned());
        ps.extend(self.l_params(i, l, k));
        ps.extend(self.l_params(i, lp, kp));
        ps.push(param("__dec_o", lex_ty(&a[i - 1..], &cs[i - 1..], self.span), self.span));
        ps.push(param("__dec_op", lex_ty(&a[i - 1..], &cs[i - 1..], self.span), self.span));
        if i < n {
            ps.push(param("__dec_d", self.dec_ty(a[i - 1].clone(), cs[i - 1].clone()), self.span));
        }
        let ls: Vec<Expr> = (1..i).map(|j| self.v(&l(j))).collect();
        let lps: Vec<Expr> = (1..i).map(|j| self.v(&lp(j))).collect();
        let side = |left: bool, d: Option<Expr>| {
            let (kn, ihn, hn, lv): (fn(usize) -> String, fn(usize) -> String, fn(usize) -> String, &Vec<Expr>) =
                if left { (k, ih, h, &ls) } else { (kp, ihp, hp, &lps) };
            let mut args = self.bound_args(n, kn, ihn);
            args.extend(cs.iter().cloned());
            args.extend((1..=n).map(|j| self.v(&hn(j))));
            args.extend(ys.iter().cloned());
            args.extend(lv.iter().cloned());
            args.push(self.v(if left { "__dec_o" } else { "__dec_op" }));
            args.extend(d);
            self.app(self.cref(&lexcall_name(&self.decl.name, i)), args)
        };
        let stmt = |d: Option<Expr>| eq_ty(side(true, d.clone()), side(false, d), self.span);
        let q = |kn: fn(usize) -> String, hn: fn(usize) -> String, lt: Expr| {
            self.le_trans(succ(a[i - 1].clone(), self.span), cs[i - 1].clone(), self.v(&kn(i)), lt, self.v(&hn(i)))
        };
        let e_call = |lt: Expr| {
            let mut args = ys.clone();
            args.extend(ls.iter().cloned());
            args.push(q(k, h, lt.clone()));
            args.extend(lps.iter().cloned());
            args.push(q(kp, hp, lt));
            self.app(self.v(&e(i)), args)
        };
        let (result, body) = if i == n {
            let mut args = ys.clone();
            args.extend(ls.iter().cloned());
            args.push(q(k, h, self.v("__dec_o")));
            args.extend(lps.iter().cloned());
            args.push(q(kp, hp, self.v("__dec_op")));
            (stmt(None), self.app(self.v(&e(i)), args))
        } else {
            let no = self.rest_then(i, &a, &cs, self.v("__dec_o"), "__dec_nl", |left, right| {
                self.rest_then_as(&format!("__dec_rp{i}"), i, &a, &cs, self.v("__dec_op"), "__dec_nl", |leftp, rightp| {
                    let mut args = self.bound_args(n, k, ih);
                    args.extend(self.bound_args(n, kp, ihp));
                    args.extend((1..=n).map(|j| self.v(&e(j))));
                    args.extend(cs.iter().cloned());
                    args.extend((1..=n).map(|j| self.v(&h(j))));
                    args.extend((1..=n).map(|j| self.v(&hp(j))));
                    args.extend(ys.iter().cloned());
                    args.extend(ls.iter().cloned());
                    args.push(self.le_trans(a[i - 1].clone(), cs[i - 1].clone(), self.v(&k(i)), left, self.v(&h(i))));
                    args.extend(lps.iter().cloned());
                    args.push(self.le_trans(a[i - 1].clone(), cs[i - 1].clone(), self.v(&kp(i)), leftp, self.v(&hp(i))));
                    args.push(right);
                    args.push(rightp);
                    if i + 1 < n {
                        args.push(self.le_dec(a[i].clone(), cs[i].clone()));
                    }
                    self.app(self.cref(&lexext_name(&self.decl.name, i + 1)), args)
                })
            });
            let motive = lam(&["__dec_dd"], ty_lit(stmt(Some(self.v("__dec_dd"))), self.span), self.span);
            (
                stmt(Some(self.v("__dec_d"))),
                self.mtch(
                    self.v("__dec_d"),
                    Some(motive),
                    vec![self.arm("Inl", &["__dec_lt"], e_call(self.v("__dec_lt"))), self.arm("Inr", &["__dec_nl"], no)],
                ),
            )
        };
        self.theorem(lexext_name(&self.decl.name, i), ps, result, body)
    }

    /// `f#rec_i` at the bounds `kn`/`ihn` (the first `i - 1`), `z`, `ȳ`,
    /// the hypotheses `hs` and `hz`.
    fn rec_at(&self, i: usize, prefix: Vec<Expr>, z: Expr, ys: &[Expr], hs: Vec<Expr>) -> Expr {
        let mut args = prefix;
        args.push(z);
        args.extend(ys.iter().cloned());
        args.extend(hs);
        self.app(self.cref(&super::lex_rec_name(&self.decl.name, i)), args)
    }

    /// `f#rel_i`: `f#rec_i` at any two bounds whose earlier ihs agree is one
    /// value, by induction on the first bound with the second generalized.
    fn rel(&self, i: usize) -> Decl {
        let n = self.n();
        let ys = self.vars(&self.params);
        let a = self.at(&ys);
        let hs: Vec<String> = (1..i).map(h).collect();
        let hps: Vec<String> = (1..i).map(hp).collect();
        let (z, w, hz, hw) = ("__dec_z", "__dec_w", "__dec_hz", "__dec_hw");
        let mut ps = self.bound_params(i - 1, k, ih);
        ps.extend(self.bound_params(i - 1, kp, ihp));
        ps.extend((1..i).map(|j| param(&e(j), self.e_ty(j), self.span)));
        ps.push(param(z, self.nat(), self.span));
        ps.push(param(w, self.nat(), self.span));
        ps.extend(self.params.iter().cloned());
        let hyp_tys = |kn: fn(usize) -> String| -> Vec<Ty> {
            (1..i).map(|j| self.lt(a[j - 1].clone(), succ(self.v(&kn(j)), self.span))).collect()
        };
        ps.extend(hs.iter().zip(hyp_tys(k)).map(|(x, t)| param(x, t, self.span)));
        ps.push(param(hz, self.lt(a[i - 1].clone(), self.v(z)), self.span));
        ps.extend(hps.iter().zip(hyp_tys(kp)).map(|(x, t)| param(x, t, self.span)));
        ps.push(param(hw, self.lt(a[i - 1].clone(), self.v(w)), self.span));
        let left = |zz: Expr, hzv: Expr| {
            let mut hv: Vec<Expr> = hs.iter().map(|x| self.v(x)).collect();
            hv.push(hzv);
            self.rec_at(i, self.bound_args(i - 1, k, ih), zz, &ys, hv)
        };
        let right = |ww: Expr, hwv: Expr| {
            let mut hv: Vec<Expr> = hps.iter().map(|x| self.v(x)).collect();
            hv.push(hwv);
            self.rec_at(i, self.bound_args(i - 1, kp, ihp), ww, &ys, hv)
        };
        let result = eq_ty(left(self.v(z), self.v(hz)), right(self.v(w), self.v(hw)), self.span);
        // λ zz => Π w ȳ h̄ (hz: aᵢ < zz) h̄' (hw: aᵢ < w). left(zz) = right(w)
        let outer_ty = |zz: Expr| {
            let mut binders: Vec<(&str, Ty)> = vec![(w, self.nat())];
            binders.extend(self.params.iter().map(|p| (p.name.as_str(), p.ty.clone())));
            binders.extend(hs.iter().map(String::as_str).zip(hyp_tys(k)));
            binders.push((hz, self.lt(a[i - 1].clone(), zz.clone())));
            binders.extend(hps.iter().map(String::as_str).zip(hyp_tys(kp)));
            binders.push((hw, self.lt(a[i - 1].clone(), self.v(w))));
            pi(binders, eq_ty(left(zz, self.v(hz)), right(self.v(w), self.v(hw)), self.span), self.span)
        };
        let (kk, ll, ihz) = ("__dec_kk", "__dec_ll", "__dec_ihz");
        let inner_ty = |ww: Expr| {
            pi(vec![(hw, self.lt(a[i - 1].clone(), ww.clone()))], eq_ty(left(succ(self.v(kk), self.span), self.v(hz)), right(ww, self.v(hw)), self.span), self.span)
        };
        // The two sides one level down: `rec_i` at `Succ kk` and `Succ ll`
        // step to `rec_{i+1}` (or to `f#body` at the last level).
        let pre = |kn: fn(usize) -> String, ihn: fn(usize) -> String, top: &str| {
            let mut p = self.bound_args(i - 1, kn, ihn);
            p.push(self.v(top));
            p.push(self.rec_at_partial(i, self.bound_args(i - 1, kn, ihn), self.v(top)));
            p
        };
        // E_i from the induction hypothesis.
        let e_i = {
            let ys2 = self.renamed("__dec_ey_");
            let ss: Vec<String> = (1..=i).map(|m| format!("__dec_s{m}")).collect();
            let sps: Vec<String> = (1..=i).map(|m| format!("__dec_sp{m}")).collect();
            let mut binders = Self::names(&ys2);
            binders.extend(ss.iter().cloned());
            binders.extend(sps.iter().cloned());
            let mut args = vec![self.v(ll)];
            args.extend(self.vars(&ys2));
            args.extend(ss.iter().map(|x| self.v(x)));
            args.extend(sps.iter().map(|x| self.v(x)));
            self.lam_s(&binders, self.app(self.v(ihz), args))
        };
        let mut es: Vec<Expr> = (1..i).map(|j| self.v(&e(j))).collect();
        es.push(e_i);
        let mut hl: Vec<Expr> = hs.iter().map(|x| self.v(x)).collect();
        hl.push(self.v(hz));
        let mut hr: Vec<Expr> = hps.iter().map(|x| self.v(x)).collect();
        hr.push(self.v(hw));
        let next = if i < n {
            let mut args = pre(k, ih, kk);
            args.extend(pre(kp, ihp, ll));
            args.extend(es);
            args.push(succ(a[i].clone(), self.span));
            args.push(succ(a[i].clone(), self.span));
            args.extend(ys.iter().cloned());
            args.extend(hl);
            args.push(self.lt_succ_self(a[i].clone()));
            args.extend(hr);
            args.push(self.lt_succ_self(a[i].clone()));
            self.app(self.cref(&rel_name(&self.decl.name, i + 1)), args)
        } else {
            let g = self.g_at(pre(k, ih, kk), a.clone(), hl.clone());
            let gp = self.g_at(pre(kp, ihp, ll), a.clone(), hr.clone());
            // `f#ext(ā(ȳ), ā(ȳ), g, g', λ ȳ p q => f#lexext_1(…, p, q, …), ȳ, refl, refl)`
            let yr = self.renamed("__dec_y_");
            let yrv = self.vars(&yr);
            let mut hg_args = pre(k, ih, kk);
            hg_args.extend(pre(kp, ihp, ll));
            hg_args.extend(es);
            hg_args.extend(a.iter().cloned());
            hg_args.extend(hl);
            hg_args.extend(hr);
            hg_args.extend(yrv.iter().cloned());
            hg_args.push(self.v("__dec_p1"));
            hg_args.push(self.v("__dec_q1"));
            if n > 1 {
                hg_args.push(self.le_dec(self.at(&yrv)[0].clone(), a[0].clone()));
            }
            let mut hg_binders = Self::names(&yr);
            hg_binders.push("__dec_p1".into());
            hg_binders.push("__dec_q1".into());
            let hg = self.lam_s(&hg_binders, self.app(self.cref(&lexext_name(&self.decl.name, 1)), hg_args));
            let mut args = a.clone();
            args.extend(a.iter().cloned());
            args.push(g);
            args.push(gp);
            args.push(hg);
            args.extend(ys.iter().cloned());
            args.push(self.refl_conj(&a));
            args.push(self.refl_conj(&a));
            self.app(self.cref(&ext_name(&self.decl.name)), args)
        };
        let inner = self.mtch(
            self.v(w),
            Some(lam(&["__dec_ww"], ty_lit(inner_ty(self.v("__dec_ww")), self.span), self.span)),
            vec![
                self.arm("Zero", &[], lam(&[hw], self.absurd(hw), self.span)),
                self.arm("Succ", &[ll], lam(&[hw], next, self.span)),
            ],
        );
        let mut zero_b: Vec<String> = vec![w.into()];
        zero_b.extend(Self::names(&self.params));
        zero_b.extend(hs.iter().cloned());
        zero_b.push(hz.into());
        zero_b.extend(hps.iter().cloned());
        let mut succ_b = zero_b.clone();
        zero_b.push(hw.into());
        let elim = self.mtch(
            self.v(z),
            Some(lam(&["__dec_zz"], ty_lit(outer_ty(self.v("__dec_zz")), self.span), self.span)),
            vec![
                self.arm("Zero", &[], self.lam_s(&zero_b, self.absurd(hz))),
                self.arm("Succ", &[kk, ihz], self.lam_s(&succ_b, inner)),
            ],
        );
        succ_b.clear();
        let mut args = vec![self.v(w)];
        args.extend(ys.iter().cloned());
        args.extend(hs.iter().map(|x| self.v(x)));
        args.push(self.v(hz));
        args.extend(hps.iter().map(|x| self.v(x)));
        args.push(self.v(hw));
        self.theorem(rel_name(&self.decl.name, i), ps, result, self.app(elim, args))
    }

    /// `f#rec_i(prefix, z)`, the recursor at a bound applied to nothing more.
    fn rec_at_partial(&self, i: usize, prefix: Vec<Expr>, z: Expr) -> Expr {
        let mut args = prefix;
        args.push(z);
        self.app(self.cref(&super::lex_rec_name(&self.decl.name, i)), args)
    }

    /// `f#irr_i(x̄, ȳ, l̄, o, d) : f#lexcall_i(canonical bounds at x̄, …, ȳ, l̄, o, d) = f(ȳ)`.
    fn irr(&self, i: usize) -> Decl {
        let n = self.n();
        let xv = self.vars(&self.params);
        let ax = self.at(&xv);
        let yr = self.renamed("__dec_y_");
        let yv = self.vars(&yr);
        let ay = self.at(&yv);
        let mut ps = self.params.clone();
        ps.extend(yr.iter().cloned());
        let ls: Vec<String> = (1..i).map(l).collect();
        ps.extend((1..i).map(|j| param(&l(j), self.lt(ay[j - 1].clone(), succ(ax[j - 1].clone(), self.span)), self.span)));
        ps.push(param("__dec_o", lex_ty(&ay[i - 1..], &ax[i - 1..], self.span), self.span));
        if i < n {
            ps.push(param("__dec_d", self.dec_ty(ay[i - 1].clone(), ax[i - 1].clone()), self.span));
        }
        let lv: Vec<Expr> = ls.iter().map(|x| self.v(x)).collect();
        let lhs = |d: Option<Expr>| {
            let mut args = self.canon(&xv, n);
            args.extend(ax.iter().cloned());
            args.extend(self.lss(&ax));
            args.extend(yv.iter().cloned());
            args.extend(lv.iter().cloned());
            args.push(self.v("__dec_o"));
            args.extend(d);
            self.app(self.cref(&lexcall_name(&self.decl.name, i)), args)
        };
        let explicit = self.decl.params.iter().any(|p| p.implicit);
        let rhs = Expr {
            kind: ExprKind::App { head: Box::new(self.cref(&self.decl.name)), args: yv.clone(), named: Vec::new(), explicit, goal_oriented: false },
            span: self.span,
        };
        let stmt = |d: Option<Expr>| eq_ty(lhs(d), rhs.clone(), self.span);
        // `E^{xy}_j`: the ihs at `x̄`'s bounds and at `ȳ`'s agree (`f#rel_j`).
        let exy = |upto: usize| -> Vec<Expr> {
            let mut out: Vec<Expr> = Vec::new();
            for j in 1..=upto {
                let y2 = self.renamed(&format!("__dec_e{j}_"));
                let ss: Vec<String> = (1..=j).map(|m| format!("__dec_s{j}_{m}")).collect();
                let sps: Vec<String> = (1..=j).map(|m| format!("__dec_sp{j}_{m}")).collect();
                let mut binders = Self::names(&y2);
                binders.extend(ss.iter().cloned());
                binders.extend(sps.iter().cloned());
                let mut args = self.canon(&xv, j - 1);
                args.extend(self.canon(&yv, j - 1));
                args.extend(out.iter().cloned());
                args.push(ax[j - 1].clone());
                args.push(ay[j - 1].clone());
                args.extend(self.vars(&y2));
                args.extend(ss.iter().map(|x| self.v(x)));
                args.extend(sps.iter().map(|x| self.v(x)));
                out.push(self.lam_s(&binders, self.app(self.cref(&rel_name(&self.decl.name, j)), args)));
            }
            out
        };
        let rel_call = |lt: Expr| {
            let q = self.le_trans(succ(ay[i - 1].clone(), self.span), ax[i - 1].clone(), ax[i - 1].clone(), lt, self.lt_succ_self(ax[i - 1].clone()));
            let mut args = self.canon(&xv, i - 1);
            args.extend(self.canon(&yv, i - 1));
            args.extend(exy(i - 1));
            args.push(ax[i - 1].clone());
            args.push(succ(ay[i - 1].clone(), self.span));
            args.extend(yv.iter().cloned());
            args.extend(lv.iter().cloned());
            args.push(q);
            args.extend(self.lss(&ay[..i - 1]));
            args.push(self.lt_succ_self(ay[i - 1].clone()));
            self.app(self.cref(&rel_name(&self.decl.name, i)), args)
        };
        let (result, body) = if i == n {
            (stmt(None), rel_call(self.v("__dec_o")))
        } else {
            let no = self.rest_then(i, &ay, &ax, self.v("__dec_o"), "__dec_nl", |left, right| {
                let mut args = xv.clone();
                args.extend(yv.iter().cloned());
                args.extend(lv.iter().cloned());
                args.push(self.le_trans(ay[i - 1].clone(), ax[i - 1].clone(), ax[i - 1].clone(), left, self.lt_succ_self(ax[i - 1].clone())));
                args.push(right);
                if i + 1 < n {
                    args.push(self.le_dec(ay[i].clone(), ax[i].clone()));
                }
                self.app(self.cref(&irr_name(&self.decl.name, i + 1)), args)
            });
            let motive = lam(&["__dec_dd"], ty_lit(stmt(Some(self.v("__dec_dd"))), self.span), self.span);
            (
                stmt(Some(self.v("__dec_d"))),
                self.mtch(self.v("__dec_d"), Some(motive), vec![self.arm("Inl", &["__dec_lt"], rel_call(self.v("__dec_lt"))), self.arm("Inr", &["__dec_nl"], no)]),
            )
        };
        self.theorem(irr_name(&self.decl.name, i), ps, result, body)
    }
}

/// Each self-call argument that holds a self-call, bound by a `let` first:
/// `ack(k, ack(Succ(k), j))` is `{ let __dec_nest1: Nat = ack(Succ(k), j); ack(k, __dec_nest1) }`
/// (§9). The outer call's obligation then names a variable, which a lifted
/// obligation quantifies, and never the inner call's rewriting; the unfolding
/// walk takes a `let` around a call as it is.
pub(crate) fn hoist_nested_calls(decl: &Decl, name: &str) -> Decl {
    let mut out = decl.clone();
    let mut n = 0usize;
    for s in out.body.stmts.iter_mut() {
        if let Stmt::Let { expr, .. } = s {
            hoist(expr, name, &mut n, &decl.params);
        }
    }
    hoist(&mut out.body.result, name, &mut n, &decl.params);
    out
}

fn is_call_of(e: &Expr, name: &str) -> bool {
    let ExprKind::App { head, .. } = &e.kind else { return false };
    let callee = match &head.kind {
        ExprKind::TyApp { head, .. } => &head.kind,
        other => other,
    };
    matches!(callee, ExprKind::Var(v) if v == name)
}

fn calls(e: &Expr, name: &str) -> bool {
    let mut found = false;
    crate::surface::walk_expr(e, &mut |x| found |= is_call_of(x, name));
    found
}

fn hoist(e: &mut Expr, name: &str, n: &mut usize, params: &[Param]) {
    crate::alpha::walk_expr_mut(e, &mut |x| {
        let span = x.span;
        let nested = matches!(&x.kind, ExprKind::App { args, .. } if is_call_of(x, name) && args.iter().any(|a| calls(a, name)));
        if !nested {
            return false;
        }
        let mut call = x.clone();
        let mut stmts = Vec::new();
        if let ExprKind::App { args, .. } = &mut call.kind {
            for (pos, a) in args.iter_mut().enumerate() {
                if !calls(a, name) {
                    continue;
                }
                hoist(a, name, n, params);
                *n += 1;
                let v = format!("__dec_nest{n}");
                // The parameter's type where it names no other parameter, so
                // a lifted obligation can quantify the `let`.
                let ty = params
                    .iter()
                    .filter(|p| !p.implicit)
                    .nth(pos)
                    .map(|p| p.ty.clone())
                    .filter(|t| !params.iter().any(|q| super::mentions_ty(t, &q.name)));
                stmts.push(Stmt::Let { name: v.clone(), ty, expr: a.clone(), span, opaque: false });
                *a = var(&v, span);
            }
        }
        *x = Expr { kind: ExprKind::Block(Box::new(Block { stmts, result: Box::new(call), ons: Vec::new(), span })), span };
        true
    });
}
