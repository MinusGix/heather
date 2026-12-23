//! Cold path. Surface arguments still go through the arena elaborator.
//! Only solved terms and rigid header universes cross the producer boundary.
use super::{Elab, Error, Result, GAS, Index, X, k, s, natural, E as Local};
use k::{Expr as E, Node::*, Kind, LevelExpr as L};
use s::{Arg, Node};
use heather_k1_tactics::{CalcRel, CalcStep, NatLemmas, ProofError, RwStep, Simp};
use heather_k1_omega::OmegaError;
mod algebra;
mod bv;
pub(super) mod facts;
pub(super) mod grind;
mod carrier;
mod linear;
mod read;

pub(super) fn err(message: impl Into<String>) -> Box<Error> {
    Box::new(Error { message: message.into(), .."tactic failed".into() })
}
fn var(i: usize) -> E { Var(i as u32).expr() }
pub(super) fn bind(dom: &[E], body: E, lambda: bool) -> E {
    let ctor = if lambda { Lam } else { Pi };
    dom.iter().rev().fold(body, |b, a| ctor(a.clone(), b).expr())
}
pub(super) fn constant(e: &E) -> Option<u32> {
    if let Const(i, _) = **e.spine().0 { Some(i) } else { None }
}

pub(super) fn is_tactic(name: &str) -> bool {
    matches!(name, "decide" | "bv_decide" | "grind" | "abel" | "ring" | "linarith" | "calc" | "linarith_chain" | "expose" | "unfold_eq" | "ext_pi" | "ext_sigma"
        | "omega" | "le_unique" | "cutsat" | "rw" | "rw_then" | "rewrite" | "simp" | "finite_cases" | "rewrite_exact"
        | "frame" | "chain_eq" | "congr_args" | "nat_ring" | "defer" | "apply" | "read")
}

impl Elab<'_, '_> {
    #[cold]
    pub(super) fn by_call(&mut self, name: &str, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        if let Some(producer) = self.module.producers.get(name) {
            return self.produce(producer.as_ref(), args, goal, d);
        }
        if let Some(&(kind, id)) = self.module.registrations.tactics.get(name) {
            self.module.reads.borrow_mut().record_table("tactic");
            return self.produce(&super::hooks::Imported(kind, id), args, goal, d);
        }
        match name {
            "defer" => return self.defer_goal(args, goal),
            "apply" => return self.apply_tactic(args, goal, d),
            "bv_decide" => return self.bv_decide(args, goal, d),
            "read" => return self.read(args, goal, d),
            _ => {}
        }
        if !self.module.tactics.as_ref().is_some_and(|s| s.dispatching) {
            return Err(err("tactic needs a synchronized kernel context"))
        }
        self.resolve()?;
        let proof = self.tactic(name, goal, args, d)?;
        self.a.proof(self.module, &proof, &mut Default::default(), d)
    }

    #[cold]
    pub(super) fn by(&mut self, block: Index, goal: Local, d: usize) -> Result<Local> {
        let call = match &self.ast[block].kind {
            X::Block(stmts, Some(call)) if stmts.is_empty() => *call,
            _ => block,
        };
        let (h,args) = match &self.ast[call].kind {
            X::Call(h,args) => (*h,args.as_slice()),
            X::Path(_) => (call,&[][..]),
            _ => return Err(err("expected one tactic call in by block")),
        };
        let X::Path(p) = &self.ast[h].kind else { return Err(err("expected tactic name")) };
        let [n] = p.as_slice() else { return Err(err("expected one tactic call in by block")) };
        let name = self.ast[n.kind];
        if self.module.registrations.tactics.contains_key(name)
            && (self.local(n.kind).is_some() || self.lets.iter().any(|l| l.0 == Some(n.kind))) {
            return Err(err("registered tactic is shadowed"));
        }
        if self.module.producers.contains_key(name) && !self.unbound(h, name) {
            return Err(err("tactic producer is shadowed"));
        }
        // Ask the owning module to synchronize at a declaration boundary,
        // before elaborating any part of the arithmetic telescope.
        let res = self.by_call(name, args, goal, d);
        if matches!(name, "defer" | "apply" | "read") {
            res.map_err(|e| e.at(self.ast[call].span))
        } else {
            res
        }
    }

    #[cold]
    fn defer_goal(&mut self, args: &[Node<Arg>], expected: Local) -> Result<Local> {
        if let Some(arg) = args.first() {
            return Err(err("defer takes no arguments").at(arg.span));
        }
        Err(self.report_goal("deferred goal", expected))
    }

    fn report_goal(&mut self, label: &str, expected: Local) -> Box<Error> {
        let goal = self.format_local(expected, self.ctx.len());
        let ctx = self.format_context();
        err(if ctx.is_empty() {
            format!("{label}: {goal}\ncontext: (empty)")
        } else {
            format!("{label}: {goal}\ncontext:\n{ctx}")
        })
    }

    #[cold]
    pub(super) fn hole(&mut self, name: Option<s::SymId>, expected: Local) -> Box<Error> {
        let name = name.map_or_else(|| "_".into(), |n| format!("?{}", self.ast[n].trim_start_matches('?')));
        self.report_goal(&format!("unsolved hole `{name}`\ngoal"), expected)
    }

    #[cold]
    pub(super) fn mismatch(&mut self, mut e: Box<Error>, expected: Local, found: Local) -> Box<Error> {
        if e.message == "type mismatch" && self.module.demand.is_none() {
            let n = self.ctx.len();
            let found = self.a.beta(found).unwrap_or(found);
            e.shown = Some(format!("type mismatch\nexpected: {}\n   found: {}",
                self.format_local(expected, n), self.format_local(found, n)).into());
        }
        e
    }

    #[cold]
    pub(super) fn unequal(&mut self, goal: Local, x: Local, y: Local, d: usize) -> Box<Error> {
        let n = self.ctx.len();
        let mut e: Box<Error> = "type mismatch".into();
        let mut text = format!("`Refl()` proves an equality only when both sides compute to the same value\n goal: {}",
            self.format_local(goal, n));
        let mut values = vec![];
        for (side, term) in [(" left", x), ("right", y)] {
            values.push(self.computed(term, d).map(|v| format!("\n{side}: {v}")));
        }
        if let [Some(l), Some(r)] = &values[..] { text += l; text += r }
        let sealed = [x, y].into_iter().any(|t| {
            matches!(self.a.head_args(t).0, super::solve::Node::Global(id, _) if self.arith_op(id) == Some("*"))
        });
        if sealed { text += "\nNat `*` does not compute here. Use `by ring`, or `by omega` for literals" }
        e.shown = Some(text.into());
        e
    }

    // The value of a closed Nat, or a head normal form that is no longer than
    // its source. A stuck recursor would only show the encoding.
    fn computed(&mut self, mut t: Local, d: usize) -> Option<String> {
        use super::solve::Node as S;
        for n in 0..=10_000 {
            t = self.a.whnf(self.module, t, d).ok()?;
            match self.a.get(t) {
                S::Succ(x) => t = x,
                S::Zero => return Some(n.to_string()),
                k @ (S::Lit(_) | S::Big(_)) => {
                    use k1_arena::nat;
                    let n = if n == 0 { vec![] } else { vec![n] };
                    return Some(nat::decimal(&nat::add(&n, &self.a.words(k)?)));
                }
                _ if n > 0 => return None,
                _ => {
                    let text = self.format_local(t, self.ctx.len());
                    return (!text.contains(['…', '#'])).then_some(text);
                }
            }
        }
        None
    }

    #[cold]
    fn apply_tactic(&mut self, args: &[Node<Arg>], expected: Local, d: usize) -> Result<Local> {
        if let Some(a) = args.iter().find(|a| a.kind.name.is_some()) {
            return Err(err("expected positional argument").at(a.span));
        }
        let Some((lemma_arg, rest_args)) = args.split_first() else {
            return Err(err("expected apply(lemma, args...)"));
        };
        let mark = self.a.mark();
        let pending_len = self.pending.len();
        let inferred_len = self.inferred.len();
        let result = self.apply_inner(lemma_arg, rest_args, expected, d, &mark);
        if result.is_err() {
            self.pending.truncate(pending_len);
            self.inferred.truncate(inferred_len);
            self.a.rollback(mark);
        }
        result
    }

    fn apply_inner(
        &mut self,
        lemma_arg: &Node<Arg>,
        rest_args: &[Node<Arg>],
        expected: Local,
        d: usize,
        mark: &super::solve::Mark,
    ) -> Result<Local> {
        use super::solve::Node as S;
        use super::Mode;
        let (mut term, mut ty) = self.infer(lemma_arg.kind.value, d)?;
        let explicit_head = matches!(self.ast[lemma_arg.kind.value].kind, X::Unary(s::Unary::Explicit, _));
        let (head, spine) = self.a.head_args(term);
        let modes = match head {
            S::Global(id, _) => self.module.modes.get(&id).map_or(&[][..], Vec::as_slice),
            _ => &[][..],
        };
        let mut param_idx = spine.len();
        let mut implicit_holes: Vec<(Local, Local)> = Vec::new();
        let mut inputs = rest_args.iter().peekable();
        while inputs.peek().is_some() {
            let mode = if explicit_head {
                Mode::Explicit
            } else {
                modes.get(param_idx).map_or(Mode::Explicit, |p| p.mode)
            };
            let wh = self.a.whnf(self.module, ty, d)?;
            let S::Pi(dom, cod) = self.a.get(wh) else {
                return Err(err("too many arguments in apply").at(inputs.next().unwrap().span));
            };
            let arg = match mode {
                Mode::Implicit => {
                    let h = self.implicit(dom)?;
                    self.a.locate_last_meta(lemma_arg.span);
                    implicit_holes.push((h, dom));
                    h
                }
                Mode::Inst => self.defer(dom)?,
                _ => {
                    let input = inputs.next().unwrap();
                    self.check(input.kind.value, dom, d)?
                }
            };
            term = self.a.put(S::App(term, arg))?;
            ty = self.a.sub(cod, arg)?;
            param_idx += 1;
        }
        let mut premises: Vec<(Local, Local)> = Vec::new();
        loop {
            let attempt_mark = self.a.mark();
            match self.a.attempt(self.module, ty, expected, true) {
                Ok(()) => break,
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => self.a.rollback(attempt_mark),
            }
            let wh = self.a.whnf(self.module, ty, d)?;
            let S::Pi(dom, cod) = self.a.get(wh) else {
                let got = self.format_local(ty, self.ctx.len());
                let want = self.format_local(expected, self.ctx.len());
                return Err(err(format!("apply: result type `{got}` does not match goal `{want}`")));
            };
            let mode = if explicit_head {
                Mode::Explicit
            } else {
                modes.get(param_idx).map_or(Mode::Explicit, |p| p.mode)
            };
            let hole = match mode {
                Mode::Implicit => {
                    let h = self.implicit(dom)?;
                    self.a.locate_last_meta(lemma_arg.span);
                    implicit_holes.push((h, dom));
                    h
                }
                Mode::Inst => self.defer(dom)?,
                _ => {
                    let h = self.a.fresh(self.ctx, dom)?;
                    premises.push((h, dom));
                    h
                }
            };
            term = self.a.put(S::App(term, hole))?;
            ty = self.a.sub(cod, hole)?;
            param_idx += 1;
        }
        let mut unsolved = Vec::new();
        for &(hole, dom) in &premises {
            if !self.a.is_solved(hole) {
                unsolved.push(self.format_local(dom, self.ctx.len()));
            }
        }
        if !unsolved.is_empty() {
            let mut msg = if unsolved.len() == 1 {
                format!("apply: unsolved subgoal:\n  {}", unsolved[0])
            } else {
                let lines = unsolved.iter().enumerate()
                    .map(|(i, s)| format!("  {}. {s}", i + 1))
                    .collect::<Vec<_>>()
                    .join("\n");
                format!("apply: {} unsolved subgoals:\n{lines}", unsolved.len())
            };
            let ctx = self.format_context();
            if !ctx.is_empty() {
                msg.push_str(&format!("\ncontext:\n{ctx}"));
            }
            return Err(err(msg));
        }
        self.resolve()?;
        let mut unsolved_implicits = Vec::new();
        for &(hole, dom) in &implicit_holes {
            if !self.a.is_solved(hole) {
                unsolved_implicits.push(self.format_local(dom, self.ctx.len()));
            }
        }
        if !unsolved_implicits.is_empty() {
            let lines = unsolved_implicits.iter()
                .map(|s| format!("  {s}"))
                .collect::<Vec<_>>()
                .join("\n");
            return Err(err(format!("apply: unsolved implicit argument(s):\n{lines}")));
        }
        if !self.a.solved_since(mark) {
            return Err(err("apply: unsolved implicit argument"));
        }
        Ok(term)
    }

    /// The orders of `Nat`, `<=` and `<`.
    fn orders(&self) -> Vec<u32> {
        let Some(state) = &self.module.tactics else { return vec![] };
        let (order, omega) = (state.order.iter().flat_map(|o| [o.ops[2], o.ops[3]]), state.omega.iter().flat_map(|o| [o.le, o.lt]));
        order.chain(omega).collect()
    }

    fn arith_op(&self, id: u32) -> Option<&'static str> {
        let state = self.module.tactics.as_ref()?;
        if let Some(o) = &state.order
            && let Some(i) = o.ops.iter().position(|&op| op == id)
        {
            return Some(["+", "*", "<=", "<"][i]);
        }
        if let Some(o) = &state.omega
            && let Some(i) = [o.add, o.mul, o.le, o.lt].iter().position(|&op| op == id)
        {
            return Some(["+", "*", "<=", "<"][i]);
        }
        None
    }

    fn format_context(&mut self) -> String {
        let mut lines = Vec::new();
        for idx in 0..self.ctx.len() {
            let Some(sym) = self.ctx[idx].0 else { continue };
            if self.ctx[idx + 1..].iter().any(|x| x.0 == Some(sym)) || self.visible(sym).is_some() {
                continue;
            }
            let ty = self.ctx[idx].1;
            let ty_s = self.format_local(ty, idx);
            lines.push(format!("  {}: {ty_s}", self.ast[sym]));
        }
        for id in 0..self.lets.len() {
            let Some(sym) = self.lets[id].0 else { continue };
            if self.visible(sym) != Some(id) {
                continue;
            }
            let depth = self.lets[id].1;
            let ty = self.lets[id].3;
            let ty_s = self.format_local(ty, depth);
            lines.push(format!("  {}: {ty_s}", self.ast[sym]));
        }
        lines.join("\n")
    }

    pub(super) fn format_local(&mut self, t: Local, base_ctx_len: usize) -> String { self.format_named(t, base_ctx_len, &|_| None) }

    /// `names` gives the name of a variable of the context, counted from the
    /// innermost, before the source is asked for one.
    fn format_named(&mut self, t: Local, base_ctx_len: usize, names: &dyn Fn(usize) -> Option<String>) -> String {
        use super::solve::Node as S;
        fn render(
            el: &mut Elab<'_, '_>,
            names: &dyn Fn(usize) -> Option<String>,
            t: Local,
            base_ctx_len: usize,
            binders: u32,
            level: u8,
            budget: &mut usize,
        ) -> String {
            let infix = |own: u8, text: String| if own < level { format!("({text})") } else { text };
            if *budget == 0 {
                return "…".into();
            }
            *budget -= 1;
            match el.a.get(t) {
                S::Var(i) => {
                    if i < binders {
                        format!("x{}", binders - 1 - i)
                    } else {
                        let outer = (i - binders) as usize;
                        if let Some(name) = names(outer) { name } else if outer < base_ctx_len {
                            el.ctx[base_ctx_len - 1 - outer]
                                .0
                                .map_or_else(|| format!("@{i}"), |n| el.ast[n].to_string())
                        } else {
                            format!("@{i}")
                        }
                    }
                }
                S::Nat => "Nat".into(),
                S::Zero => "0".into(),
                n @ (S::Lit(_) | S::Big(_)) => k1_arena::nat::decimal(&el.a.words(n).unwrap()),
                S::Succ(x) => format!("Succ({})", render(el, names, x, base_ctx_len, binders, 0, budget)),
                S::Sort(_) => "Sort".into(),
                S::Unit(_) => "Unit".into(),
                S::Triv(_) => "()".into(),
                S::Empty(_) => "Empty".into(),
                S::SEmpty(_) => "SEmpty".into(),
                S::Meta(m) => format!("?{}", m.index()),
                S::Global(id, _) => el.module.display_name(id).unwrap_or_else(|| format!("#{id}")),
                S::Rec(id, _) => format!("rec#{id}"),
                S::Id(_, x, y) => {
                    let l = render(el, names, x, base_ctx_len, binders, 2, budget);
                    let r = render(el, names, y, base_ctx_len, binders, 2, budget);
                    infix(1, format!("{l} == {r}"))
                }
                S::SEq(_, x, y) => {
                    let l = render(el, names, x, base_ctx_len, binders, 2, budget);
                    let r = render(el, names, y, base_ctx_len, binders, 2, budget);
                    infix(1, format!("{l} === {r}"))
                }
                S::Pi(dom, cod) => {
                    let dep = el.a.depends_on(cod, 0, 0).unwrap_or(false);
                    let dom_s = render(el, names, dom, base_ctx_len, binders, u8::from(!dep), budget);
                    if dep {
                        let cod_s = render(el, names, cod, base_ctx_len, binders + 1, 0, budget);
                        infix(0, format!("(x{binders}: {dom_s}) -> {cod_s}"))
                    } else {
                        let cod_s = render(el, names, cod, base_ctx_len, binders + 1, 0, budget);
                        infix(0, format!("{dom_s} -> {cod_s}"))
                    }
                }
                S::Sigma(a, b) => {
                    let a_s = render(el, names, a, base_ctx_len, binders, 0, budget);
                    let b_s = render(el, names, b, base_ctx_len, binders + 1, 0, budget);
                    format!("Sigma({a_s}, {b_s})")
                }
                S::Pair(_, a, b) => {
                    let a_s = render(el, names, a, base_ctx_len, binders, 0, budget);
                    let b_s = render(el, names, b, base_ctx_len, binders, 0, budget);
                    format!("({a_s}, {b_s})")
                }
                S::Fst(p) => format!("{}.fst", render(el, names, p, base_ctx_len, binders, 5, budget)),
                S::Snd(p) => format!("{}.snd", render(el, names, p, base_ctx_len, binders, 5, budget)),
                S::Squash(a) => format!("Squash({})", render(el, names, a, base_ctx_len, binders, 0, budget)),
                S::Lam(..) => "λ…".into(),
                S::ElimNat(..) => "ElimNat(…)".into(),
                S::App(..) => {
                    let (h, args) = el.a.head_args(t);
                    if let [x, y] = args.as_slice()
                        && let S::Global(id, _) = h
                        && let Some(op) = el.arith_op(id)
                    {
                        let own = operator_level(op);
                        let l = render(el, names, *x, base_ctx_len, binders, own.max(2), budget);
                        let r = render(el, names, *y, base_ctx_len, binders, own + 1, budget);
                        return infix(own, format!("{l} {op} {r}"));
                    }
                    if let S::Global(id, _) = h
                        && let Some(&(of, _)) = el.module.observations.get(&id)
                        && el.module.families[&of].eta
                    {
                        let at = el.module.modes.get(&of).map_or(0, Vec::len);
                        let field = el.module.families[&of].projections.get((id - of - 2) as usize).cloned();
                        if let (Some(x), Some(field)) = (args.get(at), field) {
                            let x = render(el, names, *x, base_ctx_len, binders, 5, budget);
                            let rest: Vec<_> = args[at + 1..].iter().map(|&a| render(el, names, a, base_ctx_len, binders, 0, budget)).collect();
                            let field = field.rsplit("::").next().unwrap();
                            return if rest.is_empty() { format!("{x}.{field}") } else { format!("{x}.{field}({})", rest.join(", ")) };
                        }
                    }
                    let head = match h {
                        S::Global(id, _) => el.module.display_name(id).unwrap_or_else(|| format!("#{id}")),
                        S::Rec(id, _) => format!("rec#{id}"),
                        S::Var(i) => {
                            if i < binders {
                                format!("x{}", binders - 1 - i)
                            } else {
                                let outer = (i - binders) as usize;
                                if let Some(name) = names(outer) { name } else if outer < base_ctx_len {
                                    el.ctx[base_ctx_len - 1 - outer]
                                        .0
                                        .map_or_else(|| format!("@{i}"), |n| el.ast[n].to_string())
                                } else {
                                    format!("@{i}")
                                }
                            }
                        }
                        S::Meta(m) => format!("?{}", m.index()),
                        _ => "…".into(),
                    };
                    let mut parts = Vec::new();
                    for a in args {
                        if *budget == 0 {
                            parts.push("…".into());
                            break;
                        }
                        parts.push(render(el, names, a, base_ctx_len, binders, 0, budget));
                    }
                    format!("{head}({})", parts.join(", "))
                }
                _ => "…".into(),
            }
        }
        let z = self.a.zonk(t).unwrap_or(t);
        let mut out = render(self, names, z, base_ctx_len, 0, 0, &mut 32);
        if out.len() > 160 {
            out.truncate(out.floor_char_boundary(160));
            out.push('…');
        }
        out
    }

    fn state(&self) -> &super::omega::State { self.module.tactics.as_ref().unwrap() }

    pub(super) fn kernel_term(&mut self, t: Local) -> Result<E> {
        let x = self.a.zonk(t)?;
        self.a.kernel_expr(x, &mut Default::default(), 0)
    }

    // Producers may discard any input. Check deferred conversions (notably
    // Refl endpoints) before dispatch, under the locals used by term or type.
    fn checked_argument(&mut self, i: Index, x: Local, ty: Local) -> Result<(E,E)> {
        self.resolve()?;
        let term = self.kernel_term(x)?;
        let ty = self.kernel_term(ty)?;
        let (ctx, levels) = self.tactic_ctx(&ty, std::slice::from_ref(&term))?;
        let candidate = k::Decl::Def {
            univ_params: levels, ty: bind(&ctx, ty.clone(), false),
            body: bind(&ctx, term.clone(), true), reducible: false,
        };
        let k::Decl::Def { ty: stated, body, .. } = &candidate else { unreachable!() };
        if self.state().env.infer(levels, body, heather_k1_tactics::CHECK).is_ok_and(|t| t == *stated) { return Ok((term, ty)) }
        heather_k1_tactics::settled(self.state().env.check_decl(&candidate, heather_k1_tactics::CHECK))
            .map_err(|e| Box::<Error>::from(e).at(self.ast[i].span))?;
        Ok((term, ty))
    }

    pub(super) fn rule(&mut self, i: Index, d: usize) -> Result<(E,E)> {
        let (x,t) = self.infer(i,d)?;
        let (term, ty) = self.checked_argument(i, x, t)?;
        // A local proof says what its `have` says, not what its value does.
        let named = matches!(&self.ast[i].kind, X::Path(p) if p.len() == 1 && self.visible(p[0].kind).is_some());
        if named && !matches!(*term, Var(_)) { return Ok((Lam(ty.clone(), var(0)).expr().app(term), ty)) }
        Ok((term, ty))
    }

    pub(super) fn domains(&mut self) -> Result<Vec<E>> {
        (0..self.ctx.len()).map(|i| self.kernel_term(self.ctx[i].1)).collect()
    }

    fn tactic_ctx(&mut self, goal: &E, proofs: &[E]) -> Result<(Vec<E>,u16)> {
        let domains = self.domains()?;
        Ok((context(goal, proofs, &domains)?, self.a.levels.tactic_params()))
    }

    fn beta(&self, t: &E, arithmetic: bool, domains: &[E]) -> Result<E> {
        let state = self.state();
        let mut fuel = k::Fuel::new(GAS);
        let mut args = vec![];
        let mut head = t.clone();
        loop {
            fuel.tick()?;
            match &*head {
                App(f,x) => { args.push(x.clone()); head = f.clone(); }
                Lam(_,b) if !args.is_empty() => head = fuel.sub(b,&args.pop().unwrap())?,
                Const(id,ls) if arithmetic => {
                    if state.omega.as_ref().is_some_and(|o| [o.add,o.mul,o.lt,o.le].contains(id))
                        || state.order.as_ref().is_some_and(|o| o.ops.contains(id)) { break }
                    let Kind::Def(body) = &state.env.decl(*id)?.kind else { break };
                    head = fuel.levels(body,ls)?;
                }
                _ => break,
            }
        }
        let reduce = arithmetic && (matches!(*head,ElimNat(..) | Fst(_) | Snd(_) | J(..))
            || matches!(&*head,Const(i,_) if self.module.recursors.contains_key(i)));
        let term = head.apps(args.into_iter().rev());
        if reduce {
            state.env.whnf_in(self.a.levels.tactic_params(), domains, &term, GAS).map_err(Into::into)
        } else { Ok(term) }
    }
    fn tactic(&mut self, name: &str, expected: Local, args: &[Node<Arg>], d: usize) -> Result<E> {
        let surface_calc = name == "calc"
            && args.len() >= 3
            && (args.len() - 1).is_multiple_of(2)
            && args[0].kind.name.is_none()
            && args[1..].as_chunks::<2>().0.iter().all(|[r, p]| r.kind.name.is_some() && p.kind.name.is_none());
        if !surface_calc && let Some(a) = args.iter().find(|a|a.kind.name.is_some()) {
            return Err(err("expected positional argument").at(a.span))
        }
        if name == "abel" && !args.is_empty() {
            return Err(err("abel takes no arguments").at(args[0].span));
        }
        if name == "linarith" && args.is_empty() && let Some(proof) = self.generic_linarith(expected)? {
            return Ok(proof);
        }
        // Preserve the existing constructor and setoid views before
        // attempting normalization with an identity-based dictionary.
        if matches!(name, "abel" | "omega" | "linarith" | "ring" | "le_unique" | "cutsat")
            && let Some(proof) = self.carrier_proof(name, expected, args, d)? {
            return Ok(proof);
        }
        if args.is_empty() && matches!(name, "abel" | "ring")
            && let Some(proof) = self.generic_algebra(name, expected)? {
            return Ok(proof);
        }
        if name == "decide" {
            if !args.is_empty() { return Err(err("decide takes no arguments")) }
            let goal = self.kernel_term(expected)?;
            let ctx = self.domains()?;
            let simp = Simp::in_context(&self.state().env, self.a.levels.tactic_params(), &ctx);
            return simp.decide(&goal).map_err(|e| err(format!("decide failed: false or unsupported goal ({e:?})")));
        }
        if name == "grind" {
            return self.grind(expected, args);
        }
        if matches!(name,"calc"|"linarith_chain"|"linarith") {
            return self.calculation(name,expected,args,d)
        }
        // Fold names denote declarations, without implicit argument insertion.
        let mut folds = vec![];
        let args = match name {
            "expose"|"unfold_eq" => {
                let Some((first,rest)) = args.split_first() else { return Err(err("expected fold names")) };
                let xs = match &self.ast[first.kind.value].kind {
                    X::Tuple(xs) if !xs.is_empty() => xs.as_slice(),
                    _ => std::slice::from_ref(&first.kind.value),
                };
                for &x in xs {
                    let id = if let X::Path(p) = &self.ast[x].kind { self.module.lookup(&p.iter().map(|n|self.ast[n.kind]).collect::<Vec<_>>().join("::")) } else { None }
                        .filter(|&id|matches!(self.state().env.decl(id).map(|d|&d.kind),Ok(Kind::Def(_))))
                        .ok_or_else(||err("expected reducible definition").at(self.ast[x].span))?;
                    folds.push(id);
                }
                if name=="unfold_eq" && !rest.is_empty() {
                    return Err(err("expected unfold_eq(name) or unfold_eq((names...))").at(rest[0].span))
                }
                rest
            }
            "ext_pi"|"omega"|"ring" if !args.is_empty() =>
                return Err(err(format!("{name} takes no arguments")).at(args[0].span)),
            "ext_pi"|"ext_sigma"|"omega"|"ring"|"abel"|"rw"|"rw_then"|"rewrite"|
            "simp"|"finite_cases"|"rewrite_exact"|"frame"|"chain_eq"|"congr_args"|"nat_ring" => args,
            _ if self.module.registrations.ambiguous.contains(name) => return Err(err(format!(
                "tactic `{name}` is ambiguous: imported modules register it for different declarations"))),
            _ => return Err(err(format!("unknown tactic `{name}`"))),
        };
        let mut options = Vec::new();
        let mut types = Vec::new();
        let continuation = matches!(name,"rw_then"|"rewrite");
        let proofs = if name=="rw" || continuation {
            let (rules,body) = if continuation {
                let Some((body,rules)) = args.split_last().filter(|(_,rules)|!rules.is_empty()) else {
                    return Err(err(format!("expected {name}(rule, ..., body)")))
                };
                (rules,Some(body))
            } else { (args,None) };
            let mut proofs = Vec::new();
            for a in rules {
                let (mut rule,occ) = match &self.ast[a.kind.value].kind {
                    X::Tuple(xs) if xs.len()==2 => {
                        let n = &self.ast[xs[1]];
                        let X::Nat(i) = n.kind else { return Err(err("expected occurrence index").at(n.span)) };
                        (xs[0],Some(natural(self.ast[i]).map_err(|e|e.at(n.span))?.try_into().map_err(|_|err("bad occurrence index").at(n.span))?))
                    }
                    _ => (a.kind.value,None),
                };
                let reverse = if let X::Unary(s::Unary::Neg,p) = self.ast[rule].kind {
                    rule = p;
                    true
                } else { false };
                options.push((reverse,occ));
                let (proof, ty) = self.rule(rule,d)?;
                proofs.push(proof);
                types.push(ty);
            }
            if let Some(body) = body {
                let (proof, ty) = self.rule(body.kind.value,d)?;
                proofs.push(proof);
                types.push(ty);
            }
            proofs
        } else if matches!(name, "ring" | "abel") {
            let order = self.state().order.as_ref().ok_or_else(||err("missing Nat order"))?;
            if let Some(laws) = order.ring.get() { laws.clone() } else {
                let laws = ring_laws(order.ops)?;
                order.ring.get_or_init(|| laws).clone()
            }
        } else if name=="nat_ring" {
            self.ring_arguments(args,d)?
        } else {
            args.iter().map(|a|self.rule(a.kind.value,d).map(|p|p.0)).collect::<Result<Vec<_>>>()?
        };
        let goal = self.kernel_term(expected)?;
        if name=="omega" {
            // Numbers alone first. Then with what is known about other terms.
            if self.module.registrations.facts.is_empty() && !self.module.offers_facts() { return self.omega(&goal, &[]) }
            let domains = self.domains()?;
            if let Ok(proof) = self.omega_in(&domains, &goal, &[], true) { return Ok(proof) }
            return self.omega_facts(&goal)
        }
        // Match branches can leave the motive applied to a constructor.
        // Keep predicate applications intact for occurrence selection.
        let goal = if continuation { self.beta(&goal,false,&[])? }
            else if name!="frame" && !self.rat_goal(&goal) && !matches!(*goal,Id(..)) {
                let domains = self.domains()?;
                self.state().env.whnf_in(self.a.levels.tactic_params(),&domains,&goal,GAS)?
            } else { goal };
        if continuation && !self.lets.is_empty()
            && let Ok(term) = self.rewrite_with_locals(&goal, &options, &types, &proofs)
        {
            return Ok(term);
        }
        let (ctx,levels) = self.tactic_ctx(&goal,&proofs)?;
        let mut simp = Simp::in_context(&self.state().env,levels,&ctx);
        let mut steps = args;
        let result = match name {
            "chain_eq" => {
                let Some((start, pairs)) = proofs.split_first() else {
                    return Err(err("expected chain_eq(start, (next, proof), ...)"))
                };
                let Id(_,left,right) = &*goal else { return Err(err("chain_eq needs an equality")) };
                if !simp.convertible(left,start)? {
                    return Err(err(format!("chain_eq start expected {}, got {}",
                        self.tactic_term(left),self.tactic_term(start))).at(args[0].span))
                }
                steps = &args[1..];
                let mut paths = Vec::new();
                for (pair,arg) in pairs.iter().zip(steps) {
                    let Pair(_,x,p) = &**pair else {
                        return Err(err("expected (next, proof)").at(arg.span))
                    };
                    paths.push((x.clone(),p.clone()));
                }
                let proof = simp.chain_eq(start,&paths);
                let end = paths.last().map_or(start,|pair|&pair.0);
                if proof.is_ok() && !simp.convertible(right,end)? {
                    return Err(err(format!("chain_eq endpoint mismatch after step {}, expected {}, got {}",
                        paths.len(),self.tactic_term(right),self.tactic_term(end))).at(args[paths.len()].span))
                }
                proof
            }
            "congr_args" => {
                let Some((head,paths)) = proofs.split_first() else {
                    return Err(err("expected congr_args(head, proofs...)"))
                };
                let Id(_,x,y) = &*goal else { return Err(err("congr_args needs an equality")) };
                let (f,left) = x.spine();
                let (g,right) = y.spine();
                if head!=f || head!=g || left.len()!=right.len() {
                    return Err(err(format!("congr_args expected matching heads and arity, goal {} == {}",
                        self.tactic_term(x),self.tactic_term(y))).at(args[0].span))
                }
                let count = left.iter().zip(right).filter(|(a,b)| *a!=b).count();
                if paths.len()!=count {
                    let e = err(format!("congr_args expected {count} argument proofs, got {}",paths.len()));
                    return Err(if let Some(extra) = args.get(count+1) { e.at(extra.span) } else { e })
                }
                steps = &args[1..];
                simp.congr_args(&goal,paths)
            }
            "abel" => {
                let [add, _, add_zero, _, _, add_assoc, add_comm, ..] = proofs.as_slice() else {
                    unreachable!()
                };
                let laws = heather_k1_tactics::AlgebraLemmas {
                    add: add.clone(),
                    zero: Zero.expr(),
                    add_assoc: add_assoc.clone(),
                    add_comm: add_comm.clone(),
                    add_zero: add_zero.clone(),
                    group: None,
                    product: None,
                };
                simp.abel(&goal, &laws).map_err(ProofError::from)
            }
            "nat_ring"|"ring" => {
                let [add,mul,add_zero,zero_add,add_succ,add_assoc,add_comm,
                    mul_zero,mul_succ,mul_assoc,mul_comm,left_distrib] = proofs.as_slice() else {
                    unreachable!()
                };
                let laws = NatLemmas {
                    add: constant(add).unwrap(), mul: constant(mul).unwrap(),
                    add_zero: add_zero.clone(), zero_add: zero_add.clone(), add_succ: add_succ.clone(),
                    add_assoc: add_assoc.clone(), add_comm: add_comm.clone(), mul_zero: mul_zero.clone(),
                    mul_succ: mul_succ.clone(), mul_assoc: mul_assoc.clone(), mul_comm: mul_comm.clone(),
                    left_distrib: left_distrib.clone(),
                };
                if self.rat_goal(&goal) {
                    simp.rat_ring(&goal, self.rat_ids()?, &laws)
                } else {
                    simp.nat_ring(&goal,&laws)
                }.map_err(ProofError::from)
            }
            "finite_cases" => {
                let mut vars = vec![];
                for (p,a) in proofs.iter().zip(args) {
                    let Var(i) = **p else { return Err(err("expected local variable").at(a.span)) };
                    vars.push(i);
                }
                simp.finite_cases(&goal,&vars)
            }
            "frame" => {
                if proofs.len() < 3 {
                    return Err(err("expected frame(previous, weaken, results...)"))
                };
                steps = &args[2..];
                simp.frame(&goal,&proofs[2..],&proofs[0],&proofs[1])
            }
            "rw"|"rw_then"|"rewrite" => {
                let rules = proofs.iter().zip(options).map(|(proof,(reverse,occ))|
                    RwStep { proof:proof.clone(),reverse,occ }).collect::<Vec<_>>();
                if continuation { simp.rw_then(&goal,&rules,&proofs[rules.len()]) }
                else { simp.rw(&goal,&rules) }
            }
            "ext_pi" => simp.ext_pi(&goal).map_err(ProofError::from),
            "ext_sigma" => {
                let [first,second] = proofs.as_slice() else {
                    return Err(err("expected ext_sigma(first, second)"))
                };
                simp.ext_sigma(&goal,first,second).map_err(ProofError::from)
            }
            "unfold_eq" => {
                let Id(_,left,right) = &*goal else { return Err(err("unfold_eq needs an equality")) };
                simp.unfold_eq(left,&folds,folds.len()).map_err(ProofError::from).and_then(|(end,p)| {
                    if simp.convertible(&end,right)? { Ok(p) }
                    else { Err(ProofError::Endpoint { step:steps.len(),expected:end,actual:right.clone() }) }
                })
            }
            "rewrite_exact" => simp.rewrite_exact(&goal,&proofs),
            _ => {
                for (proof,arg) in proofs.iter().zip(args) {
                    simp.insert_proof(proof.clone()).map_err(|e|Box::<Error>::from(e).at(arg.span))?;
                }
                if name=="simp" { simp.simp_eq(&goal,64) }
                else { simp.expose(&goal,&folds,64) }.map_err(ProofError::from)
            }
        };
        result.map_err(|e| {
            let mut error = self.tactic_error(name,steps,&proofs,&goal,e);
            if matches!(name,"simp"|"expose"|"nat_ring"|"ring"|"abel") && let Id(_,x,y) = &*goal {
                let (a,b) = simp.residual().map_or((x,y),|(a,b)|(a,b));
                error.message.push_str(&format!(" ({} == {})",self.tactic_term(a),self.tactic_term(b)));
            }
            error
        })
    }
    // A local argument can expand to an entire omega derivation. Rewrite
    // under fresh hypotheses so the producer need not repeatedly infer
    // those proofs. If matching needs a concrete term, retry the ordinary path
    // (which also reports errors in the original context).
    fn rewrite_with_locals(&mut self, goal: &E, options: &[(bool, Option<usize>)],
        types: &[E], proofs: &[E]) -> Result<E> {
        let (mut ctx, levels) = self.tactic_ctx(goal, types)?;
        let mut fuel = k::Fuel::new(GAS);
        for (i, ty) in types.iter().enumerate() {
            ctx.push(fuel.shift(ty, i, 0)?);
        }
        let goal = fuel.shift(goal, types.len(), 0)?;
        let steps = options.iter().enumerate().map(|(i, &(reverse, occ))| RwStep {
            proof: var(options.len() - i), reverse, occ,
        }).collect::<Vec<_>>();
        let proof = Simp::in_context(&self.state().env, levels, &ctx)
            .rw_then(&goal, &steps, &var(0)).map_err(|_| err("abstract rewrite failed"))?;
        Ok(fuel.replace(&proof, proofs, 0, 0)?)
    }

    fn calculation(&mut self, name: &str, expected: Local, args: &[Node<Arg>], d: usize) -> Result<E> {

        let mut terms = vec![];
        let mut relations = vec![];
        let mut weights = vec![];
        let surface_calc = name == "calc"
            && args.len() >= 3
            && (args.len() - 1).is_multiple_of(2)
            && args[0].kind.name.is_none()
            && args[1..].as_chunks::<2>().0.iter().all(|[r, p]| r.kind.name.is_some() && p.kind.name.is_none());
        let steps = if name=="calc" {
            let (first,rest) = args.split_first().ok_or_else(||err("expected calc(start, steps...)"))?;
            terms.push(self.rule(first.kind.value,d)?.0);
            rest
        } else { args };
        let mut calculation = None;
        if name=="linarith" && args.is_empty() {
            let ops = self.state().order.as_ref().ok_or_else(||err("missing Nat order"))?.ops;
            let goal = self.kernel_term(expected)?;
            let (_, endpoints) = goal.spine();
            let mut path = vec![];
            let mut current = endpoints.first().cloned();
            let mut fuel = k::Fuel::new(GAS);
            // Try a calculation when the local bounds join, otherwise
            // combine them with unit weights in declaration order.
            for (i, ty) in self.domains()?.iter().enumerate() {
                let rel = match constant(ty) {
                    Some(id) if id==ops[2] => CalcRel::Le,
                    Some(id) if id==ops[3] => CalcRel::Lt,
                    _ if matches!(&**ty, Id(t,..) if matches!(**t,Nat)) => CalcRel::Eq,
                    _ => continue,
                };
                let index = self.ctx.len()-1-i;
                weights.push(1);
                terms.push(var(index));
                let ty = fuel.shift(ty,index+1,0)?;
                if let [lhs,rhs] = ty.spine().1.as_slice() && current.as_ref()==Some(lhs) {
                    path.push(CalcStep { rel, rhs:rhs.clone(), proof:var(index) });
                    current = Some(rhs.clone());
                }
            }
            if let [x,y] = endpoints.as_slice() {
                let strict = path.iter().any(|s| s.rel==CalcRel::Lt);
                if x==y && constant(&goal)==Some(ops[2]) {
                    weights = vec![1];
                    terms = vec![Refl(Nat.expr(),x.clone()).expr()];
                } else if !path.is_empty() && current.as_ref()==Some(y)
                    && constant(&goal)==Some(ops[2+usize::from(strict)]) {
                    calculation = Some((x.clone(),path));
                }
            }
        } else if surface_calc {
            for [rhs, proof] in steps.as_chunks::<2>().0 {
                let op = rhs.kind.name.unwrap();
                relations.push(match self.ast[op.kind] {
                    "=" | "==" => CalcRel::Eq,
                    "<=" | "≤" => CalcRel::Le,
                    "<" => CalcRel::Lt,
                    other => return Err(err(format!("unsupported calc relation `{other}` (expected =, ==, <= or <)")).at(op.span)),
                });
                terms.push(self.rule(rhs.kind.value, d)?.0);
                let (term, ty) = self.rule(proof.kind.value, d)?;
                self.check_calc_order(&ty).map_err(|e| e.at(proof.span))?;
                terms.push(term);
            }
        } else {
        for step in steps {
            let parts = match &self.ast[step.kind.value].kind {
                X::Tuple(xs) => xs.as_slice(),
                _ => &[],
            };
            let proof = match (name,parts) {
                ("calc",[rel,rhs,p]) => {
                    relations.push(match self.name(*rel) {
                        Some("Eq") => CalcRel::Eq,
                        Some("Le") => CalcRel::Le,
                        Some("Lt") => CalcRel::Lt,
                        _ => return Err(err("expected Eq, Le or Lt").at(self.ast[*rel].span)),
                    });
                    terms.push(self.rule(*rhs,d)?.0);
                    *p
                }
                ("calc",_) => return Err(err("expected (relation, next, proof)").at(step.span)),
                ("linarith",[]) if !matches!(self.ast[step.kind.value].kind, X::Tuple(_)) => {
                    weights.push(1);
                    step.kind.value
                }
                (_,[weight,p]) => {
                    let w = &self.ast[*weight];
                    let X::Nat(i) = w.kind else { return Err(err("expected Nat weight").at(w.span)) };
                    weights.push(natural(self.ast[i]).map_err(|e|e.at(w.span))?);
                    *p
                }
                _ => return Err(err("expected (weight, proof)").at(step.span)),
            };
            let (term,ty) = self.rule(proof,d)?;
            self.check_calc_order(&ty).map_err(|e|e.at(step.span))?;
            terms.push(term);
        }
        }
        let goal = self.kernel_term(expected)?;
        self.check_calc_order(&goal)?;
        let (ctx,levels) = self.tactic_ctx(&goal,&terms)?;
        let simp = Simp::in_context(&self.state().env,levels,&ctx);
        let order = &self.state().order.as_ref().ok_or_else(||err("missing Nat order"))?.laws;
        let proof = if name=="calc" {
            let path: Vec<_> = relations.into_iter().zip(terms[1..].as_chunks::<2>().0)
                .map(|(rel,[rhs,proof])|CalcStep { rel,rhs:rhs.clone(),proof:proof.clone() }).collect();
            simp.calc(order,&terms[0],&path)
        } else if let Some((start,path)) = calculation {
            simp.calc(order,&start,&path)
        } else {
            let bounds: Vec<_> = weights.into_iter().zip(terms.iter().cloned()).collect();
            simp.linarith_chain(order,&bounds)
        }.map_err(|e|self.tactic_error(name,steps,&terms,&goal,e))?;
        // The producer checks its computed conclusion. Also check it against
        // the caller's goal, even when this proof is an unused local binding.
        let mut actual = self.state().env.infer(levels,&bind(&ctx,proof.clone(),true),GAS)?;
        for _ in &ctx {
            let Pi(_,rest) = &*actual else { return Err(err("expected Pi")) };
            actual = rest.clone();
        }
        if !simp.convertible(&goal,&actual)? {
            let step = steps.len().saturating_sub(1);
            return Err(self.tactic_error(name,steps,&terms,&goal,
                ProofError::Endpoint { step,expected:goal.clone(),actual }))
        }
        Ok(proof)
    }
    // Check even unused laws at their source spans. Operations are closed
    // constants, so their applications can be built directly under Nat binders.
    fn ring_arguments(&mut self, args:&[Node<Arg>], d: usize) -> Result<Vec<E>> {
        if args.len()!=12 { return Err(err("expected nat_ring(add, mul, ten laws)")) }
        let mut terms = vec![];
        let binary = bind(&[Nat.expr(),Nat.expr()],Nat.expr(),false);
        for arg in &args[..2] {
            let (op,ty) = self.rule(arg.kind.value,d)?;
            if !matches!(&*op,Const(_,ls) if ls.is_empty()) {
                return Err(err("expected monomorphic operation name").at(arg.span))
            }
            if !self.state().env.def_eq(self.a.levels.tactic_params(),&ty,&binary,GAS)? { return Err(err("expected binary Nat operation").at(arg.span)) }
            terms.push(op);
        }
        if terms[0]==terms[1] {
            return Err(err("nat_ring needs distinct operations").at(args[1].span))
        }
        let add = |x,y| terms[0].apps([x,y]);
        let mul = |x,y| terms[1].apps([x,y]);
        let (x,y,z) = (||var(2),||var(1),||var(0));
        let succ = |t| Succ(t).expr();
        let laws = [
            (1,add(z(),Zero.expr()),z()),
            (1,add(Zero.expr(),z()),z()),
            (2,add(y(),succ(z())),succ(add(y(),z()))),
            (3,add(add(x(),y()),z()),add(x(),add(y(),z()))),
            (2,add(y(),z()),add(z(),y())),
            (1,mul(z(),Zero.expr()),Zero.expr()),
            (2,mul(y(),succ(z())),add(mul(y(),z()),y())),
            (3,mul(mul(x(),y()),z()),mul(x(),mul(y(),z()))),
            (2,mul(y(),z()),mul(z(),y())),
            (3,mul(x(),add(y(),z())),add(mul(x(),y()),mul(x(),z()))),
        ];
        for (arg,(arity,l,r)) in args[2..].iter().zip(laws) {
            let ty = bind(&vec![Nat.expr();arity],Id(Nat.expr(),l,r).expr(),false);
            let want = self.a.proof(self.module,&ty,&mut Default::default(),d)?;
            let proof = self.check(arg.kind.value,want,d).map_err(|mut e| {
                e.message = format!("nat_ring law {} failed: {}",terms.len()-1,e.message);
                e
            })?;
            terms.push(self.checked_argument(arg.kind.value, proof, want)?.0);
        }
        Ok(terms)
    }
    fn tactic_term(&self, t:&E) -> String {
        // Binders opened while printing have no source name. Number them
        // from the outside, as format_local does.
        fn render(el:&Elab<'_, '_>, t:&E, depth:u32, level:u8, budget:&mut usize) -> String {
            if *budget==0 { return "…".into() }
            *budget-=1;
            let infix = |own:u8, text:String| if own < level { format!("({text})") } else { text };
            match &**t {
                Var(i) if *i < depth => format!("x{}",depth-1-i),
                Var(i) if ((*i-depth) as usize)<el.ctx.len() =>
                    el.ctx[el.ctx.len()-1-(*i-depth) as usize].0.map_or_else(
                        ||brief(t),|n|el.ast[n].to_string()),
                NatLit(n) => n.to_string(),
                Id(_,x,y) => infix(1,format!("{} == {}",render(el,x,depth,2,budget),render(el,y,depth,2,budget))),
                Pi(a,b) if b.loose_bvars()==0 || !mentions(b,0) => {
                    let a = render(el,a,depth,1,budget);
                    infix(0,format!("{a} -> {}",render(el,b,depth+1,0,budget)))
                }
                Pi(a,b) => {
                    let a = render(el,a,depth,0,budget);
                    infix(0,format!("(x{depth}: {a}) -> {}",render(el,b,depth+1,0,budget)))
                }
                Lam(..) => "λ…".into(),
                ElimNat(..) => "ElimNat(…)".into(),
                Const(i,_) if matches!(el.state().env.decl(*i).map(|d|&d.kind),Ok(Kind::Rec { .. })) =>
                    el.module.display_name(*i).unwrap_or_else(|| format!("rec#{i}")),
                Const(i,_) => el.module.display_name(*i).unwrap_or_else(|| brief(t)),
                Succ(x) => format!("Succ({})",render(el,x,depth,0,budget)),
                App(..) => {
                    let (h,args) = t.spine();
                    if let [x,y] = args.as_slice() && let Const(id,_) = &**h
                        && let Some(op) = el.arith_op(*id) {
                        let own = operator_level(op);
                        let l = render(el,x,depth,own.max(2),budget);
                        return infix(own,format!("{l} {op} {}",render(el,y,depth,own+1,budget)))
                    }
                    let head = render(el,h,depth,5,budget);
                    let mut parts = vec![];
                    for a in args {
                        if *budget==0 { parts.push("…".into()); break }
                        parts.push(render(el,&a,depth,0,budget));
                    }
                    format!("{head}({})",parts.join(", "))
                }
                _ => brief(t),
            }
        }
        let mut out = render(self,t,0,0,&mut 32);
        if out.len()>160 {
            out.truncate(out.floor_char_boundary(160));
            out.push('…');
        }
        out
    }
    fn tactic_error(&self, name: &str, steps: &[Node<Arg>], proofs: &[E], goal: &E, e: ProofError) -> Box<Error> {
        let show = |t:&E| self.tactic_term(t);
        let at = |step:usize, msg:String| {
            let (step,label) = if name=="congr_args" && let Id(_,x,y) = &**goal {
                // Producer indices include unchanged arguments.
                let n = x.spine().1.iter().zip(y.spine().1).take(step).filter(|(a,b)| *a!=b).count();
                (n,format!("argument {} ",step+1))
            } else if matches!(name,"chain_eq"|"calc"|"linarith_chain") { (step,format!("step {} ",step+1)) }
            else { (step,String::new()) };
            let mut e = err(format!("{name} {label}{msg}"));
            if let Some(a) = steps.get(step) { e = e.at(a.span) }
            e
        };
        match e {
            ProofError::NotEquality(step) if name=="linarith_chain" =>
                at(step,"expected Nat equality or order".into()),
            ProofError::NotEquality(step) => at(step,"expected equality proof".into()),
            ProofError::Kernel(k) => {
                let message = match k {
                    k::Error::Mismatch => format!("{name} could not prove the equality"),
                    k::Error::Fuel => format!("{name} exhausted its rewrite or kernel budget"),
                    k::Error::Expected(what) => format!("{name} expected a {what}"),
                    _ => format!("{name} failed: {k:?}"),
                };
                let mut e = Box::<Error>::from(k);
                e.message = message;
                e
            }
            ProofError::NotBinary(i) | ProofError::Duplicate(i) => {
                let step = proofs.iter().rposition(|p|matches!(**p,Var(j) if i==j))
                    .unwrap_or(steps.len());
                at(step,if matches!(e,ProofError::Duplicate(_)) { "duplicate variable" }
                    else { "expected a two-constructor enumeration" }.into())
            }
            ProofError::Counterexample(xs) if xs.is_empty() => err("finite_cases needs a split to prove this goal"),
            ProofError::Counterexample(xs) => {
                let values = xs.iter().map(|(i,x)| {
                    let local = self.ctx[self.ctx.len()-1-*i as usize].0;
                    format!("{} = {}",local.map_or("_",|n|self.ast[n]),show(x))
                }).collect::<Vec<_>>().join(", ");
                err(format!("finite_cases failed for {values}"))
            }
            ProofError::Gap { step,expected,actual } if name!="frame" =>
                at(step,format!("expected {}, got {}",show(&expected),show(&actual))),
            ProofError::Gap { step,expected,actual } =>
                at(step,format!("destination gap, expected {}, got {}",show(&expected),show(&actual))),
            ProofError::Endpoint { step,expected,actual } =>
                at(step,format!("endpoint mismatch, expected {}, got {}",show(&expected),show(&actual))),
            // Frame rewrite indices count generated paths, not Result arguments.
            ProofError::NoMatch { lhs,.. } if name=="frame" =>
                err(format!("frame could not find register read {}",show(&lhs))),
            ProofError::NoMatch { step,lhs } =>
                at(step,format!("no match for {} at rewrite {}",show(&lhs),step+1)),
            ProofError::Rewrite { step,residual,occurrence } =>
                at(step,format!("rewrite step {} left residual {} (occurrence {})",step+1,show(&residual),occurrence)),
        }
    }

}
fn omega_kernel_error(k: k::Error) -> Box<Error> {
    let mut e = Box::<Error>::from(k);
    e.message = format!("omega proof failed: {}",e.message);
    e
}

fn incompatible_order() -> Box<Error> {
    err("incompatible Nat order: calc/linarith_chain use computational <= and <, omega expects sealed order relations. Use one tactic family for the bounds and their proofs or split the declaration")
}

impl Elab<'_, '_> {
    fn check_calc_order(&mut self, ty: &E) -> Result<()> {
        if self.state().omega.is_none() { return Ok(()) }
        let domains = self.domains()?;
        if let Some(laws) = &self.state().omega
            && constant(&self.beta(ty,true,&domains)?).is_some_and(|id|id==laws.le || id==laws.lt) {
            return Err(incompatible_order())
        }
        Ok(())
    }

    fn omega(&mut self, goal: &E, cuts: &[heather_k1_omega::cutsat::Cut]) -> Result<E> {
        let domains = self.domains()?;
        self.omega_in(&domains, goal, cuts, false)
    }

    /// Prove the goal in this context: the current one, and then what the
    /// cases of a hypothesis add. If `plain`, give up on other terms.
    fn omega_in(&self, domains_in: &[E], goal: &E, cuts: &[heather_k1_omega::cutsat::Cut], plain: bool) -> Result<E> {
        let failed = match self.omega_once(domains_in, goal, cuts, plain) {
            Err(e) if cuts.is_empty() && !e.is_resource_error() && domains_in.len() < self.ctx.len() + 8 => e,
            done => return done,
        };
        // One case at a time, if a hypothesis has two. Two facts also split.
        let [or, and] = ["Or", "And"].map(|name| self.module.library("std::core::logic", name));
        let env = &self.state().env;
        for (level, t) in domains_in.iter().enumerate().rev() {
            let (head, args) = t.spine();
            let (Const(id, ls), [p, q]) = (&**head, args.as_slice()) else { continue };
            // A case that is assumed already was split before.
            let known = |c: &E| -> Result<bool> {
                for (i, t) in domains_in.iter().enumerate().skip(level + 1) {
                    if *t == k::Fuel::new(GAS).shift(c, i - level, 0)? { return Ok(true) }
                }
                Ok(false)
            };
            if Some(*id) != or && Some(*id) != and || known(p)? || known(q)? { continue }
            let up = |t: &E, by| k::Fuel::new(GAS).shift(t, by, 0);
            let by = domains_in.len() - level;
            if Some(*id) == and {
                let mut domains = domains_in.to_vec();
                domains.extend([up(p, by)?, up(q, by + 1)?]);
                let proof = self.omega_in(&domains, &up(goal, 2)?, cuts, plain)?;
                let part = |i| -> Result<E> {
                    let field = (0..).map_while(|n| env.decl(id + n).ok().map(|d| (id + n, &d.kind)))
                        .find(|(_, kind)| matches!(kind, k::Kind::StructProj { field, .. } if *field == i));
                    let (field, _) = field.ok_or_else(||err("omega: facts"))?;
                    Ok(Const(field, ls.clone()).expr().apps([up(p, by)?, up(q, by)?, var(by - 1)]))
                };
                return Ok(k::Fuel::new(GAS).replace(&proof, &[part(0)?, part(1)?], 0, 0)?);
            }
            let mut cases = vec![];
            for case in [p, q] {
                let mut domains = domains_in.to_vec();
                domains.push(up(case, by)?);
                let proof = self.omega_in(&domains, &up(goal, 1)?, cuts, plain)?;
                cases.push(Lam(domains.pop().unwrap(), proof).expr());
            }
            let k::Kind::Ctor { rec, .. } = env.decl(id + 1)?.kind else { return Err(failed) };
            let mut ls = ls.clone();
            ls.push(L::zero());
            let motive = Lam(up(t, by)?, up(goal, 1)?).expr();
            return Ok(Const(rec, ls).expr().apps([up(p, by)?, up(q, by)?, motive]).apps(cases).app(var(by - 1)));
        }
        Err(failed)
    }

    fn omega_once(&self, domains_in: &[E], goal: &E, cuts: &[heather_k1_omega::cutsat::Cut], plain: bool) -> Result<E> {
        // The cases of a hypothesis have no name in the source.
        let extra = domains_in.len() - self.ctx.len();
        let shown = |t: &E| self.tactic_term(&k::Fuel::new(GAS).replace(t, &vec![Zero.expr(); extra], 0, 0).unwrap_or_else(|_| t.clone()));
        let laws = self.state().omega.as_ref().ok_or_else(||err("omega needs Nat arithmetic"))?;
        // Expose applied match motives and aliases without unfolding the
        // arithmetic constants that the producer recognizes syntactically.
        let reduce = |t:&E,level| -> Result<E> {
            let domains = &domains_in[..level];
            let t = self.beta(t,true,domains)?;
            let t = super::omega::predecessors(&t, &self.state().env, &mut k::Fuel::new(GAS))?;
            // A computed successor can leave a suspended predecessor
            // recursor in a specialized equality.
            if let Id(a,x,y) = &*t && (matches!(**x,ElimNat(..)) || matches!(**y,ElimNat(..))) {
                return Ok(Id(a.clone(),self.beta(x,true,domains)?,self.beta(y,true,domains)?).expr())
            }
            // Equality also requires a syntactic Nat carrier.
            if let Id(a,x,y) = &*t && !matches!(**a,Nat)
                && matches!(*self.beta(a,true,domains)?,Nat) {
                return Ok(Id(Nat.expr(),x.clone(),y.clone()).expr())
            }
            // A negation can be spelled with a name for the empty type.
            if let Pi(p,e) = &*t && matches!(**e,Empty(_) | Const(..)) && matches!(**p,App(..) | Id(..))
                && let e = self.beta(e,true,&[])? && *e==Empty(L::zero()) {
                let p = if matches!(**p,App(..)) { self.beta(p,true,domains)? } else { p.clone() };
                return Ok(Pi(p,e).expr())
            }
            Ok(t)
        };
        let goal = &reduce(goal,domains_in.len())?;
        let computational = |t:&E| self.state().order.as_ref().is_some_and(|order|
            constant(t).is_some_and(|id|order.ops[2..].contains(&id)));
        if computational(goal) { return Err(incompatible_order()) }
        // Include arithmetic assumptions even when their proofs are absent
        // from the goal. Close over the same reduced domains the producer sees.
        let mut skipped_order = false;
        let mut hyps = Vec::new();
        let mut domains = Vec::new();
        for (level,t) in domains_in.iter().enumerate() {
            let t = reduce(t,level)?;
            // An unrelated computational hypothesis need not prevent a proof.
            skipped_order |= computational(&t);
            let arithmetic = match &*t {
                Id(a,..) => matches!(**a,Nat),
                Pi(d,b) => **b==Empty(L::zero()) && match &**d {
                    Id(a,..) => matches!(**a,Nat),
                    App(..) => constant(d).is_some_and(|id|id==laws.lt || id==laws.le),
                    _ => false,
                },
                App(..) => constant(&t).is_some_and(|id|id==laws.lt || id==laws.le),
                _ => false,
            };
            if arithmetic { hyps.push(var(domains_in.len()-1-level)) }
            domains.push(t);
        }
        let ctx = if cuts.is_empty() { context(goal,&hyps,&domains)? } else { domains.clone() };
        let mut proof = if cuts.is_empty() { laws.prove(&ctx, goal, GAS) }
            else { laws.cutsat(&self.state().env, &ctx, cuts, goal, GAS) };
        // Read the other terms as unknown numbers, such as `len(xs)`.
        if matches!(proof, Err(OmegaError::Unsupported)) && cuts.is_empty() && !skipped_order && !plain
            && (matches!(&**goal, Id(a,..) if matches!(**a,Nat)) || matches!(**goal,Empty(_) | Pi(..))
                || constant(goal).is_some_and(|id|id==laws.lt || id==laws.le)) {
            let mut atoms = super::omega::Atoms::new(&self.state().env, laws, self.a.levels.tactic_params(), domains_in);
            let hyp_types = hyps.iter().map(|h| {
                let Var(i) = **h else { unreachable!() };
                let i = i as usize;
                let t = k::Fuel::new(GAS).shift(&domains[domains.len()-1-i], i+1, 0)?;
                atoms.relation(&t)
            }).collect::<k::Result<Vec<_>>>()?;
            let wanted = match atoms.relation(goal) {
                Err(k::Error::Mismatch) => return Err(err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)")),
                x => x?,
            };
            let (unknowns, telescope, wanted) = atoms.telescope(hyp_types, wanted)?;
            match laws.prove(&telescope, &wanted, GAS) {
                Ok(decl) => {
                    self.state().env.check_decl(&decl, GAS).map_err(omega_kernel_error)?;
                    let k::Decl::Def { body, .. } = decl else { return Err(err("omega expected a proof")) };
                    return Ok(body.apps(unknowns.into_iter().chain(hyps)));
                }
                Err(OmegaError::Unproved(values)) => {
                    let values = values.into_iter().flatten().map(|(i,x)| {
                        let term = &unknowns[telescope.len()-1-i as usize];
                        format!("{} = {x}",shown(term))
                    }).collect::<Vec<_>>().join(", ");
                    let goal = shown(goal);
                    return Err(if values.is_empty() { err(format!("omega: unproved: {goal}")) }
                        else { err(format!("omega: counterexample to {goal} [{values}]")) });
                }
                Err(e) => proof = Err(e),
            }
        }
        let decl = proof.map_err(|e| match e {
            OmegaError::Unsupported | OmegaError::Unproved(_) if skipped_order => incompatible_order(),
            OmegaError::Unsupported => err("omega: unsupported goal or hypothesis (expected linear Nat arithmetic)"),
            OmegaError::Nonlinear => err("omega: nonlinear Nat multiplication"),
            OmegaError::Overflow => Error::kernel(k::Error::Overflow,"omega: arithmetic overflow"),
            OmegaError::Fuel => Error::kernel(k::Error::Fuel,"omega: exhausted fuel or structural limit"),
            OmegaError::Kernel(k) => omega_kernel_error(k),
            OmegaError::Unproved(None) => err("omega: unproved (possible integer gap)"),
            OmegaError::Unproved(Some(xs)) => {
                let values = xs.into_iter().map(|(i,x)|format!("{} = {x}",shown(&Var(i).expr())))
                    .collect::<Vec<_>>().join(", ");
                let goal = shown(goal);
                if values.is_empty() { err(format!("omega: counterexample to {goal}")) }
                else { err(format!("omega: counterexample to {goal} [{values}]")) }
            }
        })?;
        checked_omega(&self.state().env, &ctx, goal, short_arithmetic(laws, &ctx, goal), decl)
    }
}

fn checked_omega(env: &k::Env, ctx: &[E], goal: &E, short: Option<E>, decl: k::Decl) -> Result<E> {
    // Keep the solver's fragment, diagnostics and resource limits. For
    // elementary goals a single installed law can replace a much larger
    // refutation certificate. A failed probe leaves the proof intact.
    if let Some(short) = short {
        let candidate = k::Decl::Def {
            univ_params: 0, ty: bind(ctx, goal.clone(), false),
            body: bind(ctx, short.clone(), true), reducible: false,
        };
        if env.check_decl(&candidate, 10_000).is_ok() {
            return Ok(short);
        }
    }
    env.check_decl(&decl, GAS).map_err(omega_kernel_error)?;
    let k::Decl::Def { mut body,.. } = decl else { return Err(err("omega expected a proof")) };
    for _ in ctx {
        let Lam(_,p) = &*body else { return Err(err("omega expected a lambda")) };
        body = p.clone();
    }
    Ok(body)
}

#[test]
fn omega_reports_rejected_certificate_after_failed_short_proof() {
    let goal = Id(Nat.expr(), Zero.expr(), Zero.expr()).expr();
    let decl = k::Decl::Def {
        univ_params: 0, ty: goal.clone(), body: Zero.expr(), reducible: false,
    };
    let error = checked_omega(&k::Env::default(), &[], &goal, Some(Zero.expr()), decl).unwrap_err();
    assert_eq!(error.message, "omega proof failed: tactic kernel: Mismatch");
}

// Addition computes on its first argument. The second argument needs
// add_zero or add_succ. For successor equalities, try lifting a local
// equality through Succ, allowing conversion on either side.
fn short_arithmetic(laws: &heather_k1_omega::NatArithLemmas, ctx: &[E], goal: &E) -> Option<E> {
    let law = |i| Const(i, vec![]).expr();
    let refl = |x: &E| Refl(Nat.expr(), x.clone()).expr();
    let Id(_, x, _) = &**goal else {
        let (head, args) = goal.spine();
        if let Const(i, _) = **head && i == laws.le && let [x, y] = args.as_slice() {
            if matches!(**x, Zero | NatLit(0)) { return Some(law(laws.nonneg).app(y.clone())) }
            if x == y { return Some(law(laws.of_eq).apps([x.clone(), y.clone(), refl(x)])) }
        }
        return None;
    };
    let (head, args) = x.spine();
    if let Const(i, _) = **head && i == laws.add && let [a, b] = args.as_slice() {
        match &**b {
            Zero | NatLit(0) => return Some(law(laws.add_zero).app(a.clone())),
            Succ(n) => return Some(law(laws.add_succ).apps([n.clone(), a.clone()])),
            _ => (),
        }
    }
    for (i, ty) in ctx.iter().rev().enumerate() {
        if let Id(_, a, b) = &**ty {
            let mut fuel = k::Fuel::new(10_000);
            return Some(law(laws.succ_cong).apps([
                fuel.shift(a, i+1, 0).ok()?, fuel.shift(b, i+1, 0).ok()?, var(i),
            ]));
        }
    }
    Some(refl(x))
}

// Relations do not associate. Arithmetic associates to the left.
fn operator_level(op: &str) -> u8 { match op { "*" => 4, "+" => 3, _ => 1 } }

// Whether a binder's body uses the variable it binds.
fn mentions(t: &E, depth: u32) -> bool {
    if t.loose_bvars() <= u64::from(depth) { return false }
    if let Var(i) = **t { return i == depth }
    let mut found = false;
    let _ = t.map(&mut found, |found, x, n| { *found |= mentions(x, depth + n); Ok(x.clone()) },
        |_, l| Ok(l.clone()));
    found
}

fn brief(t: &E) -> String {
    match &**t {
        Nat => "Nat".into(),
        Sort(_) => "Sort".into(),
        Zero => "0".into(),
        Const(i,_) => format!("#{i}"),
        Var(i) => format!("@{i}"),
        Empty(_) => "Empty".into(),
        _ => "…".into(),
    }
}

fn mark(t: &E, depth: u32, used: &mut [bool], fuel: &mut k::Fuel) -> k::Result<()> {
    if t.loose_bvars() <= u64::from(depth) { return Ok(()) }
    fuel.enter()?;
    if let Var(i) = **t {
        let index = used.len().checked_sub((i-depth) as usize+1).ok_or(k::Error::Unbound(i))?;
        used[index] = true;
    } else {
        t.map(fuel, |f,x,n| { mark(x,depth+n,used,f)?; Ok(x.clone()) }, |_,l| Ok(l.clone()))?;
    }
    fuel.leave();
    Ok(())
}

// Retain transitive dependencies without renumbering local references.
fn context(goal: &E, proofs: &[E], domains: &[E]) -> Result<Vec<E>> {
    let mut fuel = k::Fuel::new(GAS);
    let mut used = vec![false; domains.len()];
    for t in std::iter::once(goal).chain(proofs) { mark(t,0,&mut used,&mut fuel)? }
    let mut ctx = vec![Nat.expr(); domains.len()];
    for i in (0..domains.len()).rev() {
        if used[i] {
            ctx[i] = domains[i].clone();
            mark(&ctx[i],0,&mut used[..i],&mut fuel)?;
        }
    }
    Ok(ctx)
}

// Elaborate the induction proofs in isolation. Inline only closed bodies,
// substituting this prefix's computational operations for the two definitions.
// No helper names or axioms enter the caller's module.
fn ring_laws([add, mul, ..]: [u32; 4]) -> Result<Vec<E>> {
    fn inline(t: &E, defs: &[E]) -> k::Result<E> {
        if let Const(i, _) = **t {
            return defs.get(i as usize).cloned().ok_or(k::Error::Mismatch)
        }
        Ok(t.map(&mut (), |_, x, _| inline(x, defs), |_, l| Ok(l.clone()))?.expr())
    }
    let mut module = super::Module::default();
    let mut batch = vec![];
    module.extend_with(&s::parse_file(include_str!("ring.hthr")), |d| batch.push(d))?;
    let mut defs = vec![];
    for (i, decl) in module.reference_batch(0, &batch)?.into_iter().enumerate() {
        let k::Decl::Def { body, .. } = decl else { return Err(err("expected ring definition")) };
        defs.push(if Some(i as u32) == module.lookup("add") { Const(add, vec![]).expr() }
            else if Some(i as u32) == module.lookup("mul") { Const(mul, vec![]).expr() }
            else { inline(&body, &defs)? });
    }
    ["add","mul","az","za","next","aa","ac","mz","ms","ma","mc","dist"].iter()
        .map(|name| module.lookup(name).map(|i| defs[i as usize].clone()).ok_or_else(||err("missing ring law")))
        .collect()
}
