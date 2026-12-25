//! Cold path. Surface arguments still go through the arena elaborator.
//! Only solved terms and rigid header universes cross the producer boundary.
use super::{trace, Elab, Error, Result, GAS, Index, X, k, s, natural, E as Local};
use k::{Expr as E, Node::*, Kind, LevelExpr as L};
use s::{Arg, Node};
use heather_k1_tactics::{CalcRel, CalcStep, NatLemmas, ProofError, RwStep, Simp};
use heather_k1_omega::{NatArithLemmas, OmegaError};
mod bv;
mod calc;
pub(super) mod facts;
pub(super) mod grind;
mod carrier;
mod ground;
mod linear;
mod ordered;
mod read;
pub(super) mod reading;
mod say;
mod relation;
mod positivity;
mod sums;
mod through;
pub(super) use positivity::SignRule;
pub(super) use step::Congruences;
mod step;

/// Whether a tactic looks in scope itself, and takes the same proof each time.
pub(super) fn reads_scope(tactic: &str) -> bool { tactic == "positivity" }

impl crate::Module {
    /// Refuse a rule that the tactic could never use.
    pub(super) fn check_rule(&self, tactic: &str, name: &str, ty: &heather_k1::Expr) -> Result<()> {
        if tactic == "positivity" { return self.sign_rule(name, ty) }
        if step::respects(ty) { return Ok(()) }
        Err(err(format!("`{name}` can't be a rule of `rw`. One says `f(x) ≈ f(y)`, or takes a statement and proves it about other values, as `add_congr` and `lt_congr` do")))
    }
}

pub(super) fn err(message: impl Into<String>) -> Box<Error> {
    Box::new(Error { message: message.into(), .."tactic failed".into() })
}
fn mentions(t: &E, depth: u32) -> bool {
    if t.loose_bvars() <= u64::from(depth) { return false }
    if let Var(i) = **t { return i == depth }
    let mut found = false;
    let _ = t.map(&mut found, |found, x, n| { *found |= mentions(x, depth + n); Ok(x.clone()) },
        |_, l| Ok(l.clone()));
    found
}

/// `domains` with `Nat` for each that `terms` don't depend on. The kernel checks a
/// scope before it computes in it, and pays for that with the same steps.
pub(super) fn needed_scope(domains: &[E], terms: &[&E]) -> Vec<E> {
    // `i` variables of `t` are bound in it, and the first `len` of `keep` are in scope.
    fn mark(t: &E, i: usize, len: usize, keep: &mut [bool], seen: &mut heather_k1::hash::HashSet<(E, usize)>) {
        if t.loose_bvars() <= i as u64 { return }
        if let Var(x) = **t {
            if let Some(level) = (len + i).checked_sub(x as usize + 1) { keep[level] = true }
            return
        }
        if !seen.insert((t.clone(), i)) { return }
        let _ = t.map(&mut (), |_, x, d| { mark(x, i + d as usize, len, keep, seen); Ok(x.clone()) }, |_, l| Ok(l.clone()));
    }
    let mut keep = vec![false; domains.len()];
    for t in terms { mark(t, 0, domains.len(), &mut keep, &mut Default::default()) }
    for level in (0..domains.len()).rev() {
        if keep[level] { mark(&domains[level], 0, level, &mut keep, &mut Default::default()) }
    }
    domains.iter().zip(keep).map(|(t, keep)| if keep { t.clone() } else { Nat.expr() }).collect()
}

/// Whether `t` has the variable `depth`, but only as a proof in bars.
fn only_in_bars(t: &E, depth: u32) -> bool {
    fn bare(t: &E, depth: u32) -> bool {
        if t.loose_bvars() <= u64::from(depth) || matches!(**t, MkSquash(..)) { return false }
        if let Var(i) = **t { return i == depth }
        let mut found = false;
        let _ = t.map(&mut found, |found, x, n| { *found = *found || bare(x, depth + n); Ok(x.clone()) }, |_, l| Ok(l.clone()));
        found
    }
    !bare(t, depth) && mentions(t, depth)
}

/// The parameter of an equation that nobody can find by looking at a term, if there is one: what
/// makes a proof in bars isn't seen from outside.
pub(super) fn hidden_parameter(ty: &E) -> Option<usize> {
    let (mut ty, mut takes) = (ty.clone(), vec![]);
    while let Pi(a, b) = &*ty.clone() { takes.push(a.clone()); ty = b.clone(); }
    let Id(_, left, _) = &*ty else { return None };
    // A later premise can speak of it, too.
    (0..takes.len()).find(|&i| only_in_bars(left, (takes.len() - 1 - i) as u32) && !(i + 1..takes.len()).any(|j| mentions(&takes[j], (j - 1 - i) as u32)))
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
    matches!(name, "decide" | "compute" | "bv_decide" | "grind" | "abel" | "ring" | "linarith" | "linarith_chain" | "expose" | "unfold_eq" | "ext_pi" | "ext_sigma"
        | "omega" | "positivity" | "le_unique" | "cutsat" | "rw" | "simp" | "finite_cases" | "rewrite_exact"
        | "ground" | "frame" | "chain_eq" | "congr_args" | "nat_ring" | "defer" | "apply" | "read" | "rule" | "rules" | "through")
}

pub(super) const SYNC: &str = "tactic needs a synchronized kernel context";
/// What `omega` says of a goal that it can't read.
const NOT_NUMBERS: &str = "omega: unsupported goal or hypothesis (expected linear Nat arithmetic)";

/// A named hole with what was around it.
pub(super) struct Passed { name: s::SymId, i: Index, ty: Local, ctx: Vec<(Option<s::SymId>, Local)>, lets: Vec<(Option<s::SymId>, usize, Local, Local)>, starts: Vec<(usize, s::SymId)>, kept: Vec<super::kept::Known> }

impl Elab<'_, '_> {
    #[cold]
    pub(super) fn by_call(&mut self, name: &str, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        if let Some((goal, why)) = self.or_say(goal)? {
            return self.by_call(name, args, goal, d).map_err(|mut e| {
                if !e.resource && !e.wants_more() && let Some(text) = self.said(why) { e.shown = Some(text.into()); }
                e
            })
        }
        let _phase = trace::phase_of("tactic", name);
        let steps = self.a.levels.steps();
        let result = self.call_tactic(name, args, goal, d);
        if let Ok(proof) = result { self.note_kept(proof)?; }
        if !trace::watched() { return result }
        let outcome = if result.is_err() { trace::Outcome::Failed } else { trace::Outcome::Done };
        trace::annotate(name.into(), 0, outcome, self.a.levels.steps() - steps);
        result
    }
    fn call_tactic(&mut self, name: &str, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        // `defer` and `apply` put new goals up, and `ground` reads what it's given.
        if self.arms.is_empty() || matches!(name, "defer" | "apply" | "ground" | "read") {
            return self.with_filled(&[goal], |el| el.run_tactic(name, args, goal, d))
        }
        self.in_arms(goal, |el| el.claims_around(d), |el, goal| el.with_filled(&[goal], |el| el.run_tactic(name, args, goal, d)), d)
    }
    fn run_tactic(&mut self, name: &str, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        let (instances, types) = self.set_aside(goal)?;
        // An instance can fill what is open in the goal.
        if !self.pending.is_empty() && self.a.unsolved(goal)? != 0 { self.resolve()?; }
        let result = self.without_bars(name, goal, d, |el, goal| el.with_first_proofs(goal, |el, goal| el.run_alone(name, args, goal, d)));
        self.pending.splice(0..0, instances);
        self.inferred.splice(0..0, types);
        result
    }

    fn run_alone(&mut self, name: &str, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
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
            "compute" => return self.compute(args, goal, d),
            "ground" => return self.ground(args, goal, d),
            "read" => return self.read(args, goal, d),
            "through" => return self.through_programs(args, goal, d),
            "rule" => return self.optimizer_rules(args, goal, d),
            "rules" => return self.every_rule(args, d),
            "positivity" => {
                if let Some(a) = args.first() { return Err(err("positivity takes no arguments. It uses what is in scope").at(a.span)) }
                return self.positivity(goal, d)
            }
            _ => {}
        }
        // What fails is then about one half.
        if name == "omega" && args.is_empty() && let Some((make, [left, right])) = self.both_parts(goal, d)? {
            let first = self.run_tactic(name, args, left, d + 1)?;
            let second = self.run_tactic(name, args, right, d + 1)?;
            let make = self.a.put(make)?;
            return self.a.apply(make, &[left, right, first, second])
        }
        self.synchronized()?;
        self.resolve()?;
        if name == "omega" && !self.after.is_empty() {
            let found = self.with_after(goal, d, |el, goal| {
                let proof = el.tactic(name, goal, args, d)?;
                el.a.proof(el.module, &proof, &mut Default::default(), d)
            });
            match found {
                Ok(None) => {}
                Err(e) if e.message == NOT_NUMBERS => return self.impossible(goal, e, d),
                found => return found.map(Option::unwrap),
            }
        }
        // What a rule leaves open would stand in the way of the next try.
        let result = if name == "rw" { self.tried(|el| el.tactic(name, goal, args, d))? } else { self.tactic(name, goal, args, d) };
        let failed = match result {
            Ok(proof) => return self.a.proof(self.module, &proof, &mut Default::default(), d),
            Err(e) => e,
        };
        if name == "rw" && !failed.is_resource_error() && let Some(proof) = self.rw_similar(args, goal, failed.message == crate::solve::OPEN, d)? { return Ok(proof) }
        if name != "omega" || failed.is_resource_error() { return Err(failed) }
        // What was proved with a name before can be what is missing.
        let mut facts = self.claims_in_scope(d)?;
        facts.extend(self.kept_facts(goal)?);
        let failed = if facts.is_empty() { failed } else {
            let goal = self.a.shift(goal, facts.len() as u32)?;
            let found = self.assuming(&facts, None, |el| {
                let proof = el.tactic(name, goal, args, d)?;
                el.a.proof(el.module, &proof, &mut Default::default(), d)
            });
            match found { Err(e) if !e.is_resource_error() => e, found => return found }
        };
        if failed.message != NOT_NUMBERS { return Err(failed) }
        self.impossible(goal, failed, d)
    }

    /// Any goal, if what is known about numbers contradicts itself.
    fn impossible(&mut self, goal: Local, mut failed: Box<Error>, d: usize) -> Result<Local> {
        use super::solve::Node as S;
        let empty = self.a.put(S::Empty(0))?;
        match self.tried(|el| el.run_tactic("omega", &[], empty, d + 1))? {
            Ok(proof) => {
                let goal = self.a.shift(goal, 1)?;
                let motive = self.a.put(S::Lam(empty, goal))?;
                self.a.put(S::ElimEmpty(motive, proof))
            }
            Err(e) => {
                if let Some((_, values)) = e.message.split_once(" [") {
                    failed.message += &format!(". What is known about numbers can be: [{values}");
                }
                Err(failed)
            }
        }
    }

    /// Both sides of an equation come to the same value. The kernel finds out when it
    /// checks the proof. Only if it refuses, it is asked about this equation alone.
    fn compute(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        use super::solve::Node as S;
        if let Some(a) = args.first() { return Err(err("compute takes no arguments").at(a.span)) }
        self.resolve()?;
        let equation = self.a.whnf(self.module, goal, d)?;
        let S::Id(ty, x, y) = self.a.get(equation) else {
            let goal = self.format_local(goal, self.ctx.len());
            return Err(err(format!("`by compute` proves that two things have the same value, and this is `{goal}`")))
        };
        if self.a.unsolved(equation)? > 0 { return Err(err("compute needs a goal with nothing left open")) }
        if self.module.explaining && self.in_kernel(|el| el.a.ask_same(el.module, x, y))? == Some(false) { return Err(self.unequal("by compute", goal, x, y, d)) }
        let x = self.a.shorter(x, y)?;
        self.a.put(S::Refl(ty, x))
    }

    /// Ask the kernel something about terms in this scope.
    fn in_kernel<T>(&mut self, ask: impl FnOnce(&mut Self) -> T) -> T {
        self.a.scope = self.ctx.iter().map(|&(_, ty)| ty).collect();
        let answer = ask(self);
        self.a.scope.clear();
        answer
    }

    /// The two halves of a goal that is an `∧`, perhaps by a name for it.
    pub(super) fn both_parts(&mut self, goal: Local, d: usize) -> Result<Option<(super::solve::Node, [Local; 2])>> {
        let orders = self.orders();
        let and = self.module.library("std::core::logic", "And");
        let goal = self.a.beta(goal)?;
        let goal = self.a.expose(self.module, goal, &|id| orders.contains(&id) || and == Some(id), d)?;
        Ok(self.both(goal))
    }

    /// The claims in the context, and those of [Self::claims_in_scope].
    fn claims_around(&mut self, d: usize) -> Result<Vec<(Local, Local)>> {
        let mut facts = self.claims_in_scope(d)?;
        let n = self.ctx.len();
        for i in 0..n {
            let by = (n - i) as u32;
            let ty = self.a.shift(self.ctx[i].1, by)?;
            if self.a.unsolved(ty)? != 0 { continue }
            let ty = self.a.zonk(ty)?;
            if self.is_claim(ty, d)? { facts.push((self.a.put(super::solve::Node::Var(by - 1))?, ty)) }
        }
        Ok(facts)
    }

    /// The names that `let` and `have` gave to proofs about numbers, with what they prove.
    pub(super) fn claims_in_scope(&mut self, d: usize) -> Result<Vec<(Local, Local)>> {
        let mut facts = vec![];
        for id in 0..self.lets.len() {
            let (Some(name), depth, x, ty) = self.lets[id] else { continue };
            if self.visible(name) != Some(id) || self.a.unsolved(ty)? != 0 { continue }
            let ty = self.a.zonk(ty)?;
            if !self.is_claim(ty, d)? { continue }
            let by = (self.ctx.len() - depth) as u32;
            let x = self.a.zonk(x)?;
            facts.push((self.a.shift(x, by)?, self.a.shift(ty, by)?));
        }
        Ok(facts)
    }

    // An equation, an order, or some of them together.
    pub(super) fn is_claim(&mut self, ty: Local, d: usize) -> Result<bool> {
        let orders = self.orders();
        let joined = ["And", "Or"].map(|name| self.module.library("std::core::logic", name));
        let stops = |id: u32| orders.contains(&id) || joined.contains(&Some(id));
        let ty = self.a.expose(self.module, ty, &stops, d)?;
        Ok(match self.a.get(ty) {
            super::solve::Node::Id(..) => true,
            super::solve::Node::Pi(_, never) => matches!(self.a.get(never), super::solve::Node::Empty(_)),
            _ => matches!(self.a.head_of(ty), super::solve::Node::Global(id, _) if orders.contains(&id) || joined.contains(&Some(id))),
        })
    }

    /// Whether the small kernel has what a tactic that asks it will need. The
    /// declaration starts over once it does.
    fn synchronized(&self) -> Result<()> {
        if !self.module.tactics.as_ref().is_some_and(|s| s.dispatching) { return Err(err(SYNC)) }
        // The declaration starts over with what it asked for, whatever this finds.
        self.module.settled()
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
            X::Generic(..) => return self.check(call, goal, d),
            _ => return Err(err("expected one tactic call in by block")),
        };
        if self.steps(h, args).is_some() { return self.check(call, goal, d) }
        // Any theorem can stand here too. It is used as if there were no `by`.
        let X::Path(p) = &self.ast[h].kind else { return self.check(call, goal, d) };
        let [n] = p.as_slice() else { return self.check(call, goal, d) };
        let goal = self.a.said(self.module, goal, d)?;
        let name = self.ast[n.kind];
        let m = self.module;
        if !is_tactic(name) && !m.producers.contains_key(name) && !m.registrations.tactics.contains_key(name)
            && !m.registrations.ambiguous.contains(name) && !self.unbound(h, name) { return self.check(call, goal, d) }
        if is_tactic(name) && !m.producers.contains_key(name) && let Some(id) = m.lookup(name) && self.is_theorem(id) {
            return Err(err(format!("`{name}` is a tactic, and here it is a theorem too. Give the theorem another name, or use it without `by`")).at(self.ast[h].span))
        }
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
        if matches!(name, "defer" | "apply" | "read" | "rule" | "rules") {
            res.map_err(|e| e.at(self.ast[call].span))
        } else {
            res
        }
    }

    /// Whether a declaration is an axiom or was proved, so that nothing computes with it.
    fn is_theorem(&self, id: u32) -> bool {
        let m = self.module;
        !m.families.contains_key(&id) && !m.observations.contains_key(&id) && m.built_by(id).is_none()
            && !matches!(m.definitions.get(id as usize), Some(Some(_)))
    }

    /// A tactic that says by itself what it proves.
    #[cold]
    pub(super) fn by_alone(&mut self, block: Index, d: usize) -> Result<(Local, Local)> {
        if let X::Call(h, args) = &self.ast[block].kind && let X::Path(p) = &self.ast[*h].kind
            && let [n] = p.as_slice() && self.ast[n.kind] == "ground" && self.unbound(*h, "ground")
        {
            return self.ground_at(args, d)
        }
        Err("tactic needs an expected type".into())
    }

    #[cold]
    fn defer_goal(&mut self, args: &[Node<Arg>], expected: Local) -> Result<Local> {
        if let Some(arg) = args.first() {
            return Err(err("defer takes no arguments").at(arg.span));
        }
        Err(self.report_goal("deferred goal", expected))
    }

    pub(super) fn report_goal(&mut self, label: &str, expected: Local) -> Box<Error> {
        let goal = self.format_plain(expected, self.ctx.len());
        let ctx = self.format_context(&goal);
        err(if ctx.is_empty() {
            format!("{label}: {goal}\ncontext: (empty)")
        } else {
            format!("{label}: {goal}\ncontext:\n{ctx}")
        })
    }

    #[cold]
    pub(super) fn hole(&mut self, name: Option<s::SymId>, expected: Local) -> Box<Error> {
        let name = name.map_or_else(|| "_".into(), |n| format!("?{}", self.ast[n].trim_start_matches('?')));
        self.report_goal(&format!("{}{name}`\ngoal", crate::HOLE), expected)
    }

    /// Report a named hole, or keep it and go on if all are wanted.
    #[cold]
    pub(super) fn pass_hole(&mut self, name: s::SymId, expected: Local, i: Index) -> Result<()> {
        let e = self.hole(Some(name), expected).at(self.ast[i].span);
        let Some(found) = &self.module.holes else { return Err(e) };
        found.borrow_mut().push(*e);
        self.passed.push(Passed { name, i, ty: expected, ctx: self.ctx.clone(), lets: self.lets.clone(), starts: self.starts.clone(), kept: self.kept_at.clone() });
        Ok(())
    }

    /// In `K.le_trans(?low, g)` only what comes after `?low` tells what it is
    /// between. So its goal is printed again when everything is there.
    pub(super) fn describe_passed(&mut self) {
        for Passed { name, i, ty, ctx, lets, starts, kept } in std::mem::take(&mut self.passed) {
            let around = (std::mem::replace(self.ctx, ctx), std::mem::replace(&mut self.lets, lets), std::mem::replace(&mut self.starts, starts), std::mem::replace(&mut self.kept_at, kept));
            let e = self.hole(Some(name), ty).at(self.ast[i].span);
            (*self.ctx, self.lets, self.starts, self.kept_at) = around;
            if let Some(found) = &self.module.holes { found.borrow_mut().push(*e) }
        }
    }

    #[cold]
    pub(super) fn mismatch(&mut self, mut e: Box<Error>, expected: Local, found: Local) -> Box<Error> {
        if e.message == "type mismatch" && e.shown.is_none() && self.module.tells_all() {
            // It can be another expression that doesn't fit, now that this one
            // says what the holes in its type are.
            let mark = self.a.mark();
            self.a.scope = self.ctx.iter().map(|&(_, ty)| ty).collect();
            let awaited = self.a.tell(self.module, found, expected);
            if let Some(about) = &awaited { e = self.mismatch_at(e, about); }
            self.a.scope.clear();
            self.a.rollback(mark);
            if awaited.is_some() { return e }
            let found = self.a.beta(found).unwrap_or(found);
            e.shown = Some(super::print::mismatched(self.format_both(expected, found)).into());
        }
        e
    }

    /// The message for a comparison that had to wait, at its own expression.
    #[cold]
    pub(super) fn mismatch_at(&mut self, mut e: Box<Error>, about: &super::solve::Awaited) -> Box<Error> {
        let ctx = std::mem::replace(self.ctx, about.ctx.clone());
        let both = self.format_both(about.expected, about.found);
        *self.ctx = ctx;
        e.span = about.span;
        e.shown = Some(super::print::mismatched(both).into());
        e
    }

    #[cold]
    pub(super) fn unequal(&mut self, by: &str, goal: Local, x: Local, y: Local, d: usize) -> Box<Error> {
        let n = self.ctx.len();
        let mut e: Box<Error> = "type mismatch".into();
        if let Ok(Some((_, why))) = self.or_say(goal) && let Some(text) = self.said(why) { e.shown = Some(text.into()); return e }
        let mut text = format!("`{by}` proves an equality only when both sides compute to the same value\n goal: {}",
            self.format_local(goal, n));
        let mut values = vec![];
        for (side, term) in [(" left", x), ("right", y)] {
            values.push(self.computed(term, d).map(|v| format!("\n{side}: {v}")));
        }
        if let [Some(l), Some(r)] = &values[..] { text += l; text += r }
        e.shown = Some(text.into());
        e
    }

    /// The value of a closed Nat.
    pub(super) fn number_in(&mut self, mut t: Local, d: usize) -> Option<String> {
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
                _ => return None,
            }
        }
        None
    }

    // That, or a head normal form that is no longer than its source. A stuck
    // recursor would only show the encoding.
    fn computed(&mut self, t: Local, d: usize) -> Option<String> {
        if let Some(n) = self.number_in(t, d) { return Some(n) }
        let t = self.a.whnf(self.module, t, d).ok()?;
        if matches!(self.a.get(t), super::solve::Node::Succ(_)) { return None }
        let text = self.format_local(t, self.ctx.len());
        (!text.contains(['…', '#']) && !text.contains("match ") && !text.contains("::rec(")).then_some(text)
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
            let ctx = self.format_context(&msg);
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
    pub(super) fn orders(&self) -> Vec<u32> {
        let Some(state) = &self.module.tactics else { return vec![] };
        let (order, omega) = (state.order.iter().flat_map(|o| [o.ops[2], o.ops[3]]), state.omega.iter().flat_map(|o| [o.le, o.lt]));
        order.chain(omega).collect()
    }

    /// The names in scope and their types. One that a later name hides is
    /// listed only if something shown here is about it.
    pub(super) fn format_context_entries(&mut self, goal: &str) -> Vec<(String, String)> {
        let names = self.context_names(self.ctx.len());
        let mut lines = Vec::new();
        for (idx, name) in names.into_iter().enumerate() {
            let kept = self.kept_shown(idx);
            if self.ctx[idx].0.is_none() {
                if let Some(claim) = kept { lines.push((false, "the loop keeps".into(), claim)); }
                continue
            }
            if super::print::said_by_impl(&name) { continue }
            let mut ty = self.format_plain(self.ctx[idx].1, idx);
            if let Some(claim) = kept { ty += &format!(", and the loop keeps {claim}"); }
            // The parser gives names that begin with `#` to what has none.
            lines.push((name.ends_with('✝') || name.starts_with('#'), name, ty));
        }
        for id in 0..self.lets.len() {
            let Some(sym) = self.lets[id].0 else { continue };
            if self.visible(sym) != Some(id) { continue }
            let ty = self.format_plain(self.lets[id].3, self.lets[id].1);
            lines.push((false, self.ast[sym].to_owned(), ty));
        }
        // From the last, since a type only mentions what is before it.
        let mut text = goal.to_owned();
        for (hidden, name, ty) in lines.iter_mut().rev() {
            *hidden &= !text.contains(&**name);
            if !*hidden { text.push(' '); text += ty; }
        }
        lines.into_iter().filter(|x| !x.0).map(|(_, name, ty)| (name, ty)).collect()
    }

    pub(super) fn format_context(&mut self, goal: &str) -> String {
        self.format_context_entries(goal)
            .into_iter()
            .map(|(name, ty)| match self.signs.iter().find(|s| self.ctx.get(s.1).and_then(|x| x.0).is_some_and(|n| *self.ast[n] == *name)) {
                Some(s) => format!("  {name} as {}: {ty}", super::declared::spelled(s.0)),
                None => format!("  {name}: {ty}"),
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn state(&self) -> &super::omega::State { self.module.tactics.as_ref().unwrap() }

    pub(super) fn kernel_term(&mut self, t: Local) -> Result<E> {
        let x = self.a.zonk(t)?;
        self.a.kernel_expr(x, &mut Default::default(), 0)
    }

    // Producers may discard any input. Check deferred conversions (notably
    // Refl endpoints) before dispatch, under the locals used by term or type.
    fn checked_argument(&mut self, i: Index, x: Local, ty: Local) -> Result<(E,E)> {
        let (term, ty) = self.with_filled(&[x, ty], |el| {
            el.resolve()?;
            Ok((el.kernel_term(x)?, el.kernel_term(ty)?))
        })?;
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
        self.typed_rule(i, x, t)
    }

    fn typed_rule(&mut self, i: Index, x: Local, t: Local) -> Result<(E,E)> {
        let (term, ty) = self.checked_argument(i, x, t)?;
        // It says the same with the proofs in bars that the goal has.
        let (t, shared) = (self.a.zonk(t)?, self.first_proofs(t)?);
        if shared != t && self.a.unsolved(shared)? == 0 {
            let ty = self.kernel_term(shared)?;
            return Ok((Lam(ty.clone(), var(0)).expr().app(term), ty))
        }
        // A local proof says what its `have` says, not what its value does.
        let named = matches!(&self.ast[i].kind, X::Path(p) if p.len() == 1 && self.visible(p[0].kind).is_some());
        if named && !matches!(*term, Var(_)) { return Ok((Lam(ty.clone(), var(0)).expr().app(term), ty)) }
        Ok((term, ty))
    }

    /// The goal and the rules of a `rw` with each operation of a known instance
    /// read as the function it names, or nothing if that changes none of them.
    fn settled_rewrite(&mut self, expected: Local, stated: &[Local], proofs: &[E], d: usize) -> Result<Option<(E, Vec<E>)>> {
        let mut memo = Default::default();
        let goal = self.a.zonk(expected)?;
        let settled = self.a.settle_all(self.module, goal, &mut memo, d)?;
        let mut changed = settled != goal;
        let goal = self.kernel_term(settled)?;
        let mut proofs = proofs.to_vec();
        for (proof, &t) in proofs.iter_mut().zip(stated) {
            let t = self.a.zonk(t)?;
            let settled = self.a.settle_all(self.module, t, &mut memo, d)?;
            if settled != t {
                changed = true;
                *proof = Lam(self.kernel_term(settled)?, var(0)).expr().app(proof.clone());
            }
        }
        Ok(changed.then_some((goal, proofs)))
    }

    pub(super) fn domains(&mut self) -> Result<Vec<E>> {
        (0..self.ctx.len()).map(|i| if self.unread == Some(i) { Ok(Nat.expr()) } else { self.kernel_term(self.ctx[i].1) }).collect()
    }

    /// The goal and the context with `i + 1` for `(page, i + 1).snd`, if that changes something.
    fn with_fields_shown(&mut self, goal: Local) -> Result<Option<(E, Vec<E>)>> {
        let zonked = self.a.zonk(goal)?;
        let goal = self.a.fields_shown(self.module, zonked)?;
        let (mut changed, mut domains) = (goal != zonked, vec![]);
        for i in 0..self.ctx.len() {
            if self.unread == Some(i) { domains.push(Nat.expr()); continue }
            let ty = self.a.zonk(self.ctx[i].1)?;
            let shown = self.a.fields_shown(self.module, ty)?;
            changed |= shown != ty;
            domains.push(self.kernel_term(shown)?);
        }
        Ok(if changed { Some((self.kernel_term(goal)?, domains)) } else { None })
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
        if let Some(a) = args.iter().find(|a|a.kind.name.is_some()) {
            return Err(err("expected positional argument").at(a.span))
        }
        if name == "abel" && !args.is_empty() {
            return Err(err("abel takes no arguments").at(args[0].span));
        }
        if name == "linarith" && let Some(proof) = self.ordered_linarith(expected, args, d)? {
            return Ok(proof);
        }
        if name == "linarith" && args.is_empty() && let Some(proof) = self.rat_linarith(expected)? {
            return Ok(proof);
        }
        if name == "ring" && let Some(proof) = self.relation_ring(expected, args, d)? {
            return Ok(proof);
        }
        if matches!(name, "abel" | "omega" | "linarith" | "ring" | "le_unique" | "cutsat")
            && let Some(proof) = self.carrier_proof(name, expected, args, d)? {
            return Ok(proof);
        }
        if name == "abel" {
            if let Some(proof) = self.sum_proof(expected)? { return Ok(proof) }
            let goal = self.a.beta(expected)?;
            if !matches!(self.a.get(goal), super::Id(..)) {
                return Err(err("`abel` proves equations between sums, for `Nat` and for a type with an `AddCommMonoid` instance. This goal is no such equation"))
            }
        }
        if name == "ring" && args.is_empty() {
            let goal = self.a.beta(expected)?;
            if self.sums_of(goal)?.is_some() {
                return Err(err("`ring` needs a type with a `CommRing` instance, and this one only has a `+`. `by abel` proves equations that change the order of a sum"))
            }
        }
        if name == "decide" {
            if !args.is_empty() { return Err(err("decide takes no arguments")) }
            let goal = self.kernel_term(expected)?;
            let ctx = self.domains()?;
            let simp = Simp::in_context(&self.state().env, self.a.levels.tactic_params(), &ctx);
            let found = simp.decide(&goal);
            if found.is_ok() || self.module.known("Decide").is_none() {
                return found.map_err(|e| err(format!("decide failed: false or unsupported goal ({e:?})")))
            }
            let proof = self.proof_by_test(expected, d)?;
            return self.kernel_term(proof)
        }
        if name == "grind" {
            return self.grind(expected, args);
        }
        if matches!(name,"linarith_chain"|"linarith") {
            if !self.state().use_order { return Err(err(super::omega::NAT_LINARITH)) }
            return self.linarith(name,expected,args,d)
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
                    let id = if let X::Path(p) = &self.ast[x].kind {
                        let name = p.iter().map(|n|self.ast[n.kind]).collect::<Vec<_>>().join("::");
                        if self.is_own(p) { return Err(self.itself(&name, self.module.lookup(&name)).at(self.ast[x].span)) }
                        self.module.lookup(&name)
                    } else { None }
                        .filter(|&id|matches!(self.state().env.decl(id).map(|d|&d.kind),Ok(Kind::Def(_))))
                        .ok_or_else(||err("expected reducible definition").at(self.ast[x].span))?;
                    folds.push(id);
                }
                if name=="unfold_eq" && !rest.is_empty() {
                    return Err(err("expected unfold_eq(name) or unfold_eq((names...))").at(rest[0].span))
                }
                rest
            }
            "ring" if !args.is_empty() && !self.has_ring() => return Err(err(
                "`ring` needs `import std::tactic::arith::ring;` to use equations").at(args[0].span)),
            "ring" if !args.is_empty() => return Err(err(
                "`ring` can use equations for a type with a `CommRing` instance, and there is none here").at(args[0].span)),
            "ext_pi"|"omega" if !args.is_empty() =>
                return Err(err(format!("{name} takes no arguments")).at(args[0].span)),
            "ext_pi"|"ext_sigma"|"omega"|"ring"|"abel"|"rw"|
            "simp"|"finite_cases"|"rewrite_exact"|"frame"|"chain_eq"|"congr_args"|"nat_ring" => args,
            _ if self.module.registrations.ambiguous.contains(name) => return Err(err(format!(
                "tactic `{name}` is ambiguous: imported modules register it for different declarations"))),
            _ => return Err(err(format!("unknown tactic `{name}`"))),
        };
        let mut options = Vec::new();
        let mut stated = Vec::new();
        let proofs = if name=="rw" {
            let mut proofs = Vec::new();
            for a in args {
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
                let (x, t) = self.infer(rule,d)?;
                let (proof, _) = self.typed_rule(rule,x,t)?;
                stated.push(t);
                proofs.push(proof);
            }
            proofs
        } else if matches!(name, "ring" | "abel") {
            let state = self.state();
            if let Some(laws) = state.ring.get() { laws.clone() } else {
                let laws = ring_laws(state.omega.as_ref().ok_or_else(||err("missing Nat arithmetic"))?)?;
                state.ring.get_or_init(|| laws).clone()
            }
        } else if name=="nat_ring" {
            self.ring_arguments(args,d)?
        } else {
            args.iter().map(|a|self.rule(a.kind.value,d).map(|p|p.0)).collect::<Result<Vec<_>>>()?
        };
        let goal = self.kernel_term(expected)?;
        if name=="omega" {
            // Numbers alone first. Then with what is known about other terms,
            // and with the parts of a hypothesis.
            let domains = self.domains()?;
            let found = self.omega_or_facts(&goal, &domains);
            if found.as_ref().err().is_none_or(|e| e.is_resource_error() || e.wants_more()) { return found }
            // `(page, i + 1).snd.toNat()` is a number like `(i + 1).toNat()`. To show that everywhere
            // makes proofs larger, so only where it is needed.
            let Some((goal, domains)) = self.with_fields_shown(expected)? else { return found };
            return self.omega_or_facts(&goal, &domains)
        }
        // Match branches can leave the motive applied to a constructor.
        // Keep predicate applications intact for occurrence selection.
        let goal = if name!="frame" && !self.rat_goal(&goal) && !matches!(*goal,Id(..)) {
                let domains = self.domains()?;
                self.state().env.whnf_in(self.a.levels.tactic_params(),&domains,&goal,GAS)?
            } else { goal };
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
                simp.with_names(&goal, |s, g| s.abel(g, &laws)).map_err(ProofError::from)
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
                    let ids = self.rat_ids()?;
                    simp.with_names(&goal, |s, g| s.rat_ring(g, ids, &laws))
                } else {
                    simp.with_names(&goal, |s, g| s.nat_ring(g, &laws))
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
            "rw" => {
                let rules = proofs.iter().zip(&options).map(|(proof,&(reverse,occ))|
                    RwStep { proof:proof.clone(),reverse,occ }).collect::<Vec<_>>();
                simp.rw(&goal,&rules)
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
        // The rule or the goal may name the function where the other has the
        // operation of a class.
        if name=="rw" && let Err(e @ ProofError::Rewrite { .. }) = result {
            let error = self.tactic_error(name,steps,&proofs,&goal,e);
            let Some((goal,proofs)) = self.settled_rewrite(expected,&stated,&proofs,d)? else { return Err(error) };
            let rules = proofs.iter().zip(&options).map(|(proof,&(reverse,occ))|
                RwStep { proof:proof.clone(),reverse,occ }).collect::<Vec<_>>();
            let (ctx,levels) = self.tactic_ctx(&goal,&proofs)?;
            let simp = Simp::in_context(&self.state().env,levels,&ctx);
            return simp.rw(&goal,&rules).map_err(|_| error)
        }
        result.map_err(|e| {
            let mut error = self.tactic_error(name,steps,&proofs,&goal,e);
            if matches!(name,"simp"|"expose"|"nat_ring"|"ring"|"abel") && let Id(_,x,y) = &*goal {
                let (a,b) = simp.residual().map_or((x,y),|(a,b)|(a,b));
                error.message.push_str(&format!(" ({} == {})",self.tactic_term(a),self.tactic_term(b)));
            }
            error
        })
    }
    fn linarith(&mut self, name: &str, expected: Local, steps: &[Node<Arg>], d: usize) -> Result<E> {
        let mut terms = vec![];
        let mut weights = vec![];
        let mut calculation = None;
        if name=="linarith" && steps.is_empty() {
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
        }
        for step in steps {
            let parts = match &self.ast[step.kind.value].kind {
                X::Tuple(xs) => xs.as_slice(),
                _ => &[],
            };
            let proof = match (name,parts) {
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
        let goal = self.kernel_term(expected)?;
        self.check_calc_order(&goal)?;
        let (ctx,levels) = self.tactic_ctx(&goal,&terms)?;
        let simp = Simp::in_context(&self.state().env,levels,&ctx);
        let order = &self.state().order.as_ref().ok_or_else(||err("missing Nat order"))?.laws;
        let proof = if let Some((start,path)) = calculation {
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
    fn tactic_error(&self, name: &str, steps: &[Node<Arg>], proofs: &[E], goal: &E, e: ProofError) -> Box<Error> {
        let show = |t:&E| self.tactic_term(t);
        let at = |step:usize, msg:String| {
            let (step,label) = if name=="congr_args" && let Id(_,x,y) = &**goal {
                // Producer indices include unchanged arguments.
                let n = x.spine().1.iter().zip(y.spine().1).take(step).filter(|(a,b)| *a!=b).count();
                (n,format!("argument {} ",step+1))
            } else if matches!(name,"chain_eq"|"linarith_chain") { (step,format!("step {} ",step+1)) }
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
                    k::Error::Fuel if name == "ring" && !self.has_ring() =>
                        "ring takes only small numbers and few terms here. `import std::tactic::arith::ring;` for any size".into(),
                    k::Error::Fuel if matches!(name, "ring" | "abel") => format!("{name} failed: too many terms"),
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
    err("incompatible Nat order: linarith_chain uses computational <= and <, omega expects sealed order relations. Use one tactic family for the bounds and their proofs or split the declaration")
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

    fn omega_or_facts(&mut self, goal: &E, domains: &[E]) -> Result<E> {
        let more = self.module.has_facts() || self.takes_apart(domains);
        match self.omega_once(domains, goal, &[], more, false) {
            Err(_) if more => self.omega_facts(goal, domains.to_vec()),
            // The numbers in the goal can still be too large to count up to, or
            // the counterexample can have a product that isn't one.
            Err(first) if self.module.operations().is_some() => self.omega_facts(goal, domains.to_vec()).map_err(|e| {
                if first.resource || e.message.contains("can't work out") { e } else { first }
            }),
            done => done,
        }
    }

    fn omega(&mut self, goal: &E, cuts: &[heather_k1_omega::cutsat::Cut]) -> Result<E> {
        let domains = self.domains()?;
        self.omega_once(&domains, goal, cuts, false, false)
    }

    /// The proof without a check of its own, for a tactic that needs many. The
    /// small kernel counts up to every constant. The one that checks the whole
    /// declaration in the end doesn't.
    fn omega_unchecked(&mut self, goal: &E) -> Result<E> {
        let domains = self.domains()?;
        self.omega_once(&domains, goal, &[], true, true)
    }

    /// Whether an assumption is an `And` or an `Or`.
    fn takes_apart(&self, domains: &[E]) -> bool {
        let parts = ["Or", "And"].map(|name| self.module.library("std::core::logic", name));
        domains.iter().any(|t| matches!(**t.spine().0, Const(id, _) if parts.contains(&Some(id))))
    }

    /// If `plain`, give up on terms that aren't numbers.
    /// If `large`, constants can be of any size, and the proof isn't checked.
    fn omega_once(&self, domains_in: &[E], goal: &E, cuts: &[heather_k1_omega::cutsat::Cut], plain: bool, large: bool) -> Result<E> {
        let shown = |t: &E| self.tactic_term(t);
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
        let mut proof = if large { laws.prove_large(&ctx, goal, GAS) } else if cuts.is_empty() { laws.prove(&ctx, goal, GAS) }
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
                Err(k::Error::Mismatch) => return Err(err(NOT_NUMBERS)),
                x => x?,
            };
            let (unknowns, telescope, wanted) = atoms.telescope(hyp_types, wanted)?;
            match laws.prove(&telescope, &wanted, GAS) {
                Ok(decl) => {
                    self.recheck(&decl)?;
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
            OmegaError::Unsupported => err(NOT_NUMBERS),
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
        if large { return certificate_body(decl, domains_in.len()) }
        // Keep the solver's fragment, diagnostics and resource limits. For
        // elementary goals a single installed law can replace a much larger
        // refutation certificate. A failed probe leaves the proof intact.
        if let Some(short) = short_arithmetic(laws, &ctx, goal) {
            let candidate = k::Decl::Def {
                univ_params: 0, ty: bind(&ctx, goal.clone(), false),
                body: bind(&ctx, short.clone(), true), reducible: false,
            };
            if self.state().env.check_decl(&candidate, 10_000).is_ok() { return Ok(short) }
        }
        self.recheck(&decl)?;
        certificate_body(decl, ctx.len())
    }

    /// The fast kernel checks each finished proof. Only if it refused one is
    /// it worth finding out here whether a certificate was at fault.
    fn recheck(&self, decl: &k::Decl) -> Result<()> {
        if !self.module.explaining { return Ok(()) }
        self.state().env.check_decl(decl, GAS).map(drop).map_err(omega_kernel_error)
    }
}

fn checked_omega(env: &k::Env, ctx: &[E], decl: k::Decl) -> Result<E> {
    env.check_decl(&decl, GAS).map_err(omega_kernel_error)?;
    certificate_body(decl, ctx.len())
}

fn certificate_body(decl: k::Decl, context: usize) -> Result<E> {
    let k::Decl::Def { mut body,.. } = decl else { return Err(err("omega expected a proof")) };
    for _ in 0..context {
        let Lam(_,p) = &*body else { return Err(err("omega expected a lambda")) };
        body = p.clone();
    }
    Ok(body)
}

#[test]
fn omega_reports_rejected_certificate() {
    let goal = Id(Nat.expr(), Zero.expr(), Zero.expr()).expr();
    let decl = k::Decl::Def {
        univ_params: 0, ty: goal.clone(), body: Zero.expr(), reducible: false,
    };
    let error = checked_omega(&k::Env::default(), &[], decl).unwrap_err();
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
// about the operations of `omega`.
// No helper names or axioms enter the caller's module.
fn ring_laws(laws: &NatArithLemmas) -> Result<Vec<E>> {
    fn inline(t: &E, defs: &[E]) -> k::Result<E> {
        if let Const(i, _) = **t {
            return defs.get(i as usize).cloned().ok_or(k::Error::Mismatch)
        }
        Ok(t.map(&mut (), |_, x, _| inline(x, defs), |_, l| Ok(l.clone()))?.expr())
    }
    let mut module = super::Module::default();
    let mut batch = vec![];
    module.extend_with(&s::parse_file(include_str!("ring.hthr")), |d| batch.push(d))?;
    let [add, mul] = ["add", "mul"].map(|name| module.lookup(name));
    let mut defs = vec![];
    for (i, decl) in module.reference_batch(0, &batch)?.into_iter().enumerate() {
        let k::Decl::Def { body, .. } = decl else { return Err(err("expected ring definition")) };
        defs.push(if Some(i as u32) == add { Const(laws.add, vec![]).expr() }
            else if Some(i as u32) == mul { Const(laws.mul, vec![]).expr() }
            else { inline(&body, &defs)? });
    }
    let mut found = vec![Const(laws.add, vec![]).expr(), Const(laws.mul, vec![]).expr()];
    for name in ["az","za","next","aa","ac","mz","ms","ma","mc","dist"] {
        let i = module.lookup(name).ok_or_else(||err("missing ring law"))? as usize;
        found.push(defs[i].clone());
    }
    Ok(found)
}
