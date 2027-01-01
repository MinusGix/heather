//! `calc { a = b := p, <= c := q }`: steps that are ordinary statements, each
//! with its proof. An equation replaces one end of the statement next to it.
//! For any other two relations, an instance of `Trans` says what they give.
use super::{err, Elab, Error, Index, Result, X};
use super::super::{solve::Node::*, E};
use heather_syntax_v2::{Arg, Binary, Node, Span};

const HOME: &str = "std::core::relation::laws";

/// `proof: relation(x, y)`, for one step or for several joined ones.
#[derive(Clone)]
struct Step {
    relation: E,
    // The types of the ends, and the universe of the statement.
    from: E,
    to: E,
    level: u32,
    x: E,
    y: E,
    proof: E,
    claim: E,
    /// Whether the statement computes to `x = y`.
    equation: bool,
    /// Whether `x` is the lower end on the page, as in `x < y` for `y > x`.
    down: bool,
    // The first and the last step that it stands for, from 1.
    steps: (usize, usize),
}

/// The laws that one `calc` has looked for, each by its class and relations:
/// the law and the relation that it gives, or the type that has no instance.
type Laws = Vec<(&'static str, Vec<E>, std::result::Result<(E, E), Option<E>>)>;

/// Say in which step an error is. The reason itself stays as it is.
fn inside(mut e: Box<Error>, n: usize, claim: Option<&str>) -> Box<Error> {
    if !e.is_resource_error() {
        let at = claim.map_or_else(|| format!("in calc step {n}"), |claim| format!("in calc step {n}: {claim}"));
        e.shown = Some(format!("{}\n{at}", e.shown.as_deref().unwrap_or(&e.message)).into());
    }
    e
}

impl Elab<'_, '_> {
    /// The steps of a calculation, if this call is one. The name is one that
    /// only the parser gives.
    pub(in super::super) fn steps<'c>(&self, head: Index, args: &'c [Node<Arg>]) -> Option<&'c [[Node<Arg>; 2]]> {
        (self.name(head) == Some(":calc")).then_some(args.as_chunks().0)
    }

    #[cold]
    pub(in super::super) fn calculation(&mut self, steps: &[[Node<Arg>; 2]], d: usize) -> Result<(E, E)> {
        let end = self.ast.symbols.iter().position(|s| *s == ":end").map(|i| heather_syntax_v2::SymId(i as u32));
        let (mut done, mut laws): (Vec<Step>, Laws) = Default::default();
        let mut above: Option<(E, E)> = None;
        for (i, [claim, proof]) in steps.iter().enumerate() {
            // The end above has a name only while the statement is read, so
            // that a goal doesn't show it.
            let lets = self.lets.len();
            if let (Some(name), Some((x, ty))) = (end, above) { self.define(name, x, ty); }
            let read = self.ty(claim.kind.value, d);
            self.lets.truncate(lets);
            let (ty, _) = read.map_err(|e| inside(e, i + 1, None))?;
            let claim = Node { span: claim.span, kind: claim.kind.value };
            let mut step = self.step(&claim, ty, above, i + 1, d)?;
            step.proof = self.check(proof.kind.value, step.claim, d).map_err(|e| {
                let text = self.format_local(step.claim, self.ctx.len());
                inside(e, i + 1, Some(&text))
            })?;
            above = Some(if step.down { (step.x, step.from) } else { (step.y, step.to) });
            done.push(step);
            self.one_way(&mut laws, &mut done, claim.span, d)?;
        }
        // Equations follow the other steps. Among themselves they go up.
        let down = done.iter().any(|s| s.down && !s.equation);
        for s in done.iter_mut().filter(|s| s.down != down) { *s = self.turned(&mut laws, s, d)?.ok_or("calc direction")?; }
        if down { done.reverse() }
        let mut done = done.into_iter();
        let mut all = done.next().ok_or("empty calculation")?;
        for next in done {
            let later = all.steps.1.max(next.steps.1);
            all = self.join(&mut laws, all, next).map_err(|e| e.at(steps[later - 1][0].span))?;
        }
        Ok((all.proof, all.claim))
    }

    /// `h.symm` and `h.trans(g)`, for equations and for the relations that a
    /// `calc` can turn or join. The laws are the same ones.
    #[cold]
    pub(in super::super) fn linked_by_dot(&mut self, (proof, ty): (E, E), field: &str, args: Option<&[Node<Arg>]>, at: Index, d: usize) -> Result<Option<(E, E)>> {
        if !matches!(field, "symm" | "trans") { return Ok(None) }
        let Some(first) = self.a_step((proof, ty), d)? else { return Ok(None) };
        let mut laws = Laws::default();
        if field == "symm" {
            if args.is_some() { return Err(err("a theorem without arguments has no `()`. Write `h.symm`").at(self.ast[at].span)) }
            if let Some(s) = self.turned(&mut laws, &first, d)? { return Ok(Some((s.proof, s.claim))) }
            if let Pi(same, no) = self.a.get(first.claim) && let Id(a, x, y) = self.a.get(same) {
                // `y ≠ x` takes a proof of `y = x`, and turns that one.
                let same = self.a.put(Id(a, y, x))?;
                self.ctx.push((None, same));
                let turned = (|| {
                    let given = (self.a.put(Var(0))?, self.a.shift(same, 1)?);
                    let step = self.a_step(given, d)?.ok_or("an equation")?;
                    let given = self.turned(&mut laws, &step, d)?.ok_or("an equation")?.proof;
                    let proof = self.a.shift(proof, 1)?;
                    self.a.put(App(proof, given))
                })();
                self.ctx.pop();
                let proof = self.a.put(Lam(same, turned?))?;
                return Ok(Some((proof, self.a.put(Pi(same, no))?)))
            }
            let text = self.format_local(first.claim, self.ctx.len());
            return Err(err(format!("`{text}` can't be turned round: there is no instance of `Symmetric` for it")).at(self.ast[at].span))
        }
        let Some([Node { kind: Arg { name: None, value }, .. }]) = args else {
            return Err(err("`trans` takes a proof of the next step, as in `h.trans(g)`").at(self.ast[at].span))
        };
        let read = self.tried(|el| {
            let next = el.before_dot(*value, d)?;
            let Some(second) = el.a_step(next, d)? else {
                let text = el.format_local(next.1, el.ctx.len());
                return Err(err(format!("`trans` takes a proof of the next step, and this proves {text}")).at(el.ast[*value].span))
            };
            let meets = el.tried(|el| {
                el.a.attempt(el.module, first.to, second.from, false)?;
                el.a.attempt(el.module, first.y, second.x, true)
            })?;
            if meets.is_err() {
                let [x, y] = el.format_both(first.y, second.x);
                return Err(err(format!("the first step ends with `{x}`, and the next one begins with `{y}`")).at(el.ast[*value].span))
            }
            Ok(second)
        })?;
        let second = match read {
            Ok(second) => second,
            Err(e) if first.equation => match self.tried(|el| el.next_equation(&first, *value, d))? { Ok(second) => second, Err(_) => return Err(e) },
            Err(e) => return Err(e),
        };
        let all = self.join(&mut laws, first, second)?;
        Ok(Some((all.proof, all.claim)))
    }

    /// The proof of an equation that begins where this one ends. What the
    /// proof leaves open can be found from that, as in `h.trans(cong(f, g))`.
    fn next_equation(&mut self, first: &Step, value: Index, d: usize) -> Result<Step> {
        let end = self.a.fresh(self.ctx, first.to)?;
        let claim = self.a.put(Id(first.to, first.y, end))?;
        let proof = self.check(value, claim, d)?;
        self.a_step((proof, claim), d)?.ok_or_else(|| "an equation".into())
    }

    /// `x: a = b` as a proof of `b = a`, where the whole equation `b = a` is
    /// expected. If one of its sides is open, the equation isn't turned: the
    /// straight way could have filled that side with something else.
    #[cold]
    pub(in super::super) fn turned_to(&mut self, (x, from): (E, E), to: E, d: usize) -> Result<Option<E>> {
        let to = self.a.zonk(to)?;
        if !matches!(self.a.get(to), Id(..)) || self.a.unsolved(to)? != 0 { return Ok(None) }
        let from = self.a.whnf(self.module, from, d)?;
        let from = self.a.zonk(from)?;
        if !matches!(self.a.get(from), Id(..)) { return Ok(None) }
        const TURN_TRIAL: usize = 400_000;
        let try_turn = |el: &mut Self| {
            let step = el.a_step((x, from), d)?.ok_or("an equation")?;
            let step = el.turned(&mut Laws::default(), &step, d)?.ok_or("an equation")?;
            el.equate(step.claim, to)?;
            Ok(step.proof)
        };
        let capped = (self.cap_fit.is_some() || self.capped_arg) && self.a.levels.fuel > TURN_TRIAL * 2;
        let found = if capped {
            self.tried_bounded(TURN_TRIAL, try_turn)?
        } else {
            self.tried(try_turn)?
        };
        if capped && found.as_ref().is_err_and(|e| e.message == "fuel" && !self.a.levels.stop.as_ref().is_some_and(crate::Stop::asked)) {
            self.fit_starved = true;
        }
        Ok(found.ok())
    }

    /// Whether an equation looks like the other one turned round: either both
    /// opposite sides match syntactically, or (when both equations are closed)
    /// one opposite side matches while neither straight side does (e.g.
    /// `TwoWords::joined(...).lane(64, 0) = x` where `x = both_at(...).lane(64, 0)`
    /// is expected).
    pub(in super::super) fn crossed(&mut self, from: E, to: E) -> Result<bool> {
        let (from, to) = (self.a.solved(from), self.a.solved(to));
        let (Id(_, a, b), Id(_, x, y)) = (self.a.get(from), self.a.get(to)) else { return Ok(false) };
        if self.a.alike(a, b)? { return Ok(false) }
        let (ay, bx) = (self.a.alike(a, y)?, self.a.alike(b, x)?);
        Ok((ay && bx) || ((ay || bx) && self.a.unsolved(from)? == 0 && self.a.unsolved(to)? == 0 && !self.a.alike(a, x)? && !self.a.alike(b, y)?))
    }

    /// Whether `from` looks like an open equation `to` turned round (e.g.
    /// `b = a` where `a = ?m` is expected), so deferring lets later arguments
    /// fill `?m` without unfolding `b` against `a`.
    pub(in super::super) fn half_crossed(&mut self, from: E, to: E) -> Result<bool> {
        let (from, to) = (self.a.solved(from), self.a.solved(to));
        let (Id(_, a, b), Id(_, x, y)) = (self.a.get(from), self.a.get(to)) else { return Ok(false) };
        let (a, b, x, y) = (self.a.solved(a), self.a.solved(b), self.a.solved(x), self.a.solved(y));
        Ok((self.a.is_flex(y) && !self.a.is_flex(a) && self.a.alike(b, x)? && !self.a.alike(a, x)?)
            || (self.a.is_flex(x) && !self.a.is_flex(b) && self.a.alike(a, y)? && !self.a.alike(b, y)?))
    }

    /// A proof as a step, unless what it proves is an implication.
    fn a_step(&mut self, (proof, ty): (E, E), d: usize) -> Result<Option<Step>> {
        // What was taken out of an `∃` has a function of the value as its type.
        let ty = self.a.beta(ty)?;
        if matches!(self.a.get(ty), Pi(_, b) if !matches!(self.a.get(b), Empty(_))) { return Ok(None) }
        Ok(self.related(ty, d)?.map(|s| Step { proof, ..s }))
    }

    /// Check what the steps prove against the goal, as for any other term.
    #[cold]
    pub(in super::super) fn proved(&mut self, proof: E, claim: E, goal: E) -> Result<E> {
        let mut same = self.a.attempt(self.module, claim, goal, true);
        if same.as_ref().is_err_and(|e| e.message == "type mismatch") && self.resolve_known()? {
            same = self.a.attempt(self.module, claim, goal, true);
        }
        same.map_err(|mut e| {
            if e.message == "type mismatch" {
                let [goal, claim] = self.format_both(goal, claim);
                e.shown = Some(format!("the steps of this calc don't prove the goal
  goal: {goal}
proved: {claim}").into());
            }
            e
        })?;
        Ok(proof)
    }

    /// Read the relation and the two ends from an elaborated statement.
    fn step(&mut self, source: &Node<Index>, claim: E, above: Option<(E, E)>, n: usize, d: usize) -> Result<Step> {
        let claim = self.a.zonk(claim)?;
        let Some(mut step) = self.related(claim, d)? else {
            let text = self.format_local(claim, self.ctx.len());
            return Err(err(format!("calc step {n} isn't a relation between two ends: {text}")).at(source.span))
        };
        step.steps = (n, n);
        step.down = match above {
            Some((end, _)) => {
                let mut down = None;
                // The same text gives the same term. Computing is for an end
                // that was written again.
                for exact in [true, false] {
                    for (lower, side) in [(false, step.x), (true, step.y)] {
                        if down.is_none() && (self.a.alike(side, end)?
                            || !exact && self.tried(|el| el.a.attempt(el.module, side, end, false))?.is_ok()) { down = Some(lower) }
                    }
                }
                let Some(down) = down else {
                    let [end, text] = [end, claim].map(|t| self.format_local(t, self.ctx.len()));
                    return Err(err(format!("calc step {n} doesn't continue from the step above\n above: … {end}\n  here: {text}")).at(source.span))
                };
                down
            }
            // `a > b` may be `b < a`. The first end is the one written first.
            None => match self.ast[source.kind].kind {
                X::Binary(Binary::Gt | Binary::Ge, a, b) => self.peeked(|el| {
                    for (side, x, y) in [(a, step.y, step.x), (b, step.x, step.y)] {
                        let Ok((side, _)) = el.infer(side, d) else { continue };
                        if el.a.alike(side, x)? != el.a.alike(side, y)? { return el.a.alike(side, x) }
                    }
                    Ok(false)
                })?,
                _ => false,
            },
        };
        Ok(step)
    }

    fn related(&mut self, claim: E, d: usize) -> Result<Option<Step>> {
        let (relation, ends, sides, level, equation);
        let [v1, v0] = [self.a.put(Var(1))?, self.a.put(Var(0))?];
        match self.a.get(claim) {
            Id(a, x, y) => {
                relation = self.on_ends([a, a], |el| { let a = el.a.shift(a, 2)?; el.a.put(Id(a, v1, v0)) })?;
                (ends, sides, level, equation) = ([x, y], [a, a], self.carrier_level(a, d)?, true);
            }
            // The arguments before the ends belong to the relation.
            App(f, y) if let App(r, x) = self.a.get(f) => {
                let ty = self.neutral_type(r, d)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                let Pi(a, rest) = self.a.get(ty) else { return Ok(None) };
                let rest = self.a.whnf(self.module, rest, d)?;
                let Pi(b, sort) = self.a.get(rest) else { return Ok(None) };
                let sort = self.a.whnf(self.module, sort, d)?;
                let Sort(l) = self.a.get(sort) else { return Ok(None) };
                if self.a.depends_on(b, 0, d)? { return Ok(None) }
                let lifted = self.a.shift(r, 2)?;
                let general = self.a.apply(lifted, &[v1, v0])?;
                let general = self.a.whnf(self.module, general, d)?;
                equation = matches!(self.a.get(general), Id(_, x, y) if self.a.get(x) == Var(1) && self.a.get(y) == Var(0));
                (relation, ends, sides, level) = (r, [x, y], [a, self.a.sub(b, x)?], l);
            }
            Pi(a, b) => {
                if self.a.depends_on(b, 0, d)? { return Ok(None) }
                let b = self.a.sub(b, a)?;
                equation = false;
                if let (Id(c, x, y), Empty(l)) = (self.a.get(a), self.a.get(b)) {
                    relation = self.on_ends([c, c], |el| {
                        let c = el.a.shift(c, 2)?;
                        let same = el.a.put(Id(c, v1, v0))?;
                        el.a.put(Pi(same, b))
                    })?;
                    let m = self.carrier_level(c, d)?;
                    (ends, sides, level) = ([x, y], [c, c], self.a.levels.max(m, l)?);
                } else {
                    let [i, j] = [self.carrier_level(a, d)?, self.carrier_level(b, d)?];
                    (ends, sides, level) = ([a, b], [self.a.put(Sort(i))?, self.a.put(Sort(j))?], self.a.levels.max(i, j)?);
                    let v2 = self.a.put(Var(1))?;
                    relation = self.on_ends(sides, |el| el.a.put(Pi(v1, v2)))?;
                }
            }
            _ => return Ok(None),
        }
        let ([x, y], [from, to]) = (ends, sides);
        Ok(Some(Step { relation, from, to, level, x, y, proof: claim, claim, equation, down: false, steps: (0, 0) }))
    }

    /// A relation as a function of its ends, `Var(1)` and `Var(0)`.
    fn on_ends(&mut self, [a, b]: [E; 2], body: impl FnOnce(&mut Self) -> Result<E>) -> Result<E> {
        let body = body(self)?;
        let b = self.a.shift(b, 1)?;
        let inner = self.a.put(Lam(b, body))?;
        self.a.put(Lam(a, inner))
    }

    fn between(&mut self, relation: E, x: E, y: E) -> Result<E> {
        let claim = self.a.apply(relation, &[x, y])?;
        self.a.beta(claim)
    }

    /// If some steps go down, so must all. An equation can be read either
    /// way, and so can a symmetric relation.
    fn one_way(&mut self, laws: &mut Laws, steps: &mut [Step], span: Span, d: usize) -> Result<()> {
        let mixed = |s: &[Step], down| s.iter().any(|s| !s.equation && s.down == down);
        if !mixed(steps, true) || !mixed(steps, false) { return Ok(()) }
        let last = steps.len() - 1;
        if let Some(turned) = self.turned(laws, &steps[last], d)? { steps[last] = turned; return Ok(()) }
        for i in 0..last {
            if steps[i].equation || steps[i].down == steps[last].down { continue }
            if let Some(turned) = self.turned(laws, &steps[i], d)? { steps[i] = turned; continue }
            let [there, here] = [i, last].map(|i| self.format_local(steps[i].claim, self.ctx.len()));
            let (now, then) = if steps[last].down { ("down", "up") } else { ("up", "down") };
            return Err(err(format!("calc step {} goes {now} and the steps before it go {then}\n step {}: {there}\n step {}: {here}",
                last + 1, i + 1, last + 1)).at(span))
        }
        Ok(())
    }

    /// `relation(y, x)`, if that follows.
    fn turned(&mut self, laws: &mut Laws, s: &Step, d: usize) -> Result<Option<Step>> {
        let (relation, proof, claim);
        if s.equation {
            claim = self.a.put(Id(s.from, s.y, s.x))?;
            relation = self.related(claim, d)?.unwrap().relation;
            let motive = self.along(s.from, s.x, |el, y| {
                let [a, x] = [el.a.shift(s.from, 2)?, el.a.shift(s.x, 2)?];
                el.a.put(Id(a, y, x))
            })?;
            let base = self.a.put(Refl(s.from, s.x))?;
            proof = self.a.put(J(motive, base, s.proof))?;
        } else {
            let Ok((law, _)) = self.law(laws, "Symmetric", s, &[(s.relation, s.level)])? else { return Ok(None) };
            proof = self.a.apply(law, &[s.x, s.y, s.proof])?;
            relation = s.relation;
            claim = self.between(relation, s.y, s.x)?;
        }
        Ok(Some(Step { relation, proof, claim, x: s.y, y: s.x, from: s.to, to: s.from, down: !s.down, ..s.clone() }))
    }

    /// `λ y (_: x = y). body(y)`.
    fn along(&mut self, a: E, x: E, body: impl FnOnce(&mut Self, E) -> Result<E>) -> Result<E> {
        let y = self.a.put(Var(1))?;
        let body = body(self, y)?;
        let (v0, a1, x1) = (self.a.put(Var(0))?, self.a.shift(a, 1)?, self.a.shift(x, 1)?);
        let path = self.a.put(Id(a1, x1, v0))?;
        let inner = self.a.put(Lam(path, body))?;
        self.a.put(Lam(a, inner))
    }

    fn join(&mut self, laws: &mut Laws, p: Step, q: Step) -> Result<Step> {
        let steps = (p.steps.0.min(q.steps.0), p.steps.1.max(q.steps.1));
        let plain = |el: &Self, s: &Step| matches!(el.a.get(s.relation), Lam(..));
        let (relation, level, proof);
        if q.equation && !(p.equation && plain(self, &p)) {
            // Replace the right end.
            (relation, level) = (p.relation, p.level);
            let motive = self.along(q.from, q.x, |el, y| {
                let [r, x] = [el.a.shift(p.relation, 2)?, el.a.shift(p.x, 2)?];
                el.between(r, x, y)
            })?;
            proof = self.a.put(J(motive, p.proof, q.proof))?;
        } else if p.equation {
            // Replace the left end, which goes the other way.
            (relation, level) = (q.relation, q.level);
            let claim = self.between(q.relation, p.x, q.y)?;
            let motive = self.along(p.from, p.x, |el, y| {
                let [r, z] = [el.a.shift(q.relation, 2)?, el.a.shift(q.y, 2)?];
                let have = el.between(r, y, z)?;
                let want = el.a.shift(claim, 3)?;
                el.a.put(Pi(have, want))
            })?;
            let v0 = self.a.put(Var(0))?;
            let same = self.a.put(Lam(claim, v0))?;
            let turn = self.a.put(J(motive, same, p.proof))?;
            proof = self.a.put(App(turn, q.proof))?;
        } else {
            let (law, given) = match self.law(laws, "Trans", &p, &[(p.relation, p.level), (q.relation, q.level)])? {
                Ok(found) => found,
                Err(wanted) => return Err(self.unjoined(&p, &q, wanted)),
            };
            relation = self.spelling(given, [p.relation, q.relation])?;
            level = p.level;
            proof = self.a.apply(law, &[p.x, p.y, q.y, p.proof, q.proof])?;
        }
        let claim = self.between(relation, p.x, q.y)?;
        let equation = p.equation && q.equation;
        Ok(Step { relation, level, x: p.x, y: q.y, from: p.from, to: q.to, proof, claim, equation, down: p.down, steps })
    }

    /// What the class says of these relations. A long chain asks for the same
    /// few again and again, and a search goes through all structures.
    fn law(&mut self, laws: &mut Laws, class: &'static str, s: &Step, relations: &[(E, u32)])
        -> Result<std::result::Result<(E, E), Option<E>>> {
        let key = relations.iter().map(|&(r, _)| self.a.zonk(r)).collect::<Result<Vec<_>>>()?;
        if let Some((.., found)) = laws.iter().find(|(c, k, _)| *c == class && *k == key) { return Ok(*found) }
        let (field, own) = if class == "Trans" { ("rel_chain", "trans") } else { ("rel_sym", "symm") };
        let found = match self.wanted(class, s, relations)? {
            Ok(ty) => match self.instance(ty)? {
                Some(law) => {
                    let ty = self.a.zonk(ty)?;
                    Ok((self.project(law, ty, field)?.0, *self.a.head_args(ty).1.last().unwrap()))
                }
                None => {
                    let found = match self.of_setoid(own, relations)? {
                        Some(found) => Some(found),
                        None if class == "Trans" => self.of_order(relations)?,
                        None => None,
                    };
                    // The relation that they give was a hole in the class.
                    if let (Some((_, relation)), Some(&hole)) = (found, self.a.head_args(ty).1.last()) { self.a.attempt(self.module, hole, relation, false)?; }
                    found.ok_or(Some(ty))
                }
            },
            Err(()) => Err(None),
        };
        laws.push((class, key, found));
        Ok(found)
    }

    /// The law of the `Setoid` instance whose `≈` all of these relations are.
    /// The search for `Trans` can't find it: `Matrix::setoid.same` computes to
    /// what the instance says, and no longer tells which instance it was.
    fn of_setoid(&mut self, law: &str, relations: &[(E, u32)]) -> Result<Option<(E, E)>> {
        let relation = relations[0].0;
        for &(r, _) in &relations[1..] { if !self.same(relation, r)? { return Ok(None) } }
        match self.setoid_of(relation).and_then(|setoid| self.class_field(setoid, law)) {
            Ok((law, _)) => Ok(Some((law, relation))),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(None),
        }
    }

    /// The law of the `Order` instance whose `<`, `<=` and `≈` these two relations are.
    fn of_order(&mut self, relations: &[(E, u32)]) -> Result<Option<(E, E)>> {
        use super::ordered::Relation::*;
        let [(first, _), (second, _)] = *relations else { return Ok(None) };
        if self.module.library("std::order::core", "Order::le_of_same_of_le").is_none() { return Ok(None) }
        let order = match self.order_of(first)? { Some(o) => Some(o), None => self.order_of(second)? };
        let Some(mut o) = order else { return Ok(None) };
        let (Some(a), Some(b)) = (self.relation(&mut o, first)?, self.relation(&mut o, second)?) else { return Ok(None) };
        let (law, result) = match (a, b) {
            (Lt, Lt) => (self.order_field(&o, "lt_trans")?.0, o.lt),
            (Lt, Le) => (self.order_law(&o, "lt_of_lt_of_le", &[])?.0, o.lt),
            (Le, Lt) => (self.order_law(&o, "lt_of_le_of_lt", &[])?.0, o.lt),
            (Le, Le) => (self.order_field(&o, "le_trans")?.0, o.le),
            (Lt, Same) => (self.order_law(&o, "lt_of_lt_of_same", &[])?.0, o.lt),
            (Same, Lt) => (self.order_law(&o, "lt_of_same_of_lt", &[])?.0, o.lt),
            (Le, Same) => (self.order_law(&o, "le_of_le_of_same", &[])?.0, o.le),
            (Same, Le) => (self.order_law(&o, "le_of_same_of_le", &[])?.0, o.le),
            (Same, Same) => return Ok(None),
        };
        Ok(Some((law, result)))
    }

    /// The class at these relations, with a hole for each one that is left.
    /// Its relations are on one type, which those of a step may not be.
    fn wanted(&mut self, class: &str, s: &Step, relations: &[(E, u32)]) -> Result<std::result::Result<E, ()>> {
        let id = self.module.library(HOME, class)
            .ok_or_else(|| err(format!("calc needs `{class}` to join these steps. Add `import {HOME};`")))?;
        let level = self.carrier_level(s.from, 0)?;
        let mut args = vec![(s.from, self.a.put(Sort(level))?)];
        for &(r, level) in relations {
            let sort = self.a.put(Sort(level))?;
            let to = self.a.shift(s.to, 1)?;
            let inner = self.a.put(Pi(to, sort))?;
            args.push((r, self.a.put(Pi(s.from, inner))?));
        }
        let (mut x, mut t) = self.global(id, None)?;
        let mut args = args.into_iter();
        loop {
            t = self.a.whnf(self.module, t, 0)?;
            let Pi(dom, cod) = self.a.get(t) else { return Ok(Ok(x)) };
            let arg = match args.next() {
                Some((arg, ty)) => {
                    if self.tried(|el| el.a.attempt(el.module, ty, dom, false))?.is_err() { return Ok(Err(())) }
                    arg
                }
                None => self.a.fresh(self.ctx, dom)?,
            };
            x = self.a.put(App(x, arg))?;
            t = self.a.sub(cod, arg)?;
        }
    }

    /// An instance, or a law that an ordinary parameter brings along.
    fn instance(&mut self, ty: E) -> Result<Option<E>> {
        let given = (0..self.ctx.len()).filter(|&i| matches!(self.a.head_of(self.ctx[i].1),
            Global(id, _) if self.module.families.contains_key(&id))).collect::<Vec<_>>();
        let locals = std::mem::replace(&mut self.locals, given);
        let found = self.tried(|el| el.algebra_instance(ty));
        self.locals = locals;
        Ok(found?.ok())
    }

    /// The relation as one of the steps wrote it, where that is the same.
    fn spelling(&mut self, given: E, written: [E; 2]) -> Result<E> {
        for r in written { if self.a.alike(given, r)? { return Ok(r) } }
        for r in written { if self.tried(|el| el.a.attempt(el.module, given, r, false))?.is_ok() { return Ok(r) } }
        Ok(given)
    }

    fn unjoined(&mut self, p: &Step, q: &Step, wanted: Option<E>) -> Box<Error> {
        let (first, second) = if p.steps.0 < q.steps.0 { (p, q) } else { (q, p) };
        let [a, b] = [first, second].map(|s| {
            let label = if s.steps.0 == s.steps.1 { format!("step {}", s.steps.0) } else { format!("steps {} to {}", s.steps.0, s.steps.1) };
            format!("{label}: {}", self.format_local(s.claim, self.ctx.len()))
        });
        let reason = match wanted {
            Some(ty) => {
                // What they would give is the hole at the end.
                let text = self.format_local(ty, self.ctx.len());
                format!("there is no instance of {}", text.rsplit_once(", ?").map_or(text.clone(), |(text, _)| format!("{text}, _)")))
            }
            None => "their relations aren't on one type".into(),
        };
        err(format!("calc can't join these steps\n {a}\n {b}\n{reason}"))
    }
}
