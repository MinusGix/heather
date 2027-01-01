//! The last steps: from the solver's refutation to a term that the kernel can
//! check. See `clause.hthr` for the parts of the certificate.
use super::*;

/// How step `i` of `count` finds the clause of the earlier step `j`: whether
/// to go to the first part, at each turn. This follows `run` in `clause.hthr`,
/// with the steps in the shape that [Front::tree] gives them.
fn way_to(j: usize, i: usize, count: usize) -> Vec<bool> {
    let (mut from, mut to) = (0, count);
    let mut way = vec![];
    let mut found = false;
    while to - from > 1 {
        let half = from + (to - from) / 2;
        if found {
            way.push(j < half);
            if j < half { to = half } else { from = half }
        } else if i < half {
            to = half;
        } else if j < half {
            // Everything that came between is in front of this part.
            way.clear();
            let (mut a, mut b) = (half, to);
            while b - a > 1 {
                let h = a + (b - a) / 2;
                if i < h { b = h } else { a = h; way.push(false) }
            }
            way.push(true);
            found = true;
            to = half;
        } else {
            from = half;
        }
    }
    way
}

/// Short hint lists can pass the branch straight to the next propagation.
/// Longer ones use a balanced tree of hints. A deep chain of learned
/// clauses also needs a tree of steps, to keep references shallow.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Form { Direct, Hints, Tree }

fn forms(r: &Refutation) -> Vec<Form> {
    const MAX_DEPTH: usize = 640;
    let given = r.given.len();
    let mut depths: Vec<usize> = Vec::with_capacity(r.learned.len());
    let mut forms = Vec::with_capacity(r.learned.len());
    for step in &r.learned {
        let depth = |p: usize| p.checked_sub(given).map_or(0, |i| depths[i]);
        let (form, height) = if step.hints.len() <= 16 {
            // assume(P, set), then propagate(P, branch, clause, literal)
            // in order, and finally learn(P, branch, last).
            let mut branch = 2;
            for &(c, _) in &step.hints {
                branch = (branch + 3).max(depth(c) + 2);
            }
            (Form::Direct, (branch + 2).max(depth(step.last) + 1))
        } else {
            // Leave room for the path through outcome, Step, Hint and
            // Given, and the applications at each level of Both.
            let levels = step.hints.len().next_power_of_two().ilog2() as usize;
            let parents = step.hints.iter().map(|h| h.0).chain([step.last]);
            let before = parents.map(depth).max().unwrap_or(0);
            (Form::Hints, before + 8 + 3 * levels)
        };
        // Once a parent is in the tree, each use of it is there too.
        depths.push(height);
        forms.push(if height > MAX_DEPTH { Form::Tree } else { form });
    }
    forms
}

#[test]
fn deep_chains_route_each_reference_through_the_tree() {
    use heather_sat::circuit::{Given, Learned};
    let given = Given { line: 0, at: 0, rule: [None; 4], reads: [None; 4] };
    let mut r = Refutation { given: vec![given], learned: vec![] };
    let hint = |i| (i, Literal { var: 0, yes: true });
    let step = |hints, last| Learned { clause: vec![], hints, last };
    // Each successive clause needs the previous one.
    for i in 0..650 { r.learned.push(step(vec![], i)); }
    // An independent derivation can still use either short form.
    r.learned.push(step(vec![hint(0); 16], 0));
    r.learned.push(step(vec![hint(0); 17], 0));
    // One reference to a deep clause, even in the first hint, suffices.
    r.learned.push(step(vec![hint(650)], 0));
    let forms = forms(&r);
    assert!(matches!(forms[0], Form::Direct));
    assert!(matches!(forms[649..], [Form::Tree, Form::Direct, Form::Hints, Form::Tree]));
}

/// The families, bits and lines that a refutation needs, with new numbers.
/// Everything else would only make each clause longer.
struct Needed { families: Vec<Option<u32>>, pool: Vec<Option<u32>>, lines: Vec<usize>, stride: u32, vars: u32 }

/// Within a run, slot i denotes the original wire numbered i + skipped.
struct Run { first: u32, skipped: u32 }

impl Needed {
    /// Keep the circuit's stride for the wire proofs. The hints and clauses
    /// only need slots for the variables the refutation actually reads.
    fn renumber(&self, r: &mut Refutation, stride: u32) -> (u32, Vec<Run>) {
        fn variables(r: &mut Refutation) -> impl Iterator<Item = &mut u32> {
            let inputs = r.given.iter_mut().flat_map(|g| g.reads.iter_mut().flatten());
            let learned = r.learned.iter_mut().flat_map(|s| {
                s.clause.iter_mut().chain(s.hints.iter_mut().map(|h| &mut h.1))
            });
            inputs.chain(learned.map(|l| &mut l.var))
        }
        for g in &mut r.given {
            // The first line is the goal.
            if g.line > 0 { g.line = self.lines.binary_search(&(g.line - 1)).unwrap() + 1 }
        }
        let mut slots = vec![0; self.vars as usize];
        // Even a constant gate takes a variable for an unused port.
        slots[0] = 1;
        for v in variables(r) {
            *v = match (*v / stride, *v % stride) {
                (0, k) => self.pool[k as usize].unwrap(),
                (j, i) => self.families[j as usize].unwrap() * self.stride + i,
            };
            slots[*v as usize] = 1;
        }

        // A branch of the lookup tree costs more than saving a few bits.
        const MIN_GAP: u32 = 8;
        let mut runs = vec![Run { first: 0, skipped: 0 }];
        let (mut end, mut skipped) = (0, 0);
        for (i, slot) in slots.iter_mut().enumerate() {
            if *slot == 0 { continue }
            let v = i as u32;
            if v - end >= MIN_GAP {
                skipped += v - end;
                runs.push(Run { first: v - skipped, skipped });
            }
            *slot = v - skipped;
            end = v + 1;
        }
        if skipped > 0 {
            for v in variables(r) { *v = slots[*v as usize]; }
        }
        (end - skipped, runs)
    }
}

impl Front<'_, '_, '_> {
    pub(super) fn finish(mut self, goal: Local, judged: read::Judged, skipped: &[String]) -> Result<Local> {
        let claim = self.bit(judged.bit)?;
        if let Some(words) = judged.words && let Some(proof) = self.rewritten_goal(words)? {
            // Reading the goal and its hypotheses created holes for the circuit.
            // Settle them even when the proof uses no wires.
            self.number_all(None)?;
            return Ok(proof);
        }
        // The first line says that the goal is false.
        let denied = self.circuit.wire(Wire::Inverted(claim.wire));
        let none = self.nothing();
        self.circuit.lines.push(Line { gate: Kind::IsTrue.truth(), count: 1, inputs: [denied, none, none, none] });
        self.circuit.lines.extend(self.lines.iter().map(|l| l.line.clone()));
        self.circuit.stride = self.families.iter().map(|f| f.width).max().unwrap_or(0).max(self.pool.len() as u32).max(1);
        let mut refutation = match self.circuit.decide(CONFLICTS) {
            Ok(Decision::Impossible(r)) => r,
            Ok(Decision::Possible(values)) => return Err(self.counterexample(&values, skipped)),
            Err(heather_sat::SatError::Unknown) => return Err(err("bv_decide: the solver gave up. Try a smaller width, or prove part of the goal as a lemma")),
            Err(e) => return Err(err(format!("bv_decide: the solver failed ({e:?})"))),
        };
        let needed = self.needed(&refutation, claim)?;
        let (half, runs) = needed.renumber(&mut refutation, self.circuit.stride);
        self.number_all(Some(&needed))?;
        let w = self.wire(denied)?;
        let first = self.call("BvDecide::says_true", &[w])?;
        let first = self.el.a.zonk(first)?;
        // Proof that every line but the first holds, from the last to the first.
        let mut statements = vec![(Kind::IsTrue, first)];
        for &i in &needed.lines { statements.push((self.lines[i].kind, self.el.a.zonk(self.lines[i].statement)?)); }
        let mut rest = self.call("BvDecide::Done", &[])?;
        let mut all = self.call("BvDecide::no_lines", &[self.value])?;
        let mut circuits = vec![rest];
        for (&i, &(_, statement)) in needed.lines.iter().zip(&statements[1..]).rev() {
            all = self.call("BvDecide::one_more", &[self.value, statement, rest, self.lines[i].proof, all])?;
            rest = self.call("BvDecide::Also", &[statement, rest])?;
            circuits.push(rest);
        }
        circuits.push(self.call("BvDecide::Also", &[first, rest])?);
        circuits.reverse();
        let sizes = [self.small(half)?, self.small(needed.stride)?, self.place(&runs)?];
        let certificate = self.certificate(&refutation, half, sizes, &circuits, &statements)?;
        let wire = self.wire(claim.wire)?;
        let done = self.el.a.put(N::Refl(Local::NAT, self.zero))?;
        self.call("BvDecide::conclude_packed", &[goal, judged.bit, judged.reflects, wire, rest, sizes[0], sizes[1], sizes[2],
            certificate, done, self.value, claim.proof, all])
    }

    /// What is left when a refutation doesn't use every line: the lines it
    /// names, and the families and bits that their proofs mention.
    fn needed(&mut self, r: &Refutation, claim: Carried) -> Result<Needed> {
        let mut lines: Vec<usize> = r.given.iter().filter_map(|g| g.line.checked_sub(1)).collect();
        lines.sort_unstable();
        lines.dedup();
        let mut families = vec![false; self.families.len() + 1];
        let mut pool = vec![false; self.pool.len()];
        let mut numbers: HashMap<N, &mut bool> = HashMap::default();
        for (f, used) in self.families.iter().zip(&mut families[1..]) { numbers.insert(self.el.a.get(f.index), used); }
        for (b, used) in self.pool.iter().zip(&mut pool) { numbers.insert(self.el.a.get(b.1), used); }
        let mut terms = vec![claim.proof];
        terms.extend(lines.iter().map(|&i| self.lines[i].proof));
        let mut seen: HashMap<Local, ()> = HashMap::default();
        while let Some(x) = terms.pop() {
            if seen.insert(x, ()).is_some() { continue }
            self.el.a.tick(self.d)?;
            let node = self.el.a.get(x);
            match node {
                N::Meta(_) => if let Some(used) = numbers.get_mut(&node) { **used = true },
                _ => { node.map(|y, _| { terms.push(y); Ok(y) })?; }
            }
        }
        // The first family is always there.
        families[0] = true;
        let number = |used: &[bool]| {
            let mut next = 0;
            used.iter().map(|u| u.then(|| { next += 1; next - 1 })).collect::<Vec<_>>()
        };
        let (families, pool) = (number(&families), number(&pool));
        let widths = self.families.iter().zip(&families[1..]).filter(|(_, j)| j.is_some()).map(|(f, _)| f.width);
        let stride = widths.max().unwrap_or(0).max(pool.iter().flatten().count() as u32).max(1);
        let vars = families.iter().flatten().count() as u32 * stride;
        Ok(Needed { families, pool, lines, stride, vars })
    }

    /// Settle the numbers of the families and bits, and what each stands for.
    fn number_all(&mut self, needed: Option<&Needed>) -> Result<()> {
        let mut rows = vec![];
        for i in 0..self.families.len() {
            let j = needed.and_then(|n| n.families[i + 1]);
            // The number of an unused family doesn't matter.
            let index = self.small(j.unwrap_or(0))?;
            self.el.a.attempt(self.el.module, self.families[i].index, index, false)?;
            if j.is_some() { rows.push(self.families[i].row) }
        }
        let mut pooled = vec![];
        for i in 0..self.pool.len() {
            let k = needed.and_then(|n| n.pool[i]);
            let index = self.small(k.unwrap_or(0))?;
            self.el.a.attempt(self.el.module, self.pool[i].1, index, false)?;
            if k.is_some() { pooled.push(self.pool[i].0) }
        }
        // Wires written from now on have the numbers in them.
        self.wire_terms.clear();
        let mut families = self.call("BvDecide::NoFamily", &[])?;
        for row in rows.into_iter().rev() { families = self.call("BvDecide::AndFamily", &[row, families])?; }
        let mut pool = self.call("BvDecide::NoBit", &[])?;
        for b in pooled.into_iter().rev() { pool = self.call("BvDecide::AndBit", &[b, pool])?; }
        let pool = self.call("BvDecide::pooled", &[pool])?;
        let families = self.call("BvDecide::AndFamily", &[pool, families])?;
        let value = self.call("BvDecide::read", &[families])?;
        self.el.a.attempt(self.el.module, self.value, value, false)
    }

    /// A balanced lookup from a slot to its wire number. The library checks
    /// the result against the actual wire before it will use a literal.
    fn place(&mut self, runs: &[Run]) -> Result<Local> {
        if let [run] = runs {
            let amount = self.small(run.skipped)?;
            return self.call("BvDecide::offset", &[amount])
        }
        let (a, b) = runs.split_at(runs.len() / 2);
        let args = [self.small(b[0].first)?, self.place(a)?, self.place(b)?];
        self.call("BvDecide::divide", &args)
    }

    /// The refutation as a closed term, a clause with no literals.
    fn certificate(&mut self, r: &Refutation, half: u32, [vars, stride, place]: [Local; 3], circuits: &[Local], statements: &[(Kind, Local)]) -> Result<Local> {
        let problem = self.call("BvDecide::packed_problem", &[vars, stride, place, circuits[0]])?;
        let ok = self.checked()?;
        let mut names: HashMap<u32, Local> = HashMap::default();
        let mut variable = |el: &mut Self, v: u32| -> Result<Local> {
            if let Some(&x) = names.get(&v) { return Ok(x) }
            let i = el.small(v)?;
            let x = el.call("BvDecide::variable", &[problem, i, ok])?;
            names.insert(v, x);
            Ok(x)
        };
        // The lines, each split off from those that follow.
        let mut later = self.call("BvDecide::packed_lines", &[vars, stride, place, circuits[0]])?;
        let mut lines = vec![];
        for (i, &(_, statement)) in statements.iter().enumerate() {
            let args = [problem, statement, circuits[i + 1], later];
            lines.push(self.call("BvDecide::first_line", &args)?);
            later = self.call("BvDecide::later_lines", &args)?;
        }
        let some = variable(self, 0)?;
        let other = self.call("BvDecide::either", &[problem, some])?;
        let mut rules: HashMap<(Kind, Rule), Local> = HashMap::default();
        let mut clauses = vec![];
        for g in &r.given {
            let (kind, statement) = statements[g.line];
            let rule = match rules.get(&(kind, g.rule)) {
                Some(&rule) => rule,
                None => {
                    let mut args = vec![self.gate(kind)?];
                    for u in g.rule {
                        args.push(match u {
                            None => self.call("BvDecide::Unused", &[])?,
                            Some(b) => {
                                let b = self.bool(b)?;
                                self.call("BvDecide::Says", &[b])?
                            }
                        });
                    }
                    args.push(ok);
                    let rule = self.call("BvDecide::rule", &args)?;
                    rules.insert((kind, g.rule), rule);
                    rule
                }
            };
            let mut args = vec![problem, statement, lines[g.line], rule, self.small(g.at)?, ok];
            for v in g.reads { args.push(match v { Some(v) => variable(self, v)?, None => some }); }
            args.push(other);
            clauses.push(self.call("BvDecide::instance", &args)?);
        }
        // When a single gate is false, there is nothing to learn.
        if r.learned.is_empty() { return Ok(*clauses.last().unwrap()) }
        enum Source { Given(Local), Earlier(usize) }
        let forms = forms(r);
        let count = forms.iter().filter(|&&f| f == Form::Tree).count();
        let mut sources: Vec<_> = clauses.into_iter().map(Source::Given).collect();
        let mut literals: HashMap<Literal, Local> = HashMap::default();
        let mut steps = Vec::with_capacity(count);
        for (step, form) in r.learned.iter().zip(forms) {
            let source = |el: &mut Self, c: usize| -> Result<Local> {
                let at = match sources[c] {
                    Source::Given(clause) if form == Form::Direct => return Ok(clause),
                    Source::Given(clause) => return el.call("BvDecide::Given", &[problem, clause]),
                    Source::Earlier(i) => i,
                };
                // Once a chain crosses the limit all its descendants
                // are in the tree as well, so the path is in scope.
                debug_assert!(form == Form::Tree && at < steps.len());
                let mut way = el.call("BvDecide::Here", &[])?;
                for first in way_to(at, steps.len(), count).into_iter().rev() {
                    way = el.call(if first { "BvDecide::First" } else { "BvDecide::Second" }, &[way])?;
                }
                el.call("BvDecide::Earlier", &[problem, way])
            };
            let set = self.set_of(&step.clause, half as usize)?;
            let mut branch = if form == Form::Direct { Some(self.call("BvDecide::assume", &[problem, set])?) } else { None };
            let mut hints = vec![];
            for &(c, l) in &step.hints {
                let literal = match literals.get(&l) {
                    Some(&t) => t,
                    None => {
                        let v = variable(self, l.var)?;
                        let t = self.call(if l.yes { "BvDecide::yes" } else { "BvDecide::no" }, &[problem, v])?;
                        literals.insert(l, t);
                        t
                    }
                };
                let c = source(self, c)?;
                if let Some(b) = branch {
                    branch = Some(self.call("BvDecide::propagate", &[problem, b, c, literal])?);
                } else {
                    hints.push(self.call("BvDecide::Hint", &[problem, c, literal])?);
                }
            }
            let last = source(self, step.last)?;
            if let Some(b) = branch {
                let clause = self.call("BvDecide::learn", &[problem, b, last])?;
                sources.push(Source::Given(clause));
                continue
            }
            let hints = if hints.is_empty() { self.call("BvDecide::NoHint", &[problem])? }
                else { self.tree("BvDecide::Both", problem, &hints)? };
            let args = [problem, set, hints, last];
            let step = self.call("BvDecide::Step", &args)?;
            if form == Form::Tree {
                sources.push(Source::Earlier(steps.len()));
                steps.push(step);
            } else {
                let clause = self.call("BvDecide::outcome", &[problem, other, step])?;
                sources.push(Source::Given(clause));
            }
        }
        if let Some(&Source::Given(last)) = sources.last() { return Ok(last) }
        let steps = self.tree("BvDecide::Then", problem, &steps)?;
        self.call("BvDecide::outcome", &[problem, other, steps])
    }

    fn tree(&mut self, node: &'static str, problem: Local, parts: &[Local]) -> Result<Local> {
        if let [one] = parts { return Ok(*one) }
        let (first, second) = parts.split_at(parts.len() / 2);
        let args = [problem, self.tree(node, problem, first)?, self.tree(node, problem, second)?];
        self.call(node, &args)
    }

    fn set_of(&mut self, clause: &[Literal], half: usize) -> Result<Local> {
        let mut set = vec![0u64; (2 * half).div_ceil(64)];
        for l in clause {
            let i = l.var as usize + if l.yes { 0 } else { half };
            set[i / 64] |= 1 << (i % 64);
        }
        while set.last() == Some(&0) { set.pop(); }
        self.number(set)
    }

}
