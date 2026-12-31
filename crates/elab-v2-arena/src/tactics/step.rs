//! `rw(h); p`: change the goal along `h: a = b` or `h: a ≈ b`, and prove what
//! it says then by `p`. Every `a` in the goal becomes `b`.
//!
//! An equation works in any goal. Along `≈` each function around the place has
//! to respect `≈`, which a theorem says that `register rw name;` adds:
//!
//! ```text
//! theorem abs_congr({ x, y: K }, h: x ≈ y): abs(x) ≈ abs(y)
//! theorem Order::le_congr({ x, x2, y, y2: K }, h: x <= y, hx: x ≈ x2, hy: y ≈ y2): x2 <= y2
//! ```
//!
//! The parts can have other types than the whole, each with its own `≈`, as in
//! `A * B` for matrices.
//!
//! The first kind is about a value. The second is about a statement: it takes
//! the statement itself, and how its parts change.
//!
//! `P ↔ Q` is `≈` for statements (`std::core::relation::setoid`), so a statement is
//! a value too, and changes inside of `∧`, `∨`, `¬`, `→`, `∀` and `∃`. A part like
//! `a <= c` gives its `↔` by the theorem about `<=`, used once for each direction.
use super::*;
use crate::ensure;
use crate::solve::Node as S;
use heather_k1::hash::{HashMap, HashSet};

const SETOID: &str = "std::core::relation::setoid";
const LOGIC: &str = "std::core::logic";

/// What changes: `from` becomes `to`, by `proof: from ~ to`.
struct Rule {
    relation: Local, from: Local, to: Local, proof: Local,
    /// The type of both sides, for an equation.
    equation: Option<Local>,
}

/// Where a rule comes from: what is written, or the equation of a function that
/// is named there.
#[derive(Clone, Copy)]
enum Source { Written(Index), Equation(u32, Index) }

/// The changed term, and why it is related to the one before.
type Changed = Option<(Local, Local)>;

/// A changed statement, a hole for its proof, and the proof of the one before.
/// With a proof of the one before, the last is a proof of the changed one.
type Restated = Option<(Local, Local, Local)>;

/// What says that something respects `≈`: a registered theorem, or an entry of
/// the context, such as `∀ x, y: K, x ≈ y → f(x) ≈ f(y)`.
#[derive(Clone, Copy)]
enum Law { Known(u32), Given(usize) }

/// The theorems about a function, and about a relation.
#[derive(Default)]
pub(in super::super) struct Congruences { values: HashMap<u32, Vec<u32>>, statements: HashMap<u32, Vec<u32>> }

/// Where a rule such as `add_congr` gets each of its arguments from: an
/// argument of the old or of the new term, why the two are the same, or an
/// instance of a class.
#[derive(Clone, Copy, PartialEq)]
enum Slot { Old(usize), New(usize), Same(usize), Instance }

/// A rule for one type, with its instances. The next use differs only by the
/// values, so a long sum needs little for each part. `about` is the `≈` of the
/// whole, and `parts` has one for each `Slot::Same`.
struct Ready { id: u32, theorem: Local, at: usize, arity: usize, slots: Vec<Slot>, types: Vec<(usize, Local)>, instances: Vec<Local>, about: Same, parts: Vec<Same> }

/// The equivalence relation `rw` walks along: either a `Setoid<A>` instance or
/// universe-polymorphic `Iff` (which spans arbitrary universes via `iff_{refl,sym,trans}`).
#[derive(Clone, Copy, PartialEq)]
enum Equiv {
    Setoid(Local, Local),
    Iff,
}

/// The `≈` that a term changes along, in the context of the term. Each part of
/// a call can have another, as `c` in `f(a, c)` with `f: A → B → A`.
#[derive(Clone, Copy, PartialEq)]
struct Same { equiv: Equiv, by_rule: bool }

/// Read `f(x) ≈ f(y)` because of `x ≈ y`, if there is nothing else to it.
/// Tells too which arguments are types.
fn slots(ty: &heather_k1::Expr) -> Option<(Vec<Slot>, Vec<usize>)> {
    use heather_k1::Node as N;
    let (mut end, mut taken) = (ty.clone(), vec![]);
    while let N::Pi(dom, rest) = &*end.clone() { taken.push(dom.clone()); end = rest.clone(); }
    let (_, sides) = end.spine();
    let [.., x, y] = &sides[..] else { return None };
    let ((_, old), (_, new)) = (x.spine(), y.spine());
    if old.is_empty() || old.len() != new.len() { return None }
    let (mut slots, mut types) = (vec![], vec![]);
    for (i, dom) in taken.iter().enumerate() {
        let own = (taken.len() - 1 - i) as u32;
        let place = |args: &[heather_k1::Expr]| args.iter().position(|a| matches!(**a, N::Var(v) if v == own));
        slots.push(match (place(&old), place(&new)) {
            (Some(j), Some(k)) if j != k => return None,
            (Some(j), _) => { if matches!(**dom, N::Sort(_)) { types.push(j); } Slot::Old(j) }
            (None, Some(j)) => Slot::New(j),
            (None, None) => {
                let (_, args) = dom.spine();
                let slot = |x: &heather_k1::Expr| if let N::Var(v) = **x { i.checked_sub(1 + v as usize).map(|at| slots[at]) } else { None };
                match &args[..] {
                    [.., x, y] if let (Some(Slot::Old(j)), Some(Slot::New(k))) = (slot(x), slot(y)) && j == k => Slot::Same(j),
                    // An instance comes before all values.
                    _ if slots.iter().all(|s| matches!(s, Slot::Old(j) if types.contains(j)) || *s == Slot::Instance) => Slot::Instance,
                    _ => return None,
                }
            }
        });
    }
    // Every new value has a reason.
    slots.iter().all(|s| !matches!(s, Slot::New(j) if !slots.contains(&Slot::Same(*j)))).then_some((slots, types))
}

/// A rule that isn't for a certain place yet, with the function that it is about and how many
/// arguments that has there.
#[derive(Clone, Copy)]
struct Open {
    source: Source,
    reverse: bool,
    call: (S, usize),
    /// How long the context was where the rule was read last. It fits no place there, so
    /// it isn't read again for the parts, up to the next binder.
    read_at: usize,
}

struct Walk {
    /// The hypotheses that could be laws, the nearest first.
    given_laws: Vec<usize>,
    laws: std::sync::Arc<Congruences>,
    /// The `≈` or `↔` of the rule.
    equiv: Equiv,
    rule: Rule,
    /// Whether that equivalence is `↔`.
    statements: bool,
    /// The rule while it fits no place outside of the binders. Below each binder it is read again.
    open: Option<Open>,
    /// Whether an open rule changed something.
    changed: bool,
    /// How long the context of the goal is. The parts can be under binders.
    base: usize,
    /// The proof of the statement, if it is a hypothesis.
    given: Option<Local>,
    /// Which terms contain the old value, for those that were there before.
    parts: HashMap<(Local, usize), bool>,
    /// Which terms contain a call of `open.call` under an inner binder, for those that were there before.
    under_binder: HashMap<(Local, usize), bool>,
    old_terms: usize,
    /// The rules used so far that `direct` can apply.
    ready: Vec<Ready>,
    /// The first part that nothing could change.
    stuck: Option<String>,
    /// Why there is no proof for a new value, as in `y⁻¹`.
    unproved: Option<String>,
}

/// Whether `rw` can use a theorem of this type: it says `f(x) ≈ f(y)` because
/// of `x ≈ y`, or it takes a statement and proves the same one about other values.
pub(super) fn respects(ty: &heather_k1::Expr) -> bool { law_about(ty).is_some() }

/// The function or relation that a rule is about, and whether it is a relation.
fn law_about(ty: &heather_k1::Expr) -> Option<(u32, bool)> {
    use heather_k1::Node as N;
    let (mut end, mut taken) = (ty.clone(), vec![]);
    while let N::Pi(dom, rest) = &*end {
        let mut dom = dom.clone();
        while let N::Pi(_, rest) = &*dom { dom = rest.clone(); }
        taken.push(dom);
        end = rest.clone();
    }
    let head = |x: &heather_k1::Expr| if let N::Const(i, _) = &**x.spine().0 { Some(*i) } else { None };
    let relation = head(&end)?;
    let same = taken.iter().filter(|&t| head(t) == Some(relation)).count();
    if let [.., x, y] = &end.spine().1[..] && x != y && let Some(f) = head(x) && head(y) == Some(f) { return (same > 0).then_some((f, false)) }
    (same == 1).then_some((relation, true))
}

impl crate::Module {
    fn congruences(&self) -> Result<std::sync::Arc<Congruences>> {
        if let Some(known) = self.registrations.congruences.get() { return Ok(known.clone()) }
        let mut found = Congruences::default();
        for id in self.laws("rw") {
            let ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
            let (about, statement) = law_about(&ty).ok_or_else(|| err("a rule of `rw` says nothing about `≈`"))?;
            (if statement { &mut found.statements } else { &mut found.values }).entry(about).or_default().push(id);
        }
        Ok(self.registrations.congruences.get_or_init(|| found.into()).clone())
    }
}

impl crate::Arena {
    /// `x` with the first variable in the place of each `part`.
    pub(in super::super) fn abstracted(&mut self, x: Local, part: Local) -> Result<Local> { self.replaced(x, part, 0, &mut HashMap::default()) }

    fn replaced(&mut self, x: Local, part: Local, depth: u32, memo: &mut HashMap<(Local, u32), Local>) -> Result<Local> {
        if let Some(&y) = memo.get(&(x, depth)) { return Ok(y) }
        self.tick(depth as usize)?;
        // Equal terms need not be one node.
        let own = self.shift(part, depth)?;
        let y = if self.bound(x) == self.bound(own) && self.alike(x, own)? { self.put(S::Var(depth))? } else {
            let node = match self.get(x) {
                S::Var(i) if i >= depth => S::Var(i + 1),
                node => node.map(|y, binds| self.replaced(y, part, depth + binds, memo))?,
            };
            self.put(node)?
        };
        memo.insert((x, depth), y);
        Ok(y)
    }

    pub(in super::super) fn has_part(&mut self, part: Local, x: Local) -> Result<bool> {
        let mut shifted = vec![part];
        self.has_part_at(&mut shifted, x, 0, &mut HashSet::default())
    }

    fn has_part_at(&mut self, shifted: &mut Vec<Local>, x: Local, depth: u32, seen: &mut HashSet<(Local, u32)>) -> Result<bool> {
        if !seen.insert((x, depth)) { return Ok(false) }
        self.tick(depth as usize)?;
        while shifted.len() <= depth as usize {
            let next = self.shift(shifted[0], shifted.len() as u32)?;
            shifted.push(next);
        }
        let own = shifted[depth as usize];
        if self.bound(x) == self.bound(own) && self.alike(x, own)? { return Ok(true) }
        let mut found = false;
        self.get(x).map(|y, binds| {
            if !found && self.has_part_at(shifted, y, depth + binds, seen)? { found = true; }
            Ok(y)
        })?;
        Ok(found)
    }

    /// The parts that mention no variable of a binder inside, from the outside in.
    pub(in super::super) fn places(&mut self, x: Local, out: &mut Vec<Local>) -> Result<()> {
        let mut todo = vec![(x, 0)];
        let mut seen = HashSet::default();
        while let Some((x, depth)) = todo.pop() {
            self.tick(0)?;
            if !seen.insert((x, depth)) { continue }
            if !self.has_free_below(x, depth)? {
                let mut own = x;
                for _ in 0..depth { let v = self.put(S::Zero)?; own = self.sub(own, v)?; }
                out.push(own);
            }
            let mut parts = vec![];
            self.get(x).map(|y, binds| { parts.push((y, depth + binds)); Ok(y) })?;
            todo.extend(parts.into_iter().rev());
        }
        Ok(())
    }
}

/// The rule fits, and leaves something open that the place should have said.
const OPEN_PLACE: &str = "rw place";

/// Places that a rule didn't fit. The goal is looked at in several forms, and they
/// have most places in common.
#[derive(Default)]
struct Misses {
    /// Whether the two differ. If not, an equation was left open.
    places: HashMap<Local, bool>,
    /// The terms before this one stay when an attempt is undone. The place of a later
    /// one can be given to another.
    lasting: usize,
}
impl Misses {
    fn add(&mut self, x: Local, differs: bool) { if x.index() < self.lasting { self.places.insert(x, differs); } }
}

/// What [Elab::carried] replaces, in a context with `base` entries.
struct Carry {
    base: usize,
    ty: Local,
    from: Local,
    /// Levels of the binders whose types have changed, in order.
    changed: Vec<usize>,
}

impl Elab<'_, '_> {
    #[cold]
    pub(in super::super) fn rw_step(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        let (rest, rules) = args.split_last().unwrap();
        self.with_rules(rules, Some(rest.kind.value), goal, d)
    }

    /// `by rw(h)` for `x ≈ y`: both sides have to be the same in the end. For `x = y` this
    /// is `rw(h); Refl()`, which takes proofs in bars along. If a rule is still `open`, as a
    /// theorem is whose arguments the goal has to say, this tells what is wrong too.
    pub(super) fn rw_similar(&mut self, args: &[Node<Arg>], goal: Local, open: bool, d: usize) -> Result<Option<Local>> {
        let goal = self.a.beta(goal)?;
        if matches!(self.a.get(goal), S::Id(..)) {
            if open { return self.with_rules(args, None, goal, d).map(Some) }
            return Ok(self.tried(|el| el.with_rules(args, None, goal, d))?.ok())
        }
        let Some((relation, ..)) = self.sides(goal)? else { return Ok(None) };
        match self.equiv_of(relation) {
            Ok(_) => self.with_rules(args, None, goal, d).map(Some),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(None),
        }
    }

    fn closed(&mut self, goal: Local) -> Result<Local> {
        if let S::Id(ty, x, y) = self.a.get(goal) && self.tried(|el| el.equate(x, y))?.is_ok() { return self.a.put(S::Refl(ty, x)) }
        if let Some((relation, x, y)) = self.sides(goal)? && self.same(x, y)? {
            let equiv = self.equiv_of(relation)?;
            return self.equiv_refl(equiv, x)
        }
        Err(err(format!("after `rw` this is left to prove. Write `rw(…);` and then its proof\n  {}", self.format_local(goal, self.ctx.len()))))
    }

    fn with_rules(&mut self, rules: &[Node<Arg>], rest: Option<Index>, goal: Local, d: usize) -> Result<Local> {
        let Some((first, rules)) = rules.split_first() else {
            let Some(rest) = rest else { return self.closed(goal) };
            return self.while_waiting(false, |el| el.check(rest, goal, d))
        };
        let (next, hole, proof) = self.restated(first, goal, None, d)?;
        let p = self.with_rules(rules, rest, next, d + 1)?;
        self.equate(hole, p)?;
        self.a.zonk(proof)
    }

    /// `rw(h) in p`: a proof of what `p` says then, and what that is.
    #[cold]
    pub(in super::super) fn rw_hypothesis(&mut self, args: &[Node<Arg>], d: usize) -> Result<(Local, Local)> {
        let (p, rules) = args.split_last().unwrap();
        let (mut proof, mut ty) = self.infer(p.kind.value, d)?;
        for rule in rules { (ty, _, proof) = self.restated(rule, ty, Some(proof), d)?; }
        Ok((self.a.zonk(proof)?, ty))
    }

    /// Change a statement by a rule. For a goal, this makes a hole for the
    /// proof of the new one, and proves the old one by that. With a proof of the
    /// old one it proves the new one.
    fn restated(&mut self, first: &Node<Arg>, start: Local, given: Option<Local>, d: usize) -> Result<(Local, Local, Local)> {
        self.with_filled(&[start], |el| el.restated_now(first, start, given, d))
    }

    fn restated_now(&mut self, first: &Node<Arg>, start: Local, given: Option<Local>, d: usize) -> Result<(Local, Local, Local)> {
        self.resolve_known()?;
        self.settle_inferred()?;
        self.link_universes()?;
        let start = self.a.zonk(start)?;
        let mut start = self.a.beta(start)?;
        let mut goal = start;
        let (i, reverse) = match self.ast[first.kind.value].kind {
            X::Unary(s::Unary::Neg, i) => (i, true),
            _ => (first.kind.value, false),
        };
        // A function alone stands for what it does.
        let i = match self.function_named(i) {
            Some(id) if !reverse => match self.own_equation(id) {
                Some(eq) => Source::Equation(eq, i),
                None => {
                    let mut next = self.with_body(id, start, d)?;
                    if next.is_none() {
                        // An operation of a class may be this function.
                        let inside = self.opened(start, d)?;
                        if inside != start { next = self.with_body(id, inside, d)?; }
                    }
                    let Some(next) = next else {
                        let (f, goal) = (self.head_text(i), self.format_local(start, self.ctx.len()));
                        let place = if given.is_some() { "this hypothesis" } else { "the goal" };
                        return Err(err(format!("rw found no `{f}(…)` in {place} that can take a step\n  {goal}")).at(first.span))
                    };
                    let hole = match given { Some(p) => p, None => self.a.fresh(self.ctx, next)? };
                    return Ok((next, hole, hole))
                }
            },
            _ => Source::Written(i),
        };
        let mut misses = Misses::default();
        let mut found = self.rule_in(i, goal, reverse, &mut misses, d)?;
        // A goal is shown after the steps that are plain to see.
        if found.is_none() {
            let shown = self.a.plain(self.module, goal, d)?;
            if shown != goal { (start, goal) = (shown, shown); found = self.rule_in(i, goal, reverse, &mut misses, d)?; }
        }
        // The name of a statement hides what it says: first as it is written,
        // then without the name.
        for _ in 0..8 {
            if found.is_some() { break }
            let inside = self.a.unfold(self.module, goal)?;
            if inside == goal { break }
            goal = inside;
            found = self.rule_in(i, goal, reverse, &mut misses, d)?;
        }
        if found.is_none() {
            found = self.inside_a_side(i, start, reverse, &mut misses, d)?;
        }
        // An operation of a class may be the function that the rule is about.
        if found.is_none() {
            let inside = self.opened(start, d)?;
            if inside != start { found = self.rule_in(i, inside, reverse, &mut misses, d)?; }
        }
        if found.is_none() && let Some(found) = self.below_binders(i, start, reverse, given, &mut misses, d)? { return Ok(found) }
        let Some((mut goal, mut rule)) = found else {
            let rule = self.rule_of(i, start, reverse, &mut misses, d)?;
            let under = !self.is_iff(rule.relation) && self.a.unsolved(rule.from)? != 0 && self.under_a_binder(rule.from, start)?;
            let from = self.with_blanks(rule.from)?;
            let goal = self.format_local(start, self.ctx.len());
            let place = if given.is_some() { "this hypothesis" } else { "the goal" };
            let mut text = format!("rw found no `{from}` in {place}\n  {goal}");
            if under { text += "\nOne is there about the variable of a binder, as in `∑ i < n, f(i)`, and `rw` can't change that. Use the theorem about what binds it, as in `apply K.sum_congr;`"; }
            return Err(err(text).at(first.span))
        };
        let mut old = None;
        if let Some(ty) = rule.equation && let Some(part) = self.about_old(ty, rule.from, goal)? {
            // A proof in it is about the old value. Along `≈` a new one can do.
            let Some(found) = self.equation_as_same(ty, &rule)? else {
                let [from, to] = [rule.from, rule.to].map(|t| self.format_local(t, self.ctx.len()));
                return Err(err(format!("rw can't change `{from}` to `{to}` here: {part} in the goal is about `{from}`, and would have to change too")).at(first.span))
            };
            (rule, old) = (found, Some(part));
        }
        if let Some(ty) = rule.equation {
            // Proofs in bars go along with what they are about.
            let carried = self.carried(ty, rule.from, goal)?;
            let body = match carried { Some(_) => goal, None => self.a.abstracted(goal, rule.from)? };
            let next = match carried {
                Some(x) => { let x = self.a.instantiate(x, &[rule.to, rule.proof])?; self.a.beta(x)? }
                None => self.a.sub(body, rule.to)?,
            };
            // For a goal, from `P(to)` back to `P(from)`, along `to = from`.
            let hole = match given { Some(p) => p, None => self.a.fresh(self.ctx, next)? };
            let (path, begin) = if given.is_some() { (rule.proof, rule.from) } else { (self.turn_equation(ty, &rule)?, rule.to) };
            let body = if let Some(x) = carried {
                let path = if given.is_some() { self.a.put(S::Var(0))? } else { self.path_through(ty, &rule)? };
                let whole = self.a.put(S::Lam(ty, x))?;
                let whole = self.a.put(S::Lam(ty, whole))?;
                let (whole, v) = (self.a.shift(whole, 2)?, self.a.put(S::Var(1))?);
                self.a.apply(whole, &[v, path])?
            } else {
                let whole = self.a.put(S::Lam(ty, body))?;
                let (whole, v) = (self.a.shift(whole, 2)?, self.a.put(S::Var(1))?);
                self.a.put(S::App(whole, v))?
            };
            let body = self.a.beta(body)?;
            let begin = self.a.shift(begin, 1)?;
            let (own, v) = (self.a.shift(ty, 1)?, self.a.put(S::Var(0))?);
            let equal = self.a.put(S::Id(own, begin, v))?;
            let motive = self.a.put(S::Lam(equal, body))?;
            let motive = self.a.put(S::Lam(ty, motive))?;
            return Ok((next, hole, self.a.put(S::J(motive, hole, path))?))
        }
        let equiv = self.equiv_of(rule.relation)?;
        let mut walk = self.walk(rule, equiv, given, d)?;
        loop {
            if let Some(found) = self.statement(&mut walk, goal, d)? { return Ok(found) }
            let inside = self.a.unfold(self.module, goal)?;
            if inside == goal { break }
            goal = inside;
        }
        let [start, from, to] = [start, walk.rule.from, walk.rule.to].map(|t| self.format_local(t, self.ctx.len()));
        if let Some(why) = walk.unproved { return Err(err(format!("rw can't change `{from}` to `{to}`: {why}")).at(first.span)) }
        let stuck = walk.stuck.unwrap_or(start);
        if let Some(part) = old {
            return Err(err(format!("rw can't change `{from}` to `{to}` here: {part} in the goal is about `{from}`. With a new proof the value is only `≈` the old one, and no theorem says that `{stuck}` respects that")).at(first.span))
        }
        Err(err(format!("rw can't change `{from}` to `{to}` in `{stuck}`: no theorem says that this respects `≈`. One that does can be added with `register rw name;`")).at(first.span))
    }

    /// Change a statement along `↔` in places that are about the variables of binders. Below
    /// each binder, that is the first place that the rule fits.
    fn below_binders(&mut self, i: Source, start: Local, reverse: bool, given: Option<Local>, misses: &mut Misses, d: usize) -> Result<Restated> {
        // The rule is only here to see what it is about. Its holes are filled further in.
        let call = self.undoing(|_| true, |el| {
            let rule = el.rule_of(i, start, reverse, misses, d)?;
            let along = el.is_iff(rule.relation);
            let (head, args) = el.a.head_args(rule.from);
            Ok((along && el.a.unsolved(rule.from)? != 0 && el.under_a_binder(rule.from, start)?).then_some((head, args.len())))
        })??;
        let Some(call) = call else { return Ok(None) };
        let (relation, _) = self.global(self.library(LOGIC, "Iff")?, None)?;
        self.undoing(|found| !matches!(found, Ok(Some(_))), |el| {
            let equiv = el.equiv_of(relation)?;
            let mut walk = el.walk(Rule { relation, from: start, to: start, proof: start, equation: None }, equiv, given, d)?;
            walk.open = Some(Open { source: i, reverse, call, read_at: el.ctx.len() });
            Ok(el.statement(&mut walk, start, d)?.filter(|_| walk.changed))
        })?
    }

    fn is_iff(&self, x: Local) -> bool { matches!(self.a.head_of(x), S::Global(id, _) if self.module.library(LOGIC, "Iff") == Some(id)) }

    fn walk(&mut self, rule: Rule, equiv: Equiv, given: Option<Local>, d: usize) -> Result<Walk> {
        let statements = matches!(equiv, Equiv::Iff) || {
            let claim = self.a.apply(rule.relation, &[rule.from, rule.to])?;
            let claim = self.a.whnf(self.module, claim, d)?;
            self.is_iff(claim)
        };
        Ok(Walk { statements, open: None, changed: false, given_laws: self.given_congruences()?, laws: self.module.congruences()?, equiv, rule, base: self.ctx.len(), given, stuck: None, unproved: None,
            parts: HashMap::default(), under_binder: HashMap::default(), old_terms: self.a.term_count(), ready: vec![] })
    }

    /// The equation of a function with `decreases`, whose body isn't of use.
    pub(in super::super) fn own_equation(&self, id: u32) -> Option<u32> { self.module.equations.get(&id).copied() }

    /// `x` with the body of a function in the place of each call that can take
    /// a step. A recursive function can if it knows what it takes apart.
    pub(in super::super) fn with_body(&mut self, id: u32, x: Local, d: usize) -> Result<Option<Local>> {
        let mut places = vec![];
        self.a.places(x, &mut places)?;
        let mut now = x;
        for call in places {
            if !matches!(self.a.head_args(call).0, S::Global(f, _) if f == id) || !self.a.has_part(call, now)? { continue }
            let mut body = self.a.unfold(self.module, call)?;
            if let S::ElimNat(m, base, step, n) = self.a.head_args(body).0 && !self.is_before(step) {
                let rest = self.a.head_args(body).1;
                let arm = match self.a.get(n) {
                    S::Zero | S::Lit(0) => base,
                    n @ (S::Succ(_) | S::Lit(_) | S::Big(_)) => {
                        let n = if let S::Succ(n) = n { n } else { self.a.pred(n)? };
                        let before = self.a.put(S::ElimNat(m, base, step, n))?;
                        self.a.apply(step, &[n, before])?
                    }
                    _ => continue,
                };
                body = self.a.apply(arm, &rest)?;
                body = self.a.beta(body)?;
            }
            let body = self.a.plain(self.module, body, d)?;
            let body = self.with_calls(id, body, d)?;
            if body == call || matches!(self.a.get(body), S::Lam(..)) { continue }
            let rest = self.a.abstracted(now, call)?;
            now = self.a.sub(rest, body)?;
        }
        if now == x { return Ok(None) }
        self.a.beta(now).map(Some)
    }

    /// Whether a match on a number is `n - 1`, and so no recursion.
    fn is_before(&self, step: Local) -> bool {
        matches!(self.a.get(step), S::Lam(_, f) if matches!(self.a.get(f), S::Lam(_, x) if matches!(self.a.get(x), S::Var(1))))
    }

    /// `x` with calls of a function again, where its recursion shows.
    fn with_calls(&mut self, id: u32, x: Local, d: usize) -> Result<Local> {
        let mut places = vec![];
        self.a.places(x, &mut places)?;
        let mut now = x;
        for part in places {
            // Only a match on something that has smaller parts can be a recursion.
            let recursive = match self.a.head_args(part).0 {
                S::Rec(rec, _) => self.module.recursors.get(&rec).is_some_and(|of| !self.module.families[of].is_flat()),
                S::ElimNat(_, _, step, _) => !self.is_before(step),
                _ => false,
            };
            if !recursive || !self.a.has_part(part, now)? { continue }
            let call = self.tried(|el| {
                let (mut call, mut ty) = el.global(id, None)?;
                loop {
                    let inside = el.a.unfold(el.module, call)?;
                    if !matches!(el.a.get(inside), S::Lam(..)) {
                        // Part by part, as a match on a number would take its steps.
                        let ((f, xs), (g, ys)) = (el.a.head_args(inside), el.a.head_args(part));
                        crate::ensure(xs.len() == ys.len() && std::mem::discriminant(&f) == std::mem::discriminant(&g), "arity")?;
                        if let (S::Rec(f, _), S::Rec(g, _)) = (f, g) { crate::ensure(f == g, "another match")?; }
                        let (xs, ys): (Vec<_>, Vec<_>) = (f.children().chain(xs).collect(), g.children().chain(ys).collect());
                        for (x, y) in xs.into_iter().zip(ys) { el.equate(x, y)?; }
                        let call = el.a.zonk(call)?;
                        crate::ensure(el.a.unsolved(call)? == 0, "unsolved")?;
                        return Ok(call)
                    }
                    ty = el.a.whnf(el.module, ty, d)?;
                    let S::Pi(dom, rest) = el.a.get(ty) else { return Err("arity".into()) };
                    let x = el.a.fresh(el.ctx, dom)?;
                    call = el.a.put(S::App(call, x))?;
                    ty = el.a.sub(rest, x)?;
                }
            })?;
            let Ok(call) = call else { continue };
            let rest = self.a.abstracted(now, part)?;
            now = self.a.sub(rest, call)?;
        }
        Ok(now)
    }

    /// `x ≈ y` from `x = y`, if the type has a `≈`.
    fn equation_as_same(&mut self, ty: Local, rule: &Rule) -> Result<Option<Rule>> {
        if self.module.library(SETOID, "Setoid::same_of_eq").is_none() { return Ok(None) }
        let mark = self.a.mark();
        let (f, law) = self.law_at((SETOID, "Setoid::same_of_eq"), ty)?;
        let S::Pi(class, _) = self.a.get(law) else { return Err(err("rw: the laws of `≈`")) };
        let own = match self.algebra_instance(class) {
            Ok(own) => own,
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => { self.a.rollback(mark); return Ok(None) }
        };
        let class = self.a.zonk(class)?;
        let relation = self.class_field((own, class), "same")?.0;
        let proof = self.a.apply(f, &[own, rule.from, rule.to, rule.proof])?;
        Ok(Some(Rule { relation, from: rule.from, to: rule.to, proof, equation: None }))
    }

    /// Something in the goal whose type mentions the old value, and that stays
    /// the same when the value changes, such as the proof in `x⁻¹`.
    pub(in super::super) fn about_old(&mut self, ty: Local, from: Local, goal: Local) -> Result<Option<String>> {
        let ctx = self.ctx.len();
        let mut seen = heather_k1::hash::HashSet::default();
        // The goal for any value in place of `from`. What a binder in it is about
        // changes too, as in `∀ h: P(from), Q(from, h)`.
        let (goal, from) = (self.a.abstracted(goal, from)?, self.a.shift(from, 1)?);
        let any = self.a.put(S::Var(0))?;
        self.ctx.push((None, ty));
        let found = self.stays_old(any, from, goal, &mut seen);
        self.ctx.truncate(ctx);
        found
    }

    /// What a proof proves, as its form tells. A tactic makes proofs along an
    /// equation, pairs and functions, and a hole for one that was filled is a
    /// function of all that was in scope.
    fn proof_says(&mut self, x: Local) -> Result<Local> {
        match self.a.get(x) {
            S::Pair(ty, ..) => Ok(ty),
            S::Refl(ty, y) => self.a.put(S::Id(ty, y, y)),
            S::Lam(dom, body) => {
                self.ctx.push((None, dom));
                let claim = self.proof_says(body);
                self.ctx.pop();
                self.a.put(S::Pi(dom, claim?))
            }
            S::J(motive, _, same) => {
                let of = self.proof_says(same)?;
                let of = self.a.whnf(self.module, of, 0)?;
                let S::Id(_, _, y) = self.a.get(of) else { return Err(err("expected an equation")) };
                let claim = self.a.put(S::App(motive, y))?;
                let claim = self.a.put(S::App(claim, same))?;
                self.a.beta(claim)
            }
            S::App(f, y) => {
                let of = self.proof_says(f)?;
                let of = self.a.whnf(self.module, of, 0)?;
                let S::Pi(_, claim) = self.a.get(of) else { return Err(err("expected a function")) };
                self.a.sub(claim, y)
            }
            _ => self.neutral_type(x, 0),
        }
    }

    fn stays_old(&mut self, any: Local, from: Local, x: Local, seen: &mut heather_k1::hash::HashSet<(Local, usize)>) -> Result<Option<String>> {
        self.a.tick(self.ctx.len())?;
        if !seen.insert((x, self.ctx.len())) || !self.a.has_part(any, x)? { return Ok(None) }
        let node = self.a.get(x);
        if let S::Lam(dom, body) | S::Pi(dom, body) | S::Sigma(dom, body) = node {
            if let Some(found) = self.stays_old(any, from, dom, seen)? { return Ok(Some(found)) }
            self.ctx.push((None, dom));
            let [any, from] = [any, from].map(|t| self.a.shift(t, 1));
            let found = self.stays_old(any?, from?, body, seen);
            self.ctx.pop();
            return found
        }
        let S::App(..) = node else {
            let mut parts = vec![];
            node.map(|y, binds| { if binds == 0 { parts.push(y); } Ok(y) })?;
            for y in parts { if let Some(found) = self.stays_old(any, from, y, seen)? { return Ok(Some(found)) } }
            return Ok(None)
        };
        let (_, args) = self.a.head_args(x);
        let mut f = x;
        while let S::App(g, _) = self.a.get(f) { f = g; }
        // A `have` in a statement: its proof goes to where it is used.
        if let S::Lam(..) = self.a.get(f) { let x = self.a.beta(x)?; return self.stays_old(any, from, x, seen) }
        let (mut own, mut takes) = (self.neutral_type(f, 0).ok(), vec![]);
        for &y in args.iter() {
            let ty = match own { Some(ty) => Some(self.a.whnf(self.module, ty, 0)?), None => None };
            let dom = ty.and_then(|ty| if let S::Pi(dom, rest) = self.a.get(ty) { Some((dom, rest)) } else { None });
            own = match dom { Some((_, rest)) => Some(self.a.sub(rest, y)?), None => None };
            takes.push(dom.map(|x| x.0));
        }
        // [Self::carried] takes a proof in bars along as a whole, whatever it is made of.
        let barred = |el: &Self, dom: Option<Local>| dom.is_some_and(|dom| el.a.one_value(el.module, dom));
        for (&y, &dom) in args.iter().zip(&takes) {
            if !barred(self, dom) && let Some(found) = self.stays_old(any, from, y, seen)? { return Ok(Some(found)) }
        }
        for (&y, &dom) in args.iter().zip(&takes) {
            let Some(dom) = dom else { return Ok(None) };
            if !barred(self, Some(dom)) && self.a.has_part(any, dom)? {
                let stays = match self.proof_says(y) {
                    Ok(t) => !self.same(t, dom)?,
                    Err(e) if e.is_resource_error() => return Err(e),
                    // The kernel will say.
                    Err(_) => false,
                };
                if stays {
                    // A proof that a tactic made has no name. Then it is called by what it proves.
                    let nameless = matches!(self.a.head_args(y).0, S::Lam(..) | S::Pair(..) | S::Refl(..) | S::J(..));
                    let part = self.a.abstracted(if nameless { dom } else { y }, any)?;
                    let part = self.a.sub(part, from)?;
                    let part = self.format_local(part, self.ctx.len());
                    return Ok(Some(format!("{}`{part}`", if nameless { "the proof of " } else { "" })))
                }
            }
        }
        Ok(None)
    }

    /// The goal for any value `v` and any proof of `from = v`, which are its last
    /// two variables, if it has a proof in bars about `from`. In `f(from, p)`,
    /// `p` becomes what it is along that equation.
    fn carried(&mut self, ty: Local, from: Local, goal: Local) -> Result<Option<Local>> {
        let ctx = self.ctx.len();
        let goal = self.a.abstracted(goal, from)?;
        let goal = self.a.shift(goal, 1)?;
        let (own, start, v) = (self.a.shift(ty, 1)?, self.a.shift(from, 1)?, self.a.put(S::Var(0))?);
        let path = self.a.put(S::Id(own, start, v))?;
        self.ctx.push((None, ty));
        self.ctx.push((None, path));
        let mut to = Carry { base: ctx, ty, from, changed: vec![] };
        let found = self.carry(&mut to, goal, &mut HashMap::default());
        self.ctx.truncate(ctx);
        Ok(Some(found?).filter(|&x| x != goal))
    }

    fn carry(&mut self, to: &mut Carry, x: Local, memo: &mut HashMap<(Local, usize), Local>) -> Result<Local> {
        self.a.tick(self.ctx.len())?;
        if !self.changing(to, x)? { return Ok(x) }
        let key = (x, self.ctx.len());
        if let Some(&y) = memo.get(&key) { return Ok(y) }
        let y = match self.a.get(x) {
            node @ (S::Lam(dom, body) | S::Pi(dom, body) | S::Sigma(dom, body)) => {
                let dom = self.carry(to, dom, memo)?;
                let changes = self.changing(to, dom)?;
                if changes { to.changed.push(self.ctx.len()); }
                self.ctx.push((None, dom));
                // What is known about one body isn't about another.
                let body = self.carry(to, body, &mut HashMap::default());
                self.ctx.pop();
                if changes { to.changed.pop(); }
                let body = body?;
                self.a.put(match node { S::Lam(..) => S::Lam(dom, body), S::Pi(..) => S::Pi(dom, body), _ => S::Sigma(dom, body) })?
            }
            S::App(..) => {
                let args = self.a.head_args(x).1;
                let mut f = x;
                while let S::App(g, _) = self.a.get(f) { f = g; }
                if let S::Lam(..) = self.a.get(f) { let x = self.a.beta(x)?; return self.carry(to, x, memo) }
                let mut own = match self.neutral_type(f, 0) {
                    Ok(ty) => Some(ty),
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => None,
                };
                let mut call = self.carry(to, f, memo)?;
                for y in args {
                    let arrow = if let Some(ty) = own {
                        let ty = self.a.whnf(self.module, ty, 0)?;
                        match self.a.get(ty) { S::Pi(dom, rest) => Some((dom, rest)), _ => None }
                    } else { None };
                    let z = if let Some((dom, _)) = arrow && self.a.one_value(self.module, dom) {
                        if self.changing(to, dom)? || self.uses_changed(to, y)? {
                            self.carried_proof(to, dom, y)?
                        } else {
                            // A proof of an unchanged fact can stay as it was.
                            let any = self.a.put(S::Var((self.ctx.len() - to.base - 1) as u32))?;
                            self.old_proof(to, any, y)?
                        }
                    } else { self.carry(to, y, memo)? };
                    own = if let Some((_, rest)) = arrow { Some(self.a.sub(rest, z)?) } else { None };
                    call = self.a.put(S::App(call, z))?;
                }
                call
            }
            node => {
                let new = node.map(|y, _| self.carry(to, y, memo))?;
                self.a.put(new)?
            }
        };
        memo.insert(key, y);
        Ok(y)
    }

    /// Either directly, through a previous proof, or through the type of a local.
    fn changing(&mut self, to: &Carry, x: Local) -> Result<bool> {
        let way = (self.ctx.len() - to.base - 2) as u32;
        Ok(self.a.depends_on(x, way + 1, 0)? || self.a.depends_on(x, way, 0)? || self.uses_changed(to, x)?)
    }

    fn uses_changed(&mut self, to: &Carry, x: Local) -> Result<bool> {
        for &level in &to.changed {
            if self.a.depends_on(x, (self.ctx.len() - level - 1) as u32, 0)? { return Ok(true) }
        }
        Ok(false)
    }

    /// A proof may use a local whose type was rewritten. For example, under
    /// `h: f(x) = x`, a proof `lemma(f, x, h)` can be about `x` alone. Changing
    /// `f(x)` changes what `h` says. Take the function of those locals along
    /// the equation, then give it the locals with their new types.
    fn carried_proof(&mut self, to: &Carry, mut claim: Local, mut proof: Local) -> Result<Local> {
        let under = (self.ctx.len() - to.base - 2) as u32;
        for &(_, dom) in self.ctx[to.base + 2..].iter().rev() {
            claim = self.a.put(S::Pi(dom, claim))?;
            proof = self.a.put(S::Lam(dom, proof))?;
        }
        // Back in the original context, with just the endpoint and the path.
        let refl = self.a.put(S::Refl(to.ty, to.from))?;
        let old = self.a.instantiate(proof, &[to.from, refl])?;
        let motive = self.a.put(S::Lam(self.ctx[to.base + 1].1, claim))?;
        let motive = self.a.put(S::Lam(to.ty, motive))?;
        let motive = self.a.shift(motive, under + 2)?;
        let old = self.a.shift(old, under + 2)?;
        let way = self.a.put(S::Var(under))?;
        let mut moved = self.a.put(S::J(motive, old, way))?;
        for i in (0..under).rev() {
            let arg = self.a.put(S::Var(i))?;
            moved = self.a.put(S::App(moved, arg))?;
        }
        Ok(moved)
    }

    /// The proof as it was, about the old value.
    fn old_proof(&mut self, to: &Carry, any: Local, proof: Local) -> Result<Local> {
        let from = self.a.shift(to.from, (self.ctx.len() - to.base) as u32)?;
        let old = self.a.abstracted(proof, any)?;
        self.a.sub(old, from)
    }

    /// Under a value `v` and a proof of `to = v`, one of `from = v`.
    fn path_through(&mut self, ty: Local, rule: &Rule) -> Result<Local> {
        let [ty, from, proof] = [ty, rule.from, rule.proof].map(|x| self.a.shift(x, 2));
        let (ty, from) = (ty?, from?);
        let (own, start, v) = (self.a.shift(ty, 1)?, self.a.shift(from, 1)?, self.a.put(S::Var(0))?);
        let claim = self.a.put(S::Id(own, start, v))?;
        let claim = self.a.shift(claim, 1)?;
        let to = self.a.shift(rule.to, 3)?;
        let path = self.a.put(S::Id(own, to, v))?;
        let motive = self.a.put(S::Lam(path, claim))?;
        let motive = self.a.put(S::Lam(ty, motive))?;
        self.a.put(S::J(motive, proof?, v))
    }

    /// The goal with one side written out until the rule fits, as in
    /// `card(a) <= n` for a rule about `len(a.elems)`.
    fn inside_a_side(&mut self, i: Source, goal: Local, reverse: bool, misses: &mut Misses, d: usize) -> Result<Option<(Local, Rule)>> {
        for side in 0..2 {
            let (mut goal, mut fuel) = (goal, 8);
            loop {
                let next = match self.a.get(goal) {
                    S::Id(ty, x, y) if side == 0 => S::Id(ty, self.a.unfold(self.module, x)?, y),
                    S::Id(ty, x, y) => S::Id(ty, x, self.a.unfold(self.module, y)?),
                    S::App(f, y) if side == 1 => S::App(f, self.a.unfold(self.module, y)?),
                    S::App(f, y) => {
                        let S::App(r, x) = self.a.get(f) else { return Ok(None) };
                        let x = self.a.unfold(self.module, x)?;
                        S::App(self.a.put(S::App(r, x))?, y)
                    }
                    _ => return Ok(None),
                };
                let next = self.a.put(next)?;
                if next == goal || fuel == 0 { break }
                (goal, fuel) = (next, fuel - 1);
                if let Some(hit) = self.rule_in(i, goal, reverse, misses, d)? { return Ok(Some(hit)) }
            }
        }
        Ok(None)
    }

    /// Whether a call of the same function has a variable of a binder in it.
    fn under_a_binder(&mut self, from: Local, goal: Local) -> Result<bool> {
        let (head, args) = self.a.head_args(from);
        self.calls_under_a_binder((head, args.len()), goal)
    }

    fn calls_under_a_binder(&mut self, (head, count): (S, usize), goal: Local) -> Result<bool> {
        self.calls_under_a_binder_at((head, count), goal, 0)
    }

    fn calls_under_a_binder_at(&mut self, (head, count): (S, usize), goal: Local, start_depth: u32) -> Result<bool> {
        let mut todo = vec![(goal, start_depth)];
        let mut seen = HashSet::default();
        while let Some((x, depth)) = todo.pop() {
            self.a.tick(0)?;
            if !seen.insert((x, depth)) { continue }
            if depth > 0 {
                let (own, own_args) = self.a.head_args(x);
                let same = match (head, own) {
                    (S::Var(i), S::Var(j)) => j == i + depth,
                    (S::Global(i, _), S::Global(j, _)) => i == j,
                    _ => false,
                };
                if same && own_args.len() == count && self.a.has_free_below(x, depth)? {
                    return Ok(true)
                }
            }
            self.a.get(x).map(|y, binds| { todo.push((y, depth + binds)); Ok(y) })?;
        }
        Ok(false)
    }

    /// Whether `x` (at binder depth 0 relative to current `ctx`) contains a call
    /// matching `call` under an inner binder, memoized across non-binding spines.
    fn has_open_call(&mut self, walk: &mut Walk, call: (S, usize), x: Local) -> Result<bool> {
        self.a.tick(0)?;
        let by = self.ctx.len() - walk.base;
        let lasts = x.index() < walk.old_terms;
        if lasts && let Some(&found) = walk.under_binder.get(&(x, by)) { return Ok(found) }
        let mut parts = vec![];
        self.a.get(x).map(|y, binds| { parts.push((y, binds)); Ok(y) })?;
        let mut found = false;
        for (y, binds) in parts {
            let hit = if binds == 0 {
                self.has_open_call(walk, call, y)?
            } else {
                self.calls_under_a_binder_at(call, y, binds)?
            };
            if hit { found = true; break }
        }
        if lasts { walk.under_binder.insert((x, by), found); }
        Ok(found)
    }

    /// The text of a rule's left side, with `_` for what it takes.
    pub(in super::super) fn with_blanks(&mut self, x: Local) -> Result<String> {
        let text = self.format_local(x, self.ctx.len());
        let mut out = String::new();
        let mut rest = text.chars().peekable();
        while let Some(c) = rest.next() {
            if c == '?' && rest.peek().is_some_and(char::is_ascii_digit) {
                while rest.next_if(char::is_ascii_digit).is_some() {}
                out.push('_');
            } else { out.push(c); }
        }
        Ok(out)
    }

    /// The rule, if it fits a place in the goal. If not, nothing is left of the
    /// attempt, such as an argument that no place says.
    fn rule_in(&mut self, i: Source, goal: Local, reverse: bool, misses: &mut Misses, d: usize) -> Result<Option<(Local, Rule)>> {
        let mut found = None;
        misses.lasting = self.a.term_count();
        let fits = self.undoing(|fits| !matches!(fits, Ok(true)), |el| {
            let Some(mut rule) = el.rule_of_in(i, goal, reverse, misses, true, d)? else { return Ok(false) };
            let (from, goal) = el.proofs_of_rule(rule.from, goal)?;
            rule.from = from;
            let fits = el.a.has_part(from, goal)?;
            found = Some((goal, rule));
            Ok(fits)
        })??;
        Ok(found.filter(|_| fits))
    }

    /// The rule, for the first place in the goal that it fits.
    fn rule_of(&mut self, i: Source, goal: Local, reverse: bool, misses: &mut Misses, d: usize) -> Result<Rule> {
        Ok(self.rule_of_in(i, goal, reverse, misses, false, d)?.expect("non-optional rule_of"))
    }

    /// Argument positions `j` of `from = Global(id, ls)(args)` where `args[j]` is an
    /// unconstrained full-scope linear meta occurring nowhere else in `from`, and parameter
    /// `j` of `id` is non-dependent.
    fn linear_meta_slots(&mut self, from: Local) -> Result<(Option<u32>, Vec<usize>)> {
        let (S::Global(id, ls), args) = self.a.head_args(from) else { return Ok((None, vec![])) };
        let Ok(decl_ty) = self.module.db.borrow().decl_type(id) else { return Ok((Some(id), vec![])) };
        let mut ty = self.a.import(self.module, decl_ty, ls, 0)?;
        let mut non_dep = Vec::with_capacity(args.len());
        for _ in 0..args.len() {
            ty = self.a.whnf(self.module, ty, 0)?;
            let S::Pi(_, rest) = self.a.get(ty) else { non_dep.clear(); break };
            non_dep.push(!self.a.depends_on(rest, 0, 0)?);
            ty = rest;
        }
        if non_dep.len() != args.len() { return Ok((Some(id), vec![])) }
        let mut slots = Vec::new();
        for (j, &arg) in args.iter().enumerate() {
            if !non_dep[j] { continue }
            let Some(m) = self.a.flex(arg) else { continue };
            let slot = &self.a.slots[m.index() as usize];
            if slot.solution.is_some() || slot.watch.is_some() || slot.scope != self.ctx.len() { continue }
            let (_, m_args) = self.a.head_args(arg);
            if m_args.len() != self.ctx.len()
                || !m_args.iter().enumerate().all(|(k, &v)| self.a.get(v) == S::Var((self.ctx.len() - 1 - k) as u32))
            {
                continue;
            }
            let mut unique = true;
            for (k, &other) in args.iter().enumerate() {
                if k != j && self.a.open_holes(other)?.contains(&m) { unique = false; break }
            }
            if unique { slots.push(j); }
        }
        Ok((Some(id), slots))
    }

    /// Whether replacing argument `j` of `x = Global(id, ls)(args)` with an arbitrary
    /// rigid variable yields a WHNF where that variable only appears in non-reducible positions.
    fn is_parametric_slot(&mut self, x: Local, j: usize) -> Result<bool> {
        let (S::Global(id, ls), args) = self.a.head_args(x) else { return Ok(false) };
        let mark = self.a.mark();
        let res = (|| -> Result<bool> {
            let mut shifted = Vec::with_capacity(args.len());
            for (k, &a) in args.iter().enumerate() {
                shifted.push(if k == j { self.a.put(S::Var(0))? } else { self.a.shift(a, 1)? });
            }
            let head = self.a.put(S::Global(id, ls))?;
            let probe = self.a.apply(head, &shifted)?;
            let w = self.a.whnf(self.module, probe, 0)?;
            self.inert_var(w, 0, &mut HashSet::default())
        })();
        self.a.rollback(mark);
        res
    }

    fn inert_var(&mut self, x: Local, depth: u32, seen: &mut HashSet<(Local, u32)>) -> Result<bool> {
        if !self.a.depends_on(x, depth, 0)? { return Ok(true) }
        if !seen.insert((x, depth)) { return Ok(true) }
        self.a.tick(0)?;
        match self.a.get(x) {
            S::Var(_) => Ok(true),
            S::Pi(a, b) | S::Lam(a, b) | S::Sigma(a, b) => {
                Ok(self.inert_var(a, depth, seen)? && self.inert_var(b, depth + 1, seen)?)
            }
            S::Id(a, b, c) | S::Pair(a, b, c) | S::SEq(a, b, c) => {
                Ok(self.inert_var(a, depth, seen)? && self.inert_var(b, depth, seen)? && self.inert_var(c, depth, seen)?)
            }
            S::Refl(a, b) | S::SRefl(a, b) | S::MkSquash(a, b) => {
                Ok(self.inert_var(a, depth, seen)? && self.inert_var(b, depth, seen)?)
            }
            S::Squash(a) | S::Succ(a) => self.inert_var(a, depth, seen),
            S::ElimNat(m, z, s, n) => {
                if self.a.depends_on(n, depth, 0)? { return Ok(false) }
                Ok(self.inert_var(m, depth, seen)? && self.inert_var(z, depth, seen)? && self.inert_var(s, depth, seen)?)
            }
            S::J(m, r, p) => {
                if self.a.depends_on(p, depth, 0)? { return Ok(false) }
                Ok(self.inert_var(m, depth, seen)? && self.inert_var(r, depth, seen)?)
            }
            S::App(..) => {
                let (head, args) = self.a.head_args(x);
                match head {
                    S::Global(id, _) if (self.module.families.contains_key(&id) || self.module.built_by(id).is_some())
                        && self.module.definitions.get(id as usize).is_none_or(Option::is_none) =>
                    {
                        for &a in &args { if !self.inert_var(a, depth, seen)? { return Ok(false) } }
                        Ok(true)
                    }
                    S::Var(i) if i != depth => {
                        for &a in &args { if !self.inert_var(a, depth, seen)? { return Ok(false) } }
                        Ok(true)
                    }
                    S::Rec(id, _) => {
                        let Some(major) = crate::solve::Arena::major(self.module, id) else { return Ok(false) };
                        let Some(&scrut) = args.get(major) else { return Ok(false) };
                        if self.a.depends_on(scrut, depth, 0)? { return Ok(false) }
                        for (k, &a) in args.iter().enumerate() {
                            if k != major && !self.inert_var(a, depth, seen)? { return Ok(false) }
                        }
                        Ok(true)
                    }
                    _ => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    fn rule_of_in(&mut self, i: Source, goal: Local, reverse: bool, misses: &mut Misses, try_if: bool, d: usize) -> Result<Option<Rule>> {
        let (span, (mut proof, mut ty)) = match i {
            Source::Written(i) => (self.ast[i].span, self.infer(i, d)?),
            Source::Equation(id, i) => (self.ast[i].span, self.global(id, None)?),
        };
        self.resolve_known()?;
        loop {
            ty = self.a.zonk(ty)?;
            ty = self.a.beta(ty)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { break };
            if !self.a.depends_on(rest, 0, d)? {
                let cod = self.a.whnf(self.module, rest, d)?;
                if matches!(self.a.get(cod), S::Empty(_)) { break }
            }
            let x = self.implicit(dom)?;
            proof = self.a.put(S::App(proof, x))?;
            ty = self.a.sub(rest, x)?;
        }
        // `Dyadic::Same(x, y)` can be a name for some `u ≈ v`, and so can a `match` on a
        // case that is known.
        let written = ty;
        let mut found = None;
        for _ in 0..8 {
            let sides = self.sides(ty)?;
            if let Some((relation, ..)) = sides {
                // `≈` by its name is known, whatever the type turns out to be.
                let known = matches!(self.a.get(ty), S::Id(..)) || self.named_setoid(relation).is_some() || match self.equiv_of(relation) {
                    Err(e) if e.is_resource_error() => return Err(e),
                    other => other.is_ok(),
                };
                if known { found = sides; break }
            }
            let mut inside = self.a.unfold(self.module, ty)?;
            // A `match` on a known case says the same as its arm.
            if inside == ty { inside = self.a.whnf(self.module, ty, d)?; }
            if inside == ty { break }
            ty = self.a.beta(inside)?;
        }
        let Some((relation, mut from, mut to)) = found else {
            if try_if && !reverse {
                return self.condition_rule(proof, written, goal, d);
            }
            if self.is_iff(written) && self.module.library(SETOID, "Setoid::statements").is_none() {
                return Err(err("`rw` along `↔` needs `import std::core::relation::setoid;`").at(span))
            }
            let ty = self.format_local(written, self.ctx.len());
            return Err(err(format!("rw takes proofs of `=`, `≈` and `↔`, and this proves `{ty}`")).at(span))
        };
        let equation = if let S::Id(own, ..) = self.a.get(ty) { Some(own) } else { None };
        if reverse { (from, to) = (to, from); }
        from = self.a.zonk(from)?;
        let mut place = None;
        let tried_unsolved = self.a.unsolved(from)? != 0;
        if tried_unsolved {
            let mut places = vec![];
            self.a.places(goal, &mut places)?;
            let arity = self.a.head_args(from).1.len();
            places.retain(|&x| !self.a.open_head(x) && self.a.head_args(x).1.len() == arity);
            // The function that the rule names comes first. Another one can
            // compute to it. An equation that waits for something else says
            // nothing about whether the rule fits, as `?f(?x) = a`.
            let (named, others): (Vec<_>, Vec<_>) = places.into_iter().partition(|&x| self.same_relation(x, from));
            let named = self.names_first(from, named)?;
            let own = self.neutral_type(from, 0).ok();
            let (from_head, linear_slots) = if named.len() > 2 {
                self.linear_meta_slots(from)?
            } else { (None, vec![]) };
            type TemplateKey = (usize, Vec<[u64; 2]>);
            type BadTemplates = HashMap<TemplateKey, Vec<(Vec<Local>, bool)>>;
            let mut arg_fps: HashMap<Local, [u64; 2]> = HashMap::default();
            let mut bad_templates: BadTemplates = HashMap::default();
            let mut tested_templates: HashSet<TemplateKey> = HashSet::default();
            let others = others.into_iter().map(|x| (x, true));
            for (x, other) in named.into_iter().map(|x| (x, false)).chain(others) {
                if self.a.open_head(from) { break }
                if misses.places.contains_key(&x) { continue }
                if !other && !linear_slots.is_empty() && !bad_templates.is_empty()
                    && let (S::Global(x_id, _), x_args) = self.a.head_args(x)
                    && Some(x_id) == from_head && x_args.len() == arity
                {
                    let mut pruned = None;
                    for &j in &linear_slots {
                        if self.a.unsolved(x_args[j])? != 0 { continue }
                        let mut fps = Vec::with_capacity(arity - 1);
                        let mut raw = Vec::with_capacity(arity - 1);
                        for (k, &a) in x_args.iter().enumerate() {
                            if k != j {
                                fps.push(self.a.fingerprint(a, &mut arg_fps, 0)?);
                                raw.push(a);
                            }
                        }
                        if let Some(entries) = bad_templates.get(&(j, fps)) {
                            for (stored, differs) in entries {
                                let mut same = true;
                                for (&a, &b) in raw.iter().zip(stored) {
                                    if a != b && !self.a.alike(a, b)? { same = false; break }
                                }
                                if same { pruned = Some(*differs); break }
                            }
                        }
                        if pruned.is_some() { break }
                    }
                    if let Some(differs) = pruned {
                        misses.add(x, differs);
                        continue;
                    }
                }
                let Err(e) = self.fits_place(from, x, own.filter(|_| other), false)? else { place = Some(x); break };
                let differs = e.message != OPEN_PLACE;
                misses.add(x, differs);
                if !other && !linear_slots.is_empty()
                    && let (S::Global(x_id, _), x_args) = self.a.head_args(x)
                    && Some(x_id) == from_head && x_args.len() == arity
                {
                    for &j in &linear_slots {
                        if self.a.unsolved(x_args[j])? != 0 { continue }
                        let mut fps = Vec::with_capacity(arity - 1);
                        let mut raw = Vec::with_capacity(arity - 1);
                        for (k, &a) in x_args.iter().enumerate() {
                            if k != j {
                                fps.push(self.a.fingerprint(a, &mut arg_fps, 0)?);
                                raw.push(a);
                            }
                        }
                        let key = (j, fps);
                        if tested_templates.insert(key.clone()) && self.is_parametric_slot(x, j)? {
                            bad_templates.entry(key).or_default().push((raw, differs));
                        }
                    }
                }
            }
        }
        from = self.a.zonk(from)?;
        // The same call can be written differently, for example with `n + 1` for
        // `Succ(n)`. Then this is about the one in the goal.
        if matches!(self.a.get(from), S::App(..)) && !self.a.has_part(from, goal)? {
            let alike = |el: &Self, x| el.same_relation(x, from) && el.a.head_args(x).1.len() == el.a.head_args(from).1.len();
            match place {
                Some(x) if alike(self, x) && self.a.has_part(x, goal)? => from = x,
                _ => {
                    let mut places = vec![];
                    self.a.places(goal, &mut places)?;
                    places.retain(|&x| alike(self, x));
                    for x in self.names_first(from, places)? {
                        if misses.places.get(&x) == Some(&true) { continue }
                        // A hole in the goal can still turn out to be right.
                        let waits = self.a.unsolved(x)? != 0;
                        // If the first loop ran on this exact `from` and failed, retrying with `!waits` is identical.
                        if tried_unsolved && place.is_none() && !waits && misses.places.contains_key(&x) { continue }
                        if self.fits_place(from, x, None, waits)?.is_ok() { from = x; break }
                        misses.add(x, true);
                    }
                }
            }
        }
        if reverse {
            // Only now is the type known, and so whose `≈` it is.
            let relation = self.a.zonk(relation)?;
            proof = match equation {
                Some(own) => self.turn_equation(own, &Rule { relation, from: to, to: from, proof, equation })?,
                None => { let equiv = self.equiv_of(relation)?; self.equiv_symm(equiv, to, from, proof)? }
            };
        }
        Ok(Some(Rule { relation: self.a.zonk(relation)?, from: self.a.zonk(from)?, to: self.a.zonk(to)?, proof: self.a.zonk(proof)?, equation: equation.map(|t| self.a.zonk(t)).transpose()? }))
    }

    /// Rewrite an `if` (`Bool::rec`, plain or dependent) in `goal` using a proof of
    /// its condition (`h: P`) or its negation (`h: ¬P` / `h: a != b`).
    fn condition_rule(&mut self, proof: Local, written: Local, goal: Local, d: usize) -> Result<Option<Rule>> {
        const BOOL: &str = "std::core::bool";
        if matches!(self.a.get(written), S::Meta(_)) { return Ok(None) }
        let Some(bool_id) = self.module.library(BOOL, "Bool") else { return Ok(None) };
        let mut places = vec![];
        self.a.places(goal, &mut places)?;
        let ifs: Vec<Local> = places.into_iter().filter(|&p| {
            let (head, args) = self.a.head_args(p);
            matches!(head, S::Rec(rec_id, _) if self.module.recursors.get(&rec_id) == Some(&bool_id))
                && (args.len() == 4 || (args.len() == 5 && matches!(self.a.get(args[4]), S::Refl(..))))
        }).collect();
        if ifs.is_empty() { return Ok(None) }
        if self.module.library(BOOL, "Decide::bit_of").is_none() || self.module.library(BOOL, "Decide::bit_of_not").is_none() {
            return Ok(None)
        }
        let bool_ty = self.global(bool_id, None)?.0;
        let base_first = self.state_shape(bool_ty, false)?.base_first;
        let not_id = self.module.library(BOOL, "Bool::not");
        for if_term in ifs {
            let (S::Rec(rec_id, ls), args) = self.a.head_args(if_term) else { continue };
            let (bit, dependent) = (args[3], args.len() == 5);
            let mut probes = vec![(bit, false)];
            if let Some(nid) = not_id
                && let (S::Global(gid, _), nargs) = self.a.head_args(bit)
                && gid == nid && nargs.len() == 1
            {
                probes.push((nargs[0], true));
            }
            for (test_bit, is_neg) in probes {
                let decided = match self.decided_by(test_bit, d)? {
                    Some(found) => Some(found),
                    None => {
                        let plain = self.a.plain(self.module, test_bit, d)?;
                        let canon = self.canonical_bit(plain, d)?;
                        if canon != test_bit { self.decided_by(canon, d)? } else { None }
                    }
                };
                let Some((claim, decision)) = decided else { continue };
                let decide_ty = self.decided((claim, claim))?.1;
                for (lemma, lit) in [("Decide::bit_of", true), ("Decide::bit_of_not", false)] {
                    let matched = self.tried(|el| {
                        let (e, _) = el.known_call(BOOL, lemma, &[(decision, decide_ty), (proof, written)])?;
                        ensure(el.a.unsolved(proof)? == 0 && el.a.unsolved(e)? == 0, "open condition")?;
                        el.a.zonk(e)
                    })?;
                    let e = match matched {
                        Ok(e) => e,
                        Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
                        Err(_) => continue,
                    };
                    let taken = if is_neg { !lit } else { lit };
                    let S::Lam(_, mut mbody) = self.a.get(args[0]) else { continue };
                    let arm_ty = if dependent {
                        let S::Pi(_, inner) = self.a.get(mbody) else { continue };
                        mbody = self.a.sub(inner, args[4])?;
                        self.a.sub(mbody, bit)?
                    } else {
                        self.a.sub(mbody, bit)?
                    };
                    let e_bit = if !is_neg { e } else {
                        let [b1, b2] = [self.a.shift(bool_ty, 1)?, self.a.shift(bool_ty, 2)?];
                        let [tb1, bit2] = [self.a.shift(test_bit, 1)?, self.a.shift(bit, 2)?];
                        let (v0, v1) = (self.a.put(S::Var(0))?, self.a.put(S::Var(1))?);
                        let eq_dom = self.a.put(S::Id(b1, tb1, v0))?;
                        let not_fn = self.global(not_id.unwrap(), None)?.0;
                        let not_fn2 = self.a.shift(not_fn, 2)?;
                        let not_w = self.a.put(S::App(not_fn2, v1))?;
                        let body = self.a.put(S::Id(b2, bit2, not_w))?;
                        let motive = self.a.put(S::Lam(eq_dom, body))?;
                        let motive = self.a.put(S::Lam(bool_ty, motive))?;
                        let refl = self.a.put(S::Refl(bool_ty, bit))?;
                        self.a.put(S::J(motive, refl, e))?
                    };
                    let (yes_arm, no_arm) = if base_first { (args[2], args[1]) } else { (args[1], args[2]) };
                    let chosen = if taken { yes_arm } else { no_arm };
                    let branch = if dependent {
                        let applied = self.a.put(S::App(chosen, e_bit))?;
                        self.a.beta(applied)?
                    } else { chosen };
                    let [b1, bit1] = [self.a.shift(bool_ty, 1)?, self.a.shift(bit, 1)?];
                    let [arm_ty2, if_term2] = [self.a.shift(arm_ty, 2)?, self.a.shift(if_term, 2)?];
                    let [m2, a0_2, a1_2] = [self.a.shift(args[0], 2)?, self.a.shift(args[1], 2)?, self.a.shift(args[2], 2)?];
                    let (v0, v1) = (self.a.put(S::Var(0))?, self.a.put(S::Var(1))?);
                    let eq_dom = self.a.put(S::Id(b1, bit1, v0))?;
                    let rec = self.a.put(S::Rec(rec_id, ls))?;
                    let rec_w = if dependent {
                        self.a.apply(rec, &[m2, a0_2, a1_2, v1, v0])?
                    } else {
                        self.a.apply(rec, &[m2, a0_2, a1_2, v1])?
                    };
                    let body = self.a.put(S::Id(arm_ty2, if_term2, rec_w))?;
                    let j_motive = self.a.put(S::Lam(eq_dom, body))?;
                    let j_motive = self.a.put(S::Lam(bool_ty, j_motive))?;
                    let refl = self.a.put(S::Refl(arm_ty, if_term))?;
                    let eq_proof = self.a.put(S::J(j_motive, refl, e_bit))?;
                    let eq_ty = self.a.put(S::Id(arm_ty, if_term, branch))?;
                    let relation = self.sides(eq_ty)?.expect("Id has sides").0;
                    return Ok(Some(Rule {
                        relation: self.a.zonk(relation)?,
                        from: self.a.zonk(if_term)?,
                        to: self.a.zonk(branch)?,
                        proof: self.a.zonk(eq_proof)?,
                        equation: Some(self.a.zonk(arm_ty)?),
                    }))
                }
            }
        }
        Ok(None)
    }

    /// Compare the rule with this place, which has to answer all that this asks, unless
    /// it `waits` for something itself. For another function than the rule's, the
    /// types come first.
    fn fits_place(&mut self, rule: Local, x: Local, own: Option<Local>, waits: bool) -> Result<std::result::Result<(), Box<Error>>> {
        self.tried(|el| {
            if let Some(own) = own && let Ok(ty) = el.neutral_type(x, 0) { el.equate(own, ty)?; }
            let open = el.a.open_count();
            el.equate(rule, x)?;
            ensure(waits || el.a.open_count() == open, OPEN_PLACE)
        })
    }

    /// The places that have the names of the rule come first, each part in the order
    /// of the goal. Another place can only fit after a function in it is opened, and
    /// to find that it doesn't takes far more than the rest of the step.
    fn names_first(&mut self, rule: Local, places: Vec<Local>) -> Result<Vec<Local>> {
        if places.len() < 2 { return Ok(places) }
        let (mut first, mut others) = (vec![], vec![]);
        for x in places { if self.written_alike(rule, x)? { first.push(x) } else { others.push(x) } }
        first.append(&mut others);
        Ok(first)
    }

    /// Whether `x` can be `rule` as it is written. Holes of the rule stand for
    /// anything. Numbers, types, instances and proofs in bars aren't looked at,
    /// since they are often the same in another form.
    fn written_alike(&mut self, rule: Local, x: Local) -> Result<bool> {
        self.a.tick(0)?;
        let [mut rule, mut x] = [rule, x].map(|t| self.a.solved(t));
        if rule == x || self.a.open_head(rule) { return Ok(true) }
        // `(0: T)` is a `let` for its value.
        if let S::Lam(..) = self.a.head_args(rule).0 { rule = self.a.beta(rule)?; }
        if let S::Lam(..) = self.a.head_args(x).0 { x = self.a.beta(x)?; }
        match (self.a.get(rule), self.a.get(x)) {
            (S::Lam(_, f), S::Lam(_, g)) | (S::Succ(f), S::Succ(g)) => return self.written_alike(f, g),
            (S::Succ(_), S::Var(_) | S::Zero) | (S::Var(_) | S::Zero, S::Succ(_)) => return Ok(false),
            _ => {}
        }
        // What the goal doesn't say yet can't say what the rule is about.
        if self.a.open_head(x) { return Ok(false) }
        let ((f, xs), (g, ys)) = (self.a.head_args(rule), self.a.head_args(x));
        let hidden = match (f, g) {
            (S::Global(i, _), S::Global(j, _)) if i == j => self.unwritten(i),
            (S::Var(i), S::Var(j)) if i == j => 0,
            (S::Global(..) | S::Var(_), S::Global(..) | S::Var(_)) => return Ok(false),
            _ => return Ok(true),
        };
        if xs.len() != ys.len() { return Ok(false) }
        for (i, (&a, &b)) in xs.iter().zip(&ys).enumerate().take(64) {
            if hidden >> i & 1 == 1 || self.a.in_bars(self.module, a) || self.a.in_bars(self.module, b) { continue }
            if !self.written_alike(a, b)? { return Ok(false) }
        }
        Ok(true)
    }

    /// The arguments of a function that aren't written, as bits.
    fn unwritten(&self, id: u32) -> u64 {
        if let Some(&(class, _)) = self.module.observations.get(&id) { return (2 << self.module.families[&class].params.len()) - 1 }
        self.module.modes.get(&id).map_or(0, |modes| modes.iter().take(64).enumerate().fold(0, |all, (i, p)| all | u64::from(p.mode != s::Mode::Explicit) << i))
    }

    /// `to = from`, for a rule `from = to`.
    fn turn_equation(&mut self, ty: Local, rule: &Rule) -> Result<Local> {
        let (own, from1) = (self.a.shift(ty, 2)?, self.a.shift(rule.from, 1)?);
        let from2 = self.a.shift(rule.from, 2)?;
        let (v1, v0) = (self.a.put(S::Var(1))?, self.a.put(S::Var(0))?);
        let body = self.a.put(S::Id(own, v1, from2))?;
        let ty1 = self.a.shift(ty, 1)?;
        let path = self.a.put(S::Id(ty1, from1, v0))?;
        let motive = self.a.put(S::Lam(path, body))?;
        let motive = self.a.put(S::Lam(ty, motive))?;
        let same = self.a.put(S::Refl(ty, rule.from))?;
        self.a.put(S::J(motive, same, rule.proof))
    }

    /// The instance in `Setoid::same<A>(instance)`, which is how a statement
    /// has its `≈`. Another one for the same type can have a `≈` of its own.
    fn named_setoid(&self, relation: Local) -> Option<Local> {
        let (S::Global(id, _), args) = self.a.head_args(relation) else { return None };
        let &[_, instance] = &args[..] else { return None };
        let &(class, _) = self.module.observations.get(&id)?;
        // `same` is the first field.
        (id == class + 2 && self.module.library(SETOID, "Setoid") == Some(class)).then_some(instance)
    }

    /// The `Setoid` whose `≈` this is.
    pub(super) fn setoid_of(&mut self, relation: Local) -> Result<(Local, Local)> {
        let ty = self.neutral_type(relation, 0)?;
        let ty = self.a.whnf(self.module, ty, 0)?;
        let S::Pi(carrier, _) = self.a.get(ty) else { return Err(err("rw expected a relation")) };
        let (_, ty) = self.law_at((SETOID, "Setoid::same_of_eq"), carrier)?;
        let S::Pi(class, _) = self.a.get(ty) else { return Err(err("rw: the laws of `≈`")) };
        if let Some(own) = self.named_setoid(relation) {
            let own = self.a.zonk(own)?;
            if !self.a.open_head(own) { return Ok((own, class)) }
        }
        match self.algebra_instance(class) {
            Ok(found) => {
                let setoid = (found, self.a.zonk(class)?);
                let own = self.class_field(setoid, "same")?.0;
                if self.same(own, relation)? { return Ok(setoid) }
            }
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => {}
        }
        let text = self.format_local(relation, self.ctx.len());
        Err(err(format!("rw works along `=` and `≈`, and `{text}` is neither")))
    }

    fn given_congruences(&mut self) -> Result<Vec<usize>> {
        let mut laws = vec![];
        for at in (0..self.ctx.len()).rev() {
            let ty = self.ctx[at].1;
            let ty = self.a.zonk(ty)?;
            if matches!(self.a.get(ty), S::Pi(..)) { laws.push(at); }
        }
        Ok(laws)
    }

    fn equiv_of(&mut self, relation: Local) -> Result<Equiv> {
        if self.is_iff(relation) && self.module.library(SETOID, "Setoid::statements").is_some() {
            return Ok(Equiv::Iff)
        }
        self.setoid_of(relation).map(|(a, b)| Equiv::Setoid(a, b))
    }

    fn iff_call(&mut self, name: &str, types: &[Local], args: &[Local]) -> Result<Local> {
        let (f, mut ty) = self.global(self.library(LOGIC, name)?, None)?;
        for &t in types {
            let S::Pi(dom, rest) = self.a.get(ty) else { return Err(err(format!("rw: {name}"))) };
            self.same_universe(t, dom, 0)?;
            ty = self.a.sub(rest, t)?;
        }
        let all: Vec<_> = types.iter().chain(args).copied().collect();
        self.a.apply(f, &all)
    }

    fn equiv_refl(&mut self, equiv: Equiv, x: Local) -> Result<Local> {
        match equiv {
            Equiv::Setoid(a, b) => {
                let refl = self.class_field((a, b), "refl")?.0;
                self.a.put(S::App(refl, x))
            }
            Equiv::Iff => self.iff_call("iff_refl", &[x], &[]),
        }
    }

    fn equiv_symm(&mut self, equiv: Equiv, x: Local, y: Local, proof: Local) -> Result<Local> {
        match equiv {
            Equiv::Setoid(a, b) => {
                let law = self.class_field((a, b), "symm")?.0;
                self.a.apply(law, &[x, y, proof])
            }
            Equiv::Iff => self.iff_call("iff_sym", &[x, y], &[proof]),
        }
    }

    fn equiv_trans(&mut self, equiv: Equiv, x: Local, y: Local, z: Local, h1: Local, h2: Local) -> Result<Local> {
        match equiv {
            Equiv::Setoid(a, b) => {
                let trans = self.class_field((a, b), "trans")?.0;
                self.a.apply(trans, &[x, y, z, h1, h2])
            }
            Equiv::Iff => self.iff_call("iff_trans", &[x, y, z], &[h1, h2]),
        }
    }

    /// What could change a term. Hypotheses come first.
    fn laws_about(&mut self, walk: &Walk, x: Local, statement: bool) -> Result<Vec<Law>> {
        let known = if statement { &walk.laws.statements } else { &walk.laws.values };
        let known = match self.a.head_of(self.a.solved(x)) {
            S::Global(id, _) => known.get(&id).cloned().unwrap_or_default(),
            // `→`, `∀` and `∥…∥` have no name that a rule could be registered for.
            S::Pi(_, end) if !statement => {
                let name = if self.a.depends_on(end, 0, 0)? { "iff_forall_congr" } else { "iff_imp_congr" };
                self.module.library(LOGIC, name).into_iter().collect()
            }
            S::Squash(_) if !statement => self.module.library(LOGIC, "iff_squash_congr").into_iter().collect(),
            _ => vec![],
        };
        Ok(walk.given_laws.iter().map(|&at| Law::Given(at)).chain(known.into_iter().map(Law::Known)).collect())
    }

    /// The new statement, with a proof of the old one from it, or the other way
    /// round for a hypothesis.
    fn statement(&mut self, walk: &mut Walk, goal: Local, d: usize) -> Result<Restated> {
        self.a.tick(d)?;
        if !walk.statements {
            let found = self.changed_relation(walk, goal, d)?;
            if found.is_some() || self.laws_about(walk, goal, false)?.is_empty() { return Ok(found) }
        }
        // The statement is itself a value, whose `≈` is `↔`.
        let (iff, _) = self.global(self.library(LOGIC, "Iff")?, None)?;
        let equiv = if walk.statements { walk.equiv } else { self.equiv_of(iff)? };
        walk.stuck = None;
        let Some((next, proof)) = self.value(walk, Same { equiv, by_rule: walk.statements }, goal, d)? else { return Ok(None) };
        let hole = match walk.given { Some(p) => p, None => self.a.fresh(self.ctx, next)? };
        // The whole can be in another universe than its parts, as `∀ x: K, P` is.
        let claim = self.neutral_type(proof, d)?;
        let claim = self.a.whnf(self.module, claim, d)?;
        let (way, _) = self.project(proof, claim, if walk.given.is_some() { "mp" } else { "mpr" })?;
        Ok(Some((next, hole, self.a.put(S::App(way, hole))?)))
    }

    /// `x ↔ new` for a statement like `a <= c`, whose theorem takes one of the
    /// two and proves the other.
    fn both_ways(&mut self, walk: &mut Walk, x: Local, d: usize) -> Result<Changed> {
        let (given, ready) = (walk.given.take(), walk.ready.len());
        let found = self.tried(|el| {
            let (own, v) = (el.a.shift(x, 1)?, el.a.put(S::Var(0))?);
            walk.given = Some(v);
            el.ctx.push((None, x));
            let there = el.changed_relation(walk, own, d);
            el.ctx.pop();
            let (next, _, there) = there?.ok_or("rw law")?;
            let [next, there] = [el.a.zonk(next)?, el.a.zonk(there)?];
            // The new statement isn't about the proof of the old one.
            let zero = el.a.put(S::Zero)?;
            let next = el.a.sub(next, zero)?;
            let there = el.a.put(S::Lam(x, there))?;
            walk.given = None;
            walk.ready.truncate(ready);
            el.ctx.push((None, next));
            let back = el.changed_relation(walk, own, d).and_then(|found| {
                let (_, hole, back) = found.ok_or("rw law")?;
                el.equate(hole, v)?;
                el.a.zonk(back)
            });
            el.ctx.pop();
            let back = back?;
            let back = el.a.put(S::Lam(next, back))?;
            let (x1, next1) = (el.a.shift(x, 1)?, el.a.shift(next, 1)?);
            let (to, from) = (el.a.put(S::Pi(x, next1))?, el.a.put(S::Pi(next, x1))?);
            Ok((next, el.known_call(LOGIC, "iff_of", &[(there, to), (back, from)])?.0))
        });
        walk.given = given;
        walk.ready.truncate(ready);
        match found? { Ok(found) => Ok(Some(found)), Err(e) if e.is_resource_error() => Err(e), Err(_) => Ok(None) }
    }

    /// The same for a relation, whose theorem says how it changes.
    fn changed_relation(&mut self, walk: &mut Walk, goal: Local, d: usize) -> Result<Restated> {
        if !matches!(self.a.get(goal), S::Id(..)) && let Some((relation, x, y)) = self.sides(goal)?
            && let Some(same) = self.same_as(walk, relation)?
        {
            let Some((x2, hx)) = self.value(walk, same, x, d + 1)? else { return Ok(None) };
            let Some((y2, hy)) = self.value(walk, same, y, d + 1)? else { return Ok(None) };
            let next = match same.equiv {
                Equiv::Iff => self.iff_call("Iff", &[x2, y2], &[])?,
                Equiv::Setoid(..) => self.a.apply(relation, &[x2, y2])?,
            };
            if let Some(p) = walk.given {
                let hx = self.equiv_symm(same.equiv, x, x2, hx)?;
                let right = self.equiv_trans(same.equiv, x, y, y2, p, hy)?;
                let all = self.equiv_trans(same.equiv, x2, x, y2, hx, right)?;
                return Ok(Some((next, p, all)))
            }
            let hole = self.a.fresh(self.ctx, next)?;
            let hy = self.equiv_symm(same.equiv, y, y2, hy)?;
            let right = self.equiv_trans(same.equiv, x2, y2, y, hole, hy)?;
            let all = self.equiv_trans(same.equiv, x, x2, y, hx, right)?;
            return Ok(Some((next, hole, all)))
        }
        for law in self.laws_about(walk, goal, true)? {
            let ready = walk.ready.len();
            let found = self.tried(|el| {
                let (next, proof, hole) = el.by_law(walk, law, None, goal, d)?;
                Ok((next, hole.ok_or("rw law")?, proof))
            })?;
            if found.is_err() { walk.ready.truncate(ready); }
            match found { Ok(found) => return Ok(Some(found)), Err(e) if e.is_resource_error() => return Err(e), Err(_) => {} }
        }
        if walk.stuck.is_none() { walk.stuck = Some(self.format_local(goal, self.ctx.len())); }
        Ok(None)
    }

    /// Which `≈` or `↔` this relation is, if it is one.
    fn same_as(&mut self, walk: &Walk, relation: Local) -> Result<Option<Same>> {
        if matches!(walk.equiv, Equiv::Iff) && self.is_iff(relation) {
            return Ok(Some(Same { equiv: Equiv::Iff, by_rule: true }))
        }
        let by = (self.ctx.len() - walk.base) as u32;
        let own = self.a.shift(walk.rule.relation, by)?;
        if self.same(relation, own)? {
            let equiv = match walk.equiv {
                Equiv::Setoid(x, ty) => Equiv::Setoid(self.a.shift(x, by)?, self.a.shift(ty, by)?),
                Equiv::Iff => Equiv::Iff,
            };
            return Ok(Some(Same { equiv, by_rule: true }))
        }
        match self.equiv_of(relation) {
            Ok(equiv) => Ok(Some(Same { equiv, by_rule: false })),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(None),
        }
    }

    /// The new value, with `x ≈ new`.
    fn value(&mut self, walk: &mut Walk, same: Same, x: Local, d: usize) -> Result<Changed> {
        self.a.tick(d)?;
        let x = self.a.zonk(x)?;
        let x = self.a.beta(x)?;
        let from = self.a.shift(walk.rule.from, (self.ctx.len() - walk.base) as u32)?;
        if let Some(open) = walk.open && self.ctx.len() > open.read_at {
            // The variables aren't those of another place, so what didn't fit there says nothing.
            if let Some((x, rule)) = self.rule_in(open.source, x, open.reverse, &mut Misses::default(), d)? {
                let outer = (std::mem::replace(&mut walk.rule, rule), std::mem::replace(&mut walk.base, self.ctx.len()),
                    std::mem::take(&mut walk.parts), std::mem::replace(&mut walk.old_terms, self.a.term_count()));
                walk.open = None;
                let found = self.value(walk, same, x, d);
                (walk.rule, walk.base, walk.parts, walk.old_terms) = outer;
                walk.open = Some(open);
                walk.changed |= matches!(found, Ok(Some(_)));
                return found
            }
            walk.open = Some(Open { read_at: self.ctx.len(), ..open });
            let found = self.value(walk, same, x, d);
            walk.open = Some(open);
            return found
        }
        if walk.open.is_none() && same.by_rule && self.a.alike(x, from)? {
            let by = (self.ctx.len() - walk.base) as u32;
            return Ok(Some((self.a.shift(walk.rule.to, by)?, self.a.shift(walk.rule.proof, by)?)))
        }
        let has = if let Some(open) = walk.open {
            let (head, count) = open.call;
            let head = match head { S::Var(i) => S::Var(i + (self.ctx.len() - walk.base) as u32), head => head };
            self.has_open_call(walk, (head, count), x)?
        } else { self.has_old(walk, x, 0)? };
        if !has {
            return Ok(Some((x, self.equiv_refl(same.equiv, x)?)))
        }
        for law in self.laws_about(walk, x, false)? {
            let ready = walk.ready.len();
            let found = self.tried(|el| {
                if let Law::Known(id) = law && let Some(found) = el.direct(walk, id, same, x, d)? { return Ok(found) }
                el.by_law(walk, law, Some(same), x, d).map(|(new, proof, _)| (new, proof))
            })?;
            if found.is_err() { walk.ready.truncate(ready); }
            match found { Ok(found) => return Ok(Some(found)), Err(e) if e.is_resource_error() => return Err(e), Err(_) => {} }
        }
        if !walk.statements && self.along_iff(same, x)? && let Some(found) = self.both_ways(walk, x, d)? { return Ok(Some(found)) }
        // Below another binder there can be a place that the rule fits.
        if walk.open.is_some() {
            return Ok(Some((x, self.equiv_refl(same.equiv, x)?)))
        }
        if walk.stuck.is_none() { walk.stuck = Some(self.format_local(x, self.ctx.len())); }
        Ok(None)
    }

    /// Whether this is a statement, with `↔` as its `≈`.
    fn along_iff(&mut self, same: Same, x: Local) -> Result<bool> {
        match self.carrier_level(x, 0) {
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => return Ok(false),
            Ok(_) => {}
        }
        Ok(matches!(same.equiv, Equiv::Iff))
    }

    /// Whether the old value is in a term, which is `depth` binders further in.
    fn has_old(&mut self, walk: &mut Walk, x: Local, depth: usize) -> Result<bool> {
        self.a.tick(depth)?;
        let by = self.ctx.len() - walk.base + depth;
        // A newer term can be undone, and its place given to another.
        let lasts = x.index() < walk.old_terms;
        if lasts && let Some(&found) = walk.parts.get(&(x, by)) { return Ok(found) }
        let from = self.a.shift(walk.rule.from, by as u32)?;
        let mut found = self.a.alike(x, from)?;
        if !found {
            let mut parts = vec![];
            self.a.get(x).map(|y, binds| { parts.push((y, binds as usize)); Ok(y) })?;
            for (y, binds) in parts { if self.has_old(walk, y, depth + binds)? { found = true; break } }
        }
        if lasts { walk.parts.insert((x, by), found); }
        Ok(found)
    }

    /// Use a theorem that only takes the values and why they are the same.
    fn direct(&mut self, walk: &mut Walk, id: u32, same: Same, x: Local, d: usize) -> Result<Changed> {
        let (head, args) = self.a.head_args(x);
        if matches!(same.equiv, Equiv::Iff) && let (S::Global(conn, _), [a, b]) = (head, &args[..]) {
            let pair = if self.module.library(LOGIC, "iff_and_congr") == Some(id) && self.module.library(LOGIC, "And") == Some(conn) {
                Some(("And", "iff_and_congr"))
            } else if self.module.library(LOGIC, "iff_or_congr") == Some(id) && self.module.library(LOGIC, "Or") == Some(conn) {
                Some(("Or", "iff_or_congr"))
            } else { None };
            if let Some((conn_name, law_name)) = pair {
                let Some((a2, ha)) = self.value(walk, same, *a, d + 1)? else { return Err(err("rw: a part of this")) };
                let Some((b2, hb)) = self.value(walk, same, *b, d + 1)? else { return Err(err("rw: a part of this")) };
                let next = self.iff_call(conn_name, &[a2, b2], &[])?;
                let proof = self.iff_call(law_name, &[*a, a2, *b, b2], &[ha, hb])?;
                return Ok(Some((next, proof)))
            }
        }
        let mut at = None;
        for (i, r) in walk.ready.iter().enumerate() {
            if r.id == id && r.at == self.ctx.len() && r.arity == args.len() && r.about == same
                && r.types.iter().all(|&(j, own)| args.get(j) == Some(&own))
            { at = Some(i); break }
        }
        let i = match at {
            Some(i) => i,
            None => { let Some(r) = self.ready(walk, id, same, x)? else { return Ok(None) }; walk.ready.push(r); walk.ready.len() - 1 }
        };
        let (theorem, slots, mut instances) = (walk.ready[i].theorem, walk.ready[i].slots.clone(), walk.ready[i].instances.clone().into_iter());
        let mut parts = walk.ready[i].parts.clone().into_iter();
        let mut changed = HashMap::default();
        for slot in &slots {
            let Slot::Same(j) = *slot else { continue };
            let Some(&arg) = args.get(j) else { return Ok(None) };
            let same = parts.next().ok_or_else(|| err("a rule of `rw` lost a part"))?;
            let Some(found) = self.value(walk, same, arg, d + 1)? else { return Err(err("rw: a part of this")) };
            changed.insert(j, found);
        }
        let mut taken = vec![];
        for slot in slots {
            taken.push(match slot {
                Slot::Old(j) => match args.get(j) { Some(&arg) => arg, None => return Ok(None) },
                Slot::New(j) => changed[&j].0,
                Slot::Same(j) => changed[&j].1,
                Slot::Instance => instances.next().ok_or_else(|| err("a rule of `rw` lost an instance"))?,
            });
        }
        let new: Vec<Local> = args.iter().enumerate().map(|(j, &x)| changed.get(&j).map_or(x, |c| c.0)).collect();
        let head = self.a.put(head)?;
        Ok(Some((self.a.apply(head, &new)?, self.a.apply(theorem, &taken)?)))
    }

    /// Find the instances of such a theorem for this function.
    fn ready(&mut self, walk: &Walk, id: u32, about: Same, x: Local) -> Result<Option<Ready>> {
        // Rewriting a sub-proposition along `↔` can change its universe (e.g. `(∀ a: K, …) ↔ R`),
        // so `direct` must not reuse the old connective's universe arguments; `by_law` handles it.
        if matches!(about.equiv, Equiv::Iff) { return Ok(None) }
        let shape = self.module.db.borrow().export(self.module.db.borrow().decl_type(id)?)?;
        let Some((slots, types)) = slots(&shape) else { return Ok(None) };
        let args = self.a.head_args(x).1;
        let (theorem, mut ty) = self.global(id, None)?;
        let (mut instances, mut parts) = (vec![], vec![]);
        for slot in &slots {
            ty = self.a.beta(ty)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { return Ok(None) };
            if let Slot::Same(_) = slot {
                let Some((relation, ..)) = self.sides(dom)? else { return Ok(None) };
                let Some(same) = self.same_as(walk, relation)? else { return Ok(None) };
                parts.push(same);
            }
            let own = match *slot {
                Slot::Old(j) | Slot::New(j) | Slot::Same(j) => match args.get(j) { Some(&x) => x, None => return Ok(None) },
                Slot::Instance => {
                    let found = self.algebra_instance(dom)?;
                    let found = self.a.zonk(found)?;
                    instances.push(found);
                    found
                }
            };
            ty = self.a.sub(rest, own)?;
        }
        // The function can be about this type in another way.
        let Some((relation, left, _)) = self.sides(ty)? else { return Ok(None) };
        if left != x && !self.same(left, x)? || !self.is_same(about, relation)? { return Ok(None) }
        let Some(types) = types.into_iter().map(|j| args.get(j).map(|&a| (j, a))).collect::<Option<Vec<_>>>() else { return Ok(None) };
        Ok(Some(Ready { id, theorem, at: self.ctx.len(), arity: args.len(), slots, types, instances, about, parts }))
    }

    /// Whether this relation is that `≈` or `↔`.
    fn is_same(&mut self, same: Same, relation: Local) -> Result<bool> {
        match same.equiv {
            Equiv::Iff => Ok(self.is_iff(relation)),
            Equiv::Setoid(a, b) => {
                let own = self.class_field((a, b), "same")?.0;
                self.same(own, relation)
            }
        }
    }

    /// Use a registered theorem at this term. What it says of the parts is
    /// proved by changing those. A statement, which has no `≈` of its own, also
    /// gets a hole for the new one.
    fn by_law(&mut self, walk: &mut Walk, law: Law, about: Option<Same>, x: Local, d: usize) -> Result<(Local, Local, Option<Local>)> {
        let (mut f, mut ty) = match law {
            Law::Known(id) => self.global(id, None)?,
            Law::Given(at) => {
                let i = (self.ctx.len() - 1 - at) as u32;
                (self.a.put(S::Var(i))?, self.a.shift(self.ctx[at].1, i + 1)?)
            }
        };
        let statement = about.is_none();
        let mut holes = vec![];
        loop {
            ty = self.a.beta(ty)?;
            let S::Pi(dom, rest) = self.a.get(ty) else { break };
            let hole = self.a.fresh(self.ctx, dom)?;
            holes.push((hole, dom));
            f = self.a.put(S::App(f, hole))?;
            ty = self.a.sub(rest, hole)?;
        }
        let forward = if statement { walk.given } else { None };
        // About a value, `x` is the left side. About a statement, it is the end,
        // or what the theorem takes if we have a proof of it.
        let (old, new) = if let Some(given) = forward {
            let i = holes.iter().position(|&(_, dom)| self.same_relation(dom, x)).ok_or("rw law")?;
            self.equate(holes[i].1, x)?;
            self.equate(holes[i].0, given)?;
            (x, None)
        } else if statement { (ty, None) } else {
            let (_, left, right) = self.sides(ty)?.ok_or("rw law")?;
            (left, Some(right))
        };
        ensure(self.same_relation(old, x), "rw law")?;
        self.equate(old, x)?;
        let (mut before, mut later) = (None, vec![]);
        // `∀ x: K, P(x)` doesn't mention the universes of its parts, which a name would.
        let unnamed = matches!(self.a.get(x), S::Pi(..) | S::Squash(_));
        for (hole, dom) in holes {
            let now = self.a.whnf(self.module, hole, d)?;
            if !self.a.open_head(now) {
                if unnamed { self.same_universe(now, dom, d)?; }
                continue
            }
            let dom = self.a.zonk(dom)?;
            let dom = self.a.beta(dom)?;
            if let S::Global(id, _) = self.a.head_args(dom).0 && self.module.families.get(&id).is_some_and(|f| f.class) {
                let found = self.algebra_instance(dom)?;
                self.equate(hole, found)?;
                continue
            }
            if statement && before.is_none() && self.same_relation(dom, x) { before = Some((hole, dom)); continue }
            if self.is_sort(dom)? || !self.says_something(dom)? { continue }
            match self.changed_part(walk, dom, statement && forward.is_none(), d + 1)? {
                Some(proof) => self.equate(hole, proof)?,
                None if new.is_some() => later.push((hole, dom)),
                None => return Err(err("rw: a part of this")),
            }
        }
        if let Some(new) = new {
            // The theorem can be about another `≈` on this type.
            let end = self.a.zonk(ty)?;
            let (relation, ..) = self.sides(end)?.ok_or("rw law")?;
            if let Some(same) = about { ensure(self.is_same(same, relation)?, "rw law")?; }
            for (hole, dom) in later {
                // A later part can say what it is, as for the terms of a sum.
                let now = self.a.whnf(self.module, hole, d)?;
                if self.a.open_head(now) { self.new_proof(walk, new, hole, dom, d)?; }
            }
            return Ok((self.a.zonk(new)?, self.a.zonk(f)?, None))
        }
        if let Some(p) = forward {
            let next = self.a.zonk(ty)?;
            ensure(self.a.unsolved(next)? == 0, "rw law")?;
            return Ok((next, self.a.zonk(f)?, Some(p)))
        }
        let (hole, dom) = before.ok_or("rw law")?;
        let dom = self.a.zonk(dom)?;
        ensure(self.a.unsolved(dom)? == 0, "rw law")?;
        Ok((dom, f, Some(hole)))
    }

    /// Let a hole for a type, or for a family of them, have the universe of what it is.
    fn same_universe(&mut self, x: Local, sort: Local, d: usize) -> Result<()> {
        let sort = self.a.zonk(sort)?;
        match (self.a.get(sort), self.a.get(x)) {
            (S::Sort(_), _) => {
                let level = self.carrier_level(x, d)?;
                let own = self.a.put(S::Sort(level))?;
                self.equate(sort, own)
            }
            (S::Pi(dom, sort), S::Lam(_, body)) => {
                self.ctx.push((None, dom));
                let found = self.same_universe(body, sort, d);
                self.ctx.pop();
                found
            }
            _ => Ok(()),
        }
    }

    /// The proof that belongs to a new value, as in `y⁻¹`. It is the one that
    /// writing the value would find.
    fn new_proof(&mut self, walk: &mut Walk, value: Local, hole: Local, claim: Local, d: usize) -> Result<()> {
        let claim = self.a.zonk(claim)?;
        let claim = self.a.beta(claim)?;
        // Something in it wasn't changed, and that is said elsewhere.
        if self.a.unsolved(claim)? > 0 { return Err(err("rw: a part of this")) }
        let value = self.a.zonk(value)?;
        let (head, args) = self.a.head_args(value);
        let at = args.iter().position(|&x| x == hole);
        let tactic = at.and_then(|at| self.argument_tactic(head, at)).map(str::to_owned);
        let found = if let Some(tactic) = tactic { self.by_call(&tactic, &[], claim, d + 1) } else {
            let known = (0..self.ctx.len()).rev().find_map(|at| {
                let i = (self.ctx.len() - 1 - at) as u32;
                let own = self.a.shift(self.ctx[at].1, i + 1).ok()?;
                self.a.equal_within(self.module, own, claim).then_some(i)
            });
            match known {
                Some(i) => self.a.put(S::Var(i)),
                None => Err(err(format!("nothing here proves `{}`", self.format_local(claim, self.ctx.len())))),
            }
        };
        match found {
            Ok(proof) => self.equate(hole, proof),
            Err(e) => {
                if !e.is_resource_error() && walk.unproved.is_none() { walk.unproved = Some(e.message.clone()); }
                Err(e)
            }
        }
    }

    /// Prove `x ≈ ?new` for a known `x`, or `?new ≈ x` for a statement. Also
    /// for all arguments of a function.
    fn changed_part(&mut self, walk: &mut Walk, ty: Local, back: bool, d: usize) -> Result<Option<Local>> {
        let ty = self.a.beta(ty)?;
        if let S::Pi(dom, rest) = self.a.get(ty) {
            self.ctx.push((None, dom));
            let ready = walk.ready.len();
            let found = self.changed_part(walk, rest, back, d + 1);
            walk.ready.truncate(ready);
            self.ctx.pop();
            let Some(p) = found? else { return Ok(None) };
            return self.a.put(S::Lam(dom, p)).map(Some)
        }
        let Some((relation, left, right)) = self.sides(ty)? else { return Ok(None) };
        let Some(same) = self.same_as(walk, relation)? else { return Ok(None) };
        let (x, new) = if back { (right, left) } else { (left, right) };
        let Some((value, mut p)) = self.value(walk, same, x, d + 1)? else { return Ok(None) };
        self.equate(new, value)?;
        if back {
            p = self.equiv_symm(same.equiv, x, value, p)?;
        }
        Ok(Some(p))
    }
}
