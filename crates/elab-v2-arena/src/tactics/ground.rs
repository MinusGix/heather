//! `ground` proves goals that follow from what is known.
//!
//! It evaluates the goal and the facts, rewrites both with the equations it
//! has, and splits on the values that a computation waits for. Numbers go to
//! `omega`. See `docs/tactics/ground-design.md`.
//!
//! Every term here is closed. A variable of the context or of a branch is a
//! metavariable that nothing solves, so a term means the same everywhere and
//! equal terms have equal IDs. The finished proof gets its binders back.
//! Everything here is untrusted: the kernel checks that proof.
use super::*;
use crate::solve::Node as N;
use crate::side::{Seen, Table, Walks};
use heather_k1::hash::{HashMap, HashSet};
use std::collections::VecDeque;

mod blocked;
mod evaluate;
mod learn;
mod lemmas;
mod links;
mod model;
mod numbers;
mod order;
mod rules;
mod watches;
mod witness;

/// Give up after this many case splits.
const SPLITS: usize = 3000;
/// How many to try when only the given facts count.
const NEAR_SPLITS: usize = 150;
/// How often one branch may take a list or a number apart.
const DEEP: usize = 3;

/// The library's lemmas that a proof can use without their being listed.
const LEMMAS: &[&str] = &[
    "Ground::and_right", "Ground::apart", "Ground::at_most", "Ground::bit", "Ground::both", "Ground::differ",
    "Ground::distinct", "Ground::divided", "Ground::last", "Ground::more", "Ground::neither",
    "Ground::not_false", "Ground::not_true", "Ground::or_right", "Ground::positive",
    "Ground::rest", "Ground::same_after_all", "Ground::word_apart", "Ground::zero_left", "Ground::zero_right", "And", "LawfulEq",
    "DecidableEq", "mul_comm", "BitVec::to_nat_inj", "BitVec::to_nat_lt_pow", "BitVec::to_nat_of_nat_mod",
    "std::num::nat::div_div", "std::num::nat::div_mod_eq_mod_div", "std::num::nat::div_mod_unique",
    "std::num::nat::mod_mul_mod", "std::num::nat::sub_add_cancel", "std::num::nat::sub_le",
];

impl crate::Module {
    /// What `ground` takes from the library, for a driver that loads on demand.
    pub fn ground_names() -> impl Iterator<Item = &'static str> { LEMMAS.iter().copied() }
}

#[derive(Clone, Copy)]
struct Fact { prop: Local, proof: Local }

/// `left` is what gets replaced.
#[derive(Clone, Copy)]
struct Equation { ty: Local, left: Local, right: Local, proof: Local }

/// The first dead end of this search. The variables stay live until
/// `with_ground` finishes, even after the search leaves this branch.
struct Stuck {
    goal: Local,
    facts: Vec<Local>,
    equations: Vec<(Local, Local)>,
}

/// Replace `from` by `to`, and perhaps a proof that the two are equal, with their type.
struct Swap { from: Local, to: Local, path: Option<(Local, Local)> }

#[derive(Clone)]
struct State {
    facts: Vec<Fact>,
    equations: Vec<Equation>,
    index: HashMap<Local, usize>,
    queue: VecDeque<Fact>,
    goal: Local,
    /// Splits of recursive types on the way here.
    depth: usize,
    /// Claims that a listed `P ↔ Q` has said in its other words.
    said: Vec<Local>,
}

/// The arguments of a call. A fact is a proof, its claim, and whether to read
/// it from right to left.
struct Given {
    listed: HashSet<u32>,
    /// Functions that have an equation, whose body isn't of use.
    measured: Vec<(u32, u32)>,
    facts: Vec<(Local, Local, bool)>,
    then: Option<Index>,
    at: Option<(Local, Local)>,
}

/// How much to do for a part of the goal: what `obvious` does, or everything.
#[derive(Clone, Copy)]
enum Way { Obvious, Any }

/// Something that a computation waits for.
#[derive(Clone, Copy)]
struct Wait { term: Local, ty: Local, rank: Rank }

/// What to split on first: whether the type is recursive, how far from the goal
/// the value is, the number of cases, and how much waits for it.
type Rank = (bool, usize, usize, usize);

/// The library's names, where they are in scope.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Known {
    // Bits.
    And, Or, Not, AtMost, Beq,
    // Arithmetic, which is evaluated for literals only.
    Arithmetic, Over, Rest, Minus, Same,
    /// Sealed orders and operations that `omega` reads.
    Le, Lt, Plus, Times,
    /// The number of a word and the word of a number, which stay together.
    Number, Word,
}

fn own_bit(x: Local) -> u128 { 1 << ((x.index() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 57) }

struct Ground<'e, 'a, 'b> {
    el: &'e mut Elab<'a, 'b>,
    d: usize,
    /// How many calls of [Ground::value] are inside each other now.
    inside: usize,
    /// The variables of the context, then those of branches.
    context: Vec<Local>,
    /// Which context variables are types, in the bits of `open`.
    type_variables: u128,
    variables: Vec<Local>,
    /// Holes in the facts, which stand for anything.
    holes: Vec<Local>,
    /// One variable per type, to mark a place in a term for a moment.
    places: Table<Local>,
    /// The parts of a claim that computation is stuck on.
    atoms: Table<std::rc::Rc<[Local]>>,
    /// Numbers mentioned by a claim, independent of branch assumptions.
    numbers: Table<std::rc::Rc<[Local]>>,
    /// What the goal and the given facts mention.
    focus: Vec<Local>,
    listed: HashSet<u32>,
    known: HashMap<u32, Known>,
    names: HashMap<Known, u32>,
    /// Whether a name is that of a theorem or an axiom, once it was asked.
    theorems: std::cell::RefCell<HashMap<u32, bool>>,
    walks: Walks,
    rules: Vec<rules::Rule>,
    by_head: rules::ByHead,
    /// Universes in given facts that the place where they are used tells.
    loose: bool,
    loose_levels: Vec<u32>,
    /// Pairs of universes that must agree for a rule to fit.
    unequal: Vec<(u32, u32)>,
    /// Given claims with variables, for goals that they fit.
    offers: Vec<rules::Rule>,
    /// `P(x) ↔ Q(x)`, to say `Q` for each `P`, or `P` for each `Q` if it is listed as `-h`.
    sides: Vec<(rules::Rule, bool)>,
    /// Functions on the left of a rule, which stay folded.
    kept: HashSet<u32>,
    /// Rules whose conditions are being looked at.
    trying: Vec<(usize, Local)>,
    /// Rules that have not rewritten anything yet.
    unused: Vec<usize>,
    /// Whether to go without case splits.
    whole: bool,
    /// Whether the shallow-first concrete rewrite pass is active (kept heads stay folded).
    shallow: bool,
    copies: Table<Local>,
    /// Types before evaluating them with what a branch knows.
    neutral_types: Table<Local>,
    universes: HashMap<k::LevelExpr, u32>,
    lists: HashMap<Vec<u32>, u32>,
    known_lists: HashMap<u32, u32>,
    bodies: HashMap<(u32, u32), Local>,
    starts: HashMap<(u32, u32), evaluate::Start>,
    /// A substitution into a body is independent of what is true in a
    /// branch. Its result may still evaluate differently in each branch.
    expanded: HashMap<(Local, u8, [Local; 6]), Local>,
    /// See [Ground::mask], and whether an argument is a variable or a field of one.
    masks: Table<u128>,
    mask_generation: usize,
    rooted: Table<bool>,
    /// What a test was last found to be from its parts. See [Ground::value_from_parts].
    became: HashMap<Local, Local>,
    became_log: Vec<(Local, Option<Local>)>,
    values: Table<Local>,
    /// For a call up to a proof in bars, the first one that it was seen with.
    first: HashMap<Local, Local>,
    /// The calls whose first proof only exists in a branch, in order.
    passing: Vec<Local>,
    carrying: Table<bool>,
    /// Whether a replacement without an equation came to a proof in bars.
    left: bool,
    inner_places: Table<Local>,
    small: HashMap<u32, bool>,
    folds: HashMap<u32, Option<evaluate::Fold>>,
    sizes: Table<u64>,
    open: Table<u128>,
    claims: Table<bool>,
    lawful: HashMap<(Local, Local), Option<Local>>,
    blocked: blocked::Blocked,
    /// Propositions unfolded up to their first connective.
    exposed: Table<Local>,
    blocker: Option<Local>,
    /// Show the match that a call waits for, instead of the call.
    opening: bool,
    /// Differences that are being compared.
    less: Vec<Local>,
    /// Sets of claims about numbers that `omega` could not use.
    hopeless: HashSet<(bool, Vec<Local>)>,
    /// Those of them that no numbers were found to refute, and whether the last
    /// was one.
    gaps: HashSet<(bool, Vec<Local>)>,
    gap: bool,
    /// The claims that the last question left open.
    doubts: Vec<Local>,
    /// Proofs that come from the given facts and from splits, and other proofs.
    given: HashSet<Local>,
    plain: HashSet<Local>,
    /// Split only on what the goal and the given facts wait for, down to this
    /// much fuel.
    near: Option<usize>,
    /// What branches have shown so far, and what each needed.
    lemmas: Vec<lemmas::Lemma>,
    /// Claims about numbers that were proved.
    sums: HashMap<Local, Vec<lemmas::Lemma>>,
    /// What was assumed on the way to this branch.
    scope: Vec<Local>,
    assumed: HashMap<lemmas::Case, Local>,
    cases: Table<(Local, Local)>,
    /// Numbers that met some set of claims, the latest first.
    models: VecDeque<HashMap<Local, u128>>,
    fixed: HashMap<(Local, Local), bool>,
    /// The same for `is_in_type`.
    typed: HashMap<(Local, Local), bool>,
    /// What `is_typed_by` said.
    typed_by: HashMap<(Local, Local), bool>,
    /// What `occurs` said about the last part.
    occurring: (Local, HashMap<Local, bool>),
    /// What `is_guarded` said.
    guarded: HashMap<Local, bool>,
    /// What `arguments_in_type` said.
    in_result: HashMap<u32, (usize, u64, bool)>,
    truth: [Local; 2],
    boolean: Local,
    /// The test for equal numbers, once it was looked for.
    number_test: Option<Option<Local>>,
    splits: usize,
    /// What the current branch has been split on.
    path: Vec<Local>,
    steps: usize,
    stuck: Option<Stuck>,
}

/// Identify a rejected proof only when the statement itself checks.
/// A resource limit or an unfinished context gives no such evidence.
fn check_ground_proof(env: &dyn heather_k1_tactics::KernelEnv, levels: u16, ty: E, body: E) -> Result<()> {
    if !env.infer(levels, &ty, GAS).is_ok_and(|t| matches!(*t, Sort(_))) { return Ok(()) }
    let proof = k::Decl::Def { univ_params: levels, ty, body, reducible: false };
    if let Err(k::Error::Mismatch | k::Error::Expected(_)) = env.check_decl(&proof, GAS) {
        let mut e = err(crate::error::REJECTED);
        e.shown = Some("the kernel rejected the proof returned by `ground`".into());
        return Err(e)
    }
    Ok(())
}

#[test]
fn ground_reports_a_rejected_proof_only_for_a_checked_goal() {
    let env = k::Draft::default();
    let goal = Id(Nat.expr(), Zero.expr(), Zero.expr()).expr();
    let proof = Refl(Nat.expr(), Zero.expr()).expr();
    check_ground_proof(&env, 0, goal.clone(), proof).unwrap();
    check_ground_proof(&env, 0, Zero.expr(), Zero.expr()).unwrap();
    let error = check_ground_proof(&env, 0, goal, Zero.expr()).unwrap_err();
    assert_eq!(error.message, crate::error::REJECTED);
    assert_eq!(error.shown.as_deref(), Some("the kernel rejected the proof returned by `ground`"));
}

impl Elab<'_, '_> {
    pub(super) fn ground(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        // The call gets another try once its goal is known.
        if self.a.unsolved(goal)? != 0 { self.resolve_known()?; }
        let outer = self.waiting_instances();
        let mut given = self.ground_arguments(args, d)?;
        self.opened_once(&given.measured, Some(goal), &mut given.facts)?;
        if given.at.is_some() {
            let (proof, ty) = self.rewritten(given, d)?;
            self.equate(ty, goal)?;
            return Ok(proof)
        }
        if self.a.unsolved(goal)? != 0 && !self.guessing { return Err(self.unknown_goal(goal)) }
        let Given { listed, facts, then, .. } = given;
        if self.a.unsolved(goal)? != 0 { self.goal_from(goal, &facts, d)?; }
        if self.a.unsolved(goal)? != 0 {
            // One of the facts can say the rest, once the others are put in.
            let goal = self.a.zonk(goal)?;
            let goal = self.a.beta(goal)?;
            let found = self.with_ground(listed.clone(), d, |ground| ground.run_facts(goal, &facts))?;
            for (proof, ty) in found {
                if self.a.attempt(self.module, ty, goal, false).is_ok() { return Ok(proof) }
            }
            return Err(self.unknown_goal(goal))
        }
        self.resolve_rules(&outer)?;
        // The branch of a `match` comes as a motive applied to a constructor,
        // whose type can mention what the facts replace.
        let goal = self.a.beta(goal)?;
        if !self.arms.is_empty() && then.is_none() {
            let failed = match self.tried(|el| el.with_ground(listed.clone(), d, |ground| ground.run(goal, &facts)))? {
                Ok(proof) => return Ok(proof),
                Err(e) => e,
            };
            let (goal, steps) = self.arm_steps(goal, d)?;
            let mut any = !steps.is_empty();
            let mut stepped = vec![];
            for (proof, ty, back) in facts {
                let (ty, steps) = self.arm_steps(ty, d)?;
                any |= !steps.is_empty();
                stepped.push((self.step_on(proof, &steps)?, ty, back));
            }
            if !any { return Err(failed) }
            return match self.tried(|el| el.with_ground(listed, d, |ground| ground.run(goal, &stepped)))? {
                Ok(proof) => self.step_back(proof, &steps),
                Err(_) => Err(failed),
            }
        }
        if let (Some(body), [(proof, ty, back)], true) = (then, &facts[..], listed.is_empty())
            && let Some(result) = self.replace_variable(goal, *proof, *ty, *back, body, d)? { return Ok(result) }
        self.with_ground(listed, d, |ground| match then {
            Some(body) => ground.run_then(goal, &facts, body),
            None => ground.run(goal, &facts),
        })
    }

    /// Only on the diagnostic pass after a refusal. A goal still waiting
    /// for a solution need not have a kernel term yet.
    #[cold]
    pub(super) fn explain_ground(&mut self, proof: Local, goal: Local) -> Result<()> {
        let saved = self.a.aside();
        let terms = (|| -> Result<_> {
            let (goal, proof) = (self.kernel_term(goal)?, self.kernel_term(proof)?);
            let (ctx, levels) = self.tactic_ctx(&goal, std::slice::from_ref(&proof))?;
            Ok((levels, bind(&ctx, goal, false), bind(&ctx, proof, true)))
        })();
        self.a.end_aside(saved);
        if let Ok((levels, ty, body)) = terms { check_ground_proof(self.module, levels, ty, body)?; }
        Ok(())
    }

    fn unknown_goal(&mut self, goal: Local) -> Box<Error> {
        let label = "ground: the goal isn't known in full";
        // A postponed argument can keep its first error. Let the module
        // driver ask for the full message if the declaration really fails.
        if self.module.tells_all() { self.report_goal(label, goal) } else { err(label) }
    }

    fn with_ground<T>(&mut self, listed: HashSet<u32>, d: usize, run: impl FnOnce(&mut Ground) -> Result<T>) -> Result<T> {
        self.synchronized()?;
        self.a.fuel = crate::CERTIFICATE_GAS;
        self.a.levels.raise((crate::CERTIFICATE_GAS as usize).saturating_sub(self.a.levels.fuel));
        let mut ground = Ground::new(self, listed, d)?;
        let result = run(&mut ground);
        for l in std::mem::take(&mut ground.loose_levels) { ground.el.a.levels.settle(l)?; }
        for x in std::mem::take(&mut ground.variables).into_iter().chain(std::mem::take(&mut ground.holes)) { ground.el.a.retire(x)?; }
        result
    }

    /// `ground(rules, at = e)`, which says by itself what it proves.
    pub(super) fn ground_at(&mut self, args: &[Node<Arg>], d: usize) -> Result<(Local, Local)> {
        let mut given = self.ground_arguments(args, d)?;
        let Some((_, at)) = given.at else { return Err("tactic needs an expected type".into()) };
        self.opened_once(&given.measured, Some(at), &mut given.facts)?;
        self.rewritten(given, d)
    }

    fn rewritten(&mut self, given: Given, d: usize) -> Result<(Local, Local)> {
        let (proof, ty) = given.at.unwrap();
        if given.then.is_some() { return Err(err("ground takes `then` or `at`, not both")) }
        self.resolve()?;
        self.with_ground(given.listed, d, |ground| ground.run_at(proof, ty, &given.facts))
    }

    fn ground_arguments(&mut self, args: &[Node<Arg>], d: usize) -> Result<Given> {
        let mut given = Given { listed: HashSet::default(), measured: vec![], facts: vec![], then: None, at: None };
        for arg in args {
            let mut value = arg.kind.value;
            if let Some(name) = arg.kind.name {
                match self.ast[name.kind] {
                    "then" if given.then.is_none() => given.then = Some(value),
                    "at" if given.at.is_none() => given.at = Some(self.infer(value, d)?),
                    _ => return Err(err("ground takes facts, names of functions, `then` and `at`").at(arg.span)),
                }
                continue;
            }
            if let Some(id) = self.function_named(value) {
                if let Some(eq) = self.own_equation(id) { given.measured.push((id, eq)); } else { given.listed.insert(id); }
                continue
            }
            let back = if let X::Unary(s::Unary::Neg, p) = self.ast[value].kind { value = p; true } else { false };
            let outer = std::mem::replace(&mut self.open_holes, true);
            let known = self.a.hole_count();
            let fact = self.infer(value, d);
            self.open_holes = outer;
            let (mut proof, mut ty) = fact?;
            // As for a hypothesis in bars.
            if let N::Squash(claim) = self.a.get(ty) && let Some(fact) = self.recover(proof, claim, d)? { (proof, ty) = fact; }
            // Only the fact's own holes stand for anything. Those from before
            // belong to what is around this call, which still has to fill them.
            if self.a.open_holes(ty)?.iter().any(|m| (m.index() as usize) < known) { return Err(err("ground: a fact isn't known in full")) }
            given.facts.push((proof, ty, back));
        }
        Ok(given)
    }

    /// What the equations of these functions say about the calls that are written in the
    /// goal, a fact or a hypothesis. A call that an equation brings isn't opened.
    fn opened_once(&mut self, measured: &[(u32, u32)], goal: Option<Local>, facts: &mut Vec<(Local, Local, bool)>) -> Result<()> {
        if measured.is_empty() { return Ok(()) }
        let mut places = vec![];
        for t in goal.into_iter().chain(facts.iter().map(|f| f.1)).collect::<Vec<_>>() {
            let t = self.a.zonk(t)?;
            self.a.places(t, &mut places)?;
        }
        for i in 0..self.ctx.len() {
            let ty = self.a.shift(self.ctx[self.ctx.len() - 1 - i].1, i as u32 + 1)?;
            self.a.places(ty, &mut places)?;
        }
        let (mut seen, mut opened) = (HashSet::default(), vec![]);
        for call in places {
            let (N::Global(f, levels), args) = self.a.head_args(call) else { continue };
            let Some(&(_, eq)) = measured.iter().find(|m| m.0 == f) else { continue };
            if self.a.unsolved(call)? != 0 || !seen.insert(call) { continue }
            let ty = self.module.db.borrow().decl_type(eq).map_err(|_| "an equation has a type")?;
            let mut ty = self.a.import(self.module, ty, levels, 0)?;
            for &x in &args {
                let N::Pi(_, rest) = self.a.get(ty) else { break };
                ty = self.a.sub(rest, x)?;
            }
            if matches!(self.a.get(ty), N::Pi(..)) { continue }
            let proof = self.a.put(N::Global(eq, levels))?;
            opened.push((call, self.a.apply(proof, &args)?, ty));
        }
        // In `digits(n) = digits(n / 10) ++ …`, the second call is what the first one leads to.
        for i in 0..opened.len() {
            let mut inner = false;
            for j in 0..opened.len() { inner |= i != j && self.a.has_part(opened[i].0, opened[j].2)?; }
            if !inner { facts.push((opened[i].1, opened[i].2, false)); }
        }
        Ok(())
    }

    /// `by ground(e, then = body)` where `e` says what a variable is. The goal
    /// can be rewritten as it stands when no later context entry depends on it.
    fn replace_variable(&mut self, goal: Local, proof: Local, ty: Local, back: bool, body: Index, d: usize) -> Result<Option<Local>> {
        let ty = self.a.whnf(self.module, ty, d)?;
        let N::Id(ty, x, v) = self.a.get(ty) else { return Ok(None) };
        let (x, v) = if back { (self.a.zonk(v)?, x) } else { (self.a.zonk(x)?, v) };
        let N::Var(var_idx) = self.a.get(x) else { return Ok(None) };
        let Some(pos) = self.ctx.len().checked_sub(1 + var_idx as usize) else { return Ok(None) };
        let ty = self.a.zonk(ty)?;
        if self.a.depends_on(ty, var_idx, d)? { return Ok(None) }
        for k in pos + 1..self.ctx.len() {
            let entry = self.a.zonk(self.ctx[k].1)?;
            if self.a.depends_on(entry, (k - 1 - pos) as u32, d)? { return Ok(None) }
        }
        let (goal, v) = (self.a.zonk(goal)?, self.a.zonk(v)?);
        // `goal` and `v` where the variable is the innermost one instead.
        let (open, apart) = (self.a.abstract_vars(goal, &[x])?, self.a.abstract_vars(v, &[x])?);
        let (v1, ty1, x1) = (self.a.shift(v, 1)?, self.a.shift(ty, 1)?, self.a.shift(x, 1)?);
        if apart != v1 || self.a.sub(open, v)? == goal { return Ok(None) }
        let y = self.a.put(N::Var(0))?;
        let proof = if back { proof } else {
            let (path, turned) = (self.a.put(N::Id(ty1, x1, y))?, self.a.put(N::Id(ty1, y, x1))?);
            let turned = self.a.shift(turned, 1)?;
            let inner = self.a.put(N::Lam(path, turned))?;
            let motive = self.a.put(N::Lam(ty, inner))?;
            let same = self.a.put(N::Refl(ty, x))?;
            self.a.put(N::J(motive, same, proof))?
        };
        let rest = self.a.sub(open, v)?;
        let body = self.check(body, rest, d)?;
        let (path, open) = (self.a.put(N::Id(ty1, v1, y))?, self.a.shift(open, 1)?);
        let inner = self.a.put(N::Lam(path, open))?;
        let motive = self.a.put(N::Lam(ty, inner))?;
        self.a.put(N::J(motive, body, proof)).map(Some)
    }

    /// Fill in an unknown end of an equation from the last fact that has one.
    fn goal_from(&mut self, goal: Local, facts: &[(Local, Local, bool)], d: usize) -> Result<()> {
        let goal = self.a.whnf(self.module, goal, d)?;
        let N::Id(_, l, r) = self.a.get(goal) else { return Ok(()) };
        for end in [r, l] {
            if self.a.unsolved(end)? == 0 { continue }
            for &(_, ty, _) in facts.iter().rev() {
                let ty = self.a.whnf(self.module, ty, d)?;
                let N::Id(_, a, b) = self.a.get(ty) else { continue };
                if self.a.attempt(self.module, end, b, false).is_ok() || self.a.attempt(self.module, end, a, false).is_ok() { break }
            }
        }
        Ok(())
    }

    /// The function that a name alone stands for.
    pub(super) fn function_named(&mut self, i: Index) -> Option<u32> {
        let X::Path(p) = &self.ast[i].kind else { return None };
        if self.local(p[0].kind).is_some() || self.lets.iter().any(|l| l.0 == Some(p[0].kind)) { return None }
        if self.is_own(p) { return None }
        let id = self.module.lookup(&p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"))?;
        if matches!(self.module.definitions.get(id as usize), Some(Some(_))) || self.module.equations.contains_key(&id) {
            if self.module.record_info {
                self.note_path_global(p, id);
            }
            Some(id)
        } else {
            None
        }
    }
}

impl<'e, 'a, 'b> Ground<'e, 'a, 'b> {
    fn new(el: &'e mut Elab<'a, 'b>, listed: HashSet<u32>, d: usize) -> Result<Self> {
        let missing = "ground needs `import std::tactic::ground;`";
        let boolean = el.module.known("Bool").ok_or_else(|| err(missing))?;
        el.module.known("Ground::both").ok_or_else(|| err(missing))?;
        let family = &el.module.families[&boolean];
        let truth = ["false", "true"].map(|n| family.named_constructor(n));
        let [Some(no), Some(yes)] = truth else { return Err(err(missing)) };
        let mut known = HashMap::default();
        for (name, k) in [
            ("Bool::and", Known::And), ("Bool::or", Known::Or), ("Bool::not", Known::Not), ("Nat::le_bool", Known::AtMost),
            ("beq", Known::Beq), ("sub", Known::Minus), ("div", Known::Over), ("mod", Known::Rest),
            ("pow", Known::Arithmetic), ("Nat::eq_bool", Known::Same), ("BitVec::to_nat", Known::Number), ("BitVec::of_nat", Known::Word),
        ] {
            // The library's own, not a neighbour of the same name.
            let id = el.module.known(&format!("std::num::nat::{name}")).or_else(|| el.module.known(name));
            if let Some(id) = id { known.insert(id, k); }
        }
        let laws = el.state().omega.as_ref().ok_or_else(|| err("ground needs Nat arithmetic"))?;
        for (id, k) in [(laws.add, Known::Plus), (laws.mul, Known::Times), (laws.le, Known::Le), (laws.lt, Known::Lt)] {
            known.insert(id, k);
        }
        let truth = [el.a.put(N::Global(no, 0))?, el.a.put(N::Global(yes, 0))?];
        let boolean = el.a.put(N::Global(boolean, 0))?;
        Ok(Self {
            by_head: rules::ByHead::default(),
            expanded: HashMap::default(), type_variables: 0, neutral_types: Table::default(), numbers: Table::default(),
            el, d, inside: 0, context: vec![], variables: vec![], holes: vec![], places: Table::default(), fixed: HashMap::default(), typed: HashMap::default(), occurring: (Local::NAT, HashMap::default()), guarded: HashMap::default(), typed_by: HashMap::default(), in_result: HashMap::default(), atoms: Table::default(), focus: vec![], listed, names: known.iter().map(|(id, k)| (*k, *id)).collect(), known, theorems: Default::default(), walks: Walks::default(), rules: vec![], offers: vec![], sides: vec![], loose: false, loose_levels: vec![], unequal: vec![], kept: HashSet::default(), trying: vec![], unused: vec![], whole: false, shallow: false, copies: Table::default(),
            universes: HashMap::default(), lists: HashMap::default(), known_lists: HashMap::default(), bodies: HashMap::default(), starts: HashMap::default(), masks: Table::default(), mask_generation: 0, rooted: Table::default(), became: HashMap::default(), became_log: vec![],
            values: Table::default(), first: HashMap::default(), passing: vec![], carrying: Table::default(), left: false, inner_places: Table::default(), small: HashMap::default(), folds: HashMap::default(), sizes: Table::default(),
            open: Table::default(), claims: Table::default(), lawful: HashMap::default(),
            blocked: blocked::Blocked::default(), exposed: Table::default(), blocker: None, opening: false, less: vec![], hopeless: HashSet::default(), gaps: HashSet::default(), gap: false, doubts: vec![], models: VecDeque::new(), given: HashSet::default(), plain: HashSet::default(), near: None, lemmas: vec![], sums: HashMap::default(), scope: vec![], assumed: HashMap::default(), cases: Table::default(), truth, boolean, number_test: None, splits: 0, path: vec![], steps: 0, stuck: None,
        })
    }

    /// The given facts that aren't equations, the last one first, after using
    /// what is known. If one side of the goal has no holes, what becomes of
    /// it can also tell the other.
    fn run_facts(&mut self, goal: Local, facts: &[(Local, Local, bool)]) -> Result<Vec<(Local, Local)>> {
        let mut queue = self.enter_context()?;
        let mut rest = vec![];
        for &(proof, prop, back) in facts {
            let f = self.enter_fact(prop, proof)?;
            let shape = self.value(f.prop)?;
            if self.general(f, back)? { continue }
            if !matches!(self.el.a.get(shape), N::Id(..)) { rest.push(f) }
            queue.push_back(f);
        }
        self.keep_rules()?;
        let nothing = self.el.a.put(N::Unit(0))?;
        let mut s = State { facts: vec![], equations: vec![], index: HashMap::default(), queue, goal: nothing, depth: 0, said: vec![] };
        if self.saturate(&mut s)?.is_some() { return Ok(vec![]) }
        let vars = self.context.clone();
        let mut out = vec![];
        for f in rest.into_iter().rev() {
            let (prop, proof) = self.settled(&s, f.prop, f.proof)?;
            out.push((self.abstracted(proof, &vars)?, self.abstracted(prop, &vars)?));
        }
        if let N::Id(ty, left, right) = self.el.a.get(goal) && self.el.a.unsolved(ty)? == 0
            && let Some((x, back)) = match (self.el.a.unsolved(left)?, self.el.a.unsolved(right)?) {
                (0, 1..) => Some((left, false)),
                (1.., 0) => Some((right, true)),
                _ => None,
            }
        {
            let (ty, x) = (self.enter(ty)?, self.enter(x)?);
            // Only the second `x` changes, so the first is a variable for now.
            let start = self.variable(ty)?;
            let same = self.equal(ty, start, x)?;
            let given = self.variable(same)?;
            let (prop, proof) = self.settled(&s, same, given)?;
            let same = self.el.a.put(N::Refl(ty, x))?;
            let proof = self.filled(proof, &HashMap::from_iter([(start, x), (given, same)]))?;
            // A hole by itself can be anything, so what the facts say has to show.
            let alone = self.el.a.open_head(if back { left } else { right });
            if let N::Id(ty, _, y) = self.el.a.get(prop) && !(alone && y == self.value(x)?) {
                let (prop, proof) = if back { (self.equal(ty, y, x)?, self.turned(ty, x, proof)?) } else { (self.equal(ty, x, y)?, proof) };
                out.push((self.abstracted(proof, &vars)?, self.abstracted(prop, &vars)?));
            }
        }
        Ok(out)
    }

    /// A goal without variables, such as `0 < 8`, hardly ever needs the
    /// context, which can be large.
    fn run_alone(&mut self, goal: Local) -> Result<Option<Local>> {
        let goal = self.el.a.zonk(goal)?;
        if !self.el.a.is_closed(goal) { return Ok(None) }
        let goal = self.copy(goal)?;
        let state = State { facts: vec![], equations: vec![], index: HashMap::default(), queue: VecDeque::new(), goal, depth: 0, said: vec![] };
        let fuel = self.el.a.levels.fuel;
        self.near = Some(fuel - fuel / 50);
        let proof = self.solve(state)?;
        self.near = None;
        (self.splits, self.stuck) = (0, None);
        proof.map(|proof| self.abstracted(proof, &[])).transpose()
    }

    /// A proof from the claims as they stand, with every call as an unknown.
    /// Two of them often contradict each other, and opening the calls would
    /// hide that behind many cases. Only then try one layer of repeated calls.
    fn unopened(&mut self, mut facts: Vec<Fact>, goal: Local) -> Result<Option<Local>> {
        if let Some(f) = facts.iter().find(|f| f.prop == goal) { return Ok(Some(f.proof)) }
        if let Some(proof) = self.linked(&facts, goal)? { return Ok(Some(proof)) }
        facts.retain(|f| self.is_number_claim(f.prop));
        if facts.is_empty() { return Ok(None) }
        let state = State { facts, equations: vec![], index: HashMap::default(), queue: VecDeque::new(), goal, depth: 0, said: vec![] };
        let mut proof = self.arithmetic(&state, goal)?;
        if proof.is_none() && !self.listed.is_empty() && self.is_order(goal) {
            proof = self.quick(|g| g.repeated_arithmetic(&state))?;
        }
        self.doubts.clear();
        Ok(proof)
    }

    fn run(&mut self, goal: Local, facts: &[(Local, Local, bool)]) -> Result<Local> {
        if facts.is_empty() && let Some(proof) = self.run_alone(goal)? { return Ok(proof) }
        let types = self.enter_variables()?;
        let goal = self.enter(goal)?;
        let vars = self.context.clone();
        let entered: Vec<(Fact, bool, bool)> = facts.iter()
            .map(|&(proof, prop, back)| {
                let closed = self.el.a.unsolved(prop)? == 0 && self.el.a.unsolved(proof)? == 0;
                Ok((self.enter_fact(prop, proof)?, back, closed))
            })
            .collect::<Result<_>>()?;
        let mut exhausted = None;
        if let Some(proof) = self.shallow_given(&entered, goal, &mut exhausted)? { return self.abstracted(proof, &vars) }
        let mut given = VecDeque::new();
        for (f, back, _) in entered {
            let atoms = self.stuck_parts(f.prop)?;
            self.focus.extend_from_slice(&atoms);
            self.given.insert(f.proof);
            if !self.general(f, back)? && !self.both_ways(f, back)? { given.push_back(f); self.offer(f)?; }
        }
        self.keep_rules()?;
        // Don't spend the same allowance again on the same equations.
        // An extra fact, such as a pair, may answer the goal at once.
        let mut defer_fields = exhausted.is_none_or(|count| given.len() > count);
        if let Some(proof) = self.given_alone(&given, goal, &mut defer_fields)? { return self.abstracted(proof, &vars) }
        // Keep record projections near the goal and given facts. A record
        // elsewhere can still constrain them, so save its place for the
        // full search. The mask can only add work on a collision.
        let mut focus = if defer_fields && !self.el.again { self.open(goal)? } else { u128::MAX };
        for f in &given { focus |= self.open(f.prop)?; }
        let mut later = vec![];
        let mut queue = self.facts_around(types, focus, &mut later)?;
        queue.extend(given);
        if let Some(proof) = self.unopened(queue.iter().copied().collect(), goal)? { return self.abstracted(proof, &vars) }
        let atoms = self.stuck_parts(goal)?;
        self.focus.extend_from_slice(&atoms);
        let mut state = State { facts: vec![], equations: vec![], index: HashMap::default(), queue, goal, depth: 0, said: vec![] };
        // Most goals only need the given facts, among many that are around.
        let fuel = self.el.a.levels.fuel;
        self.near = Some(fuel - fuel / 5);
        let mut proof = self.search("only near the goal", state.clone())?;
        self.near = None;
        if proof.is_none() {
            // Most of these would fail, but only after every case.
            if self.el.again && self.is_vague()? { return Err(err("ground: a fact isn't known in full")) }
            (self.splits, self.stuck) = (0, None);
            if !later.is_empty() {
                let mut all = VecDeque::new();
                let mut used = 0;
                for (at, ty, x) in later {
                    all.extend(state.queue.drain(..at - used));
                    used = at;
                    self.known_fields(ty, x, 0, &mut all)?;
                }
                all.append(&mut state.queue);
                state.queue = all;
                if let Some(proof) = self.unopened(state.queue.iter().copied().collect(), goal)? {
                    return self.abstracted(proof, &vars)
                }
            }
            proof = self.search("in full", state)?;
        }
        let Some(proof) = proof else {
            self.el.module.settled()?;
            let Some(stuck) = self.stuck.take() else { return Err(err("ground: too many cases")) };
            if !self.el.module.tells_all() { return Err(err("ground: can't prove the goal")) }
            return Err(self.describe(stuck)?);
        };
        self.abstracted(proof, &vars)
    }

    /// Try solving `goal` directly from concrete `given` equations without
    /// unfolding the non-listed functions that appear inside them. Runs before
    /// `stuck_parts`/`general` so small bitvec/record packers (e.g. `Flags::toBits`)
    /// are never expanded when the given equations already rewrite the goal to
    /// `Refl()` or a simple `Bool` reduction. On failure, all state is restored.
    fn shallow_given(&mut self, entered: &[(Fact, bool, bool)], goal: Local, exhausted: &mut Option<usize>) -> Result<Option<Local>> {
        if entered.is_empty() || self.context.is_empty() { return Ok(None) }
        let mut concrete = VecDeque::new();
        let mut sides = vec![];
        for &(f, _, closed) in entered {
            if !closed { continue }
            let prop = self.exposed(f.prop)?;
            if let N::Id(_, l, r) = self.el.a.get(prop) {
                concrete.push_back(f);
                sides.push(l);
                sides.push(r);
            }
        }
        if sides.is_empty() { return Ok(None) }
        let goal_exposed = self.exposed(goal)?;
        let mut goal_heads = HashSet::default();
        {
            let mut todo = vec![goal_exposed];
            let mut seen = self.walks.start();
            while let Some(x) = todo.pop() {
                if !seen.insert(x) { continue }
                self.el.a.tick(0)?;
                todo.extend(self.el.a.get(x).children());
                if let (N::Global(id, _), args) = self.el.a.head_args(x) && !args.is_empty() {
                    goal_heads.insert(id);
                }
            }
        }
        let mut extra = vec![];
        {
            let mut todo = sides;
            let mut seen = self.walks.start();
            while let Some(x) = todo.pop() {
                if !seen.insert(x) { continue }
                self.el.a.tick(0)?;
                todo.extend(self.el.a.get(x).children());
                let (N::Global(id, _), args) = self.el.a.head_args(x) else { continue };
                if args.is_empty() || self.el.module.built_by(id).is_some() || self.known.contains_key(&id) || self.listed.contains(&id) { continue }
                let mut target = id;
                if !goal_heads.contains(&id) {
                    for _ in 0..8 {
                        let Some(next) = self.is_pure_wrapper(target)? else { break };
                        if self.known.contains_key(&next) || self.listed.contains(&next) { target = next; break }
                        target = next;
                        if goal_heads.contains(&target) { break }
                    }
                }
                if !self.known.contains_key(&target) && !self.listed.contains(&target) && !self.kept.contains(&target) {
                    extra.push(target);
                }
            }
        }
        if extra.is_empty() { return Ok(None) }
        let saved_kept = self.kept.clone();
        let saved_rules = self.rules.clone();
        let saved_given = self.given.clone();
        let saved_plain = self.plain.clone();
        let (passing, became) = (self.passing.len(), self.became_log.len());
        for f in &concrete { self.given.insert(f.proof); }
        self.kept.extend(extra);
        self.shallow = true;
        self.values.clear();
        self.blocked.clear();
        self.forget_masks();
        self.atoms.clear();
        const SHALLOW_FUEL: usize = 50_000;
        let count = concrete.len();
        let kept_fuel = self.el.a.allot(SHALLOW_FUEL);
        let attempt = (|| -> Result<Option<Local>> {
            if entered.len() > count && let Some(p) = self.through_pairs(entered, goal)? { return Ok(Some(p)) }
            let mut s = State { facts: vec![], equations: vec![], index: HashMap::default(), queue: concrete, goal, depth: 0, said: vec![] };
            let mut moves: Vec<(Local, Local)> = vec![];
            let proof = loop {
                if let Some(bad) = self.saturate(&mut s)? { break Some(self.absurd(s.goal, bad)?) }
                let g = self.value(s.goal)?;
                s.goal = g;
                if let Some(e) = self.redex(&s, g)? {
                    let back = self.turned(e.ty, e.left, e.proof)?;
                    let motive = self.motive_back(&e, g)?;
                    moves.push((motive, back));
                    s.goal = self.swapped_along(g, e.left, e.right, e.ty, e.proof)?;
                    continue;
                }
                let shape = self.exposed(g)?;
                let shape = self.value(shape)?;
                if shape != g { s.goal = shape; continue }
                break self.obvious(&s, g)?;
            };
            let Some(mut p) = proof else { return Ok(None) };
            for (motive, back) in moves.into_iter().rev() { p = self.el.a.put(N::J(motive, p, back))?; }
            Ok(Some(p))
        })();
        self.el.a.give_back(kept_fuel);
        self.shallow = false;
        if let Ok(Some(proof)) = attempt {
            // Retire any open holes in unused arguments (e.g. polymorphic
            // theorems or `_` passed alongside concrete equations) so
            // `with_ground` cleans them up just as `general` would have.
            let mut todo = vec![];
            for &(f, _, closed) in entered {
                if !closed {
                    todo.push(f.prop);
                    todo.push(f.proof);
                }
            }
            let mut seen = self.walks.start();
            while let Some(x) = todo.pop() {
                if !seen.insert(x) { continue }
                self.el.a.tick(0)?;
                if let N::Meta(m) = self.el.a.get(x)
                    && !self.context.contains(&x)
                    && !self.variables.contains(&x)
                {
                    if !self.holes.contains(&x) { self.holes.push(x); }
                    todo.push(self.el.a.hole_type(m));
                }
                todo.extend(self.el.a.get(x).children());
            }
            return Ok(Some(proof));
        }
        self.kept = saved_kept;
        self.rules = saved_rules;
        self.given = saved_given;
        self.plain = saved_plain;
        self.leave_branch(passing, became);
        self.values.clear();
        self.blocked.clear();
        self.forget_masks();
        self.atoms.clear();
        self.claims.clear();
        self.doubts.clear();
        self.stuck = None;
        match attempt {
            Ok(_) => Ok(None),
            Err(e) if kept_fuel > 0 && e.message == "fuel" && !self.el.a.levels.stop.as_ref().is_some_and(crate::Stop::asked) => {
                *exhausted = Some(count);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    /// Try the goal with just the given facts before opening context records.
    /// Even an open goal can compute to a product of units in a match arm.
    fn given_alone(&mut self, queue: &VecDeque<Fact>, goal: Local, defer_fields: &mut bool) -> Result<Option<Local>> {
        if self.context.is_empty() { return Ok(None) }
        if !queue.is_empty() && let Some(proof) = self.unopened(queue.iter().copied().collect(), goal)? { return Ok(Some(proof)) }
        // Comparing two calls that return records can force every field.
        // Let a contradiction in the context rule out impossible arms first.
        if queue.is_empty() && let N::Id(ty, x, y) = self.el.a.get(goal)
            && matches!(self.el.a.get(x), N::App(..)) && matches!(self.el.a.get(y), N::App(..))
            && let N::Global(id, _) = self.el.a.head_of(ty)
            && self.el.module.families.get(&id).is_some_and(|f| f.eta)
        {
            *defer_fields = false;
            return Ok(None)
        }
        let mut s = State { facts: vec![], equations: vec![], index: HashMap::default(), queue: queue.clone(), goal, depth: 0, said: vec![] };
        if queue.is_empty() && !self.listed.is_empty() && self.is_order(goal)
            && let Some(proof) = self.quick(|g| g.repeated_arithmetic(&s))? { return Ok(Some(proof)) }
        let rules = self.rules.clone();
        let proof = if let Some(bad) = self.saturate(&mut s)? {
            Some(self.absurd(goal, bad)?)
        } else if !*defer_fields || !self.quick_goal(goal)? {
            *defer_fields = false;
            None
        } else if let Some(proof) = self.obvious(&s, goal)? {
            Some(proof)
        } else if s.facts.iter().any(|f| self.is_number_claim(f.prop)) {
            let empty = self.el.a.put(N::Empty(0))?;
            self.arithmetic(&s, empty)?.map(|bad| self.absurd(goal, bad)).transpose()?
        } else { None };
        self.rules = rules;
        self.doubts.clear();
        self.stuck = None;
        Ok(proof)
    }

    /// Try to compute the goal before looking at the context. If that is
    /// expensive, include all fields first. Even an unrelated record may
    /// give a contradiction, so that the goal need never compute at all.
    fn quick_goal(&mut self, goal: Local) -> Result<bool> {
        self.quick(|g| g.value(goal).map(Some)).map(|v| v.is_some())
    }

    fn quick(&mut self, run: impl FnOnce(&mut Self) -> Result<Option<Local>>) -> Result<Option<Local>> {
        let (passing, became) = (self.passing.len(), self.became_log.len());
        let rest = self.el.a.allot(50_000);
        let result = run(self);
        self.el.a.give_back(rest);
        match result {
            Ok(Some(proof)) => Ok(Some(proof)),
            Ok(None) => {
                self.doubts.clear();
                if self.passing.len() != passing || self.became_log.len() != became { self.leave_branch(passing, became) }
                Ok(None)
            }
            Err(e) if (e.message == "depth" || rest > 0 && e.message == "fuel")
                && !self.el.a.levels.stop.as_ref().is_some_and(crate::Stop::asked) => {
                self.doubts.clear();
                self.leave_branch(passing, became);
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    fn search(&mut self, how: &str, state: State) -> Result<Option<Local>> {
        let (span, steps) = (trace::span("search", None, String::new), self.el.a.levels.steps());
        let found = self.solve(state);
        if span.is_on() {
            let outcome = if matches!(found, Ok(Some(_))) { trace::Outcome::Done } else { trace::Outcome::Failed };
            trace::annotate(format!("{how}, {} splits", self.splits), 0, outcome, self.el.a.levels.steps() - steps);
        }
        found
    }

    /// Whether something in the context isn't known yet.
    fn is_vague(&mut self) -> Result<bool> {
        for i in 0..self.el.ctx.len() { if self.el.a.unsolved(self.el.ctx[i].1)? != 0 { return Ok(true) } }
        for i in 0..self.el.lets.len() { if self.el.a.unsolved(self.el.lets[i].3)? != 0 { return Ok(true) } }
        Ok(false)
    }

    fn enter_context(&mut self) -> Result<VecDeque<Fact>> {
        let types = self.enter_variables()?;
        self.facts_around(types, u128::MAX, &mut vec![])
    }

    /// Make our variables for those of the context. Gives their types.
    fn enter_variables(&mut self) -> Result<Vec<Local>> {
        let mut types = vec![];
        for i in 0..self.el.ctx.len() {
            let ty = self.enter(self.el.ctx[i].1)?;
            let x = self.variable(ty)?;
            if matches!(self.el.a.get(ty), N::Sort(_)) { self.type_variables |= self.variable_bit(x) }
            self.context.push(x);
            types.push(ty);
        }
        Ok(types)
    }

    /// The claims in the context. To find them, every type is opened.
    fn facts_around(&mut self, types: Vec<Local>, focus: u128, later: &mut Vec<(usize, Local, Local)>) -> Result<VecDeque<Fact>> {
        let mut queue = VecDeque::new();
        let unnamed = self.el.unnamed_equations();
        for (i, ty) in types.into_iter().enumerate() {
            let x = self.context[i];
            if unnamed.contains(&i) { continue }
            if self.claims(ty)? {
                queue.push_back(Fact { prop: ty, proof: x });
            } else if self.variable_bit(x) & focus != 0 {
                self.known_fields(ty, x, 0, &mut queue)?;
            } else {
                later.push((queue.len(), ty, x));
            }
        }
        for i in 0..self.el.lets.len() {
            let (_, depth, value, ty) = self.el.lets[i];
            let by = (self.el.ctx.len() - depth) as u32;
            let (value, ty) = (self.el.a.shift(value, by)?, self.el.a.shift(ty, by)?);
            let ty = self.enter(ty)?;
            if self.claims(ty)? { queue.push_back(Fact { prop: ty, proof: self.enter(value)? }) }
        }
        Ok(queue)
    }

    // Terms.

    /// A term of the elaborator's context, with its variables replaced by ours.
    fn enter(&mut self, x: Local) -> Result<Local> {
        let x = self.el.a.zonk(x)?;
        let x = self.copy(x)?;
        let x = self.el.a.instantiate_domain(x, &self.context)?;
        Ok(x)
    }

    /// A given fact. If it has holes, what fills them also tells its universes.
    fn enter_fact(&mut self, prop: Local, proof: Local) -> Result<Fact> {
        self.loose = self.el.a.unsolved(prop)? != 0;
        let f = Fact { prop: self.enter(prop)?, proof: self.enter(proof)? };
        self.loose = false;
        Ok(f)
    }

    /// The same term with one ID for each universe, however it was written.
    fn copy(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.copies.get(&x) { return Ok(y) }
        self.el.a.tick(0)?;
        let node = match self.el.a.get(x) {
            N::Global(id, ls) => N::Global(id, self.levels(ls)?),
            N::Rec(id, ls) => N::Rec(id, self.levels(ls)?),
            N::Sort(l) => N::Sort(self.one_level(l)?),
            N::Unit(l) => N::Unit(self.one_level(l)?),
            N::Triv(l) => N::Triv(self.one_level(l)?),
            N::Empty(l) => N::Empty(self.one_level(l)?),
            node => node.map(|y, _| self.copy(y))?,
        };
        let y = self.el.a.put(node)?;
        self.copies.insert(x, y);
        self.copies.insert(y, y);
        Ok(y)
    }

    /// Universes too have one ID each.
    fn one_level(&mut self, l: u32) -> Result<u32> {
        if l < 2 { return Ok(l) }
        // Nothing settled this universe, so take the lowest.
        if !self.loose { self.el.a.levels.settle(l)?; }
        else if !self.el.a.levels.is_closed(l)? { self.loose_levels.push(l) }
        let value = self.el.a.levels.resolve(l)?;
        if value.const_only() && value.floor() < 2 { return Ok(value.floor() as u32) }
        Ok(*self.universes.entry(value).or_insert(l))
    }

    fn levels(&mut self, list: u32) -> Result<u32> {
        if list == 0 { return Ok(0) }
        if let Some(&l) = self.known_lists.get(&list) { return Ok(l) }
        let ls: Vec<u32> = self.el.a.levels.args(list).to_vec();
        let ls = ls.into_iter().map(|l| self.one_level(l)).collect::<Result<Vec<_>>>()?;
        let one = match self.lists.get(&ls) {
            Some(&one) => one,
            None => { let one = self.el.a.levels.list(ls.clone())?; self.lists.insert(ls, one); one }
        };
        if self.loose { return Ok(one) }
        self.known_lists.insert(list, one);
        self.known_lists.insert(one, one);
        Ok(one)
    }

    fn named(&self, k: Known) -> Option<u32> { self.names.get(&k).copied() }

    fn variable(&mut self, ty: Local) -> Result<Local> {
        let x = self.el.a.variable(ty)?;
        self.variables.push(x);
        Ok(x)
    }

    fn place(&mut self, ty: Local) -> Result<Local> { Self::kept(self, ty, |g| &mut g.places) }

    /// Another one, for a motive inside of a motive.
    fn inner_place(&mut self, ty: Local) -> Result<Local> { Self::kept(self, ty, |g| &mut g.inner_places) }

    fn kept(&mut self, ty: Local, table: impl Fn(&mut Self) -> &mut Table<Local>) -> Result<Local> {
        if let Some(&x) = table(self).get(&ty) { return Ok(x) }
        let x = self.variable(ty)?;
        table(self).insert(ty, x);
        Ok(x)
    }

    /// Whether any of our variables is in a term.
    fn is_open(&mut self, x: Local) -> Result<bool> { Ok(self.open(x)? != 0) }

    /// A bit for each variable in a term. Some share one, but few variables
    /// are in use at once, so this says much more than `mask` for a large term.
    fn open(&mut self, x: Local) -> Result<u128> {
        if !self.el.a.about[x.index()].holes { return Ok(0) }
        if let Some(&m) = self.open.get(&x) { return Ok(m) }
        self.el.a.tick(0)?;
        let mut m = self.variable_bit(x);
        for y in self.el.a.get(x).children() { m |= self.open(y)?; }
        self.open.insert(x, m);
        Ok(m)
    }

    fn variable_bit(&self, x: Local) -> u128 { if let N::Meta(m) = self.el.a.get(x) { 1 << (m.index() % 128) } else { 0 } }

    /// A few bits for the terms in `x` and what the calls among them wait for.
    /// One without all bits of another can't have that in it.
    fn mask(&mut self, x: Local) -> Result<u128> {
        if let Some(&m) = self.masks.get(&x) { return Ok(m) }
        self.el.a.tick(0)?;
        let mut m = own_bit(x);
        for y in self.el.a.get(x).children() { m |= self.mask(y)?; }
        // A call can wait for a term that is around it in turn.
        self.masks.insert(x, m);
        if let Some(&on) = self.blocked.get(&x) { m |= self.mask(on)?; self.masks.insert(x, m); }
        Ok(m)
    }

    /// Whether `x` or what a call in it waits for may have `part` in it.
    fn may_wait_for(&mut self, x: Local, part: Local) -> Result<bool> { Ok(self.mask(x)? & own_bit(part) != 0) }

    /// Whether `x` itself may have `part` in it.
    fn may_have(&mut self, x: Local, part: Local) -> Result<bool> {
        // A node comes after its children. This does not hold for
        // what a call waits for, which is why may_wait_for uses mask.
        if x.index() < part.index() { return Ok(false) }
        let bit = self.variable_bit(part);
        Ok(if bit != 0 { self.open(x)? & bit != 0 } else { self.mask(x)? & own_bit(part) != 0 })
    }

    fn forget_masks(&mut self) {
        self.masks.clear();
        self.mask_generation += 1;
    }

    /// Remember what a stuck call waits for.
    fn block(&mut self, x: Local, on: Local) -> Result<()> {
        if self.blocked.insert(x, on) && let Some(&m) = self.masks.get(&x)
            && self.mask(on)? & !m != 0 { self.forget_masks(); }
        Ok(())
    }

    fn size(&mut self, x: Local) -> Result<u64> {
        if let Some(&n) = self.sizes.get(&x) { return Ok(n) }
        self.el.a.tick(0)?;
        let mut n = 1u64;
        for y in self.el.a.get(x).children() { n = n.saturating_add(self.size(y)?); }
        self.sizes.insert(x, n);
        Ok(n)
    }

    /// Turn variables into the innermost bound ones, the last into `Var(0)`.
    fn abstracted(&mut self, x: Local, vars: &[Local]) -> Result<Local> {
        // Those that stand for a larger term need the wider test.
        let mut bits = (0, 0);
        for &v in vars { match self.variable_bit(v) { 0 => bits.1 |= own_bit(v), b => bits.0 |= b } }
        self.abstract_at(x, 0, vars, bits, &mut HashMap::default())
    }

    fn abstract_at(&mut self, x: Local, cut: u32, vars: &[Local], bits: (u128, u128), memo: &mut HashMap<(Local, u32), Local>) -> Result<Local> {
        let open = self.open(x)?;
        if open == 0 || open & bits.0 == 0 && (bits.1 == 0 || self.mask(x)? & bits.1 == 0) { return Ok(x) }
        if (bits.1 != 0 || matches!(self.el.a.get(x), N::Meta(_)))
            && let Some(i) = vars.iter().rev().position(|&v| v == x)
        { return self.el.a.put(N::Var(cut + i as u32)) }
        if let Some(&y) = memo.get(&(x, cut)) { return Ok(y) }
        self.el.a.tick(0)?;
        let node = self.el.a.get(x).map(|y, n| self.abstract_at(y, cut + n, vars, bits, memo))?;
        let y = self.el.a.put(node)?;
        memo.insert((x, cut), y);
        Ok(y)
    }

    /// `x` with `to` wherever `from` was.
    fn swapped(&mut self, x: Local, from: Local, to: Local) -> Result<Local> {
        self.swap_at(x, &Swap { from, to, path: None }, &mut HashMap::default())
    }

    /// The same for the two sides of an equation. Proofs in bars go along it.
    fn swapped_along(&mut self, x: Local, from: Local, to: Local, ty: Local, proof: Local) -> Result<Local> {
        self.swap_at(x, &Swap { from, to, path: Some((ty, proof)) }, &mut HashMap::default())
    }

    fn swap_at(&mut self, x: Local, s: &Swap, memo: &mut HashMap<Local, Local>) -> Result<Local> {
        if x == s.from { return Ok(s.to) }
        if !self.may_have(x, s.from)? { return Ok(x) }
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.el.a.tick(0)?;
        let old = self.el.a.get(x);
        let y = if self.is_fixed(x, s.from)? { x } else if let N::App(f, p) = old && self.carries(x)? {
            let g = self.swap_at(f, s, memo)?;
            let q = self.carried(f, p, s)?;
            if (g, q) == (f, p) { x } else { self.el.a.put(N::App(g, q))? }
        } else {
            let node = old.map(|y, _| self.swap_at(y, s, memo))?;
            if node == old { x } else { self.el.a.put(node)? }
        };
        memo.insert(x, y);
        Ok(y)
    }

    /// Whether `x` is a call up to a proof in bars. Any other proof does as
    /// well, so what stands there says nothing.
    fn carries(&mut self, x: Local) -> Result<bool> {
        if let Some(&b) = self.carrying.get(&x) { return Ok(b) }
        let N::App(f, _) = self.el.a.get(x) else { return Ok(false) };
        let b = self.el.a.is_closed(x) && self.el.a.call_takes_bars(self.el.module, f);
        self.carrying.insert(x, b);
        Ok(b)
    }

    /// The parts of a term but for its proofs in bars.
    fn telling(&mut self, x: Local) -> Result<impl Iterator<Item = Local> + use<>> {
        let node = self.el.a.get(x);
        let n = if self.carries(x)? { 1 } else { usize::MAX };
        Ok(node.children().take(n))
    }

    /// The proof `p` in `f(p)`, for `f` after the replacement.
    fn carried(&mut self, f: Local, p: Local, s: &Swap) -> Result<Local> {
        // Without an equation, both sides compute to the same.
        let Some((ty, path)) = s.path else { self.left = true; return Ok(p) };
        let Some(N::Pi(claim, _)) = self.type_of(f)?.map(|ty| self.el.a.get(ty)) else { return Err(err("ground: a proof of unknown type")) };
        if !self.occurs(claim, s.from)? { return Ok(p) }
        let z = self.inner_place(ty)?;
        let same = self.equal(ty, s.from, z)?;
        let w = self.inner_place(same)?;
        let claim = self.swapped_along(claim, s.from, z, ty, w)?;
        let inner = self.lambda(same, w, claim)?;
        let motive = self.lambda(ty, z, inner)?;
        self.el.a.put(N::J(motive, p, path))
    }

    /// Whether `x` is a use of a theorem. One argument can be the proof of a
    /// claim about another, so that neither can change alone.
    fn is_opaque(&self, x: Local) -> bool {
        let N::Global(id, _) = self.el.a.head_of(x) else { return false };
        *self.theorems.borrow_mut().entry(id).or_insert_with(|| {
            let m = &self.el.module;
            !self.known.contains_key(&id) && !m.observations.contains_key(&id) && !matches!(m.definitions.get(id as usize), Some(Some(_)))
                && !m.families.contains_key(&id) && m.built_by(id).is_none()
        })
    }

    /// Whether `part` has to stay in `x` when it is replaced elsewhere.
    fn is_fixed(&mut self, x: Local, part: Local) -> Result<bool> {
        if let N::Id(ty, l, r) = self.el.a.get(x) {
            // The type can't change without the sides.
            return Ok(self.is_open(ty)? && self.occurs(ty, part)? && (self.keeps_type(l, part)? || self.keeps_type(r, part)?))
        }
        // The motive starts where the path does, and is about the value that goes along it.
        if let N::J(motive, value, path) = self.el.a.get(x) {
            if !self.occurs(motive, part)? { return Ok(false) }
            return Ok(!matches!(self.el.a.get(part), N::Meta(_)) || self.has_proof_about(x, &[value, path], part)?)
        }
        if !matches!(self.el.a.get(x), N::App(..)) { return Ok(false) }
        // `if h: a && b { … }` keeps `a` too, since `h` is about it. A variable can be replaced
        // everywhere at once, unless something in a branch keeps it.
        if let Some(c) = self.told(x)? && self.occurs(c, part)? {
            return Ok(c == part || !matches!(self.el.a.get(part), N::Meta(_)) || self.has_fixed_child(x, part)?)
        }
        if !self.is_opaque(x) { return Ok(self.has_fixed_proof(x, part)? || self.is_typed_by(x, part)?) }
        if !matches!(self.el.a.get(part), N::Meta(_)) { return Ok(true) }
        // A variable can be replaced in all arguments at once, unless another
        // variable in them is a proof about it.
        self.has_proof_about(x, &[x], part)
    }

    /// Whether the type of a variable in these parts of `x` mentions `part`.
    fn has_proof_about(&mut self, x: Local, parts: &[Local], part: Local) -> Result<bool> {
        if let Some(&b) = self.fixed.get(&(x, part)) { return Ok(b) }
        let (mut todo, mut seen, mut types) = (parts.to_vec(), self.walks.start(), vec![]);
        while let Some(x) = todo.pop() {
            if x == part || !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            if let N::Meta(m) = self.el.a.get(x) { types.push(self.el.a.meta_type(m)); }
            todo.extend(self.el.a.get(x).children());
        }
        let mut seen = self.walks.start();
        let mut fixed = false;
        while !fixed && let Some(x) = types.pop() {
            if !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            fixed = x == part;
            types.extend(self.el.a.get(x).children());
        }
        self.fixed.insert((x, part), fixed);
        Ok(fixed)
    }

    /// `c` in an `if h: c` or `match h: c` where a branch uses `h`. It says
    /// something about `c`, so that `c` can't be replaced by another term.
    fn told(&mut self, x: Local) -> Result<Option<Local>> {
        let N::App(call, same) = self.el.a.get(x) else { return Ok(None) };
        let (N::App(_, c), N::Refl(_, side)) = (self.el.a.get(call), self.el.a.get(same)) else { return Ok(None) };
        if c != side { return Ok(None) }
        let (N::Rec(id, _), args) = self.el.a.head_args(call) else { return Ok(None) };
        let Some((at, _)) = self.recursion(id) else { return Ok(None) };
        if at + 1 != args.len() { return Ok(None) }
        for &arm in &args[..at] {
            let mut arm = arm;
            let mut last = None;
            while let N::Lam(_, body) = self.el.a.get(arm) { last = Some(body); arm = body; }
            if let Some(body) = last && self.el.a.mentions(body, 0, self.d)? { return Ok(Some(c)) }
        }
        Ok(None)
    }

    /// The proof in bars that `x` takes last, if `x` is below a binder. There
    /// the proof can't go along an equation, since nothing says what it proves.
    fn proof_below_binder(&self, x: Local) -> Option<Local> {
        let N::App(f, p) = self.el.a.get(x) else { return None };
        (!self.el.a.is_closed(x) && self.el.a.call_takes_bars(self.el.module, f)).then_some(p)
    }

    /// Whether such a proof has a part that keeps `part`, so that the call has
    /// to wait until it is no longer below the binder.
    fn has_fixed_proof(&mut self, x: Local, part: Local) -> Result<bool> {
        let Some(p) = self.proof_below_binder(x) else { return Ok(false) };
        if let Some(&b) = self.fixed.get(&(x, part)) { return Ok(b) }
        let found = self.has_fixed_part(p, part)?;
        self.fixed.insert((x, part), found);
        Ok(found)
    }

    fn has_fixed_child(&mut self, x: Local, part: Local) -> Result<bool> {
        if let Some(&b) = self.fixed.get(&(x, part)) { return Ok(b) }
        let mut found = false;
        for y in self.el.a.head_args(x).1.to_vec() { found = found || self.has_fixed_part(y, part)?; }
        self.fixed.insert((x, part), found);
        Ok(found)
    }

    fn has_fixed_part(&mut self, p: Local, part: Local) -> Result<bool> {
        let (mut todo, mut seen) = (vec![p], self.walks.start());
        while let Some(x) = todo.pop() {
            if x == part || !self.may_have(x, part)? || !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            if self.is_fixed(x, part)? && self.occurs(x, part)? { return Ok(true) }
            todo.extend(self.el.a.get(x).children());
        }
        Ok(false)
    }

    /// Whether a call takes a variable whose type has `part` in it, and `part`
    /// in another argument, as the types in a projection from that variable.
    fn is_typed_by(&mut self, x: Local, part: Local) -> Result<bool> {
        if self.rooted.get(&x) == Some(&false) { return Ok(false) }
        if let Some(&b) = self.typed_by.get(&(x, part)) { return Ok(b) }
        if !self.may_have(x, part)? { return Ok(false) }
        let mut args = vec![];
        let mut call = x;
        while let N::App(f, a) = self.el.a.get(call) {
            if !self.carries(call)? { args.push(a); }
            call = f;
        }
        if !self.rooted.contains_key(&x) {
            let mut rooted = false;
            for &a in &args { rooted = rooted || self.source(a)?.is_some() || self.has_open_type(a)?; }
            self.rooted.insert(x, rooted);
            if !rooted { return Ok(false) }
        }
        let mut found = false;
        for &a in &args {
            if found { break }
            if !self.keeps_type(a, part)? { continue }
            for &b in &args { found = found || b != a && self.occurs(b, part)?; }
        }
        self.typed_by.insert((x, part), found);
        Ok(found)
    }

    /// Whether the type of `x` has `part` in it, and still does when `part` is
    /// replaced in `x`.
    fn keeps_type(&mut self, x: Local, part: Local) -> Result<bool> {
        if x == part { return Ok(false) }
        match self.root(x)? {
            // What a theorem proves follows its arguments.
            Some(v) if !matches!(self.el.a.get(v), N::Meta(_)) && !self.is_fixed(v, part)? && self.occurs(v, part)? => Ok(false),
            Some(v) => Ok(v != part && self.is_in_type(x, part)?),
            // What the type says beyond the arguments doesn't follow them.
            None => Ok(self.has_open_type(x)? && self.is_in_type(x, part)? && (self.is_fixed(x, part)? || self.type_of(x)?.is_some() && !self.occurs(x, part)?)),
        }
    }

    /// Whether `x` is a call whose type has a variable in it.
    fn has_open_type(&mut self, x: Local) -> Result<bool> { Ok(self.type_mentions(x)? != 0) }

    /// The bits of the variables in the type of a call, or a few more.
    fn type_mentions(&mut self, x: Local) -> Result<u128> {
        if !matches!(self.el.a.get(x), N::App(..)) || !self.is_open(x)? { return Ok(0) }
        let (N::Global(id, _), args) = self.el.a.head_args(x) else {
            return match self.type_of(x)? { Some(ty) => self.open(ty), None => Ok(0) }
        };
        let (count, used, _) = self.arguments_in_type(id, x)?;
        let mut bits = 0;
        // What is applied to more arguments than its type has says little.
        for (i, &arg) in args.iter().enumerate().take(count) { if i >= 64 || used >> i & 1 == 1 { bits |= self.open(arg)?; } }
        Ok(bits)
    }

    /// Whether the type of a call has a term about its arguments that the
    /// arguments don't have, as `n + 1` in the type of `f(n): Fin(n + 1)`.
    fn computes_in_type(&mut self, x: Local) -> Result<bool> {
        let N::Global(id, _) = self.el.a.head_of(x) else { return Ok(true) };
        Ok(self.arguments_in_type(id, x)?.2)
    }

    /// How many arguments a function has, which of the first 64 the type of its
    /// result mentions, and whether only as they are.
    fn arguments_in_type(&mut self, id: u32, call: Local) -> Result<(usize, u64, bool)> {
        if let Some(&found) = self.in_result.get(&id) { return Ok(found) }
        let head = self.el.a.head_of(call);
        let head = self.el.a.put(head)?;
        let Some(mut ty) = self.type_of(head)? else { return Ok((0, 0, false)) };
        let mut count = 0;
        while let N::Pi(_, rest) = self.el.a.get(ty) { ty = rest; count += 1; }
        let mut used = 0;
        for i in 0..count.min(64) { if self.el.a.mentions(ty, (count - 1 - i) as u32, self.d)? { used |= 1 << i; } }
        let (mut head, mut computes) = (ty, false);
        while let N::App(f, a) = self.el.a.get(head) {
            head = f;
            computes = computes || !matches!(self.el.a.get(a), N::Var(_)) && !self.el.a.is_closed(a);
        }
        computes = computes || !matches!(self.el.a.get(head), N::Global(..) | N::Var(_) | N::Sort(_));
        self.in_result.insert(id, (count, used, computes));
        Ok((count, used, computes))
    }

    /// The variable or use of a theorem or an equation that `x` is, or is a field of. The
    /// variables of a rule don't count: their types get the same replacements
    /// in the end.
    fn root(&mut self, x: Local) -> Result<Option<Local>> {
        let found = self.source(x)?;
        Ok(found.filter(|x| !matches!(self.el.a.get(*x), N::Meta(_)) || self.context.contains(x) || self.scope.contains(x)))
    }

    /// The same, with the variables of rules.
    fn source(&mut self, x: Local) -> Result<Option<Local>> {
        if let Some(v) = self.variable_in(x) { return Ok(Some(v)) }
        // A proof in bars is about the other arguments too, whatever it is made of.
        if !self.el.a.in_bars(self.el.module, x) { return Ok(None) }
        let ty = self.type_of(x)?;
        Ok(ty.filter(|&ty| matches!(self.el.a.get(ty), N::Squash(_))).map(|_| x))
    }

    fn variable_in(&self, mut x: Local) -> Option<Local> {
        loop {
            x = match self.el.a.get(x) {
                N::Meta(_) => return Some(x),
                // What goes along an equation is like a use of a theorem.
                N::J(..) => return Some(x),
                N::Fst(y) | N::Snd(y) => y,
                N::App(..) if self.is_opaque(x) => return Some(x),
                N::App(..) => {
                    let (N::Global(id, _), args) = self.el.a.head_args(x) else { return None };
                    let &(family, _) = self.el.module.observations.get(&id)?;
                    let params = self.el.module.families[&family].params.len();
                    if args.len() != params + 1 { return None }
                    args[params]
                }
                _ => return None,
            }
        }
    }

    /// Whether something in `x` may have to stay when it is replaced elsewhere.
    fn is_guarded(&mut self, x: Local) -> Result<bool> {
        if matches!(self.el.a.get(x), N::J(..)) { return self.is_open(x) }
        if !matches!(self.el.a.get(x), N::Id(..) | N::App(..)) { return Ok(false) }
        if let Some(&b) = self.guarded.get(&x) { return Ok(b) }
        self.el.a.tick(0)?;
        let b = self.has_guarded_part(x)?;
        self.guarded.insert(x, b);
        Ok(b)
    }

    fn has_guarded_part(&mut self, x: Local) -> Result<bool> {
        let args = match self.el.a.get(x) {
            N::Id(ty, l, r) => if self.is_open(ty)? { vec![l, r] } else { return Ok(false) },
            N::App(..) if self.is_opaque(x) || self.proof_below_binder(x).is_some() || self.told(x)?.is_some() => return Ok(true),
            N::App(..) => self.el.a.head_args(x).1.to_vec(),
            _ => return Ok(false),
        };
        let whole = matches!(self.el.a.get(x), N::Id(..));
        for (i, &a) in args.iter().enumerate() {
            let about = match self.root(a)? {
                Some(v) => {
                    let N::Meta(m) = self.el.a.get(v) else { return Ok(true) };
                    let ty = self.el.a.meta_type(m);
                    self.open(ty)?
                }
                None => match self.type_mentions(a)? { 0 => 0, m => if self.computes_in_type(a)? || self.is_guarded(a)? { m } else { 0 } },
            };
            if about == 0 { continue }
            if whole { return Ok(true) }
            // Only what another argument mentions too is replaced there. That is never a type.
            let about = about & !self.type_variables;
            for (j, &b) in args.iter().enumerate() { if i != j && self.open(b)? & about != 0 { return Ok(true) } }
        }
        Ok(false)
    }

    /// Whether the type of a variable or of one of its fields has `part` in it.
    fn is_in_type(&mut self, v: Local, part: Local) -> Result<bool> {
        if let Some(&b) = self.typed.get(&(v, part)) { return Ok(b) }
        let b = match self.type_of(v)? {
            Some(ty) => self.occurs(ty, part)?,
            None => true,
        };
        self.typed.insert((v, part), b);
        Ok(b)
    }

    fn occurs(&mut self, x: Local, part: Local) -> Result<bool> {
        if x == part { return Ok(true) }
        if !self.may_have(x, part)? { return Ok(false) }
        // Many questions about the same part come one after the other.
        if self.occurring.0 != part { self.occurring = (part, HashMap::default()); }
        if let Some(&b) = self.occurring.1.get(&x) { return Ok(b) }
        self.el.a.tick(0)?;
        let mut found = false;
        for y in self.el.a.get(x).children() { found = found || self.occurs(y, part)?; }
        self.occurring.1.insert(x, found);
        Ok(found)
    }

    fn mentions(&mut self, x: Local, part: Local) -> Result<bool> {
        let mut todo = vec![x];
        let mut seen = self.walks.start();
        while let Some(x) = todo.pop() {
            if x == part { return Ok(true) }
            if !self.may_have(x, part)? || !seen.insert(x) || self.is_fixed(x, part)? { continue }
            self.el.a.tick(0)?;
            todo.extend(self.telling(x)?);
        }
        Ok(false)
    }

    /// The same for many terms, with what was found for the parts of others.
    fn mentions_too(&mut self, x: Local, part: Local, memo: &mut HashMap<(Local, Local), bool>) -> Result<bool> {
        if x == part { return Ok(true) }
        if !self.may_have(x, part)? { return Ok(false) }
        if let Some(&b) = memo.get(&(x, part)) { return Ok(b) }
        self.el.a.tick(0)?;
        let mut found = false;
        if !self.is_fixed(x, part)? {
            for y in self.telling(x)? { found = found || self.mentions_too(y, part, memo)?; }
        }
        memo.insert((x, part), found);
        Ok(found)
    }

    /// Whether a proof needs one of these, also where a theorem hides it.
    fn uses(&mut self, x: Local, binders: &[(Local, Local)]) -> Result<bool> {
        let (mut todo, mut seen) = (vec![x], self.walks.start());
        let bits = binders.iter().fold(0, |m, b| m | self.variable_bit(b.0));
        while let Some(x) = todo.pop() {
            if self.open(x)? & bits == 0 || !seen.insert(x) { continue }
            if binders.iter().any(|b| b.0 == x) { return Ok(true) }
            self.el.a.tick(0)?;
            todo.extend(self.el.a.get(x).children());
        }
        Ok(false)
    }

    fn lambda(&mut self, ty: Local, x: Local, body: Local) -> Result<Local> {
        let body = self.abstracted(body, &[x])?;
        self.el.a.put(N::Lam(ty, body))
    }

    fn call(&mut self, name: &str, args: &[Local]) -> Result<Local> {
        let id = self.el.module.known(name).ok_or_else(|| err(format!("ground: `{name}` is missing from the library")))?;
        let f = self.global(id)?;
        self.el.a.apply(f, args)
    }

    /// A name at the lowest universes.
    fn global(&mut self, id: u32) -> Result<Local> {
        let levels = self.lowest(id)?;
        self.el.a.put(N::Global(id, levels))
    }

    fn lowest(&mut self, id: u32) -> Result<u32> {
        let zero = vec![0; self.el.module.arity(id).into()];
        let levels = self.el.a.levels.list(zero)?;
        self.levels(levels)
    }

    /// A name whose universes are all that of `ty`.
    fn global_for(&mut self, id: u32, ty: Local) -> Result<Local> {
        let level = self.level(ty)?;
        let levels = self.el.a.levels.list(vec![level; self.el.module.arity(id).into()])?;
        let levels = self.levels(levels)?;
        self.el.a.put(N::Global(id, levels))
    }

    fn equal(&mut self, ty: Local, x: Local, y: Local) -> Result<Local> { self.el.a.put(N::Id(ty, x, y)) }

    /// `|y, _| p[y]`, where `p` has `from` in the places of `y`.
    fn motive(&mut self, ty: Local, from: Local, start: Local, p: Local) -> Result<Local> {
        if let Some(motive) = self.plain_motive(ty, from, start, p)? { return Ok(motive) }
        self.motive_of(ty, start, |g, y, path| if from == start { g.swapped_along(p, from, y, ty, path) } else { g.swapped(p, from, y) })
    }

    /// The same for the left side of an equation in the places of `y`, to go back from the right one.
    fn motive_back(&mut self, e: &Equation, p: Local) -> Result<Local> {
        if let Some(motive) = self.plain_motive(e.ty, e.left, e.right, p)? { return Ok(motive) }
        self.motive_of(e.ty, e.right, |g, y, path| {
            // From the left side to `y`.
            let z = g.inner_place(e.ty)?;
            let (step, claim) = (g.equal(e.ty, e.right, z)?, g.equal(e.ty, e.left, z)?);
            let inner = g.el.a.put(N::Lam(step, claim))?;
            let motive = g.lambda(e.ty, z, inner)?;
            let whole = g.el.a.put(N::J(motive, e.proof, path))?;
            g.swapped_along(p, e.left, y, e.ty, whole)
        })
    }

    /// The motive if no proof in bars has to go along the equation, as is usual.
    fn plain_motive(&mut self, ty: Local, from: Local, start: Local, p: Local) -> Result<Option<Local>> {
        let y = self.place(ty)?;
        self.left = false;
        let body = self.swapped(p, from, y)?;
        if self.left { return Ok(None) }
        let same = self.equal(ty, start, y)?;
        let inner = self.el.a.put(N::Lam(same, body))?;
        self.lambda(ty, y, inner).map(Some)
    }

    /// `|y, path| body`, for `path: start == y`.
    fn motive_of(&mut self, ty: Local, start: Local, body: impl FnOnce(&mut Self, Local, Local) -> Result<Local>) -> Result<Local> {
        let y = self.place(ty)?;
        let same = self.equal(ty, start, y)?;
        let path = self.place(same)?;
        let body = body(self, y, path)?;
        let inner = self.lambda(same, path, body)?;
        self.lambda(ty, y, inner)
    }

    /// From a proof of `x == y` one of `y == x`.
    fn turned(&mut self, ty: Local, x: Local, proof: Local) -> Result<Local> {
        let y = self.place(ty)?;
        let (path, back) = (self.equal(ty, x, y)?, self.equal(ty, y, x)?);
        let inner = self.el.a.put(N::Lam(path, back))?;
        let motive = self.lambda(ty, y, inner)?;
        let same = self.el.a.put(N::Refl(ty, x))?;
        self.el.a.put(N::J(motive, same, proof))
    }

    fn absurd(&mut self, goal: Local, proof: Local) -> Result<Local> {
        let empty = self.el.a.put(N::Empty(0))?;
        let motive = self.el.a.put(N::Lam(empty, goal))?;
        self.el.a.put(N::ElimEmpty(motive, proof))
    }

    // The search.

    /// A proof of the state's goal. None if there seems to be none.
    fn solve(&mut self, s: State) -> Result<Option<Local>> {
        // Each branch knows something else.
        let rules = self.rules.clone();
        let proof = self.solve_here(s);
        self.rules = rules;
        proof
    }

    fn solve_here(&mut self, mut s: State) -> Result<Option<Local>> {
        if let Some(bad) = self.saturate(&mut s)? { return self.absurd(s.goal, bad).map(Some) }
        let mut moves: Vec<(Local, Local)> = vec![];
        let mut opened = HashSet::default();
        let mut done = self.walks.start();
        let proof = loop {
            // Rewriting the goal doesn't change the facts or the rules.
            // A subterm with no redex still has none in the next goal.
            let goal = self.value(s.goal)?;
            s.goal = goal;
            if let Some(e) = self.next_redex(&s, goal, &mut done)? {
                let back = self.turned(e.ty, e.left, e.proof)?;
                let motive = self.motive_back(&e, goal)?;
                moves.push((motive, back));
                s.goal = self.swapped_along(goal, e.left, e.right, e.ty, e.proof)?;
                continue;
            }
            if let Some((call, body)) = self.unlocked(&s, goal, &opened)? {
                opened.insert(call);
                s.goal = self.swapped(goal, call, body)?;
                continue
            }
            if let Some(next) = self.computing(goal)? { s.goal = next; continue }
            if !self.sides.is_empty() && let Some((other, _, back)) = self.side_of(&s, goal)? {
                s.goal = other;
                let Some(proof) = self.solve(s)? else { break None };
                break Some(self.el.a.put(N::App(back, proof))?)
            }
            let shape = self.exposed(goal)?;
            let shape = self.value(shape)?;
            if shape != goal { s.goal = shape; continue }
            break self.close(s)?;
        };
        let Some(mut proof) = proof else { return Ok(None) };
        for (motive, back) in moves.into_iter().rev() { proof = self.el.a.put(N::J(motive, proof, back))? }
        Ok(Some(proof))
    }

    /// A proof that takes no case distinction and at most a choice of sides.
    fn obvious(&mut self, s: &State, goal: Local) -> Result<Option<Local>> {
        // `¬p` is a name for `p → Void`, and that is one for `Empty`. The facts are written without.
        let goal = self.value(goal)?;
        if !self.sides.is_empty() && let Some((other, _, back)) = self.side_of(s, goal)? {
            let Some(proof) = self.obvious(s, other)? else { return Ok(None) };
            return self.el.a.put(N::App(back, proof)).map(Some)
        }
        let goal = self.exposed_within(goal)?;
        if let Some(proof) = self.evident(s, goal)? { return Ok(Some(proof)) }
        if let N::Pi(p, q) = self.el.a.get(goal) && matches!(self.el.a.get(q), N::Empty(0)) { return self.refuted(s, p) }
        if let N::Id(ty, x, y) = self.el.a.get(goal) {
            if self.is_word(ty) { return self.by_numbers(s, ty, x, y, Way::Obvious) }
            if let learn::Compared::Parts(parts) = self.compare(ty, x, y)? { return self.rebuild(s, ty, x, &parts, Way::Obvious) }
        }
        for (ctor, params, field) in self.alternatives(goal)? {
            if let Some(x) = self.obvious(s, field)? {
                let c = self.constructor(ctor, goal)?;
                let c = self.el.a.apply(c, &params)?;
                return self.el.a.put(N::App(c, x)).map(Some);
            }
        }
        if let N::Sigma(a, b) = self.el.a.get(goal) {
            let Some(x) = self.obvious(s, a)? else { return Ok(None) };
            let b = self.el.a.sub(b, x)?;
            let Some(y) = self.obvious(s, b)? else { return Ok(None) };
            return self.el.a.put(N::Pair(goal, x, y)).map(Some);
        }
        if self.existence(goal)?.is_some() {
            for all in self.witnesses(s, goal)? {
                if let Some(proof) = self.by_witnesses(s, goal, &all, &mut 0, Way::Obvious)? { return Ok(Some(proof)) }
            }
            return Ok(None)
        }
        let Some((ctor, params, fields)) = self.structure(goal)? else { return Ok(None) };
        let mut made = vec![];
        let mut ty = self.constructor_type(ctor, goal, &params)?;
        for _ in 0..fields {
            let N::Pi(field, rest) = self.el.a.get(ty) else { return Err(err("ground: field type")) };
            if !self.claims(field)? { return Ok(None) }
            let Some(x) = self.obvious(s, field)? else { return Ok(None) };
            made.push(x);
            ty = self.el.a.sub(rest, x)?;
        }
        let c = self.constructor(ctor, goal)?;
        let c = self.el.a.apply(c, &params)?;
        self.el.a.apply(c, &made).map(Some)
    }

    /// A function from `claim` to `Empty`, where one can be made from what is known
    /// about the parts of the claim.
    fn refuted(&mut self, s: &State, claim: Local) -> Result<Option<Local>> {
        let empty = self.el.a.put(N::Empty(0))?;
        // From `¬p`, a proof of `p` makes the contradiction.
        if let N::Pi(p, q) = self.el.a.get(claim) {
            if q != empty { return Ok(None) }
            let Some(x) = self.obvious(s, p)? else { return Ok(None) };
            let h = self.variable(claim)?;
            let bad = self.el.a.put(N::App(h, x))?;
            return self.lambda(claim, h, bad).map(Some);
        }
        let h = self.variable(claim)?;
        if let Some(parts) = self.parts_of(claim, h)? {
            for Fact { prop, proof } in parts {
                let not = self.el.a.put(N::Pi(prop, empty))?;
                let Some(f) = self.obvious(s, not)? else { continue };
                let bad = self.el.a.put(N::App(f, proof))?;
                return self.lambda(claim, h, bad).map(Some);
            }
            return Ok(None)
        }
        let cases = self.alternatives(claim)?;
        if cases.is_empty() { return Ok(None) }
        let mut minors = vec![];
        for (_, _, field) in cases {
            let not = self.el.a.put(N::Pi(field, empty))?;
            let Some(f) = self.obvious(s, not)? else { return Ok(None) };
            minors.push(f);
        }
        let shape = self.shape(claim)?;
        let motive = self.el.a.put(N::Lam(claim, empty))?;
        self.recursor(&shape, 0, motive, &minors).map(Some)
    }

    /// The goal and the facts are in their final form.
    fn close(&mut self, mut s: State) -> Result<Option<Local>> {
        let goal = s.goal;
        if let Some(f) = s.facts.iter().find(|f| f.prop == goal) { return Ok(Some(f.proof)) }
        match self.el.a.get(goal) {
            N::Pi(p, q) => {
                let x = self.assume((goal, 0, 0, p), None)?;
                self.scope.push(x);
                let (passing, became) = (self.passing.len(), self.became_log.len());
                if self.claims(p)? {
                    // It is a part of the goal, so it is near.
                    self.given.insert(x);
                    s.queue.push_back(Fact { prop: p, proof: x });
                }
                s.goal = self.el.a.sub(q, x)?;
                let proof = self.solve(s)?;
                self.scope.pop();
                self.leave_branch(passing, became);
                let Some(proof) = proof else { return Ok(None) };
                return self.lambda(p, x, proof).map(Some);
            }
            N::Unit(l) => return self.el.a.put(N::Triv(l)).map(Some),
            N::Sigma(a, b) => {
                let mut left = s.clone();
                left.goal = a;
                let Some(x) = self.solve(left)? else { return Ok(None) };
                s.goal = self.el.a.sub(b, x)?;
                let Some(y) = self.solve(s)? else { return Ok(None) };
                return self.el.a.put(N::Pair(goal, x, y)).map(Some);
            }
            N::Id(ty, x, y) => {
                if x == y { return self.el.a.put(N::Refl(ty, x)).map(Some) }
                let (left, right) = match (self.unpacked(ty, x)?, self.unpacked(ty, y)?) {
                    (Some(a), Some(b)) => (a, b),
                    _ => (x, y),
                };
                match self.compare(ty, left, right)? {
                    learn::Compared::Different => {
                        s.goal = self.el.a.put(N::Empty(0))?;
                        let Some(bad) = self.solve(s)? else { return Ok(None) };
                        return self.absurd(goal, bad).map(Some);
                    }
                    learn::Compared::Parts(parts) => return self.rebuild(&s, ty, x, &parts, Way::Any),
                    learn::Compared::Unknown => {}
                }
            }
            _ => {}
        }
        if !self.offers.is_empty() && let Some(proof) = self.offered(&s, goal)? { return Ok(Some(proof)) }
        let mut some = vec![];
        if self.existence(goal)?.is_some() {
            some = self.witnesses(&s, goal)?;
            for all in &some { if let Some(proof) = self.by_witnesses(&s, goal, all, &mut 0, Way::Obvious)? { return Ok(Some(proof)) } }
        }
        if let Some((ctor, params, fields)) = self.structure(goal)? {
            let mut made = vec![];
            let mut ty = self.constructor_type(ctor, goal, &params)?;
            for _ in 0..fields {
                let N::Pi(field, rest) = self.el.a.get(ty) else { return Err(err("ground: field type")) };
                if !self.claims(field)? { return self.fail(&s) }
                let mut part = s.clone();
                part.goal = field;
                let Some(x) = self.solve(part)? else { return Ok(None) };
                made.push(x);
                ty = self.el.a.sub(rest, x)?;
            }
            let c = self.constructor(ctor, goal)?;
            let c = self.el.a.apply(c, &params)?;
            return self.el.a.apply(c, &made).map(Some);
        }
        if let N::Id(ty, x, y) = self.el.a.get(goal) && self.is_word(ty) && self.el.module.known("BitVec::to_nat_inj").is_some() {
            return self.by_numbers(&s, ty, x, y, Way::Any)
        }
        let number = self.is_order(goal);
        if number {
            if let Some(proof) = self.arithmetic(&s, goal)? { return Ok(Some(proof)) }
            let open = std::mem::take(&mut self.doubts);
            if let Some(wait) = self.small_in(&s, &open)? { return self.split(s, wait) }
        }
        // `8 <= 0` can only hold because the facts contradict each other.
        let literal = number && self.numbers(goal)?.is_empty();
        let number = number && !literal;
        let sum = self.alternatives(goal)?;
        if !sum.is_empty() && let Some(proof) = self.obvious(&s, goal)? { return Ok(Some(proof)) }
        if !number && let Some(proof) = self.contradicted_bounds(&s)? { return Ok(Some(proof)) }
        if let Some(wait) = self.nearly(&s)? { return self.split(s, wait) }
        let wait = self.waits(&s)?;
        if let Some(wait) = wait && !wait.rank.0 { return self.split(s, wait) }
        if !number {
            if literal {
                let empty = self.el.a.put(N::Empty(0))?;
                if let Some(proof) = self.arithmetic(&s, empty)? { return self.absurd(goal, proof).map(Some) }
            } else if let Some(proof) = self.arithmetic(&s, goal)? { return Ok(Some(proof)) }
            let mut open = std::mem::take(&mut self.doubts);
            open.extend(sum.iter().map(|x| x.2).filter(|&x| self.is_order(x)));
            if let Some(wait) = self.small_in(&s, &open)? { return self.split(s, wait) }
        }
        if let N::Id(ty, x, y) = self.el.a.get(goal) && let Some(proof) = self.alike(&s, ty, x, y)? { return Ok(Some(proof)) }
        // Suppose that a test in the goal comes out the other way.
        if let N::Id(ty, x, y) = self.el.a.get(goal) && ty == self.boolean
            && let Some(&term) = [x, y].iter().find(|t| !self.truth.contains(t))
        {
            return self.split(s, Wait { term, ty, rank: (false, 0, 0, 0) });
        }
        // What the facts say of a witness can need a case distinction or a calculation.
        let before = self.stuck.take();
        for all in &some { if let Some(proof) = self.by_witnesses(&s, goal, all, &mut 0, Way::Any)? { return Ok(Some(proof)) } }
        // What is left of one guess among several says little.
        if before.is_some() || some.len() > 1 { self.stuck = before }
        // Taking a list or a number apart rarely ends, so it comes last.
        if let Some(wait) = wait { return self.split(s, wait) }
        for (ctor, params, field) in sum {
            let mut part = s.clone();
            part.goal = field;
            if let Some(x) = self.solve(part)? {
                let c = self.constructor(ctor, goal)?;
                let c = self.el.a.apply(c, &params)?;
                return self.el.a.put(N::App(c, x)).map(Some);
            }
        }
        self.fail(&s)
    }

    fn small_in(&mut self, s: &State, claims: &[Local]) -> Result<Option<Wait>> {
        let mut among = vec![];
        for &x in claims { among.extend(self.numbers(x)?.iter().copied()); }
        self.small_number(s, among)
    }

    fn fail(&mut self, s: &State) -> Result<Option<Local>> {
        if self.near.is_none() && self.stuck.is_none() {
            self.stuck = Some(Stuck {
                goal: s.goal,
                facts: s.facts.iter().take(40).map(|f| f.prop).collect(),
                equations: s.equations.iter().take(40).map(|e| (e.left, e.right)).collect(),
            });
        }
        Ok(None)
    }

    fn describe(&mut self, mut stuck: Stuck) -> Result<Box<Error>> {
        let vars = self.context.clone();
        let goal = self.abstracted(stuck.goal, &vars)?;
        for p in &mut stuck.facts { *p = self.abstracted(*p, &vars)?; }
        for (x, y) in &mut stuck.equations {
            *x = self.abstracted(*x, &vars)?;
            *y = self.abstracted(*y, &vars)?;
        }
        Ok(self.el.format_batch(|el, msg| {
            let mut shown = |x| el.local_in_message(msg, x, vars.len());
            let mut text = format!("ground: can't prove `{}`", shown(goal));
            for p in stuck.facts { text += &format!("\n  {}", shown(p)); }
            for (x, y) in stuck.equations { text += &format!("\n  {} := {}", shown(x), shown(y)); }
            err(text)
        }))
    }

    fn shown(&mut self, x: Local) -> Result<String> {
        let vars = self.context.clone();
        let x = self.abstracted(x, &vars)?;
        Ok(self.el.format_local(x, vars.len()))
    }

    fn part_proof(&mut self, s: &State, goal: Local, way: Way) -> Result<Option<Local>> {
        match way {
            Way::Obvious => self.obvious(s, goal),
            Way::Any => self.solve(State { goal, ..s.clone() }),
        }
    }

    /// Words are equal if their numbers are.
    fn by_numbers(&mut self, s: &State, ty: Local, x: Local, y: Local, way: Way) -> Result<Option<Local>> {
        let Some(law) = self.el.module.known("BitVec::to_nat_inj") else { return Ok(None) };
        let width = *self.el.a.head_args(ty).1.last().unwrap();
        let (nat, a, b) = (self.el.a.put(N::Nat)?, self.operation(Known::Number, &[width, x])?, self.operation(Known::Number, &[width, y])?);
        let same = self.equal(nat, a, b)?;
        let Some(p) = self.part_proof(s, same, way)? else { return Ok(None) };
        let law = self.global(law)?;
        self.el.a.apply(law, &[width, x, y, p]).map(Some)
    }

    /// `x == y` for two values of one constructor, from proofs for its fields.
    fn rebuild(&mut self, s: &State, ty: Local, x: Local, parts: &learn::Parts, way: Way) -> Result<Option<Local>> {
        let mut now = parts.left.clone();
        let mut proof = self.el.a.put(N::Refl(ty, x))?;
        for i in 0..now.len() {
            let (a, b) = (parts.left[i], parts.right[i]);
            if a == b { continue }
            let Some(field) = parts.types[i] else { return self.fail(s) };
            let same = self.equal(field, a, b)?;
            let Some(p) = self.part_proof(s, same, way)? else { return Ok(None) };
            let y = self.place(field)?;
            now[i] = y;
            let value = self.el.a.apply(parts.head, &now)?;
            let goal = self.equal(ty, x, value)?;
            let path = self.equal(field, a, y)?;
            let inner = self.el.a.put(N::Lam(path, goal))?;
            let motive = self.lambda(field, y, inner)?;
            proof = self.el.a.put(N::J(motive, proof, p))?;
            now[i] = b;
        }
        Ok(Some(proof))
    }

    /// Run `f` as one part of the watched declaration.
    fn traced(&mut self, name: &'static str, detail: impl FnOnce(&mut Self) -> Result<String>, f: impl FnOnce(&mut Self) -> Result<Option<Local>>) -> Result<Option<Local>> {
        if !trace::watched() { return f(self) }
        // What the text needs to know about terms must not save steps later.
        let known = (std::mem::take(&mut self.masks), std::mem::take(&mut self.open));
        let outer = self.el.a.aside();
        let detail = detail(self).unwrap_or_else(|_| "…".into());
        self.el.a.end_aside(outer);
        (self.masks, self.open) = known;
        let (span, steps) = (trace::span(name, None, || detail), self.el.a.levels.steps());
        let found = f(self);
        let outcome = if matches!(found, Ok(Some(_))) { trace::Outcome::Done } else { trace::Outcome::Failed };
        span.end(outcome, self.el.a.levels.steps() - steps);
        found
    }

    fn split(&mut self, s: State, wait: Wait) -> Result<Option<Local>> {
        let wait = if self.near.is_some() { self.common_input(&s, wait)? } else { wait };
        let term = wait.term;
        // If its value doesn't help here, asking for it again won't either.
        if self.whole || self.path.contains(&term) { return self.fail(&s) }
        self.path.push(term);
        let proof = self.traced("split on", |g| g.shown(term), |g| g.try_cases(s, wait));
        self.path.pop();
        proof
    }

    /// Try each constructor of what a computation waits for.
    fn try_cases(&mut self, mut s: State, wait: Wait) -> Result<Option<Local>> {
        self.splits += 1;
        if self.splits > if self.near.is_some() { NEAR_SPLITS } else { SPLITS } || self.near.is_some_and(|least| self.el.a.levels.fuel < least) { return Ok(None) }
        let goal = s.goal;
        let Wait { term, ty, rank } = wait;
        if rank.0 { s.depth += 1 }
        s.facts.retain(|f| f.proof != term);
        let x = self.place(ty)?;
        let same = self.equal(ty, term, x)?;
        let claim = self.el.a.put(N::Pi(same, goal))?;
        let motive = self.lambda(ty, x, claim)?;
        let level = self.level(claim)?;
        let shape = self.shape(ty)?;
        let mut minors = vec![];
        for ctor in 0..shape.constructors {
            let (value, mut binders, plain) = self.fields(&shape, ctor, Some((term, ty)), |g, field| {
                let y = g.equal(ty, term, field)?;
                g.el.a.put(N::Pi(y, goal))
            })?;
            let same = self.equal(ty, term, value)?;
            let e = self.assume((term, ctor, binders.len(), same), Some(ty))?;
            binders.push((e, same));
            let mut branch = s.clone();
            for &(x, t) in &binders[..plain] {
                if self.claims(t)? { branch.queue.push_back(Fact { prop: t, proof: x }) }
            }
            if !self.claims(ty)? { branch.queue.push_back(Fact { prop: same, proof: e }) }
            let (before, passing, became) = (self.scope.len(), self.passing.len(), self.became_log.len());
            self.scope.extend(binders.iter().map(|b| b.0));
            self.given.extend(binders.iter().map(|b| b.0));
            let proof = match self.recall(goal)? {
                Some(proof) => Some(proof),
                None => {
                    let of = shape.constructors;
                    let proof = self.traced("case", |_| Ok(format!("{} of {of}", ctor + 1)), |g| g.solve(branch))?;
                    if let Some(proof) = proof { self.remember(goal, proof)? }
                    proof
                }
            };
            self.scope.truncate(before);
            self.leave_branch(passing, became);
            let Some(proof) = proof else { return Ok(None) };
            let used = self.uses(proof, &binders)?;
            // This branch didn't need its case, so it proves the goal outright.
            if !used { return Ok(Some(proof)) }
            minors.push(self.binding(&binders, proof)?);
        }
        let rec = self.recursor(&shape, level, motive, &minors)?;
        let refl = self.el.a.put(N::Refl(ty, term))?;
        self.el.a.apply(rec, &[term, refl]).map(Some)
    }

    fn binding(&mut self, binders: &[(Local, Local)], body: Local) -> Result<Local> {
        self.bind_as(binders, body, N::Lam)
    }

    fn bind_as(&mut self, binders: &[(Local, Local)], body: Local, bind: fn(Local, Local) -> N) -> Result<Local> {
        let vars: Vec<Local> = binders.iter().map(|b| b.0).collect();
        let mut body = self.abstracted(body, &vars)?;
        for (i, &(_, ty)) in binders.iter().enumerate().rev() {
            let ty = self.abstracted(ty, &vars[..i])?;
            body = self.el.a.put(bind(ty, body))?;
        }
        Ok(body)
    }

    fn level(&mut self, ty: Local) -> Result<u32> {
        let ctx = std::mem::take(self.el.ctx);
        let level = self.el.carrier_level(ty, self.d);
        *self.el.ctx = ctx;
        level
    }
}
