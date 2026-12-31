//! Let the kernel evaluate finished terms. The elaborator's own evaluator
//! copies terms and repeats work, which is fine for the few steps most types
//! need. Sums and programs can need millions. So once a term has cost a lot,
//! or nested too deeply, ask the kernel. Local variables and holes go along as
//! variables, so the kernel stops where their values would matter.
//!
//! This only affects what the elaborator tries. The kernel still checks the
//! finished declaration.
use super::*;
use heather_k1::hash::HashSet;

/// Steps to spend on a term before asking.
const PATIENCE: usize = 1000;
/// Ask at once for a term nested this deeply inside others. Nesting stops at
/// 160, and every level may repeat the ones below it.
const DEEP: usize = 32;
/// Give up on finding out whether a larger term is finished.
const NODES: usize = 4096;

/// What a term can mention that the kernel has no definition of.
#[derive(Clone, Copy, PartialEq)]
enum Unknown {
    /// A variable, counted from the outermost.
    Local(u32),
    Hole(super::solve::MetaId),
}
/// Two terms to make equal, after the types of the variables in scope there.
pub(super) type Sides = (Vec<E>, E, E);
/// A question, and the unknowns that its variables stand for.
type Export = (Question, Vec<Unknown>);

/// The types of the unknowns, and one term to evaluate or two to compare.
/// The same question often comes up again, once an attempt was undone or for
/// other unknowns.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Question {
    params: u16,
    sealed: bool,
    ctx: Vec<k::Expr>,
    terms: Vec<k::Expr>,
    /// Which unknowns the kernel may take to be whatever makes the terms equal.
    holes: Vec<usize>,
}

#[derive(Clone)]
enum Answer {
    Head(k::Expr),
    Same(bool),
    /// What has to agree for two terms to be equal, if they can be.
    Matching(Option<Vec<k1_arena::check::Pair>>),
    /// The kernel can't tell with this many steps.
    Unknown(u64),
    /// The kernel rejected the question outright; more fuel won't change it.
    Rejected,
}

/// What the kernel was asked about one declaration. Undoing an attempt keeps
/// this: the answer only depends on the question.
#[derive(Default)]
pub(super) struct Questions {
    /// One copy of each term sent. Equal ones are then the same pointer, so
    /// comparing questions doesn't go through terms that share many parts.
    terms: HashSet<k::Expr>,
    answers: HashMap<Question, Answer>,
    /// Declaration-local cache for closed/ground operator and literal resolution.
    pub(super) operators: declared::OpCache,
    /// Declaration-local cache for closed, local-independent instance search results
    /// (`Some((term, used_ids))` on hit, `None` on cycle-free failure).
    pub(super) instances: HashMap<k::Expr, Option<(k::Expr, Vec<u32>)>>,
}
impl Questions {
    pub(super) fn clear(&mut self) {
        self.answers.clear();
        self.terms.clear();
        self.operators.clear();
        self.instances.clear();
    }
    pub(crate) fn only(&mut self, t: k::Expr) -> k::Expr {
        if let Some(t) = self.terms.get(&t) { return t.clone() }
        self.terms.insert(t.clone());
        t
    }
}

impl Arena {
    /// Whether to ask now, having started on this term with `start` steps left.
    pub(super) fn impatient(&self, start: usize, d: usize) -> bool {
        (start - self.levels.fuel >= PATIENCE || d >= DEEP) && self.levels.fuel <= self.next_ask
    }

    /// The weak head normal form of `x`, if the kernel can tell. Local
    /// variables and holes in it stand for themselves.
    pub(super) fn ask_head(&mut self, module: &Module, x: E) -> Result<Option<E>> {
        let Some((question, unknowns)) = self.finished(&[x])? else { return Ok(None) };
        let Answer::Head(t) = self.answer(module, question, &[x]) else { return Ok(None) };
        self.read_back(module, &t, &unknowns, 0).map(Some)
    }
    /// A term of an answer, under `binders` variables of its own.
    fn read_back(&mut self, module: &Module, t: &k::Expr, unknowns: &[Unknown], binders: u32) -> Result<E> {
        let x = self.proof(module, t, &mut HashMap::default(), 0)?;
        if unknowns.is_empty() { return Ok(x); }
        let n = self.scope.len() as u32 + binders;
        let args = unknowns.iter().map(|u| match *u {
            Unknown::Local(p) => Var(n - 1 - p),
            Unknown::Hole(m) => Meta(m),
        }).chain((0..binders).rev().map(Var)).map(|x| self.put(x)).collect::<Result<Vec<_>>>()?;
        self.instantiate_domain(x, &args)
    }
    /// What has to agree for `x` and `y` to be equal. `None` if they differ or the kernel can't tell.
    pub(super) fn ask_matching(&mut self, module: &Module, x: E, y: E) -> Result<Option<Vec<Sides>>> {
        let Some((mut question, unknowns)) = self.finished(&[x, y])? else { return Ok(None) };
        question.holes = unknowns.iter().enumerate().filter(|(_, u)| matches!(u, Unknown::Hole(_))).map(|(i, _)| i).collect();
        let Answer::Matching(Some(pairs)) = self.answer(module, question, &[x, y]) else { return Ok(None) };
        pairs.iter().map(|p| {
            let mut scope = self.scope.clone();
            for (i, t) in p.under.iter().enumerate() { scope.push(self.read_back(module, t, &unknowns, i as u32)?); }
            let n = p.under.len() as u32;
            Ok((scope, self.read_back(module, &p.left, &unknowns, n)?, self.read_back(module, &p.right, &unknowns, n)?))
        }).collect::<Result<_>>().map(Some)
    }
    /// Whether `x` and `y` are equal, if the kernel can tell.
    pub(super) fn ask_same(&mut self, module: &Module, x: E, y: E) -> Result<Option<bool>> {
        let Some((question, unknowns)) = self.finished(&[x, y])? else { return Ok(None) };
        // Terms that differ may still agree once their holes are filled.
        if unknowns.iter().any(|u| matches!(u, Unknown::Hole(_))) { return Ok(None); }
        let Answer::Same(same) = self.answer(module, question, &[x, y]) else { return Ok(None) };
        Ok(Some(same))
    }

    /// The outside of a term, for someone who asks what the kernel is asked.
    fn a_question(&self, module: &Module, x: E) -> String {
        fn write(a: &Arena, module: &Module, x: E, depth: usize, out: &mut String) {
            let mut args = vec![];
            let mut head = a.solved(x);
            while let App(f, x) = a.get(head) { args.push(x); head = a.solved(f); }
            match a.get(head) {
                Global(id, _) => out.push_str(&module.display_name(id).unwrap_or_else(|| format!("#{id}"))),
                Meta(_) => out.push('?'),
                Var(_) => out.push('_'),
                Lam(..) => out.push('λ'),
                Zero => out.push('0'),
                Lit(n) => out.push_str(&n.to_string()),
                _ => out.push('…'),
            }
            if args.is_empty() { return }
            if depth == 0 || out.len() > 200 { return out.push_str("(…)") }
            out.push('(');
            for (i, &x) in args.iter().rev().enumerate() {
                if i != 0 { out.push_str(", ") }
                write(a, module, x, depth - 1, out);
            }
            out.push(')');
        }
        let mut out = String::new();
        write(self, module, x, 3, &mut out);
        out
    }

    /// Ask about `terms`, unless the answer is known.
    fn answer(&mut self, module: &Module, mut question: Question, terms: &[E]) -> Answer {
        question.sealed = module.sealed_mode.get() && module.sealed_db.is_some();
        // Keep half the steps, so that a term too slow for the kernel can
        // still be compared some other way.
        let half = (self.levels.fuel / 2) as u64;
        match self.questions.answers.get(&question) {
            Some(Answer::Unknown(steps)) if *steps < half => {}
            Some(known) => return known.clone(),
            None => {}
        }
        let _kernel = trace::phase_of(trace::KERNEL, "questions");
        let mut fuel = k::Fuel::new(half);
        let Question { params, sealed, ctx, terms: sent, holes } = &question;
        let result = if *sealed {
            module.sync_sealed().and_then(|()| {
                let mut db = module.sealed_db.as_ref().unwrap().borrow_mut();
                match &sent[..] {
                    [x] => db.evaluate(*params, ctx, x, &mut fuel).map(Answer::Head),
                    [x, y] if !holes.is_empty() => db.matching(*params, ctx, holes, (x, y), &mut fuel).map(Answer::Matching),
                    [x, y] => db.agree(*params, ctx, x, y, &mut fuel).map(Answer::Same),
                    _ => unreachable!("one term or two"),
                }
            })
        } else {
            let mut db = module.db.borrow_mut();
            match &sent[..] {
                [x] => db.evaluate(*params, ctx, x, &mut fuel).map(Answer::Head),
                [x, y] if !holes.is_empty() => db.matching(*params, ctx, holes, (x, y), &mut fuel).map(Answer::Matching),
                [x, y] => db.agree(*params, ctx, x, y, &mut fuel).map(Answer::Same),
                _ => unreachable!("one term or two"),
            }
        };
        let answer = match result {
            Ok(answer) => answer,
            Err(k::Error::Fuel) => Answer::Unknown(half),
            Err(_) => Answer::Rejected,
        };
        if trace::watched() {
            module.count_opened("questions");
            let detail = terms.iter().map(|&x| self.a_question(module, x)).collect::<Vec<_>>().join(if holes.is_empty() { " =? " } else { " ≟ " });
            let key = sent.iter().fold(0, |key: u64, t| key.rotate_left(1) ^ t.structural_hash());
            let outcome = if matches!(answer, Answer::Unknown(_) | Answer::Rejected) { trace::Outcome::Failed } else { trace::Outcome::Done };
            trace::annotate(detail, key, outcome, 0);
        }
        self.levels.fuel -= (half - fuel.remaining()) as usize;
        self.questions.answers.insert(question, answer.clone());
        answer
    }

    /// Export terms, with the types of the variables and holes they mention.
    fn finished(&mut self, roots: &[E]) -> Result<Option<Export>> {
        let start = self.levels.fuel;
        let base = self.scope.len() as u32;
        let mut seen = HashSet::default();
        let mut unknowns = vec![];
        let mut known = true;
        for &x in roots {
            known = known && self.collect(x, base, &mut seen, &mut unknowns)?;
        }
        // Looking may cost at most a quarter of the work done in between, and
        // small terms are quicker to evaluate than to send.
        let gap = (4 * (start - self.levels.fuel)).max(PATIENCE);
        self.next_ask = self.levels.fuel.saturating_sub(gap);
        if !known { return Ok(None); }
        let mut ctx = vec![];
        for (i, &u) in unknowns.iter().enumerate() {
            let (ty, base) = self.type_of_unknown(u);
            let Some(ty) = self.send(ty, base, &unknowns[..i])? else { return Ok(None) };
            ctx.push(ty);
        }
        let mut terms = vec![];
        for &root in roots {
            let Some(t) = self.send(root, base, &unknowns)? else { return Ok(None) };
            terms.push(t);
        }
        let Some(params) = needed_params(ctx.iter().chain(&terms)) else { return Ok(None) };
        Ok(Some((Question { params, sealed: false, ctx, terms, holes: vec![] }, unknowns)))
    }

    /// The type of a variable or hole, and how many variables it can mention.
    fn type_of_unknown(&self, u: Unknown) -> (E, u32) {
        match u {
            Unknown::Local(p) => (self.scope[p as usize], p),
            Unknown::Hole(m) => (self.hole_type(m), 0),
        }
    }

    /// Add the variables and holes of `root` to `out`, each after those that
    /// its type mentions. `root` stands under the first `base` variables.
    fn collect(&mut self, root: E, base: u32, seen: &mut HashSet<(E, u32, u32)>, out: &mut Vec<Unknown>) -> Result<bool> {
        let mut todo = vec![(root, 0)];
        while let Some((x, depth)) = todo.pop() {
            let x = self.solved(x);
            if self.stands_alone(x) || !seen.insert((x, depth, base)) { continue; }
            self.tick(0)?;
            if seen.len() > NODES { return Ok(false); }
            let node = self.get(x);
            let unknown = match node {
                Meta(m) => Unknown::Hole(m),
                Var(i) if i >= depth => match base.checked_sub(i - depth + 1) {
                    Some(p) => Unknown::Local(p),
                    None => return Ok(false),
                },
                _ => {
                    node.map(|y, binds| { todo.push((y, depth + binds)); Ok(y) })?;
                    continue;
                }
            };
            if out.contains(&unknown) { continue; }
            let (ty, base) = self.type_of_unknown(unknown);
            if !self.collect(ty, base, seen, out)? { return Ok(false); }
            out.push(unknown);
        }
        Ok(true)
    }

    /// Export `root`, which stands under `base` variables, to where only
    /// `unknowns` are in scope.
    fn send(&mut self, root: E, base: u32, unknowns: &[Unknown]) -> Result<Option<k::Expr>> {
        // Values under evaluation can nest far deeper than source terms, so
        // convert the parts of each term before the term itself.
        let mut sent: HashMap<(E, u32), k::Expr> = HashMap::default();
        let mut todo = vec![(self.solved(root), 0, false)];
        while let Some((x, depth, ready)) = todo.pop() {
            if sent.contains_key(&(x, depth)) { continue; }
            let alone = self.stands_alone(x);
            if alone && let Some(t) = self.sent.get(x) {
                sent.insert((x, depth), t);
                continue;
            }
            let node = self.get(x);
            let unknown = match node {
                Meta(m) => Some(Unknown::Hole(m)),
                Var(i) if i >= depth => Some(Unknown::Local(base - 1 - (i - depth))),
                _ => None,
            };
            let t = if let Some(u) = unknown {
                let i = unknowns.iter().rev().position(|&v| v == u).ok_or("unknown is not in scope")?;
                k::Node::Var(depth + i as u32).expr()
            } else if ready {
                let node = node.map(|y, _| Ok(self.solved(y)))?;
                // Unsolved universes also leave a term unfinished.
                let Ok(t) = self.kernel_node(node, |y, binds| sent[&(y, depth + binds)].clone()) else { return Ok(None) };
                t
            } else {
                self.tick(0)?;
                todo.push((x, depth, true));
                node.map(|y, binds| { todo.push((self.solved(y), depth + binds, false)); Ok(y) })?;
                continue;
            };
            let t = self.questions.only(t);
            if alone && !t.has_univ_params() { self.sent.insert(x, t.clone()); }
            sent.insert((x, depth), t);
        }
        Ok(Some(sent[&(self.solved(root), 0)].clone()))
    }
}

/// The smallest universe-parameter bound covering every parameter referenced in `roots`.
fn needed_params<'a>(roots: impl IntoIterator<Item = &'a k::Expr>) -> Option<u16> {
    let mut todo: Vec<&k::Expr> = roots.into_iter().filter(|e| e.has_univ_params()).collect();
    if todo.is_empty() { return Some(0) }
    let mut params = 0u16;
    let mut seen: HashSet<*const k::Node> = HashSet::default();
    let mut cover = |l: &k::LevelExpr| -> Option<()> {
        for &(p, _) in l.offsets() {
            params = params.max(p.checked_add(1)?);
        }
        Some(())
    };
    while let Some(e) = todo.pop() {
        if !e.has_univ_params() || !seen.insert(std::ptr::from_ref(&**e)) { continue }
        use k::Node as K;
        match &**e {
            K::Const(_, ls) => for l in ls { cover(l)? },
            K::Sort(l) | K::Unit(l) | K::Triv(l) | K::Empty(l) | K::SEmpty(l) => cover(l)?,
            K::Fst(a) | K::Snd(a) | K::Squash(a) | K::UnsquashEmpty(a) | K::Succ(a) => todo.push(a),
            K::Pi(a, b) | K::Lam(a, b) | K::Sigma(a, b) | K::App(a, b)
            | K::Refl(a, b) | K::SRefl(a, b) | K::MkSquash(a, b) | K::ElimEmpty(a, b) | K::ElimSEmpty(a, b) => {
                todo.extend([a, b]);
            }
            K::Pair(a, b, c) | K::Id(a, b, c) | K::SEq(a, b, c) | K::J(a, b, c) | K::ElimSquash(a, b, c) => {
                todo.extend([a, b, c]);
            }
            K::ElimNat(a, b, c, d) => todo.extend([a, b, c, d]),
            K::Var(_) | K::Nat | K::Zero | K::NatLit(_) | K::NatBig(_) => {}
        }
    }
    Some(params)
}

#[test]
fn an_answer_outlives_the_attempt_that_asked() -> Result<()> {
    let mut module = Module::default();
    let ast = s::parse_file("fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }");
    module.extend_with(&ast, drop)?;
    let down = module.names.get("down").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(GAS as usize);
    let mut ask = |many: u64| -> Result<usize> {
        let (mark, before) = (a.mark(), a.levels.fuel);
        let (f, n) = (a.put(Global(down, 0))?, a.put(Lit(many))?);
        let call = a.put(App(f, n))?;
        let head = a.ask_head(&module, call)?.ok_or("no answer")?;
        assert!(matches!(a.get(head), Zero | Lit(0)));
        a.rollback(mark);
        Ok(before - a.levels.fuel)
    };
    let (first, again) = (ask(200)?, ask(200)?);
    assert!(again < 20 && first > 200, "{first} steps, then {again}");
    // Another number is another question.
    assert!(ask(201)? > 200);
    Ok(())
}

#[test]
fn question_params_ignores_unrelated_level_slots() -> Result<()> {
    let mut module = Module::default();
    let ast = s::parse_file("
        fn down(n: Nat) -> Nat { match n { 0 => 0, Succ(k) => down(k) } }
        fn poly<A>(x: A) -> A { x }
    ");
    module.extend_with(&ast, drop)?;
    let down = module.names.get("down").unwrap();
    let poly = module.names.get("poly").unwrap();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(GAS as usize);
    let (f, n) = (a.put(Global(down, 0))?, a.put(Lit(200))?);
    let call = a.put(App(f, n))?;
    let (q0, _) = a.finished(&[call])?.ok_or("expected question")?;
    assert_eq!(q0.params, 0);
    assert!(a.ask_head(&module, call)?.is_some());
    assert_eq!(a.questions.answers.len(), 1);
    // Allocating unrelated universe slots must not invalidate cached constant-level questions.
    let _ = a.levels.fresh_args(4)?;
    let (q1, _) = a.finished(&[call])?.ok_or("expected question")?;
    assert_eq!(q1.params, 0);
    let before = a.levels.fuel;
    assert!(a.ask_head(&module, call)?.is_some());
    assert_eq!(a.questions.answers.len(), 1);
    assert!(before - a.levels.fuel < 20);
    // A term referencing a concrete rigid level parameter gets the exact minimal bound.
    let mut a2 = Arena::default();
    a2.reset();
    a2.levels.raise(GAS as usize);
    let poly_ast = s::parse_file("fn header<A, B>(x: A, y: B) -> A { x }");
    let s::Item::Fn(ref header, ..) = poly_ast[poly_ast.roots[0]].kind.item else { unreachable!() };
    a2.levels.bind(&poly_ast, &[header])?;
    let p = a2.levels.put(k::LevelExpr::param(1))?;
    let ls = a2.levels.list(vec![p])?;
    let n2 = a2.put(Lit(200))?;
    let p_head = a2.put(Global(poly, ls))?;
    let p_ty = a2.put(App(p_head, E::NAT))?;
    let p_call = a2.put(App(p_ty, n2))?;
    let (qp0, _) = a2.finished(&[p_call])?.ok_or("expected poly question")?;
    assert_eq!(qp0.params, 2);
    let _ = a2.levels.fresh_args(5)?;
    let (qp1, _) = a2.finished(&[p_call])?.ok_or("expected poly question")?;
    assert_eq!(qp1.params, 2);
    Ok(())
}

#[test]
fn rejected_question_is_not_retried_at_higher_fuel() {
    let module = Module::default();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(1000);
    // Out-of-scope variable produces a definite kernel rejection, not `Error::Fuel`.
    let bad = Question {
        params: 0,
        sealed: false,
        ctx: vec![],
        terms: vec![k::Node::Var(3).expr()],
        holes: vec![],
    };
    assert!(matches!(a.answer(&module, bad.clone(), &[]), Answer::Rejected));
    a.levels.raise(100_000);
    let before = a.levels.fuel;
    assert!(matches!(a.answer(&module, bad, &[]), Answer::Rejected));
    assert_eq!(a.levels.fuel, before);
}

