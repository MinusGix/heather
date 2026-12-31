//! Declarations that call themselves.
//!
//! A `match` on a parameter that is the whole body gives its arms the results
//! at the parts, and a call on a part is that result. Where the `match` stands
//! elsewhere, the body is read once for each constructor of the parameter:
//!
//! ```heather
//! fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(k) }) }
//! // is read as
//! fn sum(n: Nat) → Nat { match n { Zero => Succ(0), Succ(k) => Succ(sum(k)) } }
//! ```
//!
//! So the call is on a part again, and `sum(Succ(k))` computes to `Succ(sum(k))`.
//! [Plan] says which way a declaration takes. The first is tried without one.
//!
//! If no call is on a part, a number can get smaller. [Module::with_measure]
//! tries a short list, each as if it had been written after `decreases`. A wrong
//! guess does no harm, since each call needs a proof. The order of the list is
//! fixed: another measure would give the function another value to unfold to.
use super::*;
use solve::Node::*;

/// How a declaration can call itself, other than in the arms of a `match` that
/// is its whole body.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Plan {
    /// On the parts of this parameter, with the body read for each constructor.
    Cases(usize),
}

/// The body is read for each constructor of a parameter.
pub(super) struct Cases {
    parameter: usize,
    /// The arms of each `match` on it, by their bodies, and whether some
    /// constructor led there.
    arms: Vec<(Index, bool)>,
}

/// Whether a value has the form that a pattern asks for.
enum Fit {
    Yes,
    No,
    /// That depends on this value.
    Open(E, E),
}

/// What a pattern asks for.
#[derive(Clone, Copy)]
enum Wanted {
    Pattern(s::PatId),
    /// The fields of `⟨a, b, …⟩` from this one on.
    Rest(s::PatId, usize),
    Number(u64),
}

/// A name for a value of this type.
type Named = (SymId, E, E);

impl Module {
    /// Elaborate a declaration. If a call of itself isn't on a part that is
    /// known to be one, try each other way to see that the recursion ends.
    pub(super) fn item(&mut self, ast: &s::Ast<'_>, root: s::DeclId, accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        let first = match self.item_guessing(ast, root, accept, scratch) {
            Err(e) if e.is_lost() => e,
            result => return result,
        };
        let plans = plans(ast, root);
        let next = self.plan.and_then(|old| plans.iter().position(|&p| p == old)).map_or(0, |i| i + 1);
        for &plan in &plans[next..] {
            self.plan = Some(plan);
            match self.item_guessing(ast, root, accept, scratch) {
                Err(e) if e.is_lost() => {}
                result => return result,
            }
        }
        self.plan = None;
        Err(first)
    }

    fn has_methods_on_lists(&self) -> bool { self.library("std::data::list::core", "List::len").is_some() }

    /// Look for a number that gets smaller, where none is written and the calls
    /// aren't on parts. [s::Ast::needs_measure] tells from the text which functions
    /// come with an equation. For any other, the number found is only named.
    #[cold]
    fn with_measure(
        &mut self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Option<Box<Error>>,
    ) -> Result<()> {
        let _phase = trace::phase_of("elab", "decreases");
        let theorem = matches!(ast[root].kind.item, Item::Theorem(..));
        let first = ast.needs_measure(root);
        let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &ast[root].kind.item else { return Err("expected a function".into()) };
        let params: Vec<_> = h.params.iter().filter(|p| !p.kind.generic && p.kind.mode != Mode::Inst).map(|p| p.kind.name).collect();
        let name = ast[h.name.kind].to_owned();
        self.dry = !theorem && first.is_none();
        let (mut tried, mut reason) = (vec![], None);
        let mut attempt = |this: &mut Self, ast: &mut Cow<'_, s::Ast<'_>>, m: &Measure| {
            let shown = m.shown(ast);
            match with_written(ast, &[(root, m)], |ast| this.elaborated(ast, root, accept, scratch)) {
                Err(e) if e.message.starts_with(decreases::NO_NUMBER) => Ok(false),
                Err(e) if e.message.starts_with(decreases::NOT_SMALLER) => {
                    tried.push(shown);
                    reason.get_or_insert(e);
                    Ok(true)
                }
                Err(e) if e.message == decreases::DRY => Err(Err(shown)),
                result => Err(Ok(result)),
            }
        };
        let in_list = self.has_methods_on_lists();
        let found = (|| {
            let mut numbers = vec![];
            for &p in &params {
                for m in [Measure::Length(p, in_list), Measure::Value(p)] {
                    if attempt(self, ast, &m)? { numbers.push(m); break }
                }
            }
            for m in pairs(&numbers).into_iter().chain(self.in_order(&numbers)) { attempt(self, ast, &m)?; }
            Ok(())
        })();
        self.dry = false;
        let written = match found {
            // The number does get smaller where the function is called, so what is wrong
            // now is something else, unless it is the call itself, or its name stands alone.
            Err(Ok(result)) if original.is_none() || !matches!(&result, Err(e)
                if e.message.ends_with("must be directly called") || e.message.starts_with("recursive call to")) => return result,
            Err(Err(shown)) => Some(shown),
            _ => None,
        };
        let mut e = match (original, first) {
            (Some(e), _) if e.message.contains(ITSELF) => e,
            (Some(mut e), _) => { e.message = unclear(&name, if theorem { "theorem" } else { "function" }); e }
            (None, first) => tactics::err(unclear(&name, "function") + &self.the_one_before(self.lookup(&name))).at(reason.as_ref().map(|e| e.span)
                .filter(|s| s.end > 0).or_else(|| first.map(|x| ast[x].span)).unwrap_or(ast[root].span)),
        };
        let advice = if let Some(shown) = written {
            let what = if shown.starts_with('(') { "A pair gets smaller at each call, compared from left to right" } else { "A number gets smaller at each call" };
            format!("{what}. Write it after the type: `decreases {shown}`")
        } else if let Some(last) = tried.pop() {
            if tried.is_empty() {
                let why = reason.as_ref().and_then(|e| e.message.split_once("`: ")).map_or("", |x| x.1);
                format!("`{last}` doesn't get smaller at each call ({why}). If another number does, write it after the type, as in `decreases {last}`")
            } else {
                let number = tried.iter().chain([&last]).rfind(|t| !t.starts_with('(')).unwrap_or(&last).clone();
                let others = tried.iter().map(|t| format!("`{t}`")).collect::<Vec<_>>().join(", ");
                format!("None of these gets smaller at each call: {others} and `{last}`. If another number does, write it after the type, as in `decreases {number}`")
            }
        } else { return Err(e) };
        e.message = e.message.replacen(ENDS, &advice, 1);
        Err(e)
    }

    /// The same for functions that call each other. Each of them can have
    /// another number.
    #[cold]
    fn with_measures(
        &mut self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId, ids: &[s::DeclId],
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        // The numbers that each member without `decreases` has.
        let (mut open, in_list) = (vec![], self.has_methods_on_lists());
        for &id in ids {
            if decreases::measure_for(ast, id).is_some() { continue }
            let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &ast[id].kind.item else { return Err("expected a function".into()) };
            let (name, at) = (ast[h.name.kind].to_owned(), h.name.span);
            let params: Vec<_> = h.params.iter().filter(|p| !p.kind.generic && p.kind.mode != Mode::Inst).map(|p| p.kind.name).collect();
            let mut numbers = vec![];
            for p in params {
                for m in [Measure::Length(p, in_list), Measure::Value(p)] {
                    let known = with_written(ast, &[(id, &m)], |ast| self.is_number(ast, id, scratch))?;
                    if known { numbers.push(m); break }
                }
            }
            if numbers.is_empty() {
                return Err(tactics::err(format!("`{name}` calls itself through the functions next to it, and no parameter of it is a number or has a size that could get smaller. \
                    Write a number after the type, as in `decreases n`")).at(at))
            }
            let pairs = pairs(&numbers);
            open.push((id, name, numbers, pairs));
        }
        // First the same choice for all, as they are often written alike.
        let mut tries: Vec<Vec<&Measure>> = vec![];
        let add = |tries: &mut Vec<_>, t: Vec<_>| if !tries.contains(&t) { tries.push(t) };
        let most = open.iter().map(|o| o.2.len()).max().unwrap_or(0);
        for k in 0..most { add(&mut tries, open.iter().map(|o| &o.2[k.min(o.2.len() - 1)]).collect()); }
        let mut mixed = vec![vec![]];
        for o in &open {
            mixed = mixed.into_iter().flat_map(|t: Vec<&Measure>| o.2.iter().map(move |m| [&t[..], &[m]].concat())).take(MEASURES).collect();
        }
        for t in mixed { add(&mut tries, t); }
        let most = open.iter().map(|o| o.3.len()).max().unwrap_or(0);
        for k in 0..most { add(&mut tries, open.iter().map(|o| o.3.get(k).unwrap_or(&o.2[0])).collect()); }
        // Pairs that are compared from left to right have a type of their own, so all need one.
        let ordered: Vec<_> = open.iter().map(|o| self.in_order(&o.2)).collect();
        let most = if open.len() < ids.len() { 0 } else { ordered.iter().map(Vec::len).min().unwrap_or(0) };
        for k in 0..most { add(&mut tries, ordered.iter().map(|o| &o[k]).collect()); }

        let mut reason: Option<(Box<Error>, String)> = None;
        for t in tries {
            let chosen: Vec<_> = open.iter().map(|o| o.0).zip(t.iter().copied()).collect();
            match with_written(ast, &chosen, |ast| self.elaborated(ast, root, accept, scratch)) {
                Err(e) if e.message.starts_with(decreases::NOT_SMALLER) => {
                    let shown = open.iter().zip(&t).map(|(o, m)| format!("`{}` for `{}`", m.shown(ast), o.1)).collect::<Vec<_>>().join(", ");
                    reason.get_or_insert((e, shown));
                }
                result => return result,
            }
        }
        let (mut e, shown) = reason.ok_or("no measure")?;
        let names = open.iter().map(|o| format!("`{}`", o.1)).collect::<Vec<_>>().join(", ");
        let why = e.message.trim_start_matches(decreases::NOT_SMALLER).trim_start_matches([':', ' ']);
        e.message = format!("nothing shows that the recursion of {names} ends, which are defined together. Write a number that gets smaller at each call \
            after the type of each, as in `decreases n`. With {shown} it fails {why}");
        Err(e)
    }

    /// The pairs of two numbers that are compared from left to right, if the
    /// library's order for that is there.
    fn in_order(&self, numbers: &[Measure]) -> Vec<Measure> {
        if !self.compares_pairs() { return vec![] }
        let pair = |a: &Measure, b: &Measure| Measure::Pair(a.clone().into(), b.clone().into());
        let two = |i: usize| numbers[i + 1..].iter().map(move |b| (&numbers[i], b));
        let forward = (0..numbers.len()).flat_map(two);
        let mut all: Vec<_> = forward.clone().map(|(a, b)| pair(a, b)).chain(forward.map(|(a, b)| pair(b, a))).collect();
        all.truncate(MEASURES);
        all
    }

    /// Whether the measure that is written for a member of a group is a number.
    fn is_number(&mut self, ast: &s::Ast<'_>, id: s::DeclId, scratch: &mut Scratch) -> Result<bool> {
        let warnings = self.warnings.get_mut().len();
        let result = match self.reads_measure(ast, id, scratch) {
            Ok(()) => Ok(true),
            Err(e) if e.message.starts_with(decreases::NO_NUMBER) => Ok(false),
            Err(e) => Err(e),
        };
        self.warnings.get_mut().truncate(warnings);
        result
    }

    /// Elaborate a declaration in each way in which its recursion can end.
    pub(super) fn elaborate(&mut self, ast: &mut Cow<'_, s::Ast<'_>>, root: s::DeclId, accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        if ast.needs_measure(root).is_some() { return self.with_measure(ast, root, accept, scratch, None) }
        if let Item::Mutual(ids) = &ast[root].kind.item && ast.is_recursion(root) && ids.iter().any(|&id| decreases::measure_for(ast, id).is_none()) {
            let ids = ids.clone();
            let warnings = self.warnings.get_mut().len();
            let failed = self.parameters_failed(ast, &ids);
            self.warnings.get_mut().truncate(warnings);
            if failed? { return Err("a parameter has an error".into()) }
            if ids.iter().all(|&id| decreases::measure_for(ast, id).is_none()) {
                match self.elaborated(ast, root, accept, scratch) {
                    Err(e) if e.message == decreases::NO_MEASURE => {}
                    result => return result,
                }
            }
            return self.with_measures(ast, root, &ids, accept, scratch)
        }
        self.elaborated(ast, root, accept, scratch).or_else(|e| {
            if !e.is_lost() || ast[root].kind.instance || decreases::measure_for(ast, root).is_some()
                || !matches!(ast[root].kind.item, Item::Fn(..) | Item::Theorem(..)) { return Err(e) }
            if Self::is_test(ast, root) {
                self.run_isolated(|m| m.with_measure(ast, root, &mut |_| {}, scratch, Some(e)))
            } else {
                self.with_measure(ast, root, accept, scratch, Some(e))
            }
        })
    }
}

impl Module {
    /// How to write another declaration with the name of the one being made.
    pub(super) fn the_one_before(&self, other: Option<u32>) -> String {
        // A file outside the project has a path that nobody can write.
        let home = other.and_then(|id| Some((id, self.origin(id).filter(|home| !home.starts_with("::"))?)));
        home.map_or(String::new(), |(id, home)| format!(". For the one that was there before, write `{home}::{}`", self.global_name(id)))
    }
}

/// The measures made of two numbers, most likely ones first.
fn pairs(numbers: &[Measure]) -> Vec<Measure> {
    let two = |f: fn(Box<Measure>, Box<Measure>) -> Measure, both: bool| {
        let mut found = vec![];
        for (i, a) in numbers.iter().enumerate() {
            for (j, b) in numbers.iter().enumerate() {
                if i < j || i > j && both { found.push(f(b.clone().into(), a.clone().into())) }
            }
        }
        found
    };
    let mut all = [two(Measure::Distance, true), two(Measure::Past, true), two(|a, b| Measure::Sum(b, a), false)].concat();
    all.truncate(MEASURES);
    all
}

/// Do something while these measures are in the syntax, as if they were in the file.
fn with_written<T>(ast: &mut Cow<'_, s::Ast<'_>>, chosen: &[(s::DeclId, &Measure)], run: impl FnOnce(&s::Ast<'_>) -> T) -> T {
    let kept = (ast.exprs.len(), ast.symbols.len(), ast.syntax.len());
    let tree = ast.to_mut();
    for &(id, m) in chosen {
        let x = m.write(tree);
        tree.syntax.push(s::Surface::Decreases(id, x));
    }
    let result = run(ast);
    let tree = ast.to_mut();
    tree.exprs.truncate(kept.0);
    tree.symbols.truncate(kept.1);
    tree.syntax.truncate(kept.2);
    result
}

/// At most this many measures of two parameters are tried.
const MEASURES: usize = 18;

const ITSELF: &str = " that is being declared here";
const ENDS: &str = "It does if each call is on a part of a parameter, as `k` in `match n { Succ(k) => … }`, or if a number gets smaller. \
    Write that number after the type, as in `decreases n`";
/// The errors about a call that isn't on a part of the parameter.
const LOST: [&str; 4] = [NOT_A_PART, "expected structural argument", "changed recursive parameter", "fixed recursive parameter depends on accumulator"];

/// What to say about a call of a declaration that isn't known to end.
pub(super) fn unclear(name: &str, what: &str) -> String {
    format!("`{name}` is the {what}{ITSELF}, and nothing shows that the recursion ends. {ENDS}")
}

impl Error {
    /// Whether a declaration calls itself and this doesn't seem to end.
    pub(super) fn is_lost(&self) -> bool {
        !self.resource && (LOST.contains(&&*self.message) || self.message.contains(ITSELF) || self.message.starts_with(decreases::NOT_SMALLER))
    }
}

/// A number that can get smaller in a recursion, or two of them.
#[derive(Clone, PartialEq)]
enum Measure {
    Value(s::Name),
    /// Whether it is `List::len`, which was `len`.
    Length(s::Name, bool),
    /// `n - i`, for one that counts up to `n`, and `n + 1 - i`.
    Distance(Box<Measure>, Box<Measure>),
    Past(Box<Measure>, Box<Measure>),
    Sum(Box<Measure>, Box<Measure>),
    /// `(a, b)`, compared from left to right.
    Pair(Box<Measure>, Box<Measure>),
}

impl Measure {
    fn shown(&self, ast: &s::Ast<'_>) -> String {
        match self {
            Self::Value(p) => ast[p.kind].to_owned(),
            Self::Length(p, true) => format!("{}.len()", ast[p.kind]),
            Self::Length(p, false) => format!("len({})", ast[p.kind]),
            Self::Distance(a, b) => format!("{} - {}", a.shown(ast), b.shown(ast)),
            Self::Past(a, b) => format!("{} + 1 - {}", a.shown(ast), b.shown(ast)),
            Self::Sum(a, b) => format!("{} + {}", a.shown(ast), b.shown(ast)),
            Self::Pair(a, b) => format!("({}, {})", a.shown(ast), b.shown(ast)),
        }
    }

    /// Add this to the syntax, as if it were in the file.
    fn write(&self, ast: &mut s::Ast<'_>) -> Index {
        let (span, kind) = match self {
            Self::Value(p) => (p.span, X::Path(vec![*p])),
            Self::Length(p, in_list) => {
                let path = ["List", "len"][usize::from(!in_list)..].iter().map(|part| {
                    ast.symbols.push(part);
                    s::Node { span: p.span, kind: SymId(ast.symbols.len() as u32 - 1) }
                }).collect();
                let head = bounds::push(ast, p.span, X::Path(path));
                let value = Self::Value(*p).write(ast);
                (p.span, X::Call(head, vec![s::Node { span: p.span, kind: s::Arg { name: None, value } }]))
            }
            Self::Pair(a, b) => {
                let parts = vec![a.write(ast), b.write(ast)];
                (ast[parts[0]].span, X::Tuple(parts))
            }
            Self::Distance(a, b) | Self::Past(a, b) | Self::Sum(a, b) => {
                let (mut x, y) = (a.write(ast), b.write(ast));
                let span = ast[x].span;
                if let Self::Past(..) = self {
                    let one = SymId(ast.symbols.len() as u32);
                    ast.symbols.push("1");
                    let one = bounds::push(ast, span, X::Nat(one));
                    x = bounds::push(ast, span, X::Binary(Binary::Add, x, one));
                }
                (span, X::Binary(if let Self::Sum(..) = self { Binary::Add } else { Binary::Sub }, x, y))
            }
        };
        bounds::push(ast, span, kind)
    }
}

/// The ways that are worth a try.
fn plans(ast: &s::Ast<'_>, root: s::DeclId) -> Vec<Plan> {
    let (Item::Fn(h, _, body) | Item::Theorem(h, _, body)) = &ast[root].kind.item else { return vec![] };
    if ast[root].kind.instance || decreases::measure_for(ast, root).is_some() || h.params.iter().any(|p| p.kind.mode == Mode::Mut) { return vec![] }
    let mut matched = heather_k1::hash::HashSet::default();
    let mut add = |x| if let Some(name) = variable(ast, x) { matched.insert(name); };
    for node in inside(ast, *body) {
        let X::Match(x, ..) = node.kind else { continue };
        match &ast[strip_wrappers(ast, x)].kind {
            X::Tuple(xs) => xs.iter().for_each(|&x| add(x)),
            _ => add(x),
        }
    }
    (0..h.params.len()).filter(|&i| matched.contains(&h.params[i].kind.name.kind)).map(Plan::Cases).collect()
}

/// An expression with everything in it. The parser adds the parts first.
pub(super) fn inside<'s>(ast: &'s s::Ast<'_>, whole: Index) -> &'s [s::Node<X>] {
    let end = whole.0 as usize;
    let from = ast[whole].span.start;
    let count = ast.exprs[..end].iter().rev().take_while(|x| x.span.start >= from).count();
    &ast.exprs[end - count..=end]
}

fn variable(ast: &s::Ast<'_>, x: Index) -> Option<SymId> {
    match &ast[strip_wrappers(ast, x)].kind { X::Path(path) if let [name] = path.as_slice() => Some(name.kind), _ => None }
}

impl Elab<'_, '_> {
    /// The body for each constructor of a parameter.
    pub(super) fn by_cases(&mut self, parameter: usize, body: Index, goal: E) -> Result<E> {
        self.cases = Some(Cases { parameter, arms: vec![] });
        let x = self.each_case(parameter, body, Some(goal), goal, 0)?;
        let Cases { arms, .. } = self.cases.take().unwrap();
        if let Some(&(arm, _)) = arms.iter().find(|a| !a.1) {
            return Err(Box::<Error>::from("duplicate arm or unreachable pattern").at(self.ast[arm].span))
        }
        Ok(x)
    }

    /// Elaborate `i` for each constructor of the variable at this position.
    fn each_case(&mut self, pos: usize, i: Index, expected: Option<E>, goal: E, d: usize) -> Result<E> {
        let lift = (self.ctx.len() - pos) as u32;
        let x = (self.a.put(Var(lift - 1))?, self.a.shift(self.ctx[pos].1, lift)?);
        let arm = [s::Node { span: self.ast[i].span, kind: s::Arm { pat: s::PatId::WILD, ih: None, body: i } }];
        self.several_variables(i, &[x], (None, false), &arm, expected, goal, d)
    }

    /// A `match` on the parameter whose constructor is known here. Only the arm
    /// for that one is elaborated. `None` leaves it to the usual way.
    pub(super) fn known_case(&mut self, i: Index, expected: Option<E>, d: usize) -> Result<Option<(E, E)>> {
        let Some(Cases { parameter, .. }) = self.cases else { return Ok(None) };
        let ast = self.ast;
        let X::Match(scrutinee, _, None, arms) = &ast[i].kind else { return Ok(None) };
        if arms.iter().any(|a| a.kind.ih.is_some()) || self.ends.iter().any(|e| e.0 == i) { return Ok(None) }
        let whole = strip_wrappers(ast, *scrutinee);
        let several = match &ast[whole].kind { X::Tuple(xs) => Some(xs.as_slice()), _ => None };
        let parts = several.unwrap_or(std::slice::from_ref(&whole));
        if parts.iter().any(|&x| variable(ast, x).is_none()) { return Ok(None) }
        let values = parts.iter().map(|&x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
        let known = self.standing(0)?;
        let (now, _) = self.at_position(parameter)?;
        let mut current = vec![];
        for (x, ty) in values {
            // What the splits found since a name was given to it.
            let mut x = self.a.zonk(x)?;
            for k in &known {
                let var = self.a.put(Var((self.ctx.len() - 1 - k.pos) as u32))?;
                let rest = self.a.abstract_vars(x, &[var])?;
                x = self.a.sub(rest, k.value)?;
            }
            current.push((x, ty));
        }
        let mut found = false;
        for &(x, _) in &current { found = found || self.a.alike(x, now)?; }
        if !found { return Ok(None) }
        for arm in arms {
            let state = &mut self.cases.as_mut().unwrap().arms;
            if !state.iter().any(|a| a.0 == arm.kind.body) { state.push((arm.kind.body, false)); }
        }
        for arm in arms {
            let mut wanted = vec![];
            match &ast[arm.kind.pat].kind {
                Pattern::Wild => {}
                Pattern::Tuple(ps) if several.is_some() => {
                    ensure(ps.len() == parts.len(), "pattern arity")?;
                    wanted.extend(ps.iter().map(|&p| Wanted::Pattern(p)).zip(current.iter().copied()));
                }
                _ if several.is_some() => return Err("expected a pattern for each value".into()),
                _ => wanted.push((Wanted::Pattern(arm.kind.pat), current[0])),
            }
            let mut names = vec![];
            match self.all_fit(wanted, &mut names, d)? {
                Fit::No => {}
                Fit::Open(x, _) => {
                    let Var(at) = self.a.get(x) else { return Ok(None) };
                    let goal = self.match_goal(expected)?;
                    let x = self.each_case(self.ctx.len() - 1 - at as usize, i, expected, goal, d)?;
                    return Ok(Some((x, self.a.zonk(goal)?)))
                }
                Fit::Yes => {
                    let body = arm.kind.body;
                    self.cases.as_mut().unwrap().arms.iter_mut().find(|a| a.0 == body).unwrap().1 = true;
                    if let Some(name) = ast.equation(i) {
                        let (x, ty) = current[0];
                        names.push((name.kind, self.a.put(Refl(ty, x))?, self.a.put(Id(ty, x, x))?));
                    }
                    // A later split can say more about the parameter than an
                    // earlier one did.
                    if let Some(name) = self.function.map(|(h, _)| h.params[parameter].kind.name.kind)
                        && parts.iter().any(|&x| variable(ast, x) == Some(name)) && !names.iter().any(|n| n.0 == name)
                    {
                        let (x, ty) = self.at_position(parameter)?;
                        names.insert(0, (name, x, ty));
                    }
                    return self.in_arm(body, names, expected, d).map(Some)
                }
            }
        }
        Err(MISSING.into())
    }

    /// The body of an arm, where its pattern gives names to values.
    fn in_arm(&mut self, body: Index, names: Vec<Named>, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let lets = self.lets.len();
        let mut fields = vec![];
        for (name, x, ty) in names {
            // A part that has no name yet takes this one, also in messages.
            if let Var(i) = self.a.get(x) && let pos = self.ctx.len() - 1 - i as usize && self.ctx[pos].0.is_none() {
                self.ctx[pos].0 = Some(name);
                fields.push((pos, name));
            } else {
                self.lets.push((Some(name), self.ctx.len(), x, ty));
            }
        }
        let found = match expected {
            Some(goal) => self.arm_body(body, goal, d).map(|x| (x, goal)),
            None => self.infer(body, d),
        };
        self.lets.truncate(lets);
        for (pos, name) in fields {
            if found.is_ok() && !self.a.parts.iter().any(|p| p.0 == pos) { self.a.parts.push((pos, name)); }
            self.ctx[pos].0 = None;
        }
        found
    }

    fn all_fit(&mut self, wanted: Vec<(Wanted, (E, E))>, names: &mut Vec<Named>, d: usize) -> Result<Fit> {
        let mut open = None;
        for (pattern, value) in wanted {
            match self.matches(pattern, value, names, d)? {
                Fit::Yes => {}
                Fit::No => return Ok(Fit::No),
                Fit::Open(x, ty) => { open.get_or_insert((x, ty)); }
            }
        }
        Ok(open.map_or(Fit::Yes, |(x, ty)| Fit::Open(x, ty)))
    }

    fn matches(&mut self, wanted: Wanted, (x, ty): (E, E), names: &mut Vec<Named>, d: usize) -> Result<Fit> {
        self.a.tick(d)?;
        let ast = self.ast;
        if let Wanted::Pattern(p) = wanted {
            match &ast[p].kind {
                Pattern::Wild | Pattern::Rest => return Ok(Fit::Yes),
                Pattern::Path(path, None) if let [name] = path.as_slice() && !self.field_constructor(ty, ast[name.kind], d)? => {
                    names.push((name.kind, x, ty));
                    return Ok(Fit::Yes)
                }
                Pattern::Nat(n) => return self.matches(Wanted::Number(natural(ast[*n])?), (x, ty), names, d),
                _ => {}
            }
        }
        if let Wanted::Pattern(p) = wanted { self.order_parts(p, ty)?; }
        let ty = self.a.whnf(self.module, ty, d)?;
        if let Wanted::Pattern(p) | Wanted::Rest(p, _) = wanted { self.fits_type(p, ty).map_err(|e| e.at(ast[p].span))?; }
        let Some((ctor, labels, fields)) = self.built(x, ty)? else { return Ok(Fit::Open(x, ty)) };
        let wanted = match wanted {
            Wanted::Number(0) => return Ok(if ctor == "Zero" { Fit::Yes } else { Fit::No }),
            Wanted::Number(_) if ctor == "Zero" => return Ok(Fit::No),
            Wanted::Number(n) => vec![Wanted::Number(n - 1)],
            Wanted::Rest(p, from) => self.each_field(p, from, fields.len())?,
            Wanted::Pattern(p) => match &ast[p].kind {
                Pattern::Tuple(_) => self.each_field(p, 0, fields.len())?,
                Pattern::Path(path, ps) => {
                    let name = ast[path.last().unwrap().kind];
                    // With one constructor, the name can be that of the type.
                    if name != ctor && self.constructors(ty) != Some(1) { return Ok(Fit::No) }
                    let ps = match ps {
                        Some(ps) if self.by_name(ps) => self.in_order((&ctor, &labels), fields.len(), ps)?,
                        ps => ps.clone().unwrap_or_default(),
                    };
                    ensure(ps.len() == fields.len(), "pattern arity")?;
                    ps.into_iter().map(Wanted::Pattern).collect()
                }
                _ => return Err("pattern".into()),
            },
        };
        self.all_fit(wanted.into_iter().zip(fields).collect(), names, d)
    }

    /// What `⟨a, b, …⟩` asks of each field. The last one takes what is left over.
    fn each_field(&self, p: s::PatId, from: usize, fields: usize) -> Result<Vec<Wanted>> {
        let Pattern::Tuple(ps) = &self.ast[p].kind else { return Err("pattern".into()) };
        let ps = self.ordered.get(&p).map_or(&ps[..], |parts| parts);
        let given = ps.len() - from;
        ensure(given >= fields && fields > 0 || given == fields, "pattern arity")?;
        let one = |i: usize| Wanted::Pattern(ps[from + i]);
        if given == fields { return Ok((0..fields).map(one).collect()) }
        Ok((0..fields - 1).map(one).chain([Wanted::Rest(p, from + fields - 1)]).collect())
    }
}
