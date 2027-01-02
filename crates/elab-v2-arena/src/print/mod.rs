//!
//! The printer never computes: it shows the term it is given. Surface forms
//! come back as they were written where the term says which form it was, and
//! anything else is shown as a plain call. `tests/read_back.rs` in the module
//! driver elaborates the text of every library statement again and compares.
//!
//! Hidden arguments stay hidden only where the text around them determines
//! them. So each term is printed either for a place that knows its type
//! (`known`), or for one that has to infer it from the text.

mod expr;
mod notation;
mod format_str;

use super::*;
use heather_k1::hash::HashSet;
use std::rc::Rc;

/// How long a printed term may get. Beyond it, inner parts become `…`.
pub(crate) const LENGTH: usize = 400;
/// What analysing one term may cost, apart from the declaration's own budget.
pub(crate) const FUEL: usize = 1 << 22;

pub(crate) const BOUND: &str = "$bound of ";
/// How the type of a parameter `x: impl Order` starts, which has no other name.
pub(crate) const OPAQUE: &str = "impl ";

/// Whether a goal can leave this out of its context, since `x: impl Order` says it.
pub(crate) fn said_by_impl(name: &str) -> bool { name.strip_prefix(BOUND).unwrap_or(name).starts_with(OPAQUE) }

/// `A: Order` or `impl Order`, where one of them can be written for a type.
pub(crate) fn with_bound(ty: &str, bound: &str) -> String {
    if ty.starts_with(OPAQUE) { format!("{OPAQUE}{bound}") } else { format!("{ty}: {bound}") }
}

pub(crate) fn mismatched([expected, found]: [String; 2]) -> String {
    let mut text = format!("type mismatch\nexpected: {expected}\n   found: {found}");
    if expected == found && let Some(bound) = expected.strip_prefix(OPAQUE) {
        text += &format!("\neach `impl` is a type of its own. If both are the same type, give it a name, as in `<A: {bound}>`");
    }
    text
}

// Binding powers, as in the parser.
pub(crate) const ARROW: u8 = 1;
pub(crate) const IFF: u8 = 2;
pub(crate) const NOT: u8 = 4;
pub(crate) const COMPARE: u8 = 5;
pub(crate) const PREFIX: u8 = 13;
pub(crate) const UPDATE: u8 = 14;
pub(crate) const ATOM: u8 = 15;
/// A list where something else is expected that is made from one.
pub(crate) const LITERAL: &str = "[…]";

/// The power of an operator, and those of its operands.
pub(crate) fn powers(op: &str) -> (u8, u8, u8) {
    let own = match op {
        "↔" => return (2, 2, 3),
        "∨" => return (3, 4, 3),
        "∧" => return (4, 5, 4),
        "||" => 3,
        "&&" => 4,
        "|" => 6,
        "&" => 8,
        "<<" | ">>" => 9,
        "+" | "-" | declared::DIAMOND => 10,
        "*" | "/" | "%" => 11,
        // `-x ^ 2` is `-(x ^ 2)`.
        "^" => return (12, PREFIX + 1, 12),
        "⊕" => 7,
        "∪" => 10,
        "∩" | "∖" => 11,
        "≫" | "∘" => return (12, PREFIX, PREFIX),
        // `A × B × C` is `A × (B × C)`.
        "×" => return (11, 12, 11),
        // `a ++ b ++ c` is `a ++ (b ++ c)`.
        "++" => return (10, 11, 10),
        _ => return (COMPARE, COMPARE + 1, COMPARE + 1),
    };
    (own, own, own + 1)
}

pub(crate) const LINKED: [&str; 18] = ["+", "-", "*", "/", "%", "<", "<=", "==", "!", "&&", "||", "≫", "∘", "&", "|", "⊕", "<<", ">>"];

impl Module {
    /// The operator that stands for a function on `Nat`.
    pub(crate) fn arith_op(&self, id: u32) -> Option<&'static str> {
        let ops = self.operations()?;
        ops.iter().position(|&op| op == id).map(|i| ["+", "*", "<=", "<"][i])
    }

    /// The operator that a function only gives a name to, as `mul` does with
    /// `fn mul(a, b: Nat) → Nat { a * b }`. A term has the operator then, so that
    /// `mul(a, b)` and `a * b` are one to whatever looks for terms.
    pub(crate) fn operator_named(&self, id: u32) -> Option<u32> {
        use k1_arena::Tag as T;
        let db = self.db.borrow();
        let pair = |x, tag| db.view(x).filter(|n| n.tag == tag).and_then(|n| { let mut kids = n.children(); Some((kids.next()?, kids.next()?)) });
        let mut body = (*self.definitions.get(id as usize)?)?;
        for _ in 0..2 { body = pair(body, T::Lam)?.1; }
        for i in 0..2 {
            let (f, x) = pair(body, T::App)?;
            if !db.view(x).is_some_and(|n| n.tag == T::Var && n.operands[0] == i) { return None }
            body = f;
        }
        let op = db.view(body).filter(|n| n.tag == T::Const)?.operands[0];
        self.arith_op(op).map(|_| op)
    }

    pub(crate) fn kernel_term(&self, t: &k::Expr, params: u16, ast: Option<&s::Ast<'_>>, names: Vec<String>, itself: Option<Itself>) -> String {
        let mut a = Arena::default();
        a.reset();
        a.itself = itself;
        a.levels.assume(params);
        let Ok(t) = a.proof(self, t, &mut HashMap::default(), 0) else { return "…".into() };
        Printer::new(self, &mut a, ast, names).show(t, LENGTH)
    }
}

/// The notation shared by the terms of one diagnostic. Its terms belong
/// to the temporary arena of `format_batch`, never to the next message.
#[derive(Default)]
pub(super) struct Message {
    meanings: Option<Rc<HashMap<u32, Vec<Meaning>>>>,
    shows: Option<Rc<Vec<Meaning>>>,
}

impl Elab<'_, '_> {
    /// The beginning of a term, on one line. What waited can be from deeper in
    /// than where we are now, and those variables have no names any more.
    pub(crate) fn a_line(&mut self, t: E, depth: usize) -> String {
        let known = depth.min(self.ctx.len());
        let mut names = self.context_names(known);
        names.extend((known..depth).map(|i| format!("@{}", depth - 1 - i)));
        let text = self.format_in(t, names, known, LENGTH);
        let mut line = text.split_whitespace().collect::<Vec<_>>().join(" ");
        if let Some((i, _)) = line.char_indices().nth(200) { line.truncate(i); line.push('…'); }
        line
    }
    /// A term over the first `depth` entries of the context.
    pub(crate) fn format_local(&mut self, t: E, depth: usize) -> String {
        let names = self.context_names(depth);
        self.format_in(t, names, depth, LENGTH)
    }

    /// The same, after the steps that are plain to see.
    pub(crate) fn format_plain(&mut self, t: E, depth: usize) -> String {
        self.format_batch(|el, msg| el.plain_in_message(msg, t, depth))
    }

    /// A term whose type is plain, so that a numeral can stand for itself.
    pub(crate) fn format_number(&mut self, t: E) -> String {
        let names = self.context_names(self.ctx.len());
        let t = self.a.zonk(t).unwrap_or(t);
        Printer::new(self.module, self.a, Some(self.ast), names).show_as(t, LENGTH, true)
    }

    /// The same, with these names for the context, innermost last.
    /// A test is shown as in the source, also where it is an argument: `rank(n < 5)`.
    pub(crate) fn format_named(&mut self, t: E, names: Vec<String>, length: usize) -> String { self.format_with(t, names, 0, length, true) }

    /// The first `known` of the names are those of the context.
    pub(crate) fn format_in(&mut self, t: E, names: Vec<String>, known: usize, length: usize) -> String { self.format_with(t, names, known, length, false) }

    pub(crate) fn format_with(&mut self, t: E, names: Vec<String>, known: usize, length: usize, tests: bool) -> String {
        self.format_batch(|el, msg| el.show_in_message(msg, t, names, known, length, tests))
    }

    pub(super) fn format_batch<T>(&mut self, write: impl FnOnce(&mut Self, &mut Message) -> T) -> T {
        let outer = self.a.aside();
        let out = write(self, &mut Message::default());
        self.a.end_aside(outer);
        out
    }

    pub(super) fn local_in_message(&mut self, msg: &mut Message, t: E, depth: usize) -> String {
        self.show_in_message(msg, t, self.context_names(depth), depth, LENGTH, false)
    }

    pub(super) fn plain_in_message(&mut self, msg: &mut Message, t: E, depth: usize) -> String {
        self.a.levels.fuel = FUEL;
        let t = self.a.stated(self.module, t, 0).and_then(|t| self.a.plain(self.module, t, 0)).unwrap_or(t);
        self.local_in_message(msg, t, depth)
    }

    fn show_in_message(&mut self, msg: &mut Message, t: E, names: Vec<String>, known: usize, length: usize, tests: bool) -> String {
        // Each term gets its own scope and printing budget. Looking up the
        // operator and Show instances is independent of that scope.
        self.a.levels.fuel = FUEL;
        let t = self.a.zonk(t).unwrap_or(t);
        let t = self.a.beta_inside(t, &mut HashMap::default(), 0).unwrap_or(t);
        let types = self.ctx.iter().take(known).map(|x| x.1).enumerate().collect();
        let signs = self.signs_shown();
        let mut printer = Printer::new(self.module, self.a, Some(self.ast), names);
        (printer.message, printer.types, printer.signs, printer.tests) = (true, types, signs, tests);
        (printer.meanings, printer.shows) = (msg.meanings.take(), msg.shows.take());
        let out = printer.show(t, length);
        (msg.meanings, msg.shows) = (printer.meanings, printer.shows);
        out
    }

    /// The sign of a relation, given as a function of two values.
    pub(crate) fn format_sign(&mut self, relation: E) -> Option<String> {
        let relation = self.a.zonk(relation).ok()?;
        let depth = self.ctx.len();
        let names = self.context_names(depth);
        let types = self.ctx.iter().map(|x| x.1).enumerate().collect();
        let mut printer = Printer::new(self.module, self.a, Some(self.ast), names);
        (printer.message, printer.types, printer.left, printer.max) = (true, types, LENGTH, k::nesting::limit());
        printer.sign(relation).map(|sign| if sign == "==" { "=".into() } else { sign })
    }

    /// Where the context has the parameters that have a symbol.
    pub(crate) fn signs_shown(&self) -> HashMap<usize, &'static str> {
        self.signs.iter().filter_map(|&(sign, at)| {
            let name = self.ctx.get(at)?.0?;
            Some((self.ctx.len() - 1 - self.local(name)?.0, sign))
        }).collect()
    }

    /// Two terms that differ. Where their texts don't, a hidden argument does,
    /// so they are printed with all of them.
    pub(crate) fn format_both(&mut self, x: E, y: E) -> [String; 2] {
        let depth = self.ctx.len();
        let mut texts = [x, y].map(|t| self.format_local(t, depth));
        let names = self.context_names(depth);
        // `p(n)` beside `n = 3` would look like a value.
        let in_full = [x, y].map(|t| {
            let t = self.a.zonk(t).unwrap_or(t);
            let mut printer = Printer::new(self.module, self.a, Some(self.ast), names.clone());
            printer.test(t)?;
            printer.in_full = true;
            Some(printer.show(t, LENGTH))
        });
        match in_full { [Some(x), None] => texts[0] = x, [None, Some(y)] => texts[1] = y, _ => {} }
        if texts[0] != texts[1] { return texts }
        [x, y].map(|t| {
            let t = self.a.zonk(t).unwrap_or(t);
            let mut printer = Printer::new(self.module, self.a, Some(self.ast), names.clone());
            printer.full = true;
            printer.show(t, 2 * LENGTH)
        })
    }

    /// The same for a term of the tactics, which keep their own.
    pub(crate) fn tactic_term(&self, t: &k::Expr) -> String {
        self.module.kernel_term(t, self.a.levels.tactic_params(), Some(self.ast), self.context_names(self.ctx.len()), self.a.itself.clone())
    }

    // A name that a later one hides can't be written, so it is marked.
    pub(crate) fn context_names(&self, depth: usize) -> Vec<String> {
        let ctx = &self.ctx[..];
        ctx[..depth].iter().enumerate().map(|(i, &(name, _))| match name.map(|n| (n, self.ast[n])) {
            // An unnamed bound is reached through the type it is on.
            Some((_, "$bound")) if let (_, args) = self.a.head_args(ctx[i].1) && let Some(&x) = args.first() && let Var(of) = self.a.get(x)
                && let Some((Some(n), _)) = ctx[..i].iter().rev().nth(of as usize) => format!("{BOUND}{}", self.ast[*n]),
            None => match self.starts.iter().rev().find(|s| s.0 == i) {
                Some(&(_, n)) => self.ast[n].to_owned(),
                None if let Some(at) = self.points.iter().position(|&p| p == i) => {
                    let free = |x: &&str| !ctx.iter().any(|c| c.0.is_some_and(|n| *self.ast[n] == **x));
                    ["x", "y", "z", "u", "v", "w"].into_iter().filter(free).nth(at).map_or_else(|| format!("@{}", depth - 1 - i), str::to_owned)
                }
                None if self.results.contains(&i) => kept::RESULT.into(),
                None => format!("@{}", depth - 1 - i),
            },
            Some((_, "_")) => "_".into(),
            Some((n, text)) => {
                let later = ctx[i + 1..].iter().filter(|x| x.0 == Some(n)).count() + self.visible(n).is_some() as usize;
                format!("{text}{}", "✝".repeat(later))
            }
        }).collect()
    }
}

/// Parameters of a declaration, each type under the ones before it.
pub(crate) struct Signature {
    pub(crate) domains: Vec<E>,
    pub(crate) result: E,
    /// Which of its universes each of these types gives, and which all do.
    pub(crate) levels: (Vec<u64>, u64),
}

/// Which arguments to write.
pub(crate) enum Shown {
    /// These, and whether the text around each one gives its type.
    Some(Vec<(usize, bool)>),
    /// The first few in angle brackets, then these.
    Angles(usize, Vec<(usize, bool)>),
    /// All of them, as `@f(..)`.
    All,
}

/// What an instance says that an operator, a count or `xs[i]` is, as a term
/// over the parameters of the instance and then the operands.
pub(crate) struct Meaning {
    pub(crate) symbol: &'static str,
    pub(crate) arity: u16,
    pub(crate) params: usize,
    pub(crate) operands: usize,
    pub(crate) term: E,
}

pub(crate) struct Printer<'a> {
    pub(crate) m: &'a Module,
    pub(crate) a: &'a mut Arena,
    pub(crate) ast: Option<&'a s::Ast<'a>>,
    /// Names of the variables in scope, innermost last.
    pub(crate) scope: Vec<String>,
    /// The types of those where they are known, by their place there.
    pub(crate) types: HashMap<usize, E>,
    /// The symbols of parameters, by their place there.
    pub(crate) signs: HashMap<usize, &'static str>,
    pub(crate) signatures: HashMap<u32, Rc<Signature>>,
    pub(crate) names: HashMap<u32, Option<Rc<str>>>,
    pub(crate) decide: Option<Option<u32>>,
    /// The functions that the instances of `Show` have, those that say most first.
    pub(crate) shows: Option<Rc<Vec<Meaning>>>,
    /// Under the function that each of them calls.
    pub(crate) meanings: Option<Rc<HashMap<u32, Vec<Meaning>>>>,
    pub(crate) left: usize,
    pub(crate) deep: usize,
    pub(crate) max: usize,
    /// Show the hidden arguments too.
    pub(crate) full: bool,
    /// For a message: `f * g` for `λ x => f(x) * g(x)`.
    pub(crate) message: bool,
    /// Show `leb(Succ(n), 5)` as `n < 5`, everywhere.
    pub(crate) tests: bool,
    /// The places in `scope` of what an `if h: …` has named.
    pub(crate) tested: Vec<usize>,
    /// For a text that says the same when it is read again.
    pub(crate) statement: bool,
    /// The next term stands where nothing says that it is a proposition, so
    /// `p(a) = true` can't be written `p(a)`.
    pub(crate) in_full: bool,
    /// What [Printer::matches_part] found for `at.fst` and `at.snd`, with the types of the
    /// two and the place of `at`.
    pub(crate) halves: Vec<(usize, usize, [E; 2], E)>,
    /// Universe parameters bound by [Printer::matches_part] for the current pattern.
    pub(crate) level_found: Vec<Option<k::LevelExpr>>,
    /// Compound pattern level checks deferred until matching finishes.
    pub(crate) level_checks: Vec<(k::LevelExpr, k::LevelExpr)>,
    /// Unnamed proofs bound by `∀ x < n, …`, each with its scope slot and whether
    /// it appeared outside a direct call argument position.
    pub(crate) unnamed_proofs: Vec<(usize, bool)>,
}


/// The functions being defined by a measure, with how many parameters each has.
#[derive(Clone)]
pub(crate) struct Itself {
    pub names: Vec<(String, usize)>,
    /// They have one callback if they call each other. It takes the arguments of
    /// one of them in a constructor, and this is the first.
    pub together: Option<u32>,
}

impl Itself {
    /// A call as it is in the text, without the proof that a number gets smaller.
    pub(crate) fn written(&self, a: &Arena, head: &str, args: &[E]) -> Option<(String, Vec<E>)> {
        let &(ref name, arity) = self.names.iter().find(|n| n.0 == head)?;
        let Some(first) = self.together else { return (args.len() == arity + 1).then(|| (name.clone(), args[..arity].to_vec())) };
        // Without a measure there is no proof.
        let (&[w] | &[w, _]) = args else { return None };
        let (Global(ctor, _), given) = a.head_args(w) else { return None };
        let &(ref name, arity) = self.names.get(ctor.checked_sub(first)? as usize)?;
        (given.len() == arity).then(|| (name.clone(), given))
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    fn load(src: &str) -> Module {
        let ast = s::parse_file(src);
        let mut module = Module::default();
        module.extend(&ast).unwrap();
        module
    }

    fn ctor(m: &Module, name: &str) -> u32 {
        let family = m.lookup(name).unwrap_or_else(|| panic!("missing family {name}"));
        m.families[&family].constructor().unwrap()
    }

    fn proj(m: &Module, owner: &str, field: &str) -> u32 {
        let family = m.lookup(owner).unwrap_or_else(|| panic!("missing family {owner}"));
        let f = &m.families[&family];
        let i = f.projections.iter().position(|p| p == field).unwrap_or_else(|| panic!("missing field {owner}::{field}"));
        family + if f.co { 1 } else { 2 } + i as u32
    }

    #[test]
    fn matches_part_checks_squash_recover_proposition() {
        let m = load("
            axiom P: Sort;
            axiom Q: Sort;
            axiom Decide(A: Sort): Sort;
            axiom dp1: Decide(P);
            axiom dp2: Decide(P);
            axiom dq: Decide(Q);
            axiom hp: Squash(P);
            axiom hq: Squash(Q);
            namespace Squash {
                axiom recover(A: Sort, d: Decide(A), h: Squash(A)): A;
            }
        ");
        let mut a = Arena::default();
        a.reset();
        let recover = a.put(Global(m.lookup("Squash::recover").unwrap(), 0)).unwrap();
        let p = a.put(Global(m.lookup("P").unwrap(), 0)).unwrap();
        let q = a.put(Global(m.lookup("Q").unwrap(), 0)).unwrap();
        let dp1 = a.put(Global(m.lookup("dp1").unwrap(), 0)).unwrap();
        let dp2 = a.put(Global(m.lookup("dp2").unwrap(), 0)).unwrap();
        let dq = a.put(Global(m.lookup("dq").unwrap(), 0)).unwrap();
        let hp = a.put(Global(m.lookup("hp").unwrap(), 0)).unwrap();
        let hq = a.put(Global(m.lookup("hq").unwrap(), 0)).unwrap();

        let rec_p1 = a.apply(recover, &[p, dp1, hp]).unwrap();
        let rec_p2 = a.apply(recover, &[p, dp2, hq]).unwrap();
        let rec_q = a.apply(recover, &[q, dq, hq]).unwrap();
        let mut printer = Printer::new(&m, &mut a, None, vec![]);

        // Sanity-check that `recovered()` actually fires on `App(f, _)` (`f` has 2 args).
        let App(f_p1, _) = printer.a.get(rec_p1) else { unreachable!() };
        assert_eq!(printer.recovered(f_p1), Some(p));

        // Same proposition matches even when the Decide instance and inner squash proof differ;
        // different propositions must NOT match.
        let mut found = vec![];
        assert!(printer.matches_part(rec_p1, rec_p2, &mut found));
        assert!(!printer.matches_part(rec_p1, rec_q, &mut found));
    }

    #[test]
    fn matches_part_operator_position_checks_repeat_capture() {
        let m = load("
            namespace Operator {
                class Position<A> {
                    position: A -> Nat,
                }
            }
            axiom pair(x: Nat, y: Nat): Nat;
        ");
        let mut a = Arena::default();
        a.reset();
        let pos = a.put(Global(proj(&m, "Operator::Position", "position"), 0)).unwrap();
        let pair = a.put(Global(m.lookup("pair").unwrap(), 0)).unwrap();
        let inst = a.put(Var(1)).unwrap();
        let idx = a.put(Var(0)).unwrap();
        let pos_idx = a.apply(pos, &[E::NAT, inst, idx]).unwrap();
        let pattern = a.apply(pair, &[pos_idx, pos_idx]).unwrap();

        let one = a.put(Lit(1)).unwrap();
        let two = a.put(Lit(2)).unwrap();
        let same_pair = a.apply(pair, &[one, one]).unwrap();
        let diff_pair = a.apply(pair, &[one, two]).unwrap();

        let mut printer = Printer::new(&m, &mut a, None, vec![]);
        let mut found = vec![None, None];
        assert!(printer.matches_part(pattern, same_pair, &mut found));
        assert_eq!(found[1], Some(one));

        let mut found = vec![None, None];
        assert!(!printer.matches_part(pattern, diff_pair, &mut found));
        assert_eq!(found[1], Some(one), "conflicting second capture must not overwrite the first");
    }

    #[test]
    fn full_mode_preserves_kept_state_and_condition_wrappers() {
        let m = load("
            inductive Bool { false, true }
            namespace Condition {
                axiom yes(P: Sort, b: Bool, h: b == true): P;
            }
            namespace Loop {
                struct KeptState<S>(inv: S -> Sort) {
                    now: S,
                    ok: inv(now),
                }
            }
            axiom inv: Nat -> Sort;
            axiom ok: inv(0);
            axiom flag: Bool;
            axiom P: Sort;
        ");
        let mut a = Arena::default();
        a.reset();
        let zero = a.put(Zero).unwrap();
        let inv = a.put(Global(m.lookup("inv").unwrap(), 0)).unwrap();
        let ok = a.put(Global(m.lookup("ok").unwrap(), 0)).unwrap();
        let mk = a.put(Global(ctor(&m, "Loop::KeptState"), 0)).unwrap();
        let now = a.put(Global(proj(&m, "Loop::KeptState", "now"), 0)).unwrap();
        let state = a.apply(mk, &[E::NAT, inv, zero, ok]).unwrap();
        let projected = a.apply(now, &[E::NAT, inv, state]).unwrap();

        let short_mk = Printer::new(&m, &mut a, None, vec![]).show(state, LENGTH);
        let full_mk = {
            let mut p = Printer::new(&m, &mut a, None, vec![]);
            p.full = true;
            p.show(state, LENGTH)
        };
        assert_eq!(short_mk, "0");
        assert!(full_mk.contains("Loop::KeptState::mk"), "full mode stripped KeptState::mk: {full_mk}");

        let short_now = Printer::new(&m, &mut a, None, vec![]).show(projected, LENGTH);
        let full_now = {
            let mut p = Printer::new(&m, &mut a, None, vec![]);
            p.full = true;
            p.show(projected, LENGTH)
        };
        assert_eq!(short_now, "0");
        assert!(full_now.contains("Loop::KeptState::mk") && full_now.ends_with(".now"), "full mode stripped KeptState::now: {full_now}");

        let yes = a.put(Global(m.lookup("Condition::yes").unwrap(), 0)).unwrap();
        let prop = a.put(Global(m.lookup("P").unwrap(), 0)).unwrap();
        let flag = a.put(Global(m.lookup("flag").unwrap(), 0)).unwrap();
        let h_var = a.put(Var(0)).unwrap();
        let cond_yes = a.apply(yes, &[prop, flag, h_var]).unwrap();

        let short_yes = {
            let mut p = Printer::new(&m, &mut a, None, vec!["h".into()]);
            p.tested.push(0);
            p.show(cond_yes, LENGTH)
        };
        let full_yes = {
            let mut p = Printer::new(&m, &mut a, None, vec!["h".into()]);
            p.tested.push(0);
            p.full = true;
            p.show(cond_yes, LENGTH)
        };
        assert_eq!(short_yes, "h");
        assert!(full_yes.contains("Condition::yes"), "full mode stripped Condition::yes: {full_yes}");
    }

    #[test]
    fn knowing_does_not_corrupt_string_literals() {
        let m = load("
            struct Char { code: Nat, ok: Squash(Unit) }
            inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
            struct String { chars: List<Char> }
            axiom P: Sort;
            axiom use_both(s: String, h: P): Nat;
            axiom wrap(p: P): P;
        ");
        let mut a = Arena::default();
        a.reset();
        let list_id = m.lookup("List").unwrap();
        let mk_char = a.put(Global(ctor(&m, "Char"), 0)).unwrap();
        let nil = a.put(Global(m.families[&list_id].named_constructor("Nil").unwrap(), 0)).unwrap();
        let cons = a.put(Global(m.families[&list_id].named_constructor("Cons").unwrap(), 0)).unwrap();
        let mk_str = a.put(Global(ctor(&m, "String"), 0)).unwrap();
        let char_ty = a.put(Global(m.lookup("Char").unwrap(), 0)).unwrap();
        let unit = a.put(Unit(0)).unwrap();
        let triv = a.put(Triv(0)).unwrap();
        let sq_triv = a.put(MkSquash(unit, triv)).unwrap();
        let mut list = a.apply(nil, &[char_ty]).unwrap();
        for ch in "a(h)b Squash::mk(h)".chars().rev() {
            let code = a.put(Lit(ch as u64)).unwrap();
            let c = a.apply(mk_char, &[code, sq_triv]).unwrap();
            list = a.apply(cons, &[char_ty, c, list]).unwrap();
        }
        let lit = a.apply(mk_str, &[list]).unwrap();
        let use_both = a.put(Global(m.lookup("use_both").unwrap(), 0)).unwrap();
        let p = a.put(Global(m.lookup("P").unwrap(), 0)).unwrap();
        let h = a.put(Var(0)).unwrap();
        let call = a.apply(use_both, &[lit, h]).unwrap();

        let mut printer = Printer::new(&m, &mut a, None, vec![]);
        (printer.left, printer.max) = (LENGTH, k::nesting::limit());
        let printed = printer.knowing(p, call, 0).expect("direct argument proof should print as `_`");
        assert_eq!(printed, "use_both(\"a(h)b Squash::mk(h)\", _)");

        // When the unnamed proof escapes outside a direct argument (e.g. a tuple), `knowing` refuses.
        let tuple = a.put(Pair(E::NAT, h, lit)).unwrap();
        let mut printer = Printer::new(&m, &mut a, None, vec![]);
        (printer.left, printer.max) = (LENGTH, k::nesting::limit());
        assert_eq!(printer.knowing(p, tuple, 0), None);
    }

    #[test]
    fn undeclared_ring_class_is_not_printed_as_operators() {
        let m = load("
            class Ring<A> {
                zero: A,
                add: A -> A -> A,
            }
            axiom T: Sort;
            axiom inst: Ring<T>;
            axiom x: T;
        ");
        let mut a = Arena::default();
        a.reset();
        let add = a.put(Global(proj(&m, "Ring", "add"), 0)).unwrap();
        let zero = a.put(Global(proj(&m, "Ring", "zero"), 0)).unwrap();
        let t = a.put(Global(m.lookup("T").unwrap(), 0)).unwrap();
        let inst = a.put(Global(m.lookup("inst").unwrap(), 0)).unwrap();
        let x = a.put(Global(m.lookup("x").unwrap(), 0)).unwrap();
        let sum = a.apply(add, &[t, inst, x, x]).unwrap();
        let z = a.apply(zero, &[t, inst]).unwrap();

        let sum_text = Printer::new(&m, &mut a, None, vec![]).show(sum, LENGTH);
        let zero_text = Printer::new(&m, &mut a, None, vec![]).show(z, LENGTH);
        assert!(!sum_text.contains('+'), "Ring::add without `as +` printed as `+`: {sum_text}");
        assert_ne!(zero_text, "0", "Ring::zero without `as 0` printed as `0`: {zero_text}");
    }

    #[test]
    fn monomorphic_instance_does_not_print_polymorphic_notation() {
        let m = load("
            class Eqv<A> {
                same as ≈: A -> A -> Sort,
            }
            struct Wrap<A> { val: A }
            struct Agrees<A>(x, y: Wrap<A>) { eq: x.val == y.val }
            instance<A: Type> Eqv<Wrap<A>> {
                same := λ x y => Agrees(x, y),
            }
            struct Poly<A> { val: A }
            axiom SamePoly<A>(x, y: Poly<A>): Sort;
            instance<A> Eqv<Poly<A>> {
                same := SamePoly,
            }
            theorem mono_wrap<A: Type>(x, y: Wrap<A>): Agrees(x, y) -> Agrees(x, y) { λ h => h }
            theorem poly_wrap<A>(x, y: Wrap<A>): Agrees(x, y) -> Agrees(x, y) { λ h => h }
            theorem poly_ok<A>(x, y: Poly<A>): SamePoly(x, y) -> SamePoly(x, y) { λ h => h }
        ");
        assert_eq!(m.arity(m.lookup("mono_wrap").unwrap()), 0);
        assert_eq!(m.arity(m.lookup("poly_wrap").unwrap()), 1);
        assert_eq!(m.arity(m.lookup("poly_ok").unwrap()), 1);
        let show_decl = |name: &str| {
            let id = m.lookup(name).unwrap();
            let ty = m.arena().decl_type(id).unwrap();
            let arity = m.arity(id);
            let mut a = Arena::default();
            a.reset();
            a.levels.assume(arity);
            let args = (0..arity).map(|k| a.levels.put(k::LevelExpr::param(k)).unwrap()).collect();
            let ls = a.levels.list(args).unwrap();
            let ty = a.import(&m, ty, ls, 0).unwrap();
            let mut p = Printer::new(&m, &mut a, None, vec![]);
            p.statement = true;
            p.show(ty, LENGTH)
        };
        let mono = show_decl("mono_wrap");
        let poly = show_decl("poly_wrap");
        let ok = show_decl("poly_ok");
        assert!(mono.contains('≈'), "monomorphic Wrap<A: Type> should print `≈`: {mono}");
        assert!(!poly.contains('≈'), "polymorphic Wrap<A> must not print `≈` from Type-only instance: {poly}");
        assert!(ok.contains('≈'), "polymorphic Poly<A> should print `≈` from polymorphic instance: {ok}");
    }
}
