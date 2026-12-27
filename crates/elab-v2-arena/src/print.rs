//! Terms as source text, for goals and errors.
//!
//! The printer never computes: it shows the term it is given. Surface forms
//! come back as they were written where the term says which form it was, and
//! anything else is shown as a plain call. `tests/read_back.rs` in the module
//! driver elaborates the text of every library statement again and compares.
//!
//! Hidden arguments stay hidden only where the text around them determines
//! them. So each term is printed either for a place that knows its type
//! (`known`), or for one that has to infer it from the text.
use super::*;
use heather_k1::hash::HashSet;
use std::rc::Rc;

/// How long a printed term may get. Beyond it, inner parts become `…`.
const LENGTH: usize = 400;
/// What analysing one term may cost, apart from the declaration's own budget.
pub(super) const FUEL: usize = 1 << 22;

const BOUND: &str = "$bound of ";
/// How the type of a parameter `x: impl Order` starts, which has no other name.
const OPAQUE: &str = "impl ";

/// Whether a goal can leave this out of its context, since `x: impl Order` says it.
pub(super) fn said_by_impl(name: &str) -> bool { name.strip_prefix(BOUND).unwrap_or(name).starts_with(OPAQUE) }

/// `A: Order` or `impl Order`, where one of them can be written for a type.
pub(super) fn with_bound(ty: &str, bound: &str) -> String {
    if ty.starts_with(OPAQUE) { format!("{OPAQUE}{bound}") } else { format!("{ty}: {bound}") }
}

pub(super) fn mismatched([expected, found]: [String; 2]) -> String {
    let mut text = format!("type mismatch\nexpected: {expected}\n   found: {found}");
    if expected == found && let Some(bound) = expected.strip_prefix(OPAQUE) {
        text += &format!("\neach `impl` is a type of its own. If both are the same type, give it a name, as in `<A: {bound}>`");
    }
    text
}

// Binding powers, as in the parser.
const ARROW: u8 = 1;
const IFF: u8 = 2;
const NOT: u8 = 4;
const COMPARE: u8 = 5;
const PREFIX: u8 = 13;
const UPDATE: u8 = 14;
const ATOM: u8 = 15;
/// A list where something else is expected that is made from one.
const LITERAL: &str = "[…]";

/// The power of an operator, and those of its operands.
fn powers(op: &str) -> (u8, u8, u8) {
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

const LINKED: [&str; 18] = ["+", "-", "*", "/", "%", "<", "<=", "==", "!", "&&", "||", "≫", "∘", "&", "|", "⊕", "<<", ">>"];

impl Module {
    /// The operator that stands for a function on `Nat`.
    pub(super) fn arith_op(&self, id: u32) -> Option<&'static str> {
        let ops = self.operations()?;
        ops.iter().position(|&op| op == id).map(|i| ["+", "*", "<=", "<"][i])
    }

    /// The operator that a function only gives a name to, as `mul` does with
    /// `fn mul(a, b: Nat) → Nat { a * b }`. A term has the operator then, so that
    /// `mul(a, b)` and `a * b` are one to whatever looks for terms.
    pub(super) fn operator_named(&self, id: u32) -> Option<u32> {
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

    pub(super) fn kernel_term(&self, t: &k::Expr, params: u16, ast: Option<&s::Ast<'_>>, names: Vec<String>, itself: Option<Itself>) -> String {
        let mut a = Arena::default();
        a.reset();
        a.itself = itself;
        a.levels.assume(params);
        let Ok(t) = a.proof(self, t, &mut HashMap::default(), 0) else { return "…".into() };
        Printer::new(self, &mut a, ast, names).show(t, LENGTH)
    }
}

impl Elab<'_, '_> {
    /// The beginning of a term, on one line. What waited can be from deeper in
    /// than where we are now, and those variables have no names any more.
    pub(super) fn a_line(&mut self, t: E, depth: usize) -> String {
        let known = depth.min(self.ctx.len());
        let mut names = self.context_names(known);
        names.extend((known..depth).map(|i| format!("@{}", depth - 1 - i)));
        let text = self.format_in(t, names, known, LENGTH);
        let mut line = text.split_whitespace().collect::<Vec<_>>().join(" ");
        if let Some((i, _)) = line.char_indices().nth(200) { line.truncate(i); line.push('…'); }
        line
    }
    /// A term over the first `depth` entries of the context.
    pub(super) fn format_local(&mut self, t: E, depth: usize) -> String {
        let names = self.context_names(depth);
        self.format_in(t, names, depth, LENGTH)
    }

    /// The same, after the steps that are plain to see.
    pub(super) fn format_plain(&mut self, t: E, depth: usize) -> String {
        let t = self.a.stated(self.module, t, 0).and_then(|t| self.a.plain(self.module, t, 0)).unwrap_or(t);
        self.format_local(t, depth)
    }

    /// A term whose type is plain, so that a numeral can stand for itself.
    pub(super) fn format_number(&mut self, t: E) -> String {
        let names = self.context_names(self.ctx.len());
        let t = self.a.zonk(t).unwrap_or(t);
        Printer::new(self.module, self.a, Some(self.ast), names).show_as(t, LENGTH, true)
    }

    /// The same, with these names for the context, innermost last.
    /// A test is shown as in the source, also where it is an argument: `rank(n < 5)`.
    pub(super) fn format_named(&mut self, t: E, names: Vec<String>, length: usize) -> String { self.format_with(t, names, 0, length, true) }

    /// The first `known` of the names are those of the context.
    fn format_in(&mut self, t: E, names: Vec<String>, known: usize, length: usize) -> String { self.format_with(t, names, known, length, false) }

    fn format_with(&mut self, t: E, names: Vec<String>, known: usize, length: usize, tests: bool) -> String {
        let outer = self.a.aside();
        let t = self.a.zonk(t).unwrap_or(t);
        let t = self.a.beta_inside(t, &mut HashMap::default(), 0).unwrap_or(t);
        let types = self.ctx.iter().take(known).map(|x| x.1).enumerate().collect();
        let signs = self.signs_shown();
        let mut printer = Printer::new(self.module, self.a, Some(self.ast), names);
        (printer.message, printer.types, printer.signs, printer.tests) = (true, types, signs, tests);
        let out = printer.show(t, length);
        self.a.end_aside(outer);
        out
    }

    /// The sign of a relation, given as a function of two values.
    pub(super) fn format_sign(&mut self, relation: E) -> Option<String> {
        let relation = self.a.zonk(relation).ok()?;
        let depth = self.ctx.len();
        let names = self.context_names(depth);
        let types = self.ctx.iter().map(|x| x.1).enumerate().collect();
        let mut printer = Printer::new(self.module, self.a, Some(self.ast), names);
        (printer.message, printer.types, printer.left, printer.max) = (true, types, LENGTH, k::nesting::limit());
        printer.sign(relation).map(|sign| if sign == "==" { "=".into() } else { sign })
    }

    /// Where the context has the parameters that have a symbol.
    fn signs_shown(&self) -> HashMap<usize, &'static str> {
        self.signs.iter().filter_map(|&(sign, at)| {
            let name = self.ctx.get(at)?.0?;
            Some((self.ctx.len() - 1 - self.local(name)?.0, sign))
        }).collect()
    }

    /// Two terms that differ. Where their texts don't, a hidden argument does,
    /// so they are printed with all of them.
    pub(super) fn format_both(&mut self, x: E, y: E) -> [String; 2] {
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
    pub(super) fn tactic_term(&self, t: &k::Expr) -> String {
        self.module.kernel_term(t, self.a.levels.tactic_params(), Some(self.ast), self.context_names(self.ctx.len()), self.a.itself.clone())
    }

    // A name that a later one hides can't be written, so it is marked.
    pub(super) fn context_names(&self, depth: usize) -> Vec<String> {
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
struct Signature {
    domains: Vec<E>,
    result: E,
    /// Which of its universes each of these types gives, and which all do.
    levels: (Vec<u64>, u64),
}

/// Which arguments to write.
enum Shown {
    /// These, and whether the text around each one gives its type.
    Some(Vec<(usize, bool)>),
    /// The first few in angle brackets, then these.
    Angles(usize, Vec<(usize, bool)>),
    /// All of them, as `@f(..)`.
    All,
}

/// What an instance says that an operator, a count or `xs[i]` is, as a term
/// over the parameters of the instance and then the operands.
struct Meaning {
    symbol: &'static str,
    params: usize,
    operands: usize,
    term: E,
}

pub(super) struct Printer<'a> {
    m: &'a Module,
    a: &'a mut Arena,
    ast: Option<&'a s::Ast<'a>>,
    /// Names of the variables in scope, innermost last.
    scope: Vec<String>,
    /// The types of those where they are known, by their place there.
    types: HashMap<usize, E>,
    /// The symbols of parameters, by their place there.
    signs: HashMap<usize, &'static str>,
    signatures: HashMap<u32, Rc<Signature>>,
    names: HashMap<u32, Option<Rc<str>>>,
    decide: Option<Option<u32>>,
    /// The functions that the instances of `Show` have, those that say most first.
    shows: Option<Rc<Vec<Meaning>>>,
    /// Under the function that each of them calls.
    meanings: Option<Rc<HashMap<u32, Vec<Meaning>>>>,
    left: usize,
    deep: usize,
    max: usize,
    /// Show the hidden arguments too.
    full: bool,
    /// For a message: `f * g` for `λ x => f(x) * g(x)`.
    message: bool,
    /// Show `leb(Succ(n), 5)` as `n < 5`, everywhere.
    tests: bool,
    /// The places in `scope` of what an `if h: …` has named.
    tested: Vec<usize>,
    /// For a text that says the same when it is read again.
    statement: bool,
    /// The next term stands where nothing says that it is a proposition, so
    /// `p(a) = true` can't be written `p(a)`.
    in_full: bool,
    /// What [Printer::matches_part] found for `at.fst` and `at.snd`, with the types of the
    /// two and the place of `at`.
    halves: Vec<(usize, usize, [E; 2], E)>,
    /// Unnamed proofs bound by `∀ x < n, …`, each with its scope slot and whether
    /// it appeared outside a direct call argument position.
    unnamed_proofs: Vec<(usize, bool)>,
}

impl<'a> Printer<'a> {
    pub(super) fn new(m: &'a Module, a: &'a mut Arena, ast: Option<&'a s::Ast<'a>>, scope: Vec<String>) -> Self {
        Self { m, a, ast, scope, types: HashMap::default(), signs: HashMap::default(), signatures: HashMap::default(), names: HashMap::default(), decide: None, shows: None, meanings: None, left: 0, deep: 0, max: 0, full: false, message: false, tests: false, tested: vec![], statement: false, in_full: false, halves: vec![], unnamed_proofs: vec![] }
    }

    /// The text of a term. If it is longer than `length`, leave out what is
    /// deepest inside it.
    pub(super) fn show(&mut self, t: E, length: usize) -> String { self.show_as(t, length, false) }

    fn show_as(&mut self, t: E, length: usize, known: bool) -> String {
        let outer = (self.a.levels.fuel, self.a.next_ask);
        (self.a.levels.fuel, self.a.next_ask) = (FUEL, usize::MAX);
        let mut text = String::new();
        let in_full = self.in_full;
        for max in [k::nesting::limit(), 16, 12, 9, 7, 5, 4, 3, 2, 1] {
            (self.left, self.deep, self.max, self.in_full) = (length, 0, max, in_full);
            text = self.term(t, 0, known);
            if self.left > 0 { break }
        }
        (self.a.levels.fuel, self.a.next_ask) = outer;
        text
    }

    /// A statement as the source writes it after the name of a theorem.
    /// `instance` says which of them stand for an instance.
    pub(super) fn statement(&mut self, mut t: E, instance: impl Fn(usize) -> bool) -> String {
        (self.a.levels.fuel, self.a.next_ask) = (FUEL, usize::MAX);
        (self.left, self.max, self.statement) = (usize::MAX, k::nesting::limit(), true);
        let mut params = vec![];
        while let Pi(a, b) = self.a.get(t) && (self.a.get(b) != Empty(0) || !matches!(self.a.get(a), Id(..))) {
            let ty = self.term(a, 0, false);
            let name = self.bind(self.hint(t), a, true);
            params.push(format!("{}{name}: {ty}", if instance(params.len()) { "inst " } else { "" }));
            t = b;
        }
        let goal = self.term(t, 0, false);
        if params.is_empty() { format!(": {goal}") } else { format!("({}): {goal}", params.join(", ")) }
    }

    fn write(&mut self, text: impl Into<String>) -> String {
        let text = text.into();
        self.left = self.left.saturating_sub(text.len());
        text
    }

    fn term(&mut self, t: E, level: u8, known: bool) -> String {
        if self.left == 0 { return "…".into() }
        let leaf = self.a.get(t).children().len() == 0;
        if self.deep >= self.max && !leaf { return self.write("…") }
        self.deep += 1;
        let (own, text) = self.node(t, known);
        self.deep -= 1;
        // Brackets and separators count too.
        self.left = self.left.saturating_sub(1);
        if own < level { format!("({text})") } else { text }
    }

    /// The same for a term whose type isn't given by where it stands, unless
    /// `known`.
    fn value(&mut self, t: E, level: u8, known: bool) -> String {
        self.in_full = !known;
        self.term(t, level, known)
    }

    /// `x`, if this is the claim `x = true` and `x` alone says it. For a
    /// variable that would be hard to read, and `&&` is no proposition.
    fn test(&mut self, t: E) -> Option<E> {
        let Id(carrier, x, yes) = self.a.get(t) else { return None };
        let (Global(bool, _), Global(yes, _)) = (self.a.get(carrier), self.a.get(yes)) else { return None };
        if self.m.library("std::core::bool", "Bool") != Some(bool) || self.m.families.get(&bool)?.two_valued(true) != yes
            || self.m.designated(&Binary::Eq).is_some() { return None }
        let stands = match self.a.head_of(x) {
            Var(_) => matches!(self.a.get(x), App(..)),
            Global(id, _) => self.m.built_by(id).is_none() && !self.operation(x).is_some_and(|(op, _)| matches!(op, "!" | "&&" | "||" | "==")),
            _ => false,
        };
        stands.then_some(x)
    }

    // The text and its binding power.
    fn node(&mut self, t: E, known: bool) -> (u8, String) {
        let in_full = std::mem::take(&mut self.in_full);
        let t = if self.full { t } else { self.a.state_shown(self.m, t, self.message) };
        if !in_full && !self.full && let Some(x) = self.test(t) { return self.node(x, false) }
        let node = self.a.get(t);
        let text = match node {
            Var(i) => {
                let at = self.scope.len().checked_sub(i as usize + 1);
                if let Some(slot) = at && let Some(entry) = self.unnamed_proofs.iter_mut().find(|e| e.0 == slot) {
                    entry.1 = true;
                }
                let name = at.map(|at| self.scope[at].clone());
                self.write(name.unwrap_or_else(|| format!("@{i}")))
            }
            Nat => self.write("Nat"),
            Zero | Lit(_) | Big(_) => {
                let n = k1_arena::nat::decimal(&self.a.words(node).unwrap());
                self.write(n)
            }
            Meta(m) => self.write(format!("?{}", m.index())),
            Sort(l) => match self.level(l) {
                l if l == "0" => self.write("Type"),
                l => self.write(format!("Sort({l})")),
            },
            Unit(l) => self.at_level("Unit", l),
            Empty(l) => self.at_level("Empty", l),
            SEmpty(l) => self.at_level("SEmpty", l),
            Triv(l) => if known || l == 0 { self.write("()") } else { self.at_level("Triv", l) },
            Succ(x) => self.form("Succ", &[(x, true)]),
            Id(carrier, x, y) => return self.equation(carrier, x, y, "=="),
            SEq(a, x, y) => self.form("SEq", &[(a, false), (x, true), (y, true)]),
            Refl(..) if known => self.write("Refl()"),
            SRefl(..) if known => self.write("SRefl()"),
            Refl(_, x) => self.form("Refl", &[(x, false)]),
            SRefl(_, x) => self.form("SRefl", &[(x, false)]),
            Squash(a) => self.form("Squash", &[(a, false)]),
            MkSquash(_, x) => self.form("Squash::mk", &[(x, false)]),
            UnsquashEmpty(x) => self.form("UnsquashEmpty", &[(x, false)]),
            ElimSquash(m, b, p) => self.form("ElimSquash", &[(m, true), (b, true), (p, false)]),
            ElimEmpty(m, p) => self.form("ElimEmpty", &[(m, true), (p, false)]),
            ElimSEmpty(m, p) => self.form("ElimSEmpty", &[(m, true), (p, false)]),
            J(m, b, p) => self.form("J", &[(m, true), (b, true), (p, false)]),
            Pair(_, x, y) => {
                let (x, y) = (self.value(x, 0, known), self.value(y, 0, known));
                format!("({x}, {y})")
            }
            Fst(p) => format!("{}.fst", self.term(p, ATOM, false)),
            Snd(p) => format!("{}.snd", self.term(p, ATOM, false)),
            Pi(a, b) => return self.arrow(t, a, b),
            Sigma(a, b) => return self.sigma(t, a, b),
            Lam(_, body) => {
                if self.message && let Some((op, _)) = self.calculated(body) && !matches!(op, "0" | "1") && self.mentions(body, 0) && self.by_points(body) {
                    self.unnamed(None);
                    let text = self.pointwise(body);
                    self.scope.pop();
                    return text
                }
                return (0, self.lambda(t, known))
            }
            ElimNat(motive, base, step, x) => return self.number_match([motive, base, step, x], known),
            Global(..) | Rec(..) | App(..) => return self.spine(t, known),
        };
        (ATOM, text)
    }

    fn form(&mut self, name: &str, args: &[(E, bool)]) -> String {
        let mut text = self.write(name);
        text.push('(');
        for (i, &(x, known)) in args.iter().enumerate() {
            if i != 0 { text += ", " }
            text += &self.value(x, 0, known);
        }
        text.push(')');
        text
    }

    fn at_level(&mut self, name: &str, l: u32) -> String {
        if l == 0 { return self.write(name) }
        let l = self.level(l);
        self.write(format!("{name}.[{l}]"))
    }

    fn level(&mut self, l: u32) -> String {
        let Ok(l) = self.a.levels.tactic_level(l) else { return "_".into() };
        let mut parts = vec![];
        for &(p, n) in l.offsets() {
            let name = self.ast.and_then(|ast| Some(ast[self.a.levels.label(p)?].to_owned())).unwrap_or_else(|| format!("u{p}"));
            parts.push(if n == 0 { name } else { format!("{name} + {n}") });
        }
        // The constant counts only where it exceeds every offset.
        if parts.is_empty() || l.floor() > l.offsets().iter().map(|x| x.1).max().unwrap_or(0) { parts.push(l.floor().to_string()) }
        let last = parts.pop().unwrap();
        parts.into_iter().rev().fold(last, |rest, l| format!("max({l}, {rest})"))
    }

    // Names

    fn name(&mut self, id: u32) -> Option<Rc<str>> {
        let m = self.m;
        self.names.entry(id).or_insert_with(|| m.declared_name(id).map(Rc::from)).clone()
    }

    fn global(&mut self, id: u32) -> String {
        let text = match self.name(id) {
            Some(name) => self.m.spelling(id, &name, !name.contains("::") && self.scope.iter().any(|x| **x == *name)),
            // Where a class has the sign `*`, a product is written `mul(a, b)`.
            None => match self.m.arith_op(id) {
                Some(op) => {
                    let name = match op { "+" => "add", "*" => "mul", "<=" => "Le", _ => "Lt" };
                    self.m.library("std::num::nat", name).map_or_else(|| format!("std::num::nat::{name}"), |id| self.m.spelling(id, name, self.scope.iter().any(|x| **x == *name)))
                }
                None => format!("#{id}"),
            },
        };
        self.write(text)
    }

    fn is(&mut self, id: u32, home: &str, name: &str) -> bool {
        self.name(id).is_some_and(|n| *n == *name) && self.m.origin(id).is_none_or(|m| m == home)
    }

    fn hint(&self, x: E) -> Option<String> {
        let name = self.ast?[self.a.labelled(x)?].to_owned();
        (!name.starts_with(['$', '_', ':'])).then_some(name)
    }

    /// Bring a variable into scope, under a name that nothing in scope has.
    fn bind(&mut self, hint: Option<String>, ty: E, used: bool) -> String {
        if !used {
            // It is never printed, but keeps its place.
            self.unnamed(Some(ty));
            return "_".into();
        }
        let given = hint.is_some();
        let claims = match self.a.get(ty) {
            Pi(a, b) => self.a.get(b) == Empty(0) && matches!(self.a.get(a), Id(..)),
            App(..) => self.operation(ty).is_some_and(|(op, _)| matches!(op, "<" | "<=")),
            _ => false,
        };
        let choices: &[&str] = match self.a.get(ty) {
            _ if claims => &["h", "h1", "h2"],
            Nat => &["n", "m", "k", "i", "j"],
            Sort(_) => &["A", "B", "C", "D"],
            Id(..) | SEq(..) => &["h", "h1", "h2"],
            Pi(_, mut cod) => {
                while let Pi(_, next) = self.a.get(cod) { cod = next; }
                if matches!(self.a.get(cod), Sort(_)) { &["P", "Q", "R"] } else { &["f", "g", "h"] }
            }
            _ => &["x", "y", "z", "u", "v", "w"],
        };
        let choices = hint.iter().map(String::as_str).chain(choices.iter().copied());
        let free = |name: &str| !self.scope.iter().any(|x| x == name) && (given || !self.m.is_taken(name));
        let name = choices.clone().find(|name| free(name)).map(str::to_owned).unwrap_or_else(|| {
            let base = choices.clone().next().unwrap();
            (1..).map(|i| format!("{base}{i}")).find(|name| free(name)).unwrap()
        });
        self.types.insert(self.scope.len(), ty);
        self.scope.push(name.clone());
        name
    }

    /// The same for one that has no name.
    fn unnamed(&mut self, ty: Option<E>) {
        let at = self.scope.len();
        if let Some(ty) = ty { self.types.insert(at, ty); } else { self.types.remove(&at); }
        self.scope.push("_".into());
    }

    fn mentions(&self, t: E, i: u32) -> bool {
        let (mut todo, mut seen) = (vec![(t, i)], HashSet::default());
        while let Some((t, i)) = todo.pop() {
            if self.a.bound(t) <= i || !seen.insert((t, i)) { continue }
            let node = self.a.get(t);
            if node == Var(i) { return true }
            let _ = node.map(|x, by| { todo.push((x, i + by)); Ok(x) });
        }
        false
    }

    fn same(&mut self, x: E, y: E) -> bool { self.a.alike(x, y).unwrap_or(false) }

    // Types and functions

    /// What a function gives for the variable of a new binder. It can be a name, as `P` in `∃ x, P(x)`.
    fn under_binder(&mut self, f: E) -> Option<E> {
        if let Lam(_, body) = self.a.get(f) { return Some(body) }
        let (f, x) = (self.a.shift(f, 1).ok()?, self.a.put(Var(0)).ok()?);
        self.a.put(App(f, x)).ok()
    }

    /// `∀ i < n, P` and `∃ i < n, P`, also with `<=` and `∈`. In `body`, `Var(0)`
    /// is the variable, or a proof of the test after it if it has one (`proof`).
    fn each(&mut self, sign: &str, hint: Option<String>, ty: E, test: E, body: E, proof: bool) -> Option<String> {
        // A function that gives a value isn't a statement about each `i`.
        let mut end = body;
        while let Pi(_, cod) = self.a.get(end) { end = cod; }
        if self.full || matches!(self.a.get(end), Nat | Sort(_) | Var(_)) { return None }
        let plain = self.test(test).unwrap_or(test);
        let (op, x, bound) = if let (Global(f, _), args) = self.a.head_args(plain) && self.m.symbol_of(f) == Some(sets::MEMBER)
            && let &[.., x, y] = &args[..] && self.signature(f)?.domains.len() == args.len()
        {
            if self.m.whole(f) == 0 { ("∈", y, x) } else { ("∈", x, y) }
        } else {
            let (op, args) = self.operation(test).filter(|(op, _)| matches!(*op, "<" | "<="))?;
            // The number alone would say that the variable is a `ℕ`.
            if self.a.get(ty) != Nat && self.is_number(args[1]) { return None }
            (op, args[0], args[1])
        };
        if self.a.get(x) != Var(0) || self.mentions(bound, 0) { return None }
        let start = self.scope.len();
        let name = self.bind(hint, ty, true);
        let bound = self.term(bound, COMPARE + 1, false);
        let text = if proof { self.knowing(test, body, 0) } else { Some(self.term(body, 0, false)) };
        self.scope.truncate(start);
        Some(format!("{sign} {name} {op} {bound}, {}", text?))
    }

    /// `body`, where `Var(0)` is a proof of `test` that has no name in the
    /// notation around it. As an argument it is `_`, which finds it again. There
    /// is no text if it is written in another place.
    fn knowing(&mut self, _test: E, body: E, power: u8) -> Option<String> {
        if !self.mentions(body, 0) {
            self.scope.push("_".into());
            return Some(self.term(body, power, false))
        }
        let at = self.scope.len();
        self.scope.push("_".into());
        self.unnamed_proofs.push((at, false));
        let text = self.term(body, power, false);
        let escaped = self.unnamed_proofs.pop().is_some_and(|e| e.1);
        (!escaped).then_some(text)
    }

    fn is_unnamed_proof(&self, x: E) -> bool {
        if self.full || self.unnamed_proofs.is_empty() { return false }
        let x = match self.a.get(x) { MkSquash(_, inner) => inner, _ => x };
        let Var(i) = self.a.get(x) else { return false };
        self.scope.len().checked_sub(i as usize + 1).is_some_and(|at| self.unnamed_proofs.iter().any(|e| e.0 == at))
    }

    fn arrow(&mut self, t: E, a: E, b: E) -> (u8, String) {
        if !self.mentions(b, 0) {
            if let (Id(carrier, x, y), Empty(0)) = (self.a.get(a), self.a.get(b)) { return self.equation(carrier, x, y, "!=") }
            let left = self.term(a, IFF + 1, false);
            self.unnamed(None);
            let right = self.term(b, ARROW, false);
            self.scope.pop();
            return (ARROW, format!("{left} -> {right}"));
        }
        if let Pi(test, body) = self.a.get(b) && let Some(text) = self.each("∀", self.hint(t), a, test, body, true) { return (0, text) }
        let domain = self.term(a, 0, false);
        let name = self.bind(self.hint(t), a, true);
        let right = self.term(b, ARROW, false);
        self.scope.pop();
        (ARROW, format!("({name}: {domain}) -> {right}"))
    }

    fn sigma(&mut self, t: E, a: E, b: E) -> (u8, String) {
        // Both directions of an equivalence, where there is no `Iff`.
        if self.m.library("std::core::logic", "Iff").is_none() && let (Pi(p, q), Pi(r, s)) = (self.a.get(a), self.a.get(b)) && !self.mentions(q, 0)
            && let Ok(p) = self.a.shift(p, 2) && self.same(p, s) && self.same(q, r)
        {
            let Pi(p, _) = self.a.get(a) else { unreachable!() };
            let left = self.term(p, IFF + 1, false);
            self.unnamed(None);
            let right = self.term(q, IFF + 1, false);
            self.scope.pop();
            return (IFF, format!("{left} ↔ {right}"));
        }
        let domain = self.term(a, 0, false);
        let used = self.mentions(b, 0);
        let name = self.bind(self.hint(t), a, used);
        let body = self.term(b, 0, false);
        self.scope.pop();
        (ATOM, format!("Sigma(λ ({name}: {domain}) => {body})"))
    }

    /// Whether the body of a function is operators on functions at its argument,
    /// and on values that don't mention it.
    fn by_points(&mut self, body: E) -> bool {
        if !self.mentions(body, 0) { return true }
        match self.calculated(body) {
            Some(("+" | "-" | "*" | "/" | "%", given)) => given.into_iter().all(|x| self.by_points(x)),
            Some(("^", given)) => self.by_points(given[0]) && !self.mentions(given[1], 0),
            Some(_) => false,
            None => matches!(self.a.get(body), App(f, x) if self.a.get(x) == Var(0) && !self.mentions(f, 0)),
        }
    }

    /// An operator, a quotient or a power, with its operands.
    fn calculated(&mut self, t: E) -> Option<(&'static str, Vec<E>)> {
        if let Some((op, given)) = self.operation(t) {
            if op == "*" && let Some((declared::INVERSE, over)) = self.operation(given[1]) { return Some(("/", vec![given[0], over[0]])) }
            return Some((op, given))
        }
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let n = if self.m.symbol_of(id) == Some("^") { self.signature(id)?.domains.len() } else { return None };
        let &[.., x, y] = &args[..] else { return None };
        (args.len() == n).then(|| ("^", vec![x, y]))
    }

    fn pointwise(&mut self, body: E) -> (u8, String) {
        if self.mentions(body, 0) {
            if let Some((op, given)) = self.calculated(body) {
                let (own, l, r) = if given.len() == 1 { (PREFIX, PREFIX, PREFIX) } else { powers(op) };
                let texts: Vec<_> = given.into_iter().zip([l, r]).map(|(x, level)| {
                    let (own, text) = self.pointwise(x);
                    if own < level { format!("({text})") } else { text }
                }).collect();
                return (own, if let [x] = &texts[..] { format!("{op}{x}") } else { texts.join(&format!(" {op} ")) })
            }
            if let App(f, _) = self.a.get(body) { return (ATOM, self.term(f, ATOM, false)) }
        }
        (ATOM, self.term(body, ATOM, true))
    }

    /// `<` for `λ x y => x < y`.
    fn sign(&mut self, t: E) -> Option<String> {
        let Lam(first, inner) = self.a.get(t) else { return None };
        let Lam(second, body) = self.a.get(inner) else { return None };
        let (x, y) = match self.a.get(body) {
            Id(_, x, y) => (x, y),
            _ => match self.a.head_args(body).1[..] { [.., x, y] => (x, y), _ => return None },
        };
        if self.a.get(x) != Var(1) || self.a.get(y) != Var(0) { return None }
        let start = self.scope.len();
        let [x, y] = [first, second].map(|ty| self.bind(None, ty, true));
        let text = self.value(body, 0, true);
        self.scope.truncate(start);
        let sign = text.strip_prefix(&format!("{x} "))?.strip_suffix(&format!(" {y}"))?;
        (!sign.contains(|c: char| c.is_whitespace() || c.is_alphanumeric())).then(|| sign.to_owned())
    }

    fn lambda(&mut self, mut t: E, known: bool) -> String {
        if known && let Some(sign) = self.sign(t) { return format!("({sign})") }
        let start = self.scope.len();
        let mut binders = vec![];
        while let Lam(ty, body) = self.a.get(t) {
            let domain = if known { None } else { Some(self.term(ty, 0, false)) };
            let used = self.mentions(body, 0);
            let name = self.bind(self.hint(t), ty, used);
            binders.push(domain.map_or(name.clone(), |ty| format!("{name}: {ty}")));
            t = body;
        }
        let body = self.value(t, 0, known);
        self.scope.truncate(start);
        if known {
            format!("λ {} => {body}", binders.join(" "))
        } else {
            format!("λ ({}) => {body}", binders.join(", "))
        }
    }

    fn equation(&mut self, carrier: E, x: E, y: E, op: &str) -> (u8, String) {
        if self.m.designated(&Binary::Eq).is_some() {
            let text = self.form("Id", &[(carrier, false), (x, true), (y, true)]);
            return if op == "==" { (ATOM, text) } else { (ARROW, format!("{text} -> Empty")) };
        }
        if self.both_float(x, y) {
            let (x, ty) = (self.value(x, 0, true), self.term(carrier, 0, false));
            return (COMPARE, format!("({x}: {ty}) {op} {}", self.value(y, COMPARE + 1, true)))
        }
        // The left side gives the type, unless it is a number.
        let number = self.is_number(x);
        let (p, q) = (x, y);
        let (mut x, mut y) = (self.value(p, COMPARE + 1, number), self.value(q, COMPARE + 1, !number));
        // `x == x` would hide what is different, unless that is only a proof in bars.
        if x == y && !self.full && self.left > 0 && !self.same(p, q) && !read_back::differing(self.m, self.a, p, q).is_empty() {
            self.full = true;
            (x, y) = (self.value(p, COMPARE + 1, number), self.value(q, COMPARE + 1, !number));
            self.full = false;
        }
        (COMPARE, format!("{x} {op} {y}"))
    }

    // Calls

    fn spine(&mut self, t: E, known: bool) -> (u8, String) {
        if let Some(text) = self.literal(t) { return (ATOM, text) }
        if known && let Some(n) = self.word(t) { return (ATOM, self.write(n)) }
        if !self.full && let (Global(id, _), args) = self.a.head_args(t) && let Some(value) = self.shown_value(id, &args) {
            return (ATOM, format!("f\"{{{}}}\"", self.term(value, 0, false)))
        }
        if let Some(found) = self.joined(t) { return found }
        if let Some(found) = self.element(t) { return found }
        if !self.full && let Some(found) = self.made_from_list(t, known) { return found }
        if let Some(text) = self.counted(t) { return (ATOM, text) }
        if known && let Some((declared::NUMERAL, args)) = self.operation(t)
            && let Some(n) = self.a.words(self.a.get(args[0])) && !matches!(n[..], [] | [1]) {
            return (ATOM, self.write(k1_arena::nat::decimal(&n)))
        }
        if known && let Some(x) = self.raised(t) {
            // `↑x` in it would be a step to another type than the shortest way has.
            let inner = if self.raised(x).is_some() && let Some(ty) = self.float_type(x) {
                format!("({}: {ty})", self.term(x, 0, true))
            } else { self.term(x, ATOM, false) };
            // `↑x ^ 2` is `(↑x) ^ 2`.
            return (PREFIX + 1, format!("↑{inner}"))
        }
        if let Some((op, args)) = self.operation(t).filter(|x| x.0 != declared::NUMERAL)
            && (known || !args.is_empty())
        {
            // A sign doesn't hide what type a number has.
            if known && let [x] = args[..] && op == "-" && self.is_number(x) { return (PREFIX, format!("-{}", self.term(x, PREFIX, true))) }
            return self.infix(op, &args, known);
        }
        let (head, args) = self.a.head_args(t);
        match head {
            Rec(id, _) => {
                if let Some(found) = self.recursor(id, &args, known) { return found }
                let family = self.m.recursors.get(&id).and_then(|f| self.m.families.get(f));
                let name = family.map_or_else(|| format!("rec#{id}"), |f| format!("{}::{}", f.owner, if f.co { "corec" } else { "rec" }));
                let name = self.write(name);
                (ATOM, self.applied(name, &args.iter().map(|&x| (x, false)).collect::<Vec<_>>()))
            }
            Global(id, ls) => {
                // The answer of an instance is what it says about the claim. This reads back.
                if known && !self.full && let [_, by] = args[..] && self.is_answer(id) && let Global(by, _) = self.a.head_of(by) && self.m.instances.ids().any(|i| i == by) {
                    return (0, self.condition(t, 0))
                }
                if self.tests && !self.full && args.len() == 2 && let Some(claim) = self.claim(t) && self.compared(claim).is_some() { return (0, self.condition(t, 0)) }
                if let Some(found) = self.record(t, id, &args).or_else(|| self.list(id, &args, known)).or_else(|| self.array(id, &args)) { return found }
                if let [p] = args[..] && self.is(id, "std::core::logic", "Not") {
                    let member = self.test(p).unwrap_or(p);
                    if !self.full && let (Global(f, _), given) = self.a.head_args(member) && self.m.symbol_of(f) == Some(sets::MEMBER)
                        && let Some((own, text)) = self.notation(sets::MEMBER, f, &given, false) { return (own, text.replacen(" ∈ ", " ∉ ", 1)) }
                    let text = self.term(p, COMPARE + 1, false);
                    // `¬¬P` needs no brackets.
                    let inner = text.strip_prefix("(¬").and_then(|x| x.strip_suffix(')')).filter(|_| matches!(self.a.head_of(p), Global(i, _) if i == id));
                    return (NOT, inner.map_or_else(|| format!("¬{text}"), |x| format!("¬¬{x}")))
                }
                if let [p, q] = args[..] && let Some(op) = [("And", "∧"), ("Or", "∨"), ("Iff", "↔")].into_iter()
                    .find(|(name, _)| self.is(id, "std::core::logic", name)).map(|x| x.1)
                    && self.m.library("std::core::logic", if op == "∧" { "And" } else if op == "∨" { "Or" } else { "Iff" }) == Some(id)
                {
                    let (own, l, r) = powers(op);
                    let (p, q) = (self.term(p, l, false), self.term(q, r, false));
                    return (own, format!("{p} {op} {q}"))
                }
                if let [x, y] = args[..] && !self.full && self.m.library(PAIR, "Pair") == Some(id) {
                    let (own, l, r) = powers(PRODUCT);
                    let (x, y) = (self.term(x, l, false), self.term(y, r, false));
                    return (own, format!("{x} × {y}"))
                }
                if let [_, plain] = args[..] && !self.full && self.m.library(PAIR, named::NAMED) == Some(id)
                    && let Ok(Some((names, _))) = self.a.part_names(self.m, t) && let Some(text) = self.named_type(&names, plain) { return (ATOM, text) }
                if let [ty, family] = args[..] && self.is(id, "std::core::logic", "Exists") && let Some(body) = self.under_binder(family) {
                    if let (Global(and, _), parts) = self.a.head_args(body) && let [test, body] = parts[..] && self.m.library("std::core::logic", "And") == Some(and)
                        && let Some(text) = self.each("∃", self.hint(family), ty, test, body, false) { return (0, text) }
                    // `∃ inside: i < n, P` is the same if `P` uses the proof.
                    if let (Global(inner, _), parts) = self.a.head_args(body) && inner == id && let [test, inside] = parts[..]
                        && let Lam(_, body) = self.a.get(inside) && self.mentions(body, 0)
                        && let Some(text) = self.each("∃", self.hint(family), ty, test, body, true) { return (0, text) }
                    let ty_text = self.term(ty, 0, false);
                    let used = self.mentions(body, 0);
                    let name = self.bind(self.hint(family), ty, used);
                    let body = self.term(body, 0, false);
                    self.scope.pop();
                    return (0, format!("∃ {name}: {ty_text}, {body}"))
                }
                if !self.full && let Some(symbol) = self.m.symbol_of(id) && let Some(found) = self.notation(symbol, id, &args, known) { return found }
                if let Some(found) = self.summed(id, &args, known) { return found }
                (ATOM, self.call(id, ls, &args, known))
            }
            Lam(..) => self.redex(t, &args, known),
            Meta(m) => (ATOM, self.write(format!("?{}", m.index()))),
            _ => {
                let mut head = t;
                while let App(f, _) = self.a.get(head) { head = f; }
                if !self.full && let Var(i) = self.a.get(head) && let Some(sign) = self.scope.len().checked_sub(i as usize + 1).and_then(|at| self.signs.get(&at).copied()) {
                    if let [x] = args[..] && sign == declared::NEGATE { return (PREFIX, format!("-{}", self.term(x, PREFIX, true))) }
                    if let [x, y] = args[..] {
                        let (own, l, r) = powers(sign);
                        let (x, y) = (self.term(x, l, true), self.term(y, r, true));
                        return (own, format!("{x} {sign} {y}"))
                    }
                }
                let head = self.term(head, ATOM, false);
                // The proof that a measure goes down isn't written either.
                let (head, args) = match self.a.itself.as_ref().filter(|_| !self.full).and_then(|own| own.written(self.a, &head, &args)) {
                    Some(call) => call,
                    None => (head, args),
                };
                (ATOM, self.applied(head, &args.iter().map(|&x| (x, true)).collect::<Vec<_>>()))
            }
        }
    }

    /// `∑ x ∈ s, f(x)`, for the `sum` that belongs to the type of `s`.
    fn summed(&mut self, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
        let &[.., s, f] = args else { return None };
        let Lam(ty, body) = self.a.get(f) else { return None };
        let name = self.name(id)?;
        let (owner, method) = name.rsplit_once("::")?;
        let symbol = match method { "sum" => "∑", "prod" => "∏", _ => return None };
        let signature = self.signature(id)?;
        if self.full || args.len() != signature.domains.len() { return None }
        let Global(of, _) = self.a.head_of(signature.domains[args.len() - 2]) else { return None };
        if self.m.declared_name(of) != Some(owner) { return None }
        // Everything else has to follow from these two.
        if !matches!(self.shown(id, args, known), Shown::Some(parts) if parts.len() == 2) { return None }
        let from = self.term(s, COMPARE + 1, false);
        let used = self.mentions(body, 0);
        let name = self.bind(self.hint(f), ty, used);
        let body = self.term(body, COMPARE + 1, false);
        self.scope.pop();
        Some((NOT, format!("{symbol} {name} ∈ {from}, {body}")))
    }

    /// A call of a function that was declared with a symbol.
    fn notation(&mut self, symbol: &str, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
        // Everything but the two values has to follow from them.
        let signature = self.signature(id)?;
        if args.len() != signature.domains.len() { return None }
        if symbol == notation::TRANSPOSED {
            let x = self.term(*args.last()?, ATOM, false);
            return Some((ATOM, format!("{x}ᵀ")))
        }
        let &[.., x, y] = args else { return None };
        Some(match symbol {
            "^" => {
                let (own, l, r) = powers("^");
                let (x, y) = (self.term(x, l, known), self.term(y, r, true));
                (own, format!("{x} ^ {y}"))
            }
            notation::JOINED if let Some(text) = self.formatted(id, args) => text,
            notation::JOINED => {
                let (own, l, r) = powers(symbol);
                let (x, y) = (self.term(x, l, known), self.term(y, r, known));
                (own, format!("{x} {symbol} {y}"))
            }
            two_types::TIMES => {
                let (own, l, r) = powers(symbol);
                // The matrix in `2 * A` tells what type the 2 has. For `1 * x` with a
                // vector `x`, it doesn't tell how many rows the 1 has.
                let n = args.len();
                let told = |own: usize, other: usize| (0..n - 2).all(|i| !self.mentions(signature.domains[own], (own - 1 - i) as u32)
                    || self.determines(signature.domains[other], (other - 1 - i) as u32));
                let (first, second) = (told(n - 2, n - 1), told(n - 1, n - 2));
                let (p, q) = (first && self.is_number(x), second && self.is_number(y));
                let (x, y) = (self.term(x, l, p), self.term(y, r, q));
                (own, format!("{x} {symbol} {y}"))
            }
            // The set says what the other value is.
            sets::MEMBER => {
                let (s, x) = if self.m.whole(id) == 0 { (x, y) } else { (y, x) };
                let (x, y) = (self.term(x, COMPARE + 1, true), self.term(s, COMPARE + 1, false));
                (COMPARE, format!("{x} ∈ {y}"))
            }
            "∪" | "∩" | "∖" | sets::WITHIN => {
                let (own, l, r) = powers(symbol);
                let (x, y) = (self.term(x, l, false), self.term(y, r, true));
                (own, format!("{x} {symbol} {y}"))
            }
            notation::WITHIN => {
                let (x, y) = (self.term(x, 0, false), self.term(y, COMPARE + 1, true));
                (COMPARE, format!("|{x}| <= {y}"))
            }
            _ => {
                let Lam(_, body) = self.a.get(y) else { return None };
                // Whether the terms get a proof of `i < n`.
                let proof = if let Pi(_, inner) = self.a.get(*signature.domains.last()?) && let Pi(..) = self.a.get(inner) {
                    let Lam(test, inner) = self.a.get(body) else { return None };
                    Some((test, inner))
                } else { None };
                let bound = self.term(x, COMPARE + 1, true);
                let start = self.scope.len();
                let used = proof.map_or_else(|| self.mentions(body, 0), |(_, inner)| self.mentions(inner, 0) || self.mentions(inner, 1));
                let name = self.bind(self.hint(y), E::NAT, used);
                let body = if let Some((test, inner)) = proof { self.knowing(test, inner, COMPARE + 1) } else { Some(self.term(body, COMPARE + 1, false)) };
                self.scope.truncate(start);
                (NOT, format!("{symbol} {name} < {bound}, {}", body?))
            }
        })
    }

    fn applied(&mut self, head: String, args: &[(E, bool)]) -> String {
        if args.is_empty() { return head }
        if let &[(x, true)] = args && let Some(sign) = self.sign(x) { return format!("{head}({sign})") }
        // Any proof in bars does as well as another. Whoever reads a statement again needs one that is found.
        let hidden = |p: &Self, x| !p.full && !p.statement && !matches!(p.a.get(p.a.solved(x)), Meta(_)) && p.a.in_bars(p.m, x);
        let args: Vec<_> = args.iter().map(|&(x, known)| if hidden(self, x) || self.is_unnamed_proof(x) { "_".into() } else { self.value(x, 0, known) }).collect();
        format!("{head}({})", args.join(", "))
    }

    /// `xs.len()`, for a function that stands in the namespace of the type of its first argument.
    fn by_dot(&mut self, id: u32, args: &[E], shown: &[(usize, bool)]) -> Option<String> {
        // A statement that is read again has to mean the same whatever is imported.
        if self.full || self.statement || self.m.built_by(id).is_some() || self.m.observations.contains_key(&id) { return None }
        let (&(first, _), rest) = shown.split_first()?;
        // `v.push(x)` would change `v`.
        if self.m.lends.get(&id).is_some_and(|l| l.lent(first)) { return None }
        let name = self.name(id)?;
        let (owner, method) = name.rsplit_once("::")?;
        let signature = self.signature(id)?;
        if args.len() < signature.domains.len() { return None }
        let x = args[first];
        match self.a.head_of(*signature.domains.get(first)?) {
            Global(family, _) if *self.name(family)? == *owner => {
                // `lines` is for a `Text`, and not for every `List<u8>`.
                if !self.m.families.contains_key(&family) {
                    let ty = self.type_of(x)?;
                    if !matches!(self.a.head_of(ty), Global(of, _) if of == family) { return None }
                }
            }
            of if of == self.a.get(E::NAT) && owner == "Nat" => {}
            _ => return None,
        }
        // What stands in front has to say what type it has, and `None` or `3` doesn't. A list
        // is written so that it does.
        let mut listed = false;
        let tells = match self.a.head_args(x) {
            (Var(_), _) => true,
            (Global(of, _), given) => match self.m.built_by(of) {
                Some(family) if matches!(&*self.m.families[&family].owner, "List" | "String") => { listed = true; true }
                Some(_) => given.is_empty() || !matches!(self.shown(of, &given, false), Shown::Some(parts) | Shown::Angles(_, parts) if parts.is_empty()),
                None => true,
            },
            _ => owner == "Nat",
        };
        if !tells || self.is_number(x) || self.global(id) != *name { return None }
        let x = if listed { self.value(x, ATOM, false) } else { self.term(x, ATOM, false) };
        let head = format!("{x}.{method}");
        let rest: Vec<_> = rest.iter().map(|&(i, known)| (args[i], known)).collect();
        // A proof has no `()`.
        let empty = rest.is_empty() && matches!(self.m.definitions.get(id as usize), Some(Some(_)));
        Some(self.applied(head, &rest) + if empty { "()" } else { "" })
    }

    fn call(&mut self, id: u32, ls: u32, args: &[E], known: bool) -> String {
        let shown = self.shown(id, args, known);
        // A pair is written `(x, y)`, unless its types have to be there.
        if let Shown::Some(parts) = &shown && let [(x, first), (y, second)] = parts[..] && args.len() == 4
            && self.m.built_by(id).is_some_and(|of| Some(of) == self.m.library(PAIR, "Pair"))
        {
            return format!("({}, {})", self.value(args[x], 0, first), self.value(args[y], 0, second))
        }
        // In `if h: x < y { … }` the source writes `h` for the claim, and the term has this for it.
        if !self.full && let [.., e] = args[..] && let Var(i) = self.a.get(e) && self.scope.len().checked_sub(1 + i as usize).is_some_and(|at| self.tested.contains(&at))
            && ["Condition::yes", "Condition::no"].iter().any(|name| self.is(id, "std::core::condition", name))
        {
            return self.term(e, ATOM, true)
        }
        // The state of a loop is its variables, and Heather finds the proof of what it keeps.
        if !self.full && let [_, _, now, _] = args[..] && self.m.built_by(id).is_some_and(|of| Some(of) == self.m.library("std::core::loop", "Loop::KeptState")) {
            return self.value(now, ATOM, true)
        }
        let levels = self.at_levels(id, ls, args.len(), known);
        if let Shown::Some(parts) = &shown && levels.is_empty() && let Some(text) = self.by_dot(id, args, parts) { return text }
        let name = self.global(id) + &levels;
        // A function that takes nothing is called too: `start()`, `empty<A>()`.
        let end = match &shown {
            Shown::Some(rest) | Shown::Angles(_, rest) if rest.is_empty() && self.m.called.get(&id) == Some(&Called::With(0)) => "()",
            _ => "",
        };
        match shown {
            Shown::Some(shown) => self.applied(name + end, &shown.into_iter().map(|(i, known)| (args[i], known)).collect::<Vec<_>>()),
            Shown::All => self.applied(format!("@{name}"), &args.iter().map(|&x| (x, true)).collect::<Vec<_>>()),
            Shown::Angles(n, rest) => {
                let types: Vec<_> = args[..n].iter().map(|&x| self.term(x, 0, true)).collect();
                let types = types.join(", ");
                // Without `::` the parser takes only a list of plain types.
                let plain = |c: char| c.is_alphanumeric() || "_:,.()[]<>×".contains(c);
                let open = if types.replace(" -> ", "").replace(", ", "").replace(" × ", "").replace("; ", "").chars().all(plain) { "<" } else { "::<" };
                self.applied(format!("{name}{open}{types}>{end}"), &rest.into_iter().map(|(i, known)| (args[i], known)).collect::<Vec<_>>())
            }
        }
    }

    fn signature(&mut self, id: u32) -> Option<Rc<Signature>> {
        if let Some(found) = self.signatures.get(&id) { return Some(found.clone()) }
        let ty = self.m.arena().decl_type(id).ok()?;
        let arity = self.m.arity(id);
        let ls = (0..arity).map(|i| self.a.levels.put(k::LevelExpr::param(i))).collect::<Result<_>>().ok()?;
        let ls = self.a.levels.list(ls).ok()?;
        let mut result = self.a.import(self.m, ty, ls, 0).ok()?;
        let mut domains = vec![];
        while let Pi(a, b) = self.a.get(result) { domains.push(a); result = b; }
        let levels = if arity == 0 { (vec![], 0) } else {
            (domains.iter().chain([&result]).map(|&x| self.universes(x)).collect(), u64::MAX >> (64 - arity.min(64)))
        };
        let found = Rc::new(Signature { domains, result, levels });
        self.signatures.insert(id, found.clone());
        Some(found)
    }

    // The universe parameters that a type determines, as a set.
    fn universes(&self, t: E) -> u64 {
        let (mut todo, mut seen, mut found) = (vec![t], HashSet::default(), 0);
        while let Some(t) = todo.pop() {
            if !seen.insert(t) { continue }
            let node = self.a.get(t);
            let mut see = |l: u32| {
                let l = self.a.levels.written(l);
                if let &[(p, n)] = l.offsets() && l.floor() <= n && p < 64 { found |= 1 << p }
            };
            match node {
                Sort(l) | Unit(l) | Empty(l) | SEmpty(l) => see(l),
                Global(_, ls) | Rec(_, ls) => self.a.levels.args(ls).iter().for_each(|&l| see(l)),
                _ => todo.extend(node.children()),
            }
        }
        found
    }

    /// The universes of a global, where nothing else gives them.
    fn at_levels(&mut self, id: u32, ls: u32, args: usize, known: bool) -> String {
        if ls == 0 { return String::new() }
        let Some(signature) = self.signature(id) else { return String::new() };
        let (parts, all) = &signature.levels;
        let given = parts.iter().take(args).fold(0, |x, y| x | y);
        let rest = if known { parts.iter().skip(args).fold(0, |x, y| x | y) } else { 0 };
        if (given | rest) & all == *all { return String::new() }
        let levels: Vec<_> = self.a.levels.args(ls).to_vec().into_iter().map(|l| self.level(l)).collect();
        self.write(format!(".[{}]", levels.join(", ")))
    }

    // Decide which arguments the reader, and the elaborator, can do without.
    fn shown(&mut self, id: u32, args: &[E], known: bool) -> Shown {
        // How many of them nobody writes, at the end.
        let written = args.len() - if self.full { 0 } else { self.found_again(id, args) };
        let all = |known| (0..written).map(|i| (i, known)).collect();
        let modes = self.m.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let mode = |i: usize| modes.get(i).map_or(Mode::Explicit, |p| p.mode);
        let family = self.m.families.get(&id);
        if family.is_none() && modes.iter().all(|p| p.mode == Mode::Explicit) { return Shown::Some(all(true)) }
        if self.full { return Shown::All }
        // A call takes the hidden parameters along that come before the next
        // argument, so without them it has to be written in full.
        if args.len() < modes.len() && mode(args.len()) != Mode::Explicit { return Shown::All }
        let Some(signature) = self.signature(id) else { return Shown::All };
        if let Some(f) = family {
            // Type parameters of a type are written in angle brackets.
            let types = signature.domains.iter().take(f.params.len()).take_while(|&&a| matches!(self.a.get(a), Sort(_))).count();
            let rest = |n| (n..args.len()).filter(|&i| mode(i) == Mode::Explicit);
            if types == 0 || args.len() < types { return Shown::Some(rest(0).map(|i| (i, true)).collect()) }
            return Shown::Angles(types, rest(types).map(|i| (i, true)).collect());
        }
        let mut open: Vec<_> = (0..args.len()).filter(|&i| mode(i) == Mode::Implicit).collect();
        if known {
            let mut result = signature.result;
            for &a in signature.domains.iter().skip(args.len()).rev() {
                let Ok(x) = self.a.put(Pi(a, result)) else { return Shown::All };
                result = x;
            }
            open.retain(|&i| !self.determines(result, (args.len() - 1 - i) as u32));
        }
        let mut shown = vec![];
        // The last hidden argument that each shown one has to give.
        let mut gives = vec![];
        for j in (0..written).filter(|&j| mode(j) == Mode::Explicit) {
            let Some(&domain) = signature.domains.get(j) else { shown.push((j, true)); continue };
            let mentioned: Vec<_> = open.iter().copied().filter(|&i| i < j && self.mentions(domain, (j - 1 - i) as u32)).collect();
            // `append(Nil, ys)`: a constructor waits for what a later argument says.
            if !self.tells(args[j]) && mentioned.iter().all(|&i| (j + 1..written).any(|k| mode(k) == Mode::Explicit && self.tells(args[k])
                && signature.domains.get(k).is_some_and(|&domain| self.determines(domain, (k - 1 - i) as u32))))
            {
                shown.push((j, true));
                continue
            }
            // `(<)` doesn't say of which type.
            if !mentioned.is_empty() && self.sign(args[j]).is_some() { shown.push((j, true)); continue }
            shown.push((j, mentioned.is_empty()));
            gives.push((j, mentioned.last().copied()));
            open.retain(|i| !mentioned.contains(i) || !self.determines(domain, (j - 1 - i) as u32));
        }
        let Some(&last) = open.last() else { return Shown::Some(shown) };
        if (0..=last).any(|i| mode(i) == Mode::Explicit) { return Shown::All }
        // What stands in the brackets no longer has to come from an argument.
        for (j, known) in &mut shown { *known |= gives.iter().any(|(i, given)| i == j && given.is_none_or(|i| i <= last)); }
        Shown::Angles(last + 1, shown)
    }

    /// How many arguments at the end are proofs that a tactic made, or has yet
    /// to make, where the parameter has a tactic as its default. They have no
    /// text, and a call without them gets them again.
    fn found_again(&mut self, id: u32, args: &[E]) -> usize {
        let m = self.m;
        let Some(defaults) = m.defaults.get(&id).filter(|x| x.len() == args.len()) else { return 0 };
        defaults.iter().zip(args).rev().take_while(|(d, x)| d.tactic.is_some() && self.is_nameless(**x)).count()
    }

    /// Whether this is a call of something without a name, as the lemmas of
    /// `omega` are.
    fn is_nameless(&mut self, mut t: E) -> bool {
        while let Lam(_, body) | MkSquash(_, body) = self.a.get(t) { t = body; }
        match self.a.head_of(t) {
            Global(id, _) => self.name(id).is_none() && self.m.arith_op(id).is_none() && self.m.projection(id).is_none(),
            Meta(_) => true,
            _ => false,
        }
    }

    /// Whether a term has its type from its own text, whatever it is.
    fn tells(&self, x: E) -> bool {
        match self.a.head_of(x) {
            Var(_) => true,
            Global(id, _) => self.m.built_by(id).is_none() && self.m.modes.get(&id).is_none_or(|modes| modes.iter().all(|p| p.mode == Mode::Explicit)),
            _ => false,
        }
    }

    /// Whether comparing something with this type always finds the variable.
    fn determines(&self, t: E, i: u32) -> bool {
        let (mut todo, mut seen) = (vec![(t, i, 0)], HashSet::default());
        while let Some((t, i, under)) = todo.pop() {
            if self.a.bound(t) <= i || !seen.insert((t, i)) { continue }
            match self.a.get(t) {
                Var(j) => if i == j { return true },
                App(..) => {
                    let (head, args) = self.a.head_args(t);
                    match head {
                        // As a function of bound variables only it is what stands there.
                        Var(j) if i == j => {
                            let mut vars: Vec<_> = args.iter().map(|&x| match self.a.get(x) { Var(v) if v < under => Some(v), _ => None }).collect();
                            vars.sort_unstable();
                            if vars.iter().all(Option::is_some) && vars.windows(2).all(|w| w[0] != w[1]) { return true }
                        }
                        Global(..) | Var(_) => todo.extend(args.into_iter().map(|x| (x, i, under))),
                        _ => {}
                    }
                }
                Fst(_) | Snd(_) | ElimNat(..) | J(..) | ElimSquash(..) => {}
                node => { let _ = node.map(|x, by| { todo.push((x, i + by, under + by)); Ok(x) }); }
            }
        }
        false
    }

    // Operators

    /// The operator that a term applies, if writing it gives this term again.
    fn operation(&mut self, t: E) -> Option<(&'static str, Vec<E>)> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let m = self.m;
        let plain = |op: Binary| m.designated(&op).is_none();
        if let [x, y] = args[..] {
            let found = if let Some(op) = m.arith_op(id) {
                let kind = match op { "+" => Binary::Add, "*" => Binary::Mul, "<=" => Binary::Le, _ => Binary::Lt };
                plain(kind).then_some(op)
            } else if self.is(id, "std::num::nat", "sub") && plain(Binary::Sub) && !matches!(self.a.get(y), Lit(1)) {
                Some("-")
            } else if self.is(id, "std::num::nat", "Divides") || self.is(id, "std::num::int", "Int::Divides") {
                Some("∣")
            } else if self.is(id, "std::core::bool", "Bool::and") && plain(Binary::And) {
                Some("&&")
            } else if self.is(id, "std::core::bool", "Bool::or") && plain(Binary::Or) {
                Some("||")
            } else { None };
            if let Some(op) = found { return Some((op, vec![x, y])) }
        }
        if let [x] = args[..] && self.is(id, "std::core::bool", "Bool::not") && m.operator("!").is_none() { return Some(("!", vec![x])) }
        if let [x, y] = args[..] && let Some(op) = [("div", "/", Binary::Div), ("mod", "%", Binary::Rem)].into_iter()
            .find(|x| self.is(id, "std::num::nat", x.0) && plain(x.2)) {
            return Some((op.1, vec![x, y]))
        }
        if let Some((op, given)) = self.meant(t) && !matches!(op, "count" | "[]" | LITERAL) {
            let kind = match op {
                "+" => Some(Binary::Add), "-" if given.len() == 2 => Some(Binary::Sub), "*" => Some(Binary::Mul),
                "/" => Some(Binary::Div), "%" => Some(Binary::Rem), "<" => Some(Binary::Lt), "<=" => Some(Binary::Le),
                _ => None,
            };
            // With everything shown, so is the proof that an inverse takes.
            if kind.is_none_or(plain) && (kind.is_some() || m.operator(op).is_none()) && !(self.full && op == declared::INVERSE) {
                if op == "+" && plain(Binary::Sub) && m.operator("-").is_none() && !self.subtracts(id)
                    && let Some(("-", y)) = self.operation(given[1]) && let [y] = y[..] { return Some(("-", vec![given[0], y])) }
                return Some((op, given))
            }
        }
        let (class, field) = self.m.projection(id)?;
        let f = &m.families[&class];
        if !f.class { return None }
        let given = args.get(f.params.len() + 1..)?.to_vec();
        let field = &f.projections[field];
        let linked = LINKED.into_iter().find(|op| m.operator(op).is_some_and(|(c, name)| c == class && name == field));
        if let Some(op) = linked { return (given.len() == if op == "!" { 1 } else { 2 }).then_some((op, given)) }
        // With everything shown, so is the proof that an inverse takes.
        if self.full && f.operators.iter().any(|o| o.0 == declared::INVERSE && f.projections[o.1] == *field) { return None }
        if let Some((op, operands)) = f.operators.iter().find(|o| f.projections[o.1] == *field).and_then(|o| declared::shown(&o.0)) {
            let designated = matches!(op, "+" | "-" | "*" | "/" | "%" | "<" | "<=") && operands == 2 && m.operator(op).is_some();
            let carrier = self.a.get(*args.first()?);
            if given.len() != operands || designated || carrier == Nat { return None }
            // `x - y` is `x + -y`, unless the type has its own subtraction.
            if op == "+" && matches!(carrier, Var(_)) && plain(Binary::Sub) && m.operator("-").is_none()
                && let Some(("-", y)) = self.operation(given[1]) && let [y] = y[..] { return Some(("-", vec![given[0], y])) }
            return Some((op, given))
        }
        None
    }

    /// What the instances of the operator classes say.
    fn meanings(&mut self) -> Rc<HashMap<u32, Vec<Meaning>>> {
        if let Some(found) = &self.meanings { return found.clone() }
        let m = self.m;
        let mut found: HashMap<u32, Vec<Meaning>> = HashMap::default();
        let symbols = operators::OPERATORS.into_iter().chain([("count", "Position", "position"), ("[]", "Index", "get"), (LITERAL, "FromList", "from_list")]);
        for (symbol, class, method) in symbols {
            let home = if symbol == LITERAL { loops::LIST } else { operators::HOME };
            let Some(class) = m.library(home, &format!("Operator::{class}")) else { continue };
            let family = &m.families[&class];
            let Some(field) = family.projections.iter().position(|p| p == method) else { continue };
            let ids: Vec<_> = m.instances.candidates(std::iter::once(instance::Head::Global(class))
                .chain(family.params.iter().map(|_| instance::Head::Any)).collect()).map(|x| x.0).filter(|&id| m.knows(id)).collect();
            for id in ids {
                let Some((params, operands, term)) = self.method(id, class, field) else { continue };
                // `rem := imod` leaves the operands out.
                let taken = match symbol { "neg" | "count" | "[]" => operands, _ => operands.max(2) };
                let Some(term) = self.with_operands(term, taken - operands) else { continue };
                let operands = taken;
                let (Global(head, _), args) = self.a.head_args(term) else { continue };
                // One that only passes its operands on would be found everywhere.
                if args.is_empty() { continue }
                let symbol = if symbol == "neg" { "-" } else { symbol };
                found.entry(head).or_default().push(Meaning { symbol, params, operands, term });
            }
        }
        // `x + y` of rationals computes to `radd(x, y)`, as the instance of their field says.
        let mut classes: Vec<_> = m.families.iter().filter(|(_, f)| f.class).map(|(&id, f)| (id, f.params.len())).collect();
        classes.sort_unstable();
        for (class, params) in classes {
            let mut ids: Vec<_> = m.instances.candidates(std::iter::once(instance::Head::Global(class))
                .chain((0..params).map(|_| instance::Head::Any)).collect()).map(|x| x.0).filter(|&id| m.knows(id)).collect();
            ids.sort_unstable();
            for id in ids { self.declared_meanings(id, &mut found); }
        }
        let found = Rc::new(found);
        self.meanings = Some(found.clone());
        found
    }

    /// What an instance has for the operators that its class, or one that the
    /// class extends, declares.
    fn declared_meanings(&mut self, id: u32, found: &mut HashMap<u32, Vec<Meaning>>) {
        let m = self.m;
        let Some((params, body)) = self.instance_body(id) else { return };
        let numbers = self.has_every_number(id);
        let mut todo = vec![body];
        while let Some(x) = todo.pop() {
            let (Global(ctor, _), fields) = self.a.head_args(x) else { continue };
            let Some(family) = m.built_by(ctor).and_then(|id| m.families.get(&id)).filter(|f| f.class) else { continue };
            let Some(fields) = fields.get(family.params.len()..) else { continue };
            todo.extend(fields);
            for (op, field) in &family.operators {
                let (Some((symbol, taken)), Some(&(mut term))) = (declared::shown(op), fields.get(*field)) else { continue };
                if matches!(symbol, "0" | "1" | declared::NUMERAL) && !numbers { continue }
                let mut operands = 0;
                while let Lam(_, inner) = self.a.get(term) { term = inner; operands += 1; }
                let Some(term) = self.with_operands(term, taken.saturating_sub(operands)) else { continue };
                let (Global(head, _), args) = self.a.head_args(term) else { continue };
                // The function has these operands last, and no others.
                // `P ↔ Q` has a sign of its own, and is `≈` for statements.
                if self.is(head, "std::core::logic", "Iff") { continue }
                if operands > taken || args.len() < taken || m.projection(head).is_some() || m.arith_op(head).is_some()
                    || !args[args.len() - taken..].iter().zip((0..taken as u32).rev()).all(|(&x, i)| self.a.get(x) == Var(i)) { continue }
                found.entry(head).or_default().push(Meaning { symbol, params, operands: taken, term });
            }
        }
    }

    /// `f(x, y)`, for the `f` of an instance that leaves this many operands out.
    fn with_operands(&mut self, f: E, count: usize) -> Option<E> {
        let mut f = self.a.shift(f, count as u32).ok()?;
        for i in (0..count as u32).rev() { f = self.a.put(Var(i)).and_then(|x| self.a.put(App(f, x))).ok()?; }
        Some(f)
    }

    /// Whether numerals of any size stand for values of the type that this
    /// instance is for. For words they don't, and a multiset has only `0`.
    fn has_every_number(&mut self, id: u32) -> bool {
        let m = self.m;
        let Some(signature) = self.signature(id) else { return false };
        let (Global(class, _), args) = self.a.head_args(signature.result) else { return false };
        let Some(Global(carrier, _)) = args.first().map(|&t| self.a.head_of(t)) else { return false };
        if !m.gives_operators(class).contains(&declared::NUMERAL) { return false }
        let Some(literal) = m.library(operators::HOME, "Operator::Literal") else { return true };
        let Some(limit) = m.families[&literal].projections.iter().position(|p| p == "limit") else { return true };
        let ids: Vec<_> = m.candidates(vec![instance::Head::Global(literal), instance::Head::Global(carrier)]).iter().map(|x| x.0).collect();
        // `None`, or `Some(most)`.
        !ids.into_iter().any(|id| self.method(id, literal, limit).is_some_and(|(_, _, limit)| self.a.head_args(limit).1.len() == 2))
    }

    /// The body of an instance, and how many parameters it is under.
    fn instance_body(&mut self, id: u32) -> Option<(usize, E)> {
        let &body = self.m.definitions.get(id as usize)?.as_ref()?;
        let ls = self.a.levels.list(vec![0; self.m.arity(id) as usize]).ok()?;
        let mut body = self.a.import(self.m, body, ls, 0).ok()?;
        let mut params = 0;
        while let Lam(_, inner) = self.a.get(body) { body = inner; params += 1; }
        Some((params, body))
    }

    // The body of a method in an instance, under all its parameters.
    fn method(&mut self, id: u32, class: u32, field: usize) -> Option<(usize, usize, E)> {
        let m = self.m;
        let (params, body) = self.instance_body(id)?;
        let (Global(ctor, _), fields) = self.a.head_args(body) else { return None };
        if m.built_by(ctor) != Some(class) { return None }
        let mut body = *fields.get(m.families[&class].params.len() + field)?;
        let mut operands = 0;
        while let Lam(_, inner) = self.a.get(body) { body = inner; operands += 1; }
        Some((params, operands, body))
    }

    /// `at` from the halves that were found: `p` for `p.fst` and `p.snd`, and `(i, j)`
    /// for others if that is one of the `pairs` to write. False if they don't fit.
    fn join_halves(&mut self, found: &mut [Option<E>], pairs: bool) -> bool {
        let halves = std::mem::take(&mut self.halves);
        for &(at, half, types, x) in &halves {
            let other = halves.iter().find(|h| h.0 == at && h.1 != half).map(|h| h.3);
            let whole = |el: &Self, x| match el.a.head_args(x) {
                (Global(id, _), of) if let [_, _, p] = of[..] && let Some((family, half)) = el.m.projection(id)
                    && Some(family) == el.m.library(PAIR, "Pair") => Some((p, half)),
                _ => None,
            };
            let place = match (whole(self, x), other.map(|y| whole(self, y))) {
                (Some((p, own)), None) if own == half => Some(p),
                (Some((p, own)), Some(Some((q, _)))) if own == half && p == q => Some(p),
                _ => None,
            };
            let place = match (place, other, self.m.library(PAIR, "Pair")) {
                (Some(p), ..) => p,
                (None, Some(y), Some(pair)) if pairs && types.iter().all(|&ty| self.a.is_closed(ty)) => {
                    let given = if half == 0 { [types[0], types[1], x, y] } else { [types[0], types[1], y, x] };
                    let ctor = self.m.families[&pair].first_ctor();
                    let Ok(ls) = self.a.levels.list(vec![0; self.m.arity(ctor) as usize]) else { return false };
                    let Ok(p) = self.a.put(Global(ctor, ls)).and_then(|f| self.a.apply(f, &given)) else { return false };
                    p
                }
                _ => return false,
            };
            match found[at] {
                Some(old) if !self.same(old, place) => return false,
                _ => found[at] = Some(place),
            }
        }
        true
    }

    /// The symbol that an instance gives to this call, with its operands.
    fn meant(&mut self, t: E) -> Option<(&'static str, Vec<E>)> {
        let Global(id, _) = self.a.head_of(t) else { return None };
        let meanings = self.meanings();
        for x in meanings.get(&id)? {
            let mut found = vec![None; x.params + x.operands];
            self.halves.clear();
            if !self.matches_part(x.term, t, &mut found) { continue }
            // Without the proof, nothing says that `xs[i]` could be written here.
            let pairs = x.symbol == "[]" && x.operands == 3 && self.mentions(x.term, 0);
            if !self.join_halves(&mut found, pairs) { continue }
            let mut given = found.split_off(x.params);
            // `xs[i]` can have a proof that is made of the one that the instance gets.
            if x.symbol == "[]" && given.last() == Some(&None) { given.pop(); }
            // Nor does it matter how one knows that a list fits.
            if x.symbol == LITERAL { given.truncate(1); }
            let Some(given) = given.into_iter().collect() else { continue };
            return Some((x.symbol, given))
        }
        None
    }

    /// Whether the type that this function gives has its own subtraction.
    fn subtracts(&mut self, id: u32) -> bool {
        let Some(ty) = self.signature(id).map(|s| self.a.head_of(s.result)) else { return false };
        let meanings = self.meanings();
        meanings.iter().any(|(&f, all)| all.iter().any(|x| x.symbol == "-" && x.operands == 2)
            && self.signature(f).is_some_and(|s| self.a.head_of(s.result) == ty))
    }

    // `i`, for the number that `i` counts as.
    fn position(&mut self, t: E) -> Option<E> {
        match self.meant(t)? { ("count", given) => given.first().copied(), _ => None }
    }

    /// Whether this is an operator at a type that its operands call something
    /// else. With `x: Byte`, `BitVec::to_nat(x + x)` adds in `BitVec(8)`, and
    /// `(x + x).to_nat()` would add in `Byte`.
    fn renamed(&mut self, t: E) -> bool {
        let (Global(id, _), args) = self.a.head_args(t) else { return false };
        if self.m.projection(id).is_none() { return false }
        let Some((_, operands)) = self.operation(t) else { return false };
        let Some(&carrier) = args.first() else { return false };
        operands.into_iter().any(|x| self.type_name(x).is_some_and(|name| !matches!(self.a.head_of(carrier), Global(id, _) if id == name)))
    }

    /// `(out: A, errors: B)`.
    fn named_type(&mut self, names: &[String], mut ty: E) -> Option<String> {
        let mut parts = vec![];
        for _ in 1..names.len() {
            let (Global(_, _), args) = self.a.head_args(ty) else { return None };
            let &[first, rest] = &args[..] else { return None };
            parts.push(first);
            ty = rest;
        }
        parts.push(ty);
        let parts: Vec<_> = names.iter().zip(parts).map(|(name, ty)| format!("{name}: {}", self.term(ty, 0, false))).collect();
        Some(format!("({})", parts.join(", ")))
    }

    /// `x.out`, for a part of a tuple whose type names its parts.
    fn part(&mut self, t: E) -> Option<String> {
        let pair = self.m.library(PAIR, "Pair")?;
        let (mut x, mut path) = (t, vec![]);
        while let (Global(id, _), args) = self.a.head_args(x) && let &[_, _, p] = &args[..]
            && let Some((family, field)) = self.m.projection(id) && family == pair
        {
            x = p;
            path.insert(0, if field == 0 { "fst" } else { "snd" });
            let Some(ty) = self.type_of(x) else { continue };
            let Some((names, _)) = self.a.part_names(self.m, ty).ok()? else { continue };
            let i = (0..names.len()).find(|&i| named::steps(i, names.len()).eq(path.iter().copied()))?;
            if names[i] == "_" { return None }
            let x = self.term(x, ATOM, false);
            return Some(if x == kept::RESULT { names[i].clone() } else { format!("{x}.{}", names[i]) })
        }
        None
    }

    /// The type of a variable, a call or a choice, as far as it is plain.
    fn type_of(&mut self, x: E) -> Option<E> {
        match self.a.head_args(x) {
            (Var(i), args) if args.is_empty() => {
                let ty = *self.types.get(&self.scope.len().checked_sub(i as usize + 1)?)?;
                self.a.shift(ty, i + 1).ok()
            }
            (Global(id, _), args) => {
                let signature = self.signature(id)?;
                if args.len() != signature.domains.len() { return None }
                self.a.instantiate(signature.result, &args).ok()
            }
            // An `if` or a `match` says what it gives.
            (Rec(id, _), args) => {
                let family = self.m.families.get(self.m.recursors.get(&id)?)?;
                if Arena::major(self.m, id)? + 1 != args.len() || family.members != 1 { return None }
                let of = &args[args.len() - family.indices - 1..];
                self.a.apply(args[family.params.len()], of).and_then(|t| self.a.beta(t)).ok()
            }
            _ => None,
        }
    }

    /// The type of a variable or a call, as it was written.
    fn plain_type(&mut self, x: E) -> Option<E> {
        Some(match self.a.head_args(x) {
            (Var(i), args) if args.is_empty() => *self.types.get(&self.scope.len().checked_sub(i as usize + 1)?)?,
            (Global(id, _), args) => {
                let signature = self.signature(id)?;
                if args.len() != signature.domains.len() { return None }
                signature.result
            }
            _ => return None,
        })
    }

    /// The name of a type that a variable or a call has, such as `Byte`.
    fn type_name(&mut self, x: E) -> Option<u32> {
        let ty = self.plain_type(x)?;
        match self.a.head_of(ty) { Global(id, _) if self.m.names_type(id) => Some(id), _ => None }
    }

    /// `i.to_nat()`, where that is a method of the type of `i`.
    fn counted(&mut self, t: E) -> Option<String> {
        let x = self.position(t)?;
        let Global(id, _) = self.a.head_of(t) else { return None };
        if self.full || self.m.projection(id).is_some() || self.is_number(x) || self.renamed(x) { return None }
        let name = self.name(id)?;
        let (owner, method) = name.rsplit_once("::")?;
        let signature = self.signature(id)?;
        let Global(family, _) = self.a.head_of(*signature.domains.last()?) else { return None };
        if self.m.families.get(&family)?.owner != owner { return None }
        let x = self.term(x, ATOM, false);
        Some(format!("{x}.{method}()"))
    }

    /// Whether this is a proof from what is in scope that `xs[i]` doesn't find.
    /// It takes the oldest that says it.
    fn is_later(&mut self, proof: E) -> bool {
        let (head, given) = self.a.head_args(proof);
        // For `A[i, j]` there is one proof for each number.
        if let (Global(id, _), [_, _, row, column]) = (head, &given[..]) && self.is(id, "std::core::logic", "And::mk") {
            return self.is_later(*row) || self.is_later(*column)
        }
        let Var(i) = head else { return false };
        // What a function in scope gives.
        if !given.is_empty() { return true }
        let Some(own) = self.scope.len().checked_sub(i as usize + 1) else { return true };
        if self.scope[own].ends_with('✝') { return true }
        let Some(&ty) = self.types.get(&own) else { return false };
        (0..own).any(|at| !self.scope[at].ends_with('✝')
            && self.types.get(&at).is_some_and(|&x| self.a.shift(x, (own - at) as u32) == Ok(ty)))
    }

    /// Whether `xs[i]` would have another type than this term. An instance is
    /// for the lowest universe, and `xs: List<Byte>` has no `BitVec(8)`.
    fn has_other_items(&mut self, t: E, xs: E) -> bool {
        let (Global(_, ls), given) = self.a.head_args(t) else { return true };
        if self.a.levels.args(ls).to_vec().into_iter().any(|l| self.a.levels.tactic_level(l).is_ok_and(|l| l != k::LevelExpr::zero())) { return true }
        let Some(ty) = self.plain_type(xs) else { return false };
        let of = self.a.head_args(ty).1;
        of.iter().any(|&x| matches!(self.a.head_of(x), Global(id, _) if self.m.names_type(id)
            && !given.iter().any(|&y| matches!(self.a.head_of(y), Global(other, _) if other == id))))
    }

    /// `[a, b]`, for something else that is made from this list. Its type says
    /// what it is, so where nothing tells that, `([a, b]: T)`.
    fn made_from_list(&mut self, t: E, known: bool) -> Option<(u8, String)> {
        let (LITERAL, given) = self.meant(t)? else { return None };
        let mut rest = given[0];
        while let Some([_, tail]) = self.constructed(rest, "List", "Cons").as_deref() { rest = *tail; }
        self.constructed(rest, "List", "Nil")?;
        let ty = if known { None } else { Some(self.type_of(t)?) };
        let text = if rest == given[0] { "[]".into() } else {
            let (Global(id, _), args) = self.a.head_args(given[0]) else { return None };
            self.list(id, &args, true)?.1
        };
        Some((ATOM, match ty { Some(ty) => format!("({text}: {})", self.term(ty, 0, false)), None => text }))
    }

    /// The `i: Index(xs)` or `k: Key(m)` that this is the number/key of, for the same container.
    fn index_of(&mut self, at: E, xs: E) -> Option<E> {
        let (Global(id, _), args) = self.a.head_args(at) else { return None };
        let (family, 0) = self.m.projection(id)? else { return None };
        if self.m.library("std::data::list::index", "Index") == Some(family) {
            // The type of the items, the list, the kind of number and what is known about it.
            return if let [_, own, _, _, i] = args[..] && own == xs { Some(i) } else { None }
        }
        if self.m.library("std::data::map::key", "Key") == Some(family) {
            // The map type, `Keyed` instance, the map, and the key.
            return if let [_, _, own, k] = args[..] && own == xs { Some(k) } else { None }
        }
        None
    }

    /// `xs[i]`, if reading that gives the same term.
    fn element(&mut self, t: E) -> Option<(u8, String)> {
        let ("[]", given) = self.meant(t)? else { return None };
        let [xs, i, ref proof @ ..] = given[..] else { return None };
        if self.full || proof.iter().any(|&p| self.is_later(p)) || self.has_other_items(t, xs) { return None }
        let i = self.position(i).unwrap_or(i);
        let i = self.index_of(i, xs).unwrap_or(i);
        let xs = self.term(xs, ATOM, false);
        // `A[i, j]` is `A[(i, j)]`.
        let i = match self.a.head_args(i) {
            (Global(id, _), given) if let [.., i, j] = given[..] && given.len() == 4
                && self.m.built_by(id).is_some_and(|of| Some(of) == self.m.library(PAIR, "Pair")) =>
                format!("{}, {}", self.term(i, 0, false), self.term(j, 0, false)),
            _ => self.term(i, 0, false),
        };
        Some((ATOM, format!("{xs}[{i}]")))
    }

    /// `x && y` and `x || y`, where `y` needs what `x` says.
    fn joined(&mut self, t: E) -> Option<(u8, String)> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let [x, next] = args[..] else { return None };
        let Lam(claim, y) = self.a.get(next) else { return None };
        if !self.mentions(y, 0) { return None }
        let (op, _) = [("&&", "Condition::also"), ("||", "Condition::unless")].into_iter().find(|x| self.is(id, "std::core::condition", x.1))?;
        if self.m.designated(if op == "&&" { &Binary::And } else { &Binary::Or }).is_some() || self.full { return None }
        let (own, l, r) = powers(op);
        let x = self.condition(x, l);
        self.unnamed(Some(claim));
        let y = self.condition(y, r);
        self.scope.pop();
        Some((own, format!("{x} {op} {y}")))
    }

    /// An order that an instance defines by this one, as `x < y` on words is
    /// by their numbers. Both give the same test.
    fn compared(&mut self, claim: E) -> Option<(&'static str, [E; 2])> {
        let (Global(id, _), args) = self.a.head_args(claim) else { return None };
        let given = *<&[E; 2]>::try_from(&args[..]).ok()?;
        let op = self.m.arith_op(id)?;
        let (op, given) = match self.a.get(given[0]) { Succ(x) if op == "<=" => ("<", [x, given[1]]), _ => (op, given) };
        for x in self.meanings().values().flatten().filter(|x| x.symbol == op && x.operands == 2) {
            let (Global(order, _), args) = self.a.head_args(x.term) else { continue };
            let Some(&Some(body)) = self.m.definitions.get(order as usize) else { continue };
            let Ok(body) = self.a.levels.list(vec![0; self.m.arity(order) as usize]).and_then(|ls| self.a.import(self.m, body, ls, 0))
                .and_then(|f| self.a.apply(f, &args)).and_then(|x| self.a.beta(x)) else { continue };
            let (Global(id, _), sides) = self.a.head_args(body) else { continue };
            if self.m.arith_op(id) != Some(op) || sides.len() != 2 { continue }
            let mut found = vec![None; x.params + 2];
            if !(self.matches(sides[0], given[0], &mut found) && self.matches(sides[1], given[1], &mut found)) { continue }
            if let [Some(p), Some(q)] = found[x.params..] { return Some((op, [p, q])) }
        }
        None
    }

    /// Whether this is only a number, so that its text doesn't tell its type.
    fn is_number(&mut self, x: E) -> bool {
        matches!(self.a.get(x), Lit(_) | Big(_)) || self.word(x).is_some() || match self.operation(x) {
            Some((declared::NUMERAL, args)) => !matches!(self.a.get(args[0]), Lit(0 | 1)),
            Some(("+" | "-" | "*" | "/" | "%", args)) => args.iter().all(|&x| self.is_number(x)),
            Some((_, args)) => args.is_empty(),
            None => self.raised(x).is_some() || self.base(x).is_some_and(|x| self.is_number(x)),
        }
    }

    /// The `x` of `x ^ n`.
    fn base(&mut self, t: E) -> Option<E> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        (self.m.symbol_of(id) == Some("^") && args.len() == self.signature(id)?.domains.len()).then(|| args[args.len() - 2])
    }

    /// The type of a number that is written without it.
    fn float_type(&mut self, x: E) -> Option<String> {
        if let Some(x) = self.base(x) { return self.float_type(x) }
        let Some(ty) = self.type_of(x) else {
            // The operands have the same type.
            return self.operation(x)?.1.into_iter().find_map(|x| self.float_type(x))
        };
        Some(self.term(ty, 0, false))
    }

    /// Whether two sides are numbers, and one has a `↑`, so that nothing says what type they have.
    fn both_float(&mut self, x: E, y: E) -> bool {
        !self.full && self.is_number(x) && self.is_number(y) && (self.floats(x) || self.floats(y))
    }

    fn floats(&mut self, x: E) -> bool {
        self.raised(x).is_some() || self.base(x).is_some_and(|x| self.floats(x)) || self.operation(x).is_some_and(|(_, args)| args.iter().any(|&x| self.floats(x)))
    }

    /// The `x` of `↑x`, from one step or from the shortest way of several.
    fn raised(&mut self, t: E) -> Option<E> {
        if self.full { return None }
        // A number is written without it.
        let number = |el: &Self, x| el.a.words(el.a.get(x)).is_some();
        if let Some((declared::NUMERAL, args)) = self.operation(t) { return args.first().copied().filter(|&x| !number(self, x)) }
        let (mut found, mut at, mut way) = (None, t, vec![]);
        while let (Global(id, _), args) = self.a.head_args(at)
            && (self.m.symbol_of(id) == Some(cast::UP) || self.m.whole_number() == Some(id)) {
            let modes = self.m.modes.get(&id).map_or(&[][..], Vec::as_slice);
            let slot = (0..args.len()).find(|&i| !modes.get(i).is_some_and(|p| matches!(p.mode, Mode::Implicit | Mode::Inst)))?;
            if slot + 1 != args.len() || number(self, args[slot]) { break }
            way.insert(0, id);
            let (from, to) = self.m.step_of(id).ok()?;
            // A function to every type of a class is for those that no other goes to.
            if to == cast::Kind::Any && !args.first().is_some_and(|&t| matches!(self.a.head_of(t), Var(_))) { break }
            let (_, to) = self.m.step_of(*way.last()?).ok()?;
            // One step is always the way. Of several, only the shortest, and a
            // `Nat` could have a way of its own.
            if way.len() > 1 && (from == cast::Kind::Nat || self.m.ways(from, to) != [way.clone()]) { break }
            at = args[slot];
            found = Some(at);
        }
        found
    }

    // The number of a word that could be written as one.
    fn word(&mut self, t: E) -> Option<String> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let [width, code] = args[..] else { return None };
        if self.full || !self.is(id, "std::data::bitvec::core", "BitVec::of_nat") { return None }
        let n = self.a.words(self.a.get(code))?.to_vec();
        let fits = n.is_empty() || matches!(self.a.get(width), Lit(w) if (n.len() as u64 * 64 - u64::from(n.last()?.leading_zeros())) <= w);
        (fits && self.m.library(operators::HOME, "Operator::Literal").is_some()).then(|| k1_arena::nat::decimal(&n))
    }

    fn infix(&mut self, op: &str, args: &[E], known: bool) -> (u8, String) {
        match *args {
            // The proof that it has an inverse goes without saying.
            [x, _] if op == declared::INVERSE => (ATOM, format!("{}⁻¹", self.term(x, ATOM, false))),
            [x, y] if op == "*" && let Some((declared::INVERSE, over)) = self.operation(y) => {
                let (own, l, r) = powers("/");
                let (x, y) = (self.term(x, l, false), self.term(over[0], r, false));
                (own, format!("{x} / {y}"))
            }
            [x] => (PREFIX, format!("{op}{}", self.term(x, PREFIX, false))),
            [x, y] => {
                let (own, l, r) = powers(op);
                // A count has a type of its own.
                let count = matches!(op, "<<" | ">>");
                let number = !count && self.is_number(x);
                let y = if count { self.position(y).unwrap_or(y) } else { y };
                if !count && self.both_float(x, y) {
                    // Where a module links an operator to a class, only an operand tells the type.
                    if !matches!(op, "<" | "<=" | "≈" | "#" | "∣") && self.m.operator(op).is_none() { return (own, format!("{} {op} {}", self.term(x, l, known), self.term(y, r, true))) }
                    if let Some(ty) = self.float_type(x) {
                        return (own, format!("({}: {ty}) {op} {}", self.term(x, 0, true), self.term(y, r, true)))
                    }
                }
                let (x, y) = (self.term(x, l, number), self.term(y, r, !number));
                (own, format!("{x} {op} {y}"))
            }
            _ => (ATOM, self.write(op)),
        }
    }

    // Records

    fn record(&mut self, t: E, id: u32, args: &[E]) -> Option<(u8, String)> {
        let m = self.m;
        if let Some((family, field)) = self.m.projection(id) {
            let f = &m.families[&family];
            let at = f.params.len() + f.indices;
            let base = *args.get(at)?;
            if !self.full && args.len() >= 3 && self.m.library(PAIR, "Pair") == Some(family) {
                let head = (0..args.len() - 3).try_fold(t, |t, _| match self.a.get(t) { App(f, _) => Some(f), _ => None })?;
                if let Some(text) = self.part(head) {
                    let rest: Vec<_> = args[3..].iter().map(|&x| (x, true)).collect();
                    return Some((ATOM, self.applied(text, &rest)))
                }
            }
            // An instance without a name is found again from the arguments.
            let unnamed = if let Global(instance, _) = self.a.head_of(base) { self.name(instance).is_some_and(|n| n.starts_with('$')) } else { false };
            let base = if unnamed { self.term(*args.first().filter(|_| f.class)?, ATOM, false) } else { self.receiver(base, &f.projections[field]) };
            let text = format!("{base}.{}", f.projections[field]);
            let hidden = f.hidden.iter().find(|h| h.0 == field).map_or(&[][..], |h| &h.1);
            let rest: Vec<_> = args[at + 1..].iter().enumerate().filter(|(i, _)| !hidden.get(*i).is_some_and(|&h| h)).map(|(_, &x)| (x, true)).collect();
            return Some((ATOM, self.applied(text, &rest)));
        }
        let family = m.built_by(id)?;
        let f = &m.families[&family];
        let (params, fields) = args.split_at_checked(f.params.len())?;
        if !f.eta || fields.len() != f.projections.len() { return None }
        // Another first part leaves nothing of a pair to go on from.
        if self.m.library(PAIR, "Pair") == Some(family) { return None }
        let (base, changes) = self.changes(family, params, fields)?;
        let base = self.term(base, UPDATE, false);
        let changes: Vec<_> = changes.into_iter().map(|(name, x)| format!("{name} = {}", self.term(x, 0, true))).collect();
        Some((UPDATE, format!("{base} with {{ {} }}", changes.join(", "))))
    }

    // A field of a parent is written as if it were the record's own.
    fn receiver(&mut self, mut x: E, field: &str) -> String {
        while let (Global(id, _), args) = self.a.head_args(x)
            && let Some((family, at)) = self.m.projection(id)
            && let f = &self.m.families[&family]
            && at < f.parents.len() && !f.projections.iter().any(|p| p == field)
            && args.len() == f.params.len() + 1
        { x = args[f.params.len()]; }
        // An unnamed bound is reached through its type.
        if let Var(i) = self.a.get(x) && let Some(name) = self.scope.len().checked_sub(i as usize + 1).map(|at| &self.scope[at])
            && let Some(of) = name.strip_prefix(BOUND) {
            let text = if of.starts_with(OPAQUE) { format!("({of})") } else { of.to_owned() };
            return self.write(text);
        }
        self.term(x, ATOM, false)
    }

    /// The record that a constructor call changes, and the fields it sets.
    fn changes(&mut self, family: u32, params: &[E], fields: &[E]) -> Option<(E, Vec<(String, E)>)> {
        let m = self.m;
        let f = &m.families[&family];
        let mut base = None;
        for (i, &x) in fields.iter().enumerate() {
            let found = self.kept(family, params, i, x).or_else(|| {
                // A parent changed in place shows the record it belongs to.
                let (parent, args) = self.parent_fields(f, i, x)?;
                let (outer, inner) = args.split_at(m.families[&parent].params.len());
                let (old, _) = self.changes(parent, outer, inner)?;
                self.kept(family, params, i, old)
            });
            if let Some(x) = found { base = Some(x); break }
        }
        let base = base?;
        let mut changes = vec![];
        for (i, &x) in fields.iter().enumerate() {
            if let Some(old) = self.kept(family, params, i, x) && self.same(old, base) { continue }
            if let Some((parent, args)) = self.parent_fields(f, i, x)
                && let (outer, inner) = args.split_at(m.families[&parent].params.len())
                && let Some((old, more)) = self.changes(parent, outer, inner)
                && let Some(old) = self.kept(family, params, i, old) && self.same(old, base)
            {
                changes.extend(more);
                continue
            }
            changes.push((f.projections[i].clone(), x));
        }
        (!changes.is_empty()).then_some((base, changes))
    }

    /// The parent built at field `i`, and what its constructor is given.
    fn parent_fields(&self, f: &Family, i: usize, x: E) -> Option<(u32, Vec<E>)> {
        let &parent = f.parents.get(i)?;
        let (Global(ctor, _), args) = self.a.head_args(x) else { return None };
        let p = self.m.families.get(&parent)?;
        (self.m.built_by(ctor) == Some(parent) && args.len() == p.params.len() + p.projections.len())
            .then_some((parent, args))
    }

    // `s`, if this is field `i` of `s`.
    // An update can't change the type, so `s` has these parameters.
    fn kept(&mut self, family: u32, params: &[E], i: usize, x: E) -> Option<E> {
        let (Global(id, _), args) = self.a.head_args(x) else { return None };
        let (&s, own) = args.split_last()?;
        (self.m.projection(id)? == (family, i) && own.len() == params.len() && own.iter().zip(params).all(|(&x, &y)| self.same(x, y))).then_some(s)
    }

    // Text and lists

    fn constructed(&self, t: E, owner: &str, name: &str) -> Option<Vec<E>> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let f = &self.m.families[&self.m.built_by(id)?];
        (f.owner == owner && f.named_constructor(name) == Some(id)).then(|| args[f.params.len().min(args.len())..].to_vec())
    }

    fn literal(&mut self, t: E) -> Option<String> {
        if let Some(c) = self.character(t) { let text = escaped(&[c], '\'', false, usize::MAX); return Some(self.write(text)) }
        if let Some(c) = self.byte(t) && (32..127).contains(&c) {
            let text = format!("b{}", escaped(&[c], '\'', true, usize::MAX));
            return Some(self.write(text));
        }
        let (items, bytes) = match self.constructed(t, "String", "mk") {
            Some(args) => (*args.first()?, false),
            None => (t, true),
        };
        let mut codes = vec![];
        let mut rest = items;
        while let Some([x, tail]) = self.constructed(rest, "List", "Cons").as_deref() {
            codes.push(if bytes { self.byte(*x)? } else { self.character(*x)? });
            rest = *tail;
        }
        self.constructed(rest, "List", "Nil")?;
        // An empty list has no bytes to tell what it is.
        if bytes && codes.iter().filter(|c| (32..127).contains(*c)).count() * 2 <= codes.len() { return None }
        let text = escaped(&codes, '"', bytes, if self.max < 16 { 24 } else { usize::MAX });
        Some(self.write(if bytes { format!("b{text}") } else { text }))
    }

    /// The bytes of a list that is written out.
    fn bytes(&mut self, t: E) -> Option<Vec<u32>> {
        let (mut codes, mut rest) = (vec![], t);
        while let Some([x, tail]) = self.constructed(rest, "List", "Cons").as_deref() {
            codes.push(self.byte(*x)?);
            rest = *tail;
        }
        self.constructed(rest, "List", "Nil").map(|_| codes)
    }

    fn shows(&mut self) -> Rc<Vec<Meaning>> {
        if let Some(found) = &self.shows { return found.clone() }
        let mut found = vec![];
        if let Some(class) = self.m.show_class() {
            let key = [instance::Head::Global(class), instance::Head::Any];
            let ids: Vec<_> = self.m.instances.candidates(key.to_vec()).map(|x| x.0).filter(|&id| self.m.knows(id)).collect();
            for id in ids {
                let Some((params, operands, term)) = self.method(id, class, 0) else { continue };
                // `shown := decimal` is `λ n => decimal(n)`.
                let term = if operands == 0 {
                    let (Ok(f), Ok(x)) = (self.a.shift(term, 1), self.a.put(Var(0))) else { continue };
                    let Ok(term) = self.a.put(App(f, x)) else { continue };
                    term
                } else { term };
                if operands <= 1 && let Global(id, _) = self.a.head_of(term) && self.m.names_a_text(id) { found.push(Meaning { symbol: "show", params, operands: 1, term }); }
            }
        }
        // `decimal(w.to_nat())` is a word, and not the number that it stands for.
        let size = |x: &Meaning, a: &Arena| { let (mut n, mut todo) = (0, vec![x.term]); while let Some(x) = todo.pop() { n += 1; todo.extend(a.get(x).children()); } n };
        found.sort_by_cached_key(|x| std::cmp::Reverse(size(x, self.a)));
        let found = Rc::new(found);
        self.shows = Some(found.clone());
        found
    }

    /// The value, where the instance has no function with a name.
    fn shown_value(&self, id: u32, args: &[E]) -> Option<E> {
        let &[_, _, value] = args else { return None };
        self.m.projection(id).is_some_and(|(class, _)| Some(class) == self.m.show_class()).then_some(value)
    }

    /// The value that this is the text of.
    fn whose_text(&mut self, t: E) -> Option<E> {
        if let (Global(id, _), args) = self.a.head_args(t) && let Some(value) = self.shown_value(id, &args) { return Some(value) }
        for x in self.shows().iter() {
            let mut found = vec![None; x.params + 1];
            if self.matches(x.term, t, &mut found) && let Some(given) = found[x.params] { return Some(given) }
        }
        None
    }

    /// `f"cat: {name}"` for `b"cat: " ++ name`. They are the same term. A text before the first
    /// words stays outside, as in `was ++ f"cat: {name}"`.
    fn formatted(&mut self, join: u32, args: &[E]) -> Option<(u8, String)> {
        if self.full || self.max < 16 || self.m.show_class().is_none_or(|id| !self.m.knows(id)) { return None }
        let &[item, x, y] = args else { return None };
        // `Text` has `u8`. A list of `BitVec(8)` is equal to it, but another term.
        let u8 = self.m.library("std::data::bitvec::core", "u8")?;
        let of_text = |a: &Arena, item| matches!(a.get(item), Global(id, _) if id == u8);
        if !of_text(&*self.a, item) { return None }
        let (mut pieces, mut rest) = (vec![x], y);
        while let (Global(id, _), args) = self.a.head_args(rest) && id == join && let [item, x, y] = args[..] && of_text(&*self.a, item) { pieces.push(x); rest = y; }
        pieces.push(rest);
        enum Piece { Words(String), Value(E), Text(E) }
        let mut readable = false;
        let pieces: Vec<_> = pieces.into_iter().map(|x| {
            if let Some(value) = self.whose_text(x) { return Piece::Value(value) }
            let Some(codes) = self.bytes(x) else { return Piece::Text(x) };
            let plain = |c: &u32| (32..127).contains(c);
            if codes.is_empty() || !codes.iter().all(|c| plain(c) || matches!(c, 9 | 10 | 13)) { return Piece::Text(x) }
            readable |= codes.iter().any(plain);
            let text = escaped(&codes, '"', true, usize::MAX);
            Piece::Words(text[1..text.len() - 1].replace('{', "{{").replace('}', "}}"))
        }).collect();
        let from = pieces.iter().position(|p| !matches!(p, Piece::Text(_)))?;
        if !readable || pieces[from..].iter().all(|p| matches!(p, Piece::Words(_))) { return None }
        let (own, left, _) = powers(notation::JOINED);
        let mut before = String::new();
        let mut text = self.write("f\"");
        for (i, piece) in pieces.into_iter().enumerate() {
            match piece {
                Piece::Words(words) => text += &self.write(words),
                Piece::Text(x) if i < from => before += &format!("{} ++ ", self.term(x, left, false)),
                Piece::Value(x) | Piece::Text(x) => {
                    let value = self.term(x, 0, false);
                    if value.contains('\n') { return None }
                    text += &format!("{{{value}}}");
                }
            }
        }
        Some((if from == 0 { ATOM } else { own }, format!("{before}{text}\"")))
    }

    fn character(&self, t: E) -> Option<u32> {
        let args = self.constructed(t, "Char", "mk")?;
        match (self.a.get(*args.first()?), self.a.get(*args.get(1)?)) {
            (Lit(c), MkSquash(..)) => u32::try_from(c).ok(),
            _ => None,
        }
    }

    fn byte(&mut self, t: E) -> Option<u32> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let [width, code] = args[..] else { return None };
        match (self.a.get(width), self.a.get(code)) {
            (Lit(8), Lit(c)) if c < 256 && self.name(id).is_some_and(|n| &*n == "BitVec::of_nat") => Some(c as u32),
            _ => None,
        }
    }

    /// Whether brackets mean this type: it is `List`, and its constructors go by their names.
    fn is_list(&mut self, family: u32) -> bool {
        let f = &self.m.families[&family];
        f.owner == "List" && ["Nil", "Cons"].iter().all(|own| f.named_constructor(own)
            .is_some_and(|id| self.m.spelling(id, own, false) == *own))
    }

    fn list(&mut self, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
        let family = self.m.built_by(id)?;
        if !self.is_list(family) { return None }
        // Alone it doesn't tell its type, as `Nil<A>` does.
        if let [_] = args { return known.then(|| (ATOM, "[]".into())) }
        let [_, first, mut rest] = args[..] else { return None };
        let mut items = vec![first];
        while let Some([x, tail]) = self.constructed(rest, "List", "Cons").as_deref() { items.push(*x); rest = *tail; }
        let closed = self.constructed(rest, "List", "Nil").is_some();
        let mut parts = vec![];
        for (i, x) in items.into_iter().enumerate() {
            if self.left == 0 || self.max <= 16 && i == 8 { parts.push("…".into()); break }
            parts.push(self.term(x, 0, known || i != 0));
        }
        if !closed { parts.push(format!("..{}", self.term(rest, 0, true))) }
        Some((ATOM, format!("[{}]", parts.join(", "))))
    }

    /// `[A; n]`, where the name `Array` means the one of the library.
    fn array(&mut self, id: u32, args: &[E]) -> Option<(u8, String)> {
        let &[item, length] = args else { return None };
        if self.full || !self.is(id, "std::data::vec::array", "Array") { return None }
        if self.m.spelling(id, "Array", self.scope.iter().any(|x| **x == *"Array")) != "Array" { return None }
        Some((ATOM, format!("[{}; {}]", self.term(item, 0, true), self.term(length, 0, true))))
    }

    // Choices

    fn redex(&mut self, t: E, args: &[E], known: bool) -> (u8, String) {
        let mut head = t;
        while let App(f, _) = self.a.get(head) { head = f; }
        if let Some((value, ty)) = self.a.typed(t) {
            return (ATOM, format!("({}: {})", self.term(value, 0, true), self.term(ty, 0, false)))
        }
        // A statement whose value nothing uses.
        if let (Lam(_, body), &[value]) = (self.a.get(head), args) && !self.mentions(body, 0) {
            let value = self.term(value, 0, false);
            self.unnamed(None);
            let body = self.term(body, 0, known);
            self.scope.pop();
            return (0, format!("{{ let _ = {value}; {body} }}"));
        }
        // Several of them, as `closed_block` writes them.
        if let (Some((mut lets, value)), 2) = (self.a.block(t), args.len()) {
            let mut out = String::from("{ ");
            while let Some((_, x, rest)) = self.a.a_let(lets) {
                out += &format!("let _ = {}; ", self.term(x, 0, false));
                lets = rest;
            }
            return (0, out + &self.term(value, 0, known) + " }")
        }
        // A record taken apart.
        if let (Global(id, _), of) = self.a.head_args(args[0]) && let Some((family, 0)) = self.m.projection(id)
            && let f = &self.m.families[&family] && f.eta && args.len() == f.projections.len()
            && let Some((&base, params)) = of.split_last() && args.iter().enumerate().all(|(i, &x)| self.kept(family, params, i, x).is_some_and(|x| self.same(x, base)))
        {
            let scrutinee = self.term(base, 1, false);
            let (pattern, body) = self.arm(head, &f.ctors[0], false, known);
            return (0, format!("match {scrutinee} {{ {pattern} => {body} }}"));
        }
        let head = self.lambda(head, false);
        (ATOM, self.applied(format!("({head})"), &args.iter().map(|&x| (x, true)).collect::<Vec<_>>()))
    }

    /// Pattern and body of an arm, from the function that stands for it.
    fn arm(&mut self, minor: E, shape: &nominal::Shape, list: bool, known: bool) -> (String, String) {
        self.case(minor, (&shape.name, list), shape.fields, shape.children.len(), &shape.labels, known)
    }

    fn case(&mut self, mut body: E, (name, list): (&str, bool), fields: usize, results: usize, labels: &[String], known: bool) -> (String, String) {
        let start = self.scope.len();
        let mut binders = vec![];
        while binders.len() < fields + results && let Lam(ty, inner) = self.a.get(body) {
            binders.push((self.hint(body), ty));
            body = inner;
        }
        // A function that takes the parts itself.
        let missing = fields + results - binders.len();
        if missing != 0 {
            let applied = (|| {
                let mut x = self.a.shift(body, missing as u32)?;
                for i in (0..missing).rev() {
                    let v = self.a.put(Var(i as u32))?;
                    x = self.a.put(App(x, v))?;
                }
                Ok::<_, Box<Error>>(x)
            })();
            let Ok(x) = applied else { return (self.write(name), "…".into()) };
            body = x;
            binders.resize(fields + results, (None, E::NAT));
        }
        let mut names = vec![];
        for (i, (hint, ty)) in binders.into_iter().enumerate() {
            let used = self.mentions(body, (fields + results - 1 - i) as u32);
            let label = if i > fields { Some(format!("ih{}", i - fields)) } else if i == fields { Some("ih".into()) }
                else { labels.get(i).filter(|l| *l != "_").cloned() };
            names.push(self.bind(hint.or(label), ty, used));
        }
        let mut pattern = match &names[..fields] {
            [] if list => "[]".into(),
            [x, rest] if list => format!("[{x}, ..{rest}]"),
            [] => self.write(name),
            fields => self.write(name) + &format!("({})", fields.join(", ")),
        };
        if names[fields..].iter().any(|n| n != "_") { pattern += &format!(" with ({})", names[fields..].join(", ")) }
        let body = self.value(body, 0, known);
        self.scope.truncate(start);
        (pattern, body)
    }

    fn chosen(&mut self, scrutinee: E, motive: E, indices: usize, arms: Vec<(String, String)>, rest: &[E]) -> (u8, String) {
        let mut result = motive;
        let mut constant = true;
        for _ in 0..=indices {
            let Lam(_, body) = self.a.get(result) else { constant = false; break };
            constant &= !self.mentions(body, 0);
            result = body;
        }
        for i in 0..indices as u32 { constant &= !self.mentions(result, i + 1); }
        let x = self.term(scrutinee, 1, false);
        let motive = if constant { String::new() } else { format!(" as {}", self.term(motive, 1, false)) };
        let arms: Vec<_> = arms.into_iter().map(|(p, body)| format!("{p} => {body}")).collect();
        let text = format!("match {x}{motive} {{ {} }}", arms.join(", "));
        if rest.is_empty() { return (0, text) }
        (ATOM, self.applied(format!("({text})"), &rest.iter().map(|&x| (x, true)).collect::<Vec<_>>()))
    }

    fn number_match(&mut self, [motive, base, step, x]: [E; 4], known: bool) -> (u8, String) {
        let to_nat = matches!(self.a.get(motive), Lam(_, ty) if self.a.get(ty) == Nat);
        let inner = match self.a.get(step) { Lam(_, f) => match self.a.get(f) { Lam(_, body) => Some(self.a.get(body)), _ => None }, _ => None };
        let stuck = !matches!(self.a.get(x), Zero | Lit(_) | Big(_) | Succ(_));
        if to_nat && stuck && self.a.get(base) == Zero && inner == Some(Var(1)) && self.m.designated(&Binary::Sub).is_none() {
            return (10, format!("{} - 1", self.term(x, 10, true)));
        }
        // Addition, in a file that has no other.
        if to_nat && let Some(Succ(ih)) = inner && self.a.get(ih) == Var(0)
            && self.m.operations().is_none() && self.m.designated(&Binary::Add).is_none()
        {
            return (10, format!("{} + {}", self.term(base, 10, true), self.term(x, 11, true)));
        }
        let arms = vec![(self.write("0"), self.value(base, 0, known)), self.case(step, ("Succ", false), 1, 1, &[], known)];
        self.chosen(x, motive, 0, arms, &[])
    }

    fn recursor(&mut self, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
        let family = *self.m.recursors.get(&id)?;
        let f = self.m.families.get(&family)?;
        if f.co || f.members != 1 { return None }
        let motive = f.params.len();
        let scrutinee = motive + 1 + f.ctors.len() + f.indices;
        let &x = args.get(scrutinee)?;
        let (minors, rest) = (&args[motive + 1..=motive + f.ctors.len()], &args[scrutinee + 1..]);
        if let [a, b] = &f.ctors[..] && a.fields + b.fields == 0 && [&*a.name, &*b.name].iter().all(|n| ["true", "false", "True", "False"].contains(n)) {
            let first = ["true", "True"].contains(&&*a.name);
            let arms = if first { [minors[0], minors[1]] } else { [minors[1], minors[0]] };
            if let Some(found) = self.conditional(x, args[motive], arms, rest, known) { return Some(found) }
        }
        let list = self.is_list(family);
        let arms = minors.iter().zip(&f.ctors).map(|(&minor, shape)| self.arm(minor, shape, list, known)).collect();
        Some(self.chosen(x, args[motive], f.indices, arms, rest))
    }

    fn conditional(&mut self, bit: E, motive: E, [yes, no]: [E; 2], rest: &[E], known: bool) -> Option<(u8, String)> {
        let Lam(_, goal) = self.a.get(motive) else { return None };
        let (arms, facts, rest) = if !self.mentions(goal, 0) { ([yes, no], false, rest) } else {
            // Each arm takes a proof of what the condition said.
            let (Pi(says, goal), [refl, rest @ ..]) = (self.a.get(goal), rest) else { return None };
            if self.mentions(goal, 0) || self.mentions(goal, 1) || !matches!(self.a.get(says), Id(..)) || !matches!(self.a.get(*refl), Refl(..)) { return None }
            let (Lam(_, yes), Lam(_, no)) = (self.a.get(yes), self.a.get(no)) else { return None };
            ([yes, no], true, rest)
        };
        let condition = self.condition(bit, 1);
        let mut name = None;
        if facts {
            let used = arms.iter().any(|&x| self.mentions(x, 0));
            let h = self.bind(used.then(|| "h".into()), E::NAT, used);
            name = used.then_some(h);
            self.tested.push(self.scope.len() - 1);
        }
        let yes = self.term(arms[0], 0, known);
        let no = self.term(arms[1], 0, true);
        if facts {
            self.tested.pop();
            self.scope.pop();
        }
        let capture = name.map_or(String::new(), |h| format!("{h}: "));
        let no = if no.starts_with("if ") { no } else { format!("{{ {no} }}") };
        let text = format!("if {capture}{condition} {{ {yes} }} else {no}");
        if rest.is_empty() { return Some((0, text)) }
        Some((ATOM, self.applied(format!("({text})"), &rest.iter().map(|&x| (x, true)).collect::<Vec<_>>())))
    }

    /// The test of an `if`. A proposition there stands for its decided bit.
    fn condition(&mut self, bit: E, level: u8) -> String {
        let (own, text) = if let Some((op @ ("!" | "&&" | "||"), args)) = self.operation(bit) && self.m.operator(op).is_none() {
            match args[..] {
                [x] => {
                    if let Some(claim) = self.claim(x) && let Id(carrier, x, y) = self.a.get(claim) { self.equation(carrier, x, y, "!=") }
                    else { (PREFIX, format!("!{}", self.condition(x, PREFIX))) }
                }
                [x, y] => {
                    let (own, l, r) = powers(op);
                    (own, format!("{} {op} {}", self.condition(x, l), self.condition(y, r)))
                }
                _ => unreachable!(),
            }
        } else if let Some(claim) = self.claim(bit) {
            if let Some((op, [x, y])) = self.compared(claim) {
                let number = self.is_number(x);
                let text = format!("{} {op} {}", self.term(x, COMPARE + 1, number), self.term(y, COMPARE + 1, !number));
                return if COMPARE < level { format!("({text})") } else { text }
            }
            // `n < k` is another name for `Succ(n) <= k`.
            let (head, args) = self.a.head_args(claim);
            if let Global(id, _) = head && self.m.arith_op(id) == Some("<=") && self.m.designated(&Binary::Lt).is_none()
                && let Succ(x) = self.a.get(args[0])
            {
                (COMPARE, format!("{} < {}", self.term(x, COMPARE + 1, true), self.term(args[1], COMPARE + 1, true)))
            } else { return self.value(claim, level, false) }
        } else { return self.term(bit, level, false) };
        if own < level { format!("({text})") } else { text }
    }

    /// Whether this is the field `bit` of `Decide`.
    fn is_answer(&self, id: u32) -> bool {
        self.m.projection(id).is_some_and(|(class, field)| {
            Some(class) == self.m.library("std::core::bool", "Decide") && self.m.families[&class].projections[field] == "bit"
        })
    }

    // Find the instance that answers with this bit, and what it decides.
    fn claim(&mut self, bit: E) -> Option<E> {
        let m = self.m;
        if let (Global(id, _), args) = self.a.head_args(bit) && let [claim, _] = args[..] && self.is_answer(id) { return Some(claim) }
        if !matches!(self.a.head_of(bit), Global(..)) { return None }
        let class = *self.decide.get_or_insert_with(|| m.library("std::core::bool", "Decide").filter(|id| m.families.get(id).is_some_and(|f| f.class)));
        let ids: Vec<_> = m.instances.candidates(vec![instance::Head::Global(class?), instance::Head::Any]).map(|x| x.0).filter(|&id| m.knows(id)).collect();
        for id in ids {
            let Some(&Some(body)) = m.definitions.get(id as usize) else { continue };
            let ty = m.arena().decl_type(id).ok()?;
            let ls = self.a.levels.list(vec![0; m.arity(id) as usize]).ok()?;
            let mut body = self.a.import(m, body, ls, 0).ok()?;
            let mut result = self.a.import(m, ty, ls, 0).ok()?;
            let mut params = 0;
            while let (Lam(_, inner), Pi(_, rest)) = (self.a.get(body), self.a.get(result)) { (body, result) = (inner, rest); params += 1; }
            let (Global(ctor, _), fields) = self.a.head_args(body) else { continue };
            let [.., _, pattern, _] = fields[..] else { continue };
            // One for every `Bool`, or for a constant, says nothing about this one.
            let constant = matches!(self.a.head_of(pattern), Global(id, _) if m.built_by(id).is_some());
            if m.built_by(ctor) != class || constant || matches!(self.a.get(pattern), Var(_)) { continue }
            let mut found = vec![None; params];
            if !self.matches(pattern, bit, &mut found) { continue }
            let Some(found) = found.into_iter().collect::<Option<Vec<_>>>() else { continue };
            let App(_, claim) = self.a.get(result) else { continue };
            return self.a.instantiate_domain(claim, &found).ok();
        }
        None
    }

    fn matches(&mut self, pattern: E, t: E, found: &mut [Option<E>]) -> bool {
        self.halves.clear();
        self.matches_part(pattern, t, found) && self.join_halves(found, false)
    }

    /// The proposition of `Squash::recover` up to its proof.
    fn recovered(&self, f: E) -> Option<E> {
        match self.a.head_args(f) {
            (Global(id, _), args) if let [prop, _] = args[..] && Some(id) == self.m.library("std::core::bool", "Squash::recover") => Some(prop),
            _ => None,
        }
    }

    fn matches_part(&mut self, pattern: E, t: E, found: &mut [Option<E>]) -> bool {
        match (self.a.get(pattern), self.a.get(t)) {
            (Var(i), _) => {
                let i = found.len() - 1 - i as usize;
                match found[i] {
                    Some(old) => self.same(old, t),
                    None => { found[i] = Some(t); true }
                }
            }
            // Half of a place in a matrix.
            (App(f, x), _) if let Var(i) = self.a.get(x) && let (Global(id, _), of) = self.a.head_args(f) && let [a, b] = of[..]
                && let Some((family, half)) = self.m.projection(id) && Some(family) == self.m.library(PAIR, "Pair") => {
                let at = found.len() - 1 - i as usize;
                match self.halves.iter().find(|h| (h.0, h.1) == (at, half)) {
                    Some(&(.., old)) => self.same(old, t),
                    None => { self.halves.push((at, half, [a, b], t)); true }
                }
            }
            // The place of an index, whatever says what it counts.
            (App(f, x), _) if let Var(i) = self.a.get(x) && let (Global(id, _), of) = self.a.head_args(f)
                && let [_, of] = of[..] && let Var(_) = self.a.get(of)
                && self.m.projection(id).is_some_and(|(class, _)| Some(class) == self.m.library(operators::HOME, "Operator::Position")) => {
                let i = found.len() - 1 - i as usize;
                match found[i] {
                    Some(old) => self.same(old, t),
                    None => { found[i] = Some(t); true }
                }
            }
            // Any proof in bars is as good as another, and so is one that comes out of them.
            (App(f, x), App(g, y)) if self.a.call_takes_bars(self.m, f) => {
                let head_ok = match (self.recovered(f), self.recovered(g)) {
                    (Some(p), Some(q)) => self.matches_part(p, q, found),
                    _ => self.matches_part(f, g, found),
                };
                if !head_ok { return false }
                let before = found.to_vec();
                if !self.matches_part(x, y, found) { found.copy_from_slice(&before); }
                true
            }
            (App(f, x), App(g, y)) => self.matches_part(f, g, found) && self.matches_part(x, y, found),
            (Succ(x), Succ(y)) => self.matches_part(x, y, found),
            (Global(i, _), Global(j, _)) => i == j,
            (x, y) => self.a.is_closed(pattern) && x == y,
        }
    }
}

/// A literal between quotes. After `most` characters it stops, visibly.
fn escaped(codes: &[u32], quote: char, bytes: bool, most: usize) -> String {
    let mut text = String::from(quote);
    for &c in codes.iter().take(most) {
        match char::from_u32(c).filter(|_| !bytes || c < 128) {
            Some('\n') => text += "\\n",
            Some('\r') => text += "\\r",
            Some('\t') => text += "\\t",
            Some('\0') => text += "\\0",
            Some('\\') => text += "\\\\",
            Some(c) if c == quote => { text.push('\\'); text.push(c) }
            Some(c) if !c.is_control() => text.push(c),
            _ if c < 128 || bytes => text += &format!("\\x{c:02x}"),
            _ => text += &format!("\\u{{{c:x}}}"),
        }
    }
    text.push(quote);
    if codes.len() > most { text += " ++ …" }
    text
}

/// The functions being defined by a measure, with how many parameters each has.
#[derive(Clone)]
pub(super) struct Itself {
    pub names: Vec<(String, usize)>,
    /// They have one callback if they call each other. It takes the arguments of
    /// one of them in a constructor, and this is the first.
    pub together: Option<u32>,
}

impl Itself {
    /// A call as it is in the text, without the proof that a number gets smaller.
    fn written(&self, a: &Arena, head: &str, args: &[E]) -> Option<(String, Vec<E>)> {
        let &(ref name, arity) = self.names.iter().find(|n| n.0 == head)?;
        let Some(first) = self.together else { return (args.len() == arity + 1).then(|| (name.clone(), args[..arity].to_vec())) };
        // Without a measure there is no proof.
        let (&[w] | &[w, _]) = args else { return None };
        let (Global(ctor, _), given) = a.head_args(w) else { return None };
        let &(ref name, arity) = self.names.get(ctor.checked_sub(first)? as usize)?;
        (given.len() == arity).then(|| (name.clone(), given))
    }
}

impl Arena {
    /// Apply every function that is written out where it is called.
    pub(super) fn beta_inside(&mut self, x: E, memo: &mut HashMap<E, E>, d: usize) -> Result<E> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.tick(d)?;
        let old = self.get(x);
        let node = old.map(|c, _| self.beta_inside(c, memo, d + 1))?;
        // A binder keeps the name that the source gave it.
        let mut y = if node == old { x } else { let name = self.labelled(x); self.binder(node, name)? };
        if let App(f, _) = node && matches!(self.get(f), Lam(..)) {
            let done = self.beta(y)?;
            y = self.beta_inside(done, memo, d + 1)?;
        }
        memo.insert(x, y);
        Ok(y)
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
}
