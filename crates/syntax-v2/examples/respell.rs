//! Write the agreed spelling for the older one, in Heather sources.
//!
//!     cargo run --release -p heather-syntax-v2 --example respell -- [--lib DIR] [--without RULE,…] [--skip FILE] [--out DIR] FILE...
//!
//! `scripts/respell` runs it, checks what comes out, and says which rewrites to leave out. It is for
//! one pass over `lib/`, and is deleted afterwards (docs/library/spelling-pass.md, which lists the
//! rewrites).
//!
//! The old forms are found in the syntax tree and replaced in the tokens, so comments stay where they
//! are, and a form gets parentheses where it needs them and nowhere else. The result is formatted.
//!
//! With `--out DIR` the results go to `DIR/0.hthr`, `DIR/1.hthr`, …, in the order of the files. Then each
//! declaration with a rewrite in it gets a line `file declaration line name rule=count,…`, tab-separated.
//! `--shorten TABLE` does four others, and none of those. `types` takes the type off a λ's parameter where nobody
//! needs it, and `tuple` writes `(a, b, c)` for `(a, (b, c))`. TABLE lists parameters that are implicit now, as
//! examples/implicit.rs reads them. For those, `holes` takes `a := _` out of a call, and `values` takes `a := x` out.
//! `--skip FILE` has lines `file declaration rule` or `file declaration rule#n`, for the n-th place
//! of the rule in the declaration.
use heather_syntax_v2::{format_source, parse_file, Arg, Ast, Binary, DeclId, Expr, ExprId, Header, Item, Kind, Mode, Name, Node, Param, PatId, Pattern, Stmt, StmtId, Surface, Binary as Bin, Unary as Op};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Whether an expression is known to be a proposition.
#[derive(Clone, Copy, PartialEq)]
enum Reads {
    Value,
    /// The test of an `if` or a `while`, where `==` gives a `Bool`.
    Test,
    /// A type, so that `==` says that two things are equal and gives no `Bool`.
    Type,
    /// What a theorem or a `have` claims.
    Claim,
}

/// What stands around an expression: how tight an operator in it has to bind, and how tight the operator
/// behind it does.
#[derive(Clone, Copy)]
struct Around { least: u8, follow: Option<u8>, base: bool }

const FREE: Around = Around { least: 0, follow: None, base: false };
const ATOM: u8 = 100;
/// A λ with more words than this says the types of its parameters, as a definition does.
const LONG: usize = 60;

/// What the text of the library says of its functions. Each has only the last part of its name here.
#[derive(Default)]
pub struct Library {
    /// Those that give a proposition.
    claims: HashSet<String>,
    /// The parameters that are a proposition or give one, as `P` in `along(P: A → Sort, …)`. One bit for each.
    takes: HashMap<String, u64>,
    /// The functions with implicit parameters that a call need not name, for `--shorten`.
    pub implicit: HashMap<String, HashSet<String>>,
}

#[derive(Default, Clone)]
struct Edit { before: String, text: Option<String>, after: String }

/// Whether it is a `∀`, the type if it is written, the λ's parameters and its body.
type Binder<'a> = (bool, Option<ExprId>, &'a [Node<Param>], ExprId);

struct Respell<'a> {
    ast: &'a Ast<'a>,
    source: &'a str,
    skip: &'a HashSet<String>,
    without: &'a [String],
    library: &'a Library,
    edits: HashMap<usize, Edit>,
    seen: HashSet<ExprId>,
    /// The declaration with its place in the file, and how often each rule was used in it.
    decl: usize,
    counts: BTreeMap<usize, (u32, BTreeMap<&'static str, usize>)>,
    names: HashMap<usize, String>,
    /// The namespaces around the declaration.
    within: Vec<&'a str>,
    theorem: bool,
    lists: HashSet<PatId>,
    ranges: HashSet<ExprId>,
    each: HashSet<ExprId>,
    /// The rest of a list that stays as it is.
    rests: HashSet<ExprId>,
    rest_patterns: HashSet<PatId>,
    compound: HashSet<StmtId>,
    loops: HashMap<StmtId, Vec<ExprId>>,
    extends: HashMap<DeclId, Vec<ExprId>>,
    fills: HashMap<ExprId, Vec<(Option<ExprId>, ExprId)>>,
    named: HashMap<ExprId, &'a [Node<Param>]>,
    /// The λs that are a definition themselves, or the value of a `let` that says no type.
    defines: HashSet<ExprId>,
    /// The first argument of a `J`.
    motives: HashSet<ExprId>,
    more: HashMap<DeclId, Vec<ExprId>>,
}

impl<'a> Respell<'a> {
    fn new(ast: &'a Ast<'a>, source: &'a str, skip: &'a HashSet<String>, without: &'a [String], library: &'a Library) -> Self {
        let mut r = Respell { ast, source, skip, without, library, edits: HashMap::new(), seen: HashSet::new(), decl: 0, counts: BTreeMap::new(), names: HashMap::new(), within: vec![],
            theorem: false, lists: HashSet::new(), ranges: HashSet::new(), each: HashSet::new(), rests: HashSet::new(), rest_patterns: HashSet::new(), compound: HashSet::new(),
            loops: HashMap::new(), extends: HashMap::new(), fills: HashMap::new(), named: HashMap::new(), defines: HashSet::new(), motives: HashSet::new(), more: HashMap::new() };
        for note in &ast.syntax {
            match note {
                Surface::BracedPattern(id) => { r.lists.insert(*id); }
                Surface::Range(id, ..) | Surface::Over(id, _) => { r.ranges.insert(*id); }
                Surface::Each(id, _) => { r.each.insert(*id); }
                Surface::CompoundAssign(id, _) => { r.compound.insert(*id); }
                Surface::LoopInvariant(id, e) | Surface::LoopMeasure(id, e) | Surface::Suffices(id, _, e) => r.loops.entry(*id).or_default().push(*e),
                Surface::Extends(id, parents) | Surface::Class(id, parents) => r.extends.entry(*id).or_default().extend(parents.iter().map(|p| p.0)),
                Surface::Fills(id, fills) => { r.fills.insert(*id, fills.iter().map(|f| (f.ty, f.value)).collect()); }
                Surface::NamedTuple(id, params) => { r.named.insert(*id, params); }
                Surface::Decreases(id, e) | Surface::Depth(id, e) | Surface::GeneratorPrefix(id, e) | Surface::MetaTarget(id, e) => r.more.entry(*id).or_default().push(*e),
                _ => {}
            }
        }
        r
    }

    fn token(&self, start: u32) -> usize { self.ast.tokens.partition_point(|t| t.span.start < start) }
    fn first(&self, id: ExprId) -> usize { self.token(self.ast[id].span.start) }
    /// The last token of an expression.
    fn last(&self, id: ExprId) -> usize { self.token(self.ast[id].span.end) - 1 }
    fn kind(&self, i: usize) -> Kind { self.ast.tokens[i].kind }
    fn text(&self, i: usize) -> &'a str { &self.source[self.ast.tokens[i].span] }

    fn put(&mut self, i: usize, text: &str) { self.edits.entry(i).or_default().text = Some(text.into()); }
    fn drop(&mut self, tokens: std::ops::RangeInclusive<usize>) { for i in tokens { self.put(i, ""); } }

    /// Count a place of this rule, and say whether to rewrite it.
    fn may(&mut self, rule: &'static str) -> bool {
        let n = self.counts.get_mut(&self.decl).unwrap().1.entry(rule).or_default();
        *n += 1;
        let n = *n - 1;
        !self.without.iter().any(|r| r == rule) && !self.skip.contains(&format!("{} {rule}", self.decl)) && !self.skip.contains(&format!("{} {rule}#{n}", self.decl))
    }

    /// The word that this expression is, if the source has it.
    fn word(&self, id: ExprId) -> &'a str {
        match &self.ast[id].kind {
            Expr::Path(p) if let [n] = p.as_slice() && self.source[n.span] == *self.ast[n.kind] => self.ast[n.kind],
            _ => "",
        }
    }

    /// A name with these parts, as the source has it.
    fn is(&self, id: ExprId, parts: &[&str]) -> bool {
        matches!(&self.ast[id].kind, Expr::Path(p) if p.len() == parts.len() && p.iter().zip(parts).all(|(n, x)| self.ast[n.kind] == *x && self.source[n.span] == **x))
    }

    /// The function and the arguments of `f(x, y)`, written like this and without names.
    fn called(&self, id: ExprId) -> Option<(ExprId, &'a [Node<Arg>])> {
        let Expr::Call(f, args) = &self.ast[id].kind else { return None };
        (matches!(self.ast[*f].kind, Expr::Path(_)) && self.first(*f) == self.first(id) && self.kind(self.last(*f) + 1) == Kind::LParen
            && self.kind(self.last(id)) == Kind::RParen && args.iter().all(|a| a.kind.name.is_none())).then_some((*f, &args[..]))
    }

    /// The parts of `Cons(x, rest)`.
    fn cons(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        match self.called(id)? { (f, [x, rest]) if self.is(f, &["Cons"]) => Some((x.kind.value, rest.kind.value)), _ => None }
    }

    /// `[x, y, ..rest]` for `Cons(x, Cons(y, rest))`, and `[]` for `Nil`.
    fn list(&mut self, id: ExprId, around: Around) -> bool {
        if around.base || self.rests.contains(&id) { return false }
        if self.word(id) == "Nil" {
            if !self.may("list") { return false }
            self.put(self.first(id), "[]");
            return true
        }
        if self.cons(id).is_none() { return false }
        let yes = self.may("list");
        let mut at = id;
        while let Some((x, rest)) = self.cons(at) {
            if yes {
                if at == id { self.put(self.first(at), "["); self.put(self.first(at) + 1, ""); } else { self.drop(self.first(at)..=self.first(at) + 1); }
                let close = self.last(at);
                self.put(close, if at == id { "]" } else { "" });
                if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); }
                self.expr(x, FREE, Reads::Value);
                self.seen.insert(rest);
            }
            self.rests.insert(rest);
            at = rest;
        }
        if yes {
            if self.word(at) == "Nil" {
                self.put(self.first(at), "");
                // The comma before it.
                let mut comma = self.first(at) - 1;
                while self.kind(comma) != Kind::Comma { comma -= 1; }
                self.put(comma, "");
            } else {
                self.edits.entry(self.first(at)).or_default().before.push_str("..");
                self.seen.remove(&at);
                self.expr(at, FREE, Reads::Value);
            }
        }
        yes
    }

    /// `a && b`, `a || b` and `! a`. `if c { a } else { b }` is another term than `Bool::select(c, a, b)`.
    fn bool(&mut self, id: ExprId, around: Around) -> bool {
        let Some((f, args)) = self.called(id) else { return false };
        let (open, close) = (self.last(f) + 1, self.last(id));
        let args: Vec<_> = args.iter().map(|a| a.kind.value).collect();
        let trailing = self.kind(close - 1) == Kind::Comma;
        match args[..] {
            [a, b] => {
                let Some((sign, left, right)) = [("and", " && ", 4, 5), ("or", " || ", 3, 4)].into_iter().find(|x| self.is(f, &["Bool", x.0])).map(|x| (x.1, x.2, x.3)) else { return false };
                if !self.may("bool") { return false }
                let after = self.place(id, left, right, around);
                self.drop(self.first(id)..=open);
                self.put(self.first(b) - 1, sign);
                self.put(close, "");
                self.expr(a, Around { least: 0, follow: Some(left), base: false }, Reads::Test);
                self.expr(b, after, Reads::Test);
            }
            [a] if self.is(f, &["Bool", "not"]) => {
                if !self.may("bool") { return false }
                let after = self.place(id, ATOM, 13, around);
                self.drop(self.first(id)..=open);
                self.edits.entry(self.first(a)).or_default().before.push_str("! ");
                self.put(close, "");
                self.expr(a, after, Reads::Test);
            }
            _ => return false,
        }
        if trailing { self.put(close - 1, ""); }
        true
    }

    /// `h.symm` and `h.trans(k)` for `iff_sym(h)` and `iff_trans(h, k)`.
    fn iff(&mut self, id: ExprId) -> bool {
        let Expr::Call(f, _) = self.ast[id].kind else {
            if !self.word(id).is_empty() && let Some(new) = iff(self.word(id)) && self.may("iff") { self.put(self.first(id), new); return true }
            return false
        };
        // It has no arguments, so no `()` either.
        let (head, types) = match &self.ast[f].kind { Expr::Generic(g, types, _) => (*g, &types[..]), _ => (f, &[][..]) };
        if self.word(head) == "iff_refl" && self.last(id) == self.last(f) + 2 {
            if !self.may("iff") { return false }
            self.put(self.first(f), "Iff::refl");
            self.drop(self.last(f) + 1..=self.last(id));
            for t in types { self.expr(t.kind.value, FREE, Reads::Type); }
            return true
        }
        let Some((f, args)) = self.called(id) else { return false };
        let (h, rest) = match args { [h] if self.word(f) == "iff_sym" => (h.kind.value, None), [h, k] if self.word(f) == "iff_trans" => (h.kind.value, Some(k.kind.value)), _ => return false };
        if self.is_block(h) { return false }
        if !self.may("iff") { self.seen.insert(f); return false }
        let close = self.last(id);
        self.drop(self.first(id)..=self.last(f) + 1);
        self.expr(h, Around { base: true, ..FREE }, Reads::Value);
        match rest {
            None => { self.put(close, ".symm"); if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); } }
            Some(k) => { self.put(self.first(k) - 1, ".trans("); self.expr(k, FREE, Reads::Value); }
        }
        true
    }

    /// What has a goal of its own, so that nothing can be asked of it: `by …`, a λ, a `match`.
    fn is_block(&self, id: ExprId) -> bool {
        !matches!(self.ast[self.group(id)].kind, Expr::Path(_) | Expr::Call(..) | Expr::Generic(..) | Expr::Project(..))
    }

    fn group(&self, mut id: ExprId) -> ExprId {
        while let Expr::Group(x) = self.ast[id].kind { id = x; }
        id
    }

    /// `a ≈ b` and other operators that are read as calls: its sign, and how tight it binds on both sides.
    fn sign(&self, id: ExprId) -> Option<(u8, u8)> {
        let Expr::Call(f, args) = &self.ast[id].kind else { return None };
        let [a, _] = args.as_slice() else { return None };
        if self.ast[a.kind.value].span.end > self.ast[*f].span.start { return None }
        let Expr::Path(p) = &self.ast[*f].kind else { return None };
        Some(match self.ast[p[0].kind] {
            // `x[i]` and `x with { a = 1 }`
            "Index" | "RecordUpdate" => return None,
            "Concat" => (11, 10), "|-" => (1, 1), ".." => (4, 5), "|" => (6, 7), "<<" | ">>" => (9, 10), "&" => (8, 9), "⊕" => (7, 8),
            "∪" => (10, 11), "×" => (11, 11), "^" => (12, 12), "Same" | "∈" | "∉" | "⊆" => (5, 6), _ => (11, 12),
        })
    }

    /// `Pi`, `Exists` or another generic type of the library with its arguments, as in `And<P, Q>`.
    fn generic(&self, id: ExprId) -> Option<(&'a str, &'a [Node<Arg>])> {
        match &self.ast[id].kind {
            Expr::Generic(f, args, _) if args.iter().all(|a| a.kind.name.is_none()) => Some((self.word(*f), &args[..])).filter(|x| !x.0.is_empty()),
            _ => None,
        }
    }

    fn connective(&self, id: ExprId) -> Option<(&'static str, &'static str, u8, u8, ExprId, ExprId)> {
        let (word, args) = self.generic(id)?;
        let [a, b] = args else { return None };
        let (rule, sign, left, right) = match word {
            "And" => ("logic", " ∧ ", 4, 4), "Or" => ("logic", " ∨ ", 3, 3), "Iff" => ("logic", " ↔ ", 2, 3), "Pair" => ("pair", " × ", 11, 11),
            _ => return None,
        };
        Some((rule, sign, left, right, a.kind.value, b.kind.value))
    }

    /// The function in `Pi(λ x => P)`, `∀ x: A, P`, `(x: A) → P`, `Exists<A>(λ x => P)` or `∃ x: A, P`.
    fn binder(&self, id: ExprId) -> Option<Binder<'a>> {
        if self.each.contains(&id) { return None }
        let Expr::Call(f, args) = &self.ast[id].kind else { return None };
        let [arg] = args.as_slice() else { return None };
        if arg.kind.name.is_some() { return None }
        let Expr::Lambda(ps, body) = &self.ast[arg.kind.value].kind else { return None };
        let (head, domain) = match &self.ast[*f].kind {
            Expr::Generic(h, types, false) if types.len() == 1 && types[0].kind.name.is_none() => (*h, Some(types[0].kind.value)),
            _ => (*f, None),
        };
        let Expr::Path(p) = &self.ast[head].kind else { return None };
        if p.len() != 1 { return None }
        match self.ast[p[0].kind] { "Pi" => Some((true, domain, ps, *body)), "Exists" => Some((false, domain, ps, *body)), _ => None }
    }

    /// Whether it can only be a proposition, by its form or since the library says so of its name.
    fn claims(&self, id: ExprId) -> bool {
        use Binary::*;
        if self.each.contains(&id) { return true }
        if let Some((_, sign, ..)) = self.connective(id) { return sign != " × " }
        if let Some((all, _, _, body)) = self.binder(id) { return !all || self.claims(body) }
        match &self.ast[id].kind {
            Expr::Group(x) => self.claims(*x),
            Expr::Binary(op, _, b) => match op {
                Arrow => self.claims(*b),
                Eq | Ne | Lt | Le | Gt | Ge | Divides | Iff | Disj | Conj => true,
                _ => false,
            },
            Expr::Call(f, _) => match &self.ast[*f].kind {
                Expr::Path(p) => matches!(self.ast[p[0].kind], "Same" | "∈" | "∉" | "⊆" | "Not") || self.library.claims.contains(self.ast[p.last().unwrap().kind]),
                Expr::Generic(g, ..) if let Expr::Path(p) = &self.ast[*g].kind => self.library.claims.contains(self.ast[p.last().unwrap().kind]),
                Expr::Project(_, n) => self.library.claims.contains(self.ast[n.kind]),
                _ => false,
            },
            Expr::Path(p) => matches!(self.ast[p[0].kind], "⊥" | "False") || self.library.claims.contains(self.ast[p.last().unwrap().kind]),
            _ => false,
        }
    }

    /// `Sort`, or the type of a function that gives one.
    fn sort(&self, id: ExprId) -> bool {
        if let Some((true, _, _, body)) = self.binder(id) { return self.sort(body) }
        match &self.ast[id].kind {
            Expr::Sort(_) => true,
            Expr::Group(x) | Expr::Binary(Binary::Arrow, _, x) => self.sort(*x),
            _ => false,
        }
    }

    /// The arguments of this call that are a proposition or give one. In `h.f(P)`, `h` was the first.
    fn takes(&self, f: ExprId) -> u64 {
        let of = |name: Name| self.library.takes.get(self.ast[name.kind]).copied().unwrap_or(0);
        match &self.ast[f].kind {
            Expr::Generic(g, ..) | Expr::Universes(g, _) => self.takes(*g),
            Expr::Path(p) if matches!(self.ast[p.last().unwrap().kind], "J" | "Not" | "Sigma" | "ElimEmpty") => 1,
            Expr::Path(p) => of(*p.last().unwrap()),
            Expr::Project(_, name) => of(*name) >> 1,
            _ => 0,
        }
    }

    fn natural(&self, id: ExprId) -> bool { matches!(self.word(id), "Nat" | "ℕ") }

    /// `i < n → P` or `i < n ∧ P` below a binder of `i`: where `n` is, the token between, and `P`.
    fn ranged(&self, all: bool, name: Name, ty: ExprId, body: ExprId) -> Option<Ranged> {
        if !self.natural(ty) { return None }
        let (test, rest, generic) = match &self.ast[body].kind {
            Expr::Binary(Binary::Arrow, a, b) if all => (*a, *b, false),
            Expr::Binary(Binary::Conj, a, b) if !all => (*a, *b, false),
            _ if !all && let Some((_, " ∧ ", _, _, a, b)) = self.connective(body) => (a, b, true),
            _ => return None,
        };
        let Expr::Binary(Binary::Lt | Binary::Le, x, bound) = self.ast[test].kind else { return None };
        (self.word(x) == self.ast[name.kind] && !self.mentions(bound, name)).then(|| Ranged {
            first: self.first(body), var: self.first(x), between: self.first(rest) - 1, end: generic.then(|| self.last(body)), bound, rest,
        })
    }

    /// Whether this name is written in an expression.
    fn mentions(&self, id: ExprId, name: Name) -> bool {
        (self.first(id)..=self.last(id)).any(|i| self.kind(i) == Kind::Ident && self.text(i) == self.ast[name.kind])
    }

    /// Parentheses around these tokens.
    fn wrap(&mut self, id: ExprId) {
        let (first, last) = (self.first(id), self.last(id));
        self.edits.entry(first).or_default().before.push('(');
        self.edits.entry(last).or_default().after.push(')');
    }

    /// How an expression with this operator goes into its place. Gives what is around its last part.
    fn place(&mut self, id: ExprId, left: u8, right: u8, around: Around) -> Around {
        if around.base && left < ATOM || left < around.least || around.base || around.follow.is_some_and(|f| f >= right) {
            self.wrap(id);
            return Around { least: right, ..FREE }
        }
        Around { least: right, follow: around.follow, base: false }
    }

    fn params(&mut self, params: &'a [Node<Param>]) {
        for p in params { self.expr(p.kind.ty, FREE, Reads::Type); }
        for p in params {
            if let Some(&(_, value)) = self.ast.defaults.iter().find(|d| d.0 == p.kind.ty) { self.expr(value, FREE, Reads::Value); }
        }
    }

    /// `|x: A, y| e` as `λ(x: A) y => e`.
    fn lambda(&mut self, open: usize, close: usize, ps: &'a [Node<Param>]) {
        let typed = |p: &Node<Param>| !matches!(self.ast[p.kind.ty].kind, Expr::InferredSort | Expr::Hole(_)) || p.kind.mode != Mode::Explicit;
        let all = ps.iter().all(typed);
        let mut groups: Vec<(&Node<Param>, &Node<Param>, bool)> = vec![];
        for p in ps {
            match groups.last_mut() { Some(g) if g.1.kind.ty == p.kind.ty => g.1 = p, _ => groups.push((p, p, typed(p))) }
        }
        self.put(open, if all { "λ(" } else { "λ " });
        self.put(close, if all { ") => " } else { " => " });
        if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); }
        if all { return }
        for (first, last, typed) in groups {
            let start = self.token(first.span.start);
            // `|x, y: _|` says no more than `λ x y`.
            let hole = matches!(self.ast[last.kind.ty].kind, Expr::Hole(_));
            let end = if typed || hole { self.last(last.kind.ty) + usize::from(first.kind.braced) } else { start };
            if hole && !typed {
                for i in start..=end { if self.kind(i) == Kind::Comma { self.put(i, " "); } }
                let name = self.token(last.kind.name.span.start);
                self.drop(name + 1..=end);
            }
            if typed {
                self.edits.entry(start).or_default().before.push('(');
                self.edits.entry(end).or_default().after.push(')');
            }
            if end + 1 < close { self.put(end + 1, " "); }
        }
    }

    /// `f(h)` for `f(a := _, b := x, h)`, if `a` and `b` are implicit.
    fn unnamed(&mut self, f: ExprId, args: &'a [Node<Arg>]) {
        let ast = self.ast;
        let (open, known) = (self.last(f) + 1, self.library);
        let head = match &ast[f].kind { Expr::Generic(g, ..) => *g, _ => f };
        let name = match &ast[head].kind { Expr::Path(p) => p.last().unwrap(), Expr::Project(_, n) => n, _ => return };
        let Some(implicit) = known.implicit.get(ast[name.kind]) else { return };
        if args.is_empty() || self.kind(open) != Kind::LParen { return }
        let (holes, values): (Vec<_>, Vec<_>) = args.iter().filter(|a| a.kind.name.is_some_and(|n| implicit.contains(ast[n.kind])))
            .partition(|a| matches!(ast[a.kind.value].kind, Expr::Hole(_)));
        let mut gone = vec![];
        if !holes.is_empty() && self.may("holes") { gone.extend(holes); }
        if !values.is_empty() && self.may("values") { gone.extend(values); }
        let mut clear = |tokens: std::ops::RangeInclusive<usize>| for i in tokens { self.edits.insert(i, Edit { text: Some(String::new()), ..Edit::default() }); };
        let place = |start: u32| ast.tokens.partition_point(|t| t.span.start < start);
        for a in &gone {
            let last = place(ast[a.kind.value].span.end) - 1;
            clear(place(a.kind.name.unwrap().span.start)..=last + usize::from(ast.tokens[last + 1].kind == Kind::Comma));
        }
        let end = |a: &Node<Arg>| place(ast[a.kind.value].span.end);
        match args.iter().rfind(|a| !gone.iter().any(|g| g.span == a.span)) {
            // The comma before a last one that is gone.
            Some(a) => if !gone.is_empty() && ast.tokens[end(a)].kind == Kind::Comma && a.span != args.last().unwrap().span { clear(end(a)..=end(a)) },
            // `f(a := _)` is `f`.
            None => {
                let close = end(args.last().unwrap());
                clear(open..=open);
                clear(close..=close + usize::from(ast.tokens[close].kind == Kind::Comma));
            }
        }
    }

    /// `(a, b, c)` for `(a, (b, c))`, with the inner brackets at these tokens.
    fn flat(&mut self, open: usize, close: usize) {
        if self.kind(open) != Kind::LParen || self.kind(close) != Kind::RParen || !self.may("tuple") { return }
        self.put(open, "");
        self.put(close, "");
        if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); }
    }

    /// `λ x (h: P(x)) => e` for `λ(x: A, h: P(x)) => e`. A type stays where it tells the reader something: a claim,
    /// and what a long λ is about.
    /// What `J` is for has a claim for its second parameter, which is always the same one.
    fn untyped(&mut self, open: usize, arrow: usize, ps: &'a [Node<Param>], body: ExprId, motive: bool) {
        let ast = self.ast;
        if self.weight(body) > LONG { return }
        // `x, y: A` have one type.
        let mut groups: Vec<&'a [Node<Param>]> = vec![];
        let mut from = 0;
        for i in 1..=ps.len() { if i == ps.len() || ps[i].kind.ty != ps[from].kind.ty { groups.push(&ps[from..i]); from = i; } }
        let mut found = vec![];
        for group in groups {
            let ty = group[0].kind.ty;
            let written = !matches!(ast[ty].kind, Expr::InferredSort) && ast[ty].span.start > group[0].kind.name.span.start;
            let plain = group.iter().all(|p| p.kind.mode == Mode::Explicit && !p.kind.generic && !p.kind.braced && self.kind(self.token(p.kind.name.span.start)) != Kind::LParen);
            let gone = written && plain && (motive || !self.claims(ty)) && self.may("types");
            let (mut start, mut end) = (self.token(group[0].span.start), if written { self.last(ty) } else { self.token(group.last().unwrap().kind.name.span.start) });
            // `{ n: ℕ }` keeps its own brackets.
            if self.kind(start - 1) == Kind::LBrace { start -= 1; }
            if self.kind(end + 1) == Kind::RBrace { end += 1; }
            found.push((group, start..=end, written && self.kind(start) != Kind::LBrace, gone));
        }
        if !found.iter().any(|g| g.3) { return }
        let inside: HashSet<usize> = found.iter().flat_map(|g| g.1.clone()).collect();
        for i in open + 1..arrow { if !inside.contains(&i) { self.put(i, " "); } }
        for (group, all, written, gone) in found {
            let (start, end) = (*all.start(), *all.end());
            if gone {
                let names: HashSet<usize> = group.iter().map(|p| self.token(p.kind.name.span.start)).collect();
                // What was changed in a type goes with it.
                for i in all { if !names.contains(&i) { self.edits.insert(i, Edit { text: Some(" ".into()), ..Edit::default() }); } }
            } else if written {
                self.edits.entry(start).or_default().before.insert(0, '(');
                self.edits.entry(end).or_default().after.push(')');
            }
        }
        self.edits.entry(open).or_default().after.push(' ');
    }

    /// How many words and signs an expression has, without those that a pass takes away: brackets, commas, and the
    /// parameters of a λ.
    fn weight(&self, id: ExprId) -> usize {
        let mut count = 0;
        let (mut i, last) = (self.first(id), self.last(id));
        while i <= last {
            if self.text(i) == "λ" { while i < last && self.kind(i) != Kind::FatArrow { i += 1; } }
            else if !matches!(self.kind(i), Kind::LParen | Kind::RParen | Kind::LBrace | Kind::RBrace | Kind::Comma | Kind::Semi) { count += 1; }
            i += 1;
        }
        count
    }

    /// Everything from `Pi(λ x => P)` to `∃ x: A, P`. False if it isn't one of them.
    fn bound(&mut self, id: ExprId, around: Around, reads: Reads) -> bool {
        let Some((all, domain, ps, body)) = self.binder(id) else { return false };
        let Expr::Call(_, args) = &self.ast[id].kind else { unreachable!() };
        let family = args[0].kind.value;
        let (open, close) = (self.first(id), self.last(id));
        let spelled = matches!(self.text(open), "Pi" | "Exists") && self.kind(close) == Kind::RParen;
        let explicit = ps.iter().all(|p| p.kind.mode == Mode::Explicit && !p.kind.generic);
        let typed = |r: &Self, p: &Node<Param>| !matches!(r.ast[p.kind.ty].kind, Expr::InferredSort | Expr::Hole(_));
        let Some(last) = ps.last() else { return false };
        let reads = if reads == Reads::Claim { reads } else { Reads::Type };
        if !spelled {
            // `∀`, `∃` and `(x: A) →` already. Only the range is new.
            let sign = self.text(open);
            let after = self.place(id, ATOM, 0, around);
            self.params(ps);
            let inner = Around { least: 0, ..after };
            if explicit && (matches!(sign, "∀" | "∃") || sign == "(" && ps.len() == 1 && (reads == Reads::Claim || self.claims(body)))
                && let Some(range) = self.ranged(all, last.kind.name, last.kind.ty, body)
                // `∃ x, y: A, P` is read as two, and only the outer one is from the start.
                && !(ps.len() == 1 && self.token(last.span.start) != open + 1)
                && self.may("range")
            {
                let name = self.token(last.kind.name.span.start);
                if ps.len() > 1 {
                    // `∀ a, i: Nat, i < n → P` is `∀ a: Nat, ∀ i < n, P`.
                    let ty = if self.without.iter().any(|r| r == "nat") { self.text(self.first(last.kind.ty)) } else { "ℕ" };
                    self.put(name - 1, &format!(": {ty}, ∀ "));
                }
                if sign == "(" { self.put(open, "∀ "); }
                self.drop(name + 1..=range.var);
                self.finish(range, inner, reads);
                return true
            }
            self.expr(body, inner, reads);
            return true
        }
        let bar = self.first(body) - 1;
        let start = self.first(family);
        let header = match self.kind(start) { Kind::Pipe => start + 1, _ if self.text(start) == "λ" => start + 1, _ => return false };
        if !explicit || !matches!(self.kind(bar), Kind::Pipe | Kind::FatArrow) { return false }
        // Old lambdas bind in one list, and the new ones in several.
        let paren = self.kind(header) == Kind::LParen;
        if self.kind(bar) == Kind::FatArrow && paren && self.kind(bar - 1) != Kind::RParen { return false }
        if !all {
            let [p] = ps else { return false };
            let same = |r: &Self, a: ExprId, b: ExprId| (r.first(a)..=r.last(a)).map(|i| r.text(i)).eq((r.first(b)..=r.last(b)).map(|i| r.text(i)));
            let ty = match (domain, typed(self, p)) {
                (Some(d), true) if !same(self, d, p.kind.ty) => return false,
                (Some(d), _) => d,
                (None, true) => p.kind.ty,
                (None, false) => return false,
            };
            if !self.may("exists") { return false }
            let after = self.place(id, ATOM, 0, around);
            let inner = Around { least: 0, ..after };
            let name = self.ast[p.kind.name.kind];
            let range = self.ranged(false, p.kind.name, ty, body);
            self.expr(ty, FREE, Reads::Type);
            self.seen.insert(p.kind.ty);
            self.put(close, "");
            if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); }
            if let Some(range) = range && self.may("range") {
                self.put(open, &format!("∃ {name}"));
                self.drop(open + 1..=range.var);
                self.finish(range, inner, reads);
                return true
            }
            let keep = self.first(ty)..=self.last(ty);
            self.put(open, &format!("∃ {name}: "));
            for i in open + 1..=bar { if !keep.contains(&i) { self.put(i, ""); } }
            self.put(bar, ", ");
            self.expr(body, inner, reads);
            return true
        }
        if domain.is_some() || !ps.iter().all(|p| typed(self, p)) || self.kind(header - 1) != Kind::Pipe && !paren { return false }
        // `λ(x: A) (y: B) =>`
        let ends = if self.kind(bar) == Kind::Pipe { bar } else { bar - 1 };
        let from = if paren { header + 1 } else { header };
        if (from..ends).any(|i| self.kind(i) == Kind::LParen && self.kind(i - 1) == Kind::RParen) { return false }
        if !self.may("forall") { return false }
        let after = self.place(id, ATOM, 0, around);
        let inner = Around { least: 0, ..after };
        self.params(ps);
        self.put(close, "");
        if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); }
        self.drop(open..=from - 1);
        let sentence = reads == Reads::Claim || self.claims(body);
        let range = self.ranged(true, last.kind.name, last.kind.ty, body).filter(|_| sentence);
        if !sentence {
            self.put(open, "(");
            if ends != bar { self.put(ends, ""); }
            self.put(bar, ") → ");
            self.expr(body, inner, reads);
            return true
        }
        self.put(open, "∀ ");
        if ends != bar { self.put(ends, ""); }
        self.put(bar, ", ");
        // A new `∀` for each type.
        for two in ps.windows(2) {
            if two[0].kind.ty != two[1].kind.ty { self.put(self.last(two[0].kind.ty) + 1, ", ∀ "); }
        }
        if let Some(range) = range && self.may("range") {
            let name = self.token(last.kind.name.span.start);
            if let [.., before, _] = ps && before.kind.ty == last.kind.ty {
                let ty = if self.without.iter().any(|r| r == "nat") { self.text(self.first(last.kind.ty)) } else { "ℕ" };
                self.put(name - 1, &format!(": {ty}, ∀ "));
            }
            self.drop(name + 1..=range.var);
            self.finish(range, inner, reads);
            return true
        }
        self.expr(body, inner, reads);
        true
    }

    /// The part of `∀ i < n, P` from `n` on.
    fn finish(&mut self, range: Ranged, around: Around, reads: Reads) {
        for i in range.first..range.var { self.put(i, ""); }
        self.put(range.between, ", ");
        if let Some(end) = range.end { self.put(end, ""); }
        self.expr(range.bound, FREE, Reads::Value);
        self.expr(range.rest, around, reads);
    }

    fn expr(&mut self, id: ExprId, around: Around, reads: Reads) {
        use Expr::*;
        if !self.seen.insert(id) || self.ast[id].span.start == self.ast[id].span.end { return }
        // Generic types and calls that have a sign now.
        if !around.base && let Some((rule, sign, left, right, a, b)) = self.connective(id) && self.may(rule) {
            let Generic(f, ..) = self.ast[id].kind else { unreachable!() };
            let after = self.place(id, left, right, around);
            self.drop(self.first(f)..=self.first(a) - 1);
            for i in self.last(a) + 1..self.first(b) { self.put(i, ""); }
            self.put(self.first(b) - 1, sign);
            self.drop(self.last(b) + 1..=self.last(id));
            let reads = if rule == "logic" && reads == Reads::Claim { reads } else { Reads::Type };
            self.expr(a, Around { least: 0, follow: Some(left), base: false }, reads);
            self.expr(b, after, reads);
            return
        }
        if self.bound(id, around, reads) { return }
        if self.list(id, around) || self.bool(id, around) || self.iff(id) { return }
        if !around.base && self.word(id) == "Nat" {
            if self.may("nat") { self.put(self.first(id), "ℕ"); }
            return
        }
        if self.each.contains(&id) {
            // `∀ i < n, P`
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let Lambda(ps, inner) = &self.ast[args[0].kind.value].kind else { unreachable!() };
            let family = match &self.ast[*inner].kind { Within(f) => *f, Call(_, args) => args[0].kind.value, _ => unreachable!() };
            let Lambda(test, body) = &self.ast[family].kind else { unreachable!() };
            let after = self.place(id, ATOM, 0, around);
            let _ = ps;
            if let Binary(_, _, bound) = &self.ast[test[0].kind.ty].kind { self.expr(*bound, FREE, Reads::Value); }
            else if let Call(_, args) = &self.ast[test[0].kind.ty].kind { self.expr(args[1].kind.value, FREE, Reads::Value); }
            self.expr(*body, Around { least: 0, ..after }, if reads == Reads::Claim { reads } else { Reads::Type });
            return
        }
        if self.ranges.contains(&id) {
            // `∑ i < n, f(i)`
            let Call(f, args) = &self.ast[id].kind else { unreachable!() };
            let after = self.place(id, ATOM, 6, around);
            if let Project(from, _) = self.ast[*f].kind { self.expr(from, FREE, Reads::Value); }
            let (body, bounds) = args.split_last().unwrap();
            for a in bounds { self.expr(a.kind.value, FREE, Reads::Value); }
            if let Lambda(_, body) = self.ast[body.kind.value].kind { self.expr(body, after, Reads::Value); }
            return
        }
        if let Some((left, right)) = self.sign(id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let after = self.place(id, left, right, around);
            let inner = if right == 11 && left == 11 { Reads::Type } else { Reads::Value };
            self.expr(args[0].kind.value, Around { least: 0, follow: Some(left), base: false }, inner);
            self.expr(args[1].kind.value, after, inner);
            return
        }
        let ast = self.ast;
        match &ast[id].kind {
            Path(_) | Nat(_) | Str(_) | Hole(_) | InferredSort | Ranged(_) | Within(_) | Known(_) => {}
            Format(parts, _) => for p in parts { self.expr(p.1, FREE, Reads::Value); },
            Sort(x) => if let Some(x) = x { self.expr(*x, FREE, Reads::Value); },
            Group(x) => self.expr(*x, FREE, reads),
            Tuple(xs) => match self.named.get(&id) {
                Some(params) => self.params(params),
                None => {
                    if let Some(&x) = xs.last() && matches!(&ast[x].kind, Tuple(ys) if ys.len() > 1) && !self.named.contains_key(&x) { self.flat(self.first(x), self.last(x)); }
                    for &x in xs { self.expr(x, FREE, Reads::Value); }
                }
            },
            Lambda(ps, body) => {
                let (open, bar) = (self.first(id), self.first(*body) - 1);
                let after = self.place(id, ATOM, 0, around);
                self.params(ps);
                if self.text(open) == "λ" && !self.defines.contains(&id) { self.untyped(open, bar, ps, *body, self.motives.contains(&id)); }
                if self.kind(open) == Kind::Pipe && self.kind(bar) == Kind::Pipe && self.may("lambda") { self.lambda(open, bar, ps); }
                else if self.text(open) == "fun" && self.may("lambda") { self.put(open, "λ"); }
                self.expr(*body, Around { least: 0, ..after }, reads);
            }
            Unary(Op::Explicit, x) => self.expr(*x, Around { base: true, ..FREE }, Reads::Value),
            Unary(op, x) => {
                // `-x ^ 2` is `-(x ^ 2)`.
                let after = self.place(id, ATOM, if *op == Op::Neg { 12 } else { 13 }, around);
                self.expr(*x, after, Reads::Test);
            }
            Binary(op, a, b) => {
                let (left, right) = power(*op);
                let sign = self.first(*b) - 1;
                // `f(x) = true` says what `f(x)` says.
                if *op == Bin::Eq && reads != Reads::Test && self.word(*b) == "true" && self.test(*a) && self.may("truth") {
                    self.drop(sign..=self.last(*b));
                    self.expr(*a, around, Reads::Value);
                    return
                }
                let after = self.place(id, left, right, around);
                let inner = match op {
                    Bin::Arrow | Bin::Iff | Bin::Disj | Bin::Conj =>
                        if reads == Reads::Claim { reads } else { Reads::Type },
                    _ => Reads::Test,
                };
                if *op == Bin::Eq && !matches!(reads, Reads::Value | Reads::Test) && self.text(sign) == "==" && self.may("equal") { self.put(sign, "="); }
                self.expr(*a, Around { least: 0, follow: Some(left), base: false }, inner);
                self.expr(*b, after, inner);
            }
            Generic(f, args, _) => {
                self.expr(*f, Around { base: true, ..FREE }, Reads::Value);
                for a in args { self.expr(a.kind.value, FREE, Reads::Type); self.argument(a.kind.value); }
            }
            Call(f, args) if let [x] = args.as_slice() && self.prefix(id, *f) => {
                let not = self.text(self.first(id)) == "¬";
                let after = self.place(id, ATOM, if not { 5 } else { 13 }, around);
                self.expr(x.kind.value, after, if !not { Reads::Test } else if reads == Reads::Claim { reads } else { Reads::Type });
            }
            Call(f, args) => {
                self.expr(*f, Around { base: true, ..FREE }, Reads::Value);
                let takes = self.takes(*f);
                if self.word(*f) == "J" && let Some(a) = args.first() { self.motives.insert(a.kind.value); }
                for (i, a) in args.iter().enumerate() {
                    // `x[i]`, `x⁻¹` and `x with { a = 1 }` have their function behind `x`.
                    let base = i == 0 && ast[a.kind.value].span.end <= ast[*f].span.start;
                    self.expr(a.kind.value, Around { base, ..FREE }, if i < 64 && takes >> i & 1 == 1 { Reads::Type } else { Reads::Value });
                    self.argument(a.kind.value);
                }
                self.unnamed(*f, args);
            }
            Universes(x, levels) => {
                self.expr(*x, Around { base: true, ..FREE }, Reads::Value);
                for &l in levels { self.expr(l, FREE, Reads::Value); }
            }
            Project(x, _) | Try(x) => self.expr(*x, Around { base: true, ..FREE }, Reads::Value),
            If { cond, yes, no, .. } => {
                self.expr(*cond, FREE, Reads::Test);
                self.expr(*yes, FREE, reads);
                self.expr(*no, FREE, reads);
            }
            Match(x, names, motive, arms) => {
                self.expr(*x, FREE, Reads::Value);
                if let Some(m) = motive { self.expr(*m, FREE, Reads::Type); }
                if !names.is_empty() && self.theorem && self.may("generalizing") {
                    let first = self.token(names[0].span.start) - 2;
                    let last = self.token(names.last().unwrap().span.start) + 1;
                    let last = if self.kind(last) == Kind::Comma { last + 1 } else { last };
                    if self.text(first) == "generalizing" { self.drop(first..=last); }
                }
                for a in arms {
                    self.pattern(a.kind.pat);
                    for &p in a.kind.ih.iter().flatten() { self.pattern(p); }
                    self.expr(a.kind.body, FREE, reads);
                }
                // `let (a, b) = v;` was read as a match.
                let open = self.first(id);
                if self.kind(open) != Kind::Match && arms.len() == 1 { self.define(self.first(*x) - 1); }
            }
            Corec { init, fields, .. } => {
                self.expr(*init, FREE, Reads::Value);
                for f in fields { self.expr(f.kind.value, FREE, Reads::Value); }
            }
            Block(stmts, tail) => {
                for &s in stmts { self.stmt(s); }
                if let Some(t) = tail { self.expr(*t, FREE, reads); }
                for (ty, value) in self.fills.get(&id).cloned().unwrap_or_default() {
                    if let Some(t) = ty { self.expr(t, FREE, Reads::Claim); }
                    let at = self.first(value) - 1;
                    self.define(at);
                    self.expr(value, FREE, Reads::Value);
                }
            }
            By(x) => self.expr(*x, FREE, Reads::Value),
        }
    }

    /// In `f(a = b)`, `a` names a parameter. The claim is `f((a = b))`.
    fn argument(&mut self, id: ExprId) {
        let at = self.first(id);
        let now = |i| self.edits.get(&i).and_then(|e| e.text.as_deref());
        if self.kind(at) == Kind::Ident && now(at).is_none() && now(at + 1) == Some("=") { self.wrap(id); }
    }

    /// Whether a call is written with a sign before its argument.
    fn prefix(&self, id: ExprId, f: ExprId) -> bool {
        let at = self.first(id);
        self.last(f) == at && matches!(self.text(at), "¬" | "&" | "↑" | "~" | "move" | "copy") && self.last(id) > at
            && !(matches!(self.text(at), "move" | "copy") && self.kind(at + 1) == Kind::LParen)
    }

    /// A call that gives a `Bool`, as far as one can see. A comparison isn't, since it says something else
    /// as a proposition, and a name alone reads as if it were a proof.
    fn test(&self, id: ExprId) -> bool {
        match &self.ast[id].kind {
            // `&&` and `!` are for tests, and a claim has `= true` behind them.
            Expr::Call(f, _) if matches!(&self.ast[*f].kind, Expr::Path(p) if p.len() == 2 && self.ast[p[0].kind] == "Bool" && matches!(self.ast[p[1].kind], "and" | "or" | "not")) => false,
            Expr::Call(f, _) => self.sign(id).is_none() && self.binder(id).is_none() && !self.each.contains(&id) && !self.ranges.contains(&id)
                && self.ast[*f].span.start == self.ast[id].span.start && !matches!(self.text(self.first(*f)), "¬" | "&" | "~" | "↑")
                && matches!(self.ast[*f].kind, Expr::Path(_) | Expr::Generic(..) | Expr::Project(..)),
            Expr::Project(..) => true,
            _ => false,
        }
    }

    /// `:=` for the `=` of a definition.
    fn define(&mut self, at: usize) {
        if self.kind(at) == Kind::Assign && self.may("define") { self.put(at, ":="); }
    }

    fn stmt(&mut self, id: StmtId) {
        let ast = self.ast;
        for e in self.loops.get(&id).cloned().unwrap_or_default() { self.expr(e, FREE, Reads::Claim); }
        match &ast.stmts[id.0 as usize].kind {
            Stmt::Bind { name, ty, value, .. } => {
                if ast[name.kind] == ":" {
                    // `(e: T)`
                    self.expr(*value, FREE, Reads::Value);
                    if let Some(t) = ty { self.expr(*t, FREE, Reads::Type); }
                    return
                }
                match ty { Some(t) => self.expr(*t, FREE, Reads::Claim), None => { let x = self.group(*value); self.defines.insert(x); } }
                self.define(self.first(*value) - 1);
                self.expr(*value, FREE, Reads::Value);
            }
            Stmt::Assign(a, b) => {
                if !self.compound.contains(&id) { self.define(self.first(*b) - 1); }
                self.expr(*a, FREE, Reads::Value);
                self.expr(*b, FREE, Reads::Value);
            }
            Stmt::Return(x) => if let Some(x) = x { self.expr(*x, FREE, Reads::Value); },
            Stmt::While(a, b) => { self.expr(*a, FREE, Reads::Test); self.expr(*b, FREE, Reads::Value); }
            Stmt::For { iter, body, .. } => { self.expr(*iter, FREE, Reads::Value); self.expr(*body, FREE, Reads::Value); }
            Stmt::Eval(x) => self.expr(*x, FREE, Reads::Value),
        }
    }

    /// The parts of the pattern `Cons(x, rest)`.
    fn cons_pattern(&self, id: PatId) -> Option<(PatId, PatId)> {
        match &self.ast[id].kind {
            Pattern::Path(p, Some(args)) if let ([n], [x, rest]) = (p.as_slice(), args.as_slice()) && self.source[n.span] == *"Cons" => Some((*x, *rest)),
            _ => None,
        }
    }

    fn pattern(&mut self, id: PatId) {
        let ast = self.ast;
        let (first, last) = (self.token(ast[id].span.start), self.token(ast[id].span.end).max(1) - 1);
        if self.cons_pattern(id).is_some() {
            let yes = !self.rest_patterns.contains(&id) && self.may("cons");
            let mut at = id;
            while let Some((x, rest)) = self.cons_pattern(at) {
                let (open, close) = (self.token(ast[at].span.start), self.token(ast[at].span.end) - 1);
                self.pattern(x);
                if yes {
                    self.put(open, if at == id { "[" } else { "" });
                    self.put(open + 1, "");
                    self.put(close, if at == id { "]" } else { "" });
                    if self.kind(close - 1) == Kind::Comma { self.put(close - 1, ""); }
                }
                self.rest_patterns.insert(rest);
                at = rest;
            }
            let start = self.token(ast[at].span.start);
            if !yes { self.pattern(at); }
            else if self.source[ast[at].span] == *"Nil" { self.put(start, ""); self.put(start - 1, ""); }
            else { self.pattern(at); self.edits.entry(start).or_default().before.insert_str(0, ".."); }
            return
        }
        if first == last && self.text(first) == "Nil" {
            if !self.rest_patterns.contains(&id) && self.may("cons") { self.put(first, "[]"); }
            return
        }
        match &ast[id].kind {
            Pattern::Path(path, args) if let [n] = path.as_slice() && self.source[n.span] == *ast[n.kind] => match (ast[n.kind], args.as_deref()) {
                ("Zero", None) => { if self.may("pattern") { self.put(self.token(n.span.start), "0"); } }
                ("Succ", Some([_])) => {
                    // How often, and what is in it.
                    let (mut count, mut inner) = (0, id);
                    while let Pattern::Path(p, Some(args)) = &ast[inner].kind && let ([s], [x]) = (p.as_slice(), args.as_slice())
                        && ast[s.kind] == "Succ" && self.source[s.span] == *"Succ" { count += 1; inner = *x; }
                    let at = self.token(ast[inner].span.start);
                    let text = match &ast[inner].kind {
                        Pattern::Wild => format!("_ + {count}"),
                        Pattern::Path(p, None) if let [x] = p.as_slice() && ast[x.kind] == "Zero" => count.to_string(),
                        Pattern::Path(p, None) if p.len() == 1 => format!("{} + {count}", ast[p[0].kind]),
                        _ => return args.iter().flatten().for_each(|&p| self.pattern(p)),
                    };
                    if self.token(ast[inner].span.end) != at + 1 || !self.may("pattern") { return }
                    let first = self.token(ast[id].span.start);
                    self.drop(first..=self.token(ast[id].span.end) - 1);
                    self.put(first, &text);
                }
                _ => args.iter().flatten().for_each(|&p| self.pattern(p)),
            },
            Pattern::Path(_, args) => args.iter().flatten().for_each(|&p| self.pattern(p)),
            Pattern::Tuple(xs) => {
                if let Some(&x) = xs.last() && matches!(&ast[x].kind, Pattern::Tuple(ys) if ys.len() > 1 && !ys.iter().any(|&y| matches!(ast[y].kind, Pattern::Field(..)))) && self.kind(first) == Kind::LParen {
                    self.flat(self.token(ast[x].span.start), self.token(ast[x].span.end) - 1);
                }
                for &x in xs { self.pattern(x); }
            }
            Pattern::Field(_, x) => self.pattern(*x),
            Pattern::Wild | Pattern::Nat(_) | Pattern::Rest => {}
        }
    }

    fn header(&mut self, h: &'a Header) { self.params(&h.params); }

    fn declaration(&mut self, id: DeclId) {
        let ast = self.ast;
        let item = &ast[id].kind.item;
        if let Item::Namespace(_, ids) | Item::Mutual(ids) = item {
            for &e in self.more.get(&id).cloned().unwrap_or_default().iter() { self.expr(e, FREE, Reads::Value); }
            let name = match item { Item::Namespace(n, _) if ast[n.kind] != "section" => Some(ast[n.kind]), _ => None };
            self.within.extend(name);
            ids.iter().for_each(|&id| self.declaration(id));
            if name.is_some() { self.within.pop(); }
            return
        }
        if let Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, _) | Item::Inductive(h, ..) | Item::Struct(h, ..) | Item::Coinductive(h, ..) = item {
            // `Matrix` in `fn Matrix::mul`.
            let before = ast.syntax.iter().find_map(|s| match s { Surface::Qualifier(n, path) if n.span == h.name.span => Some(path), _ => None });
            let before = before.into_iter().flatten().map(|n| ast[n.kind]);
            self.names.insert(id.0 as usize, self.within.iter().copied().chain(before).chain([ast[h.name.kind]]).collect::<Vec<_>>().join("::"));
        }
        self.decl = id.0 as usize;
        self.theorem = matches!(item, Item::Theorem(..));
        self.counts.insert(self.decl, (ast[id].span.start, BTreeMap::new()));
        for e in self.extends.get(&id).cloned().unwrap_or_default() { self.expr(e, FREE, Reads::Type); }
        for e in self.more.get(&id).cloned().unwrap_or_default() { self.expr(e, FREE, Reads::Value); }
        match item {
            Item::Fn(h, ty, body) => {
                self.header(h);
                let sort = matches!(ast[self.group(*ty)].kind, Expr::Sort(_));
                self.expr(*ty, FREE, Reads::Type);
                // `fn f → A → B { λ(x: A) => … }`
                let mut x = *body;
                loop {
                    x = match &ast[x].kind {
                        Expr::Group(y) => *y,
                        Expr::Block(stmts, Some(y)) if stmts.is_empty() => *y,
                        Expr::Lambda(_, y) => { self.defines.insert(x); *y }
                        _ => break,
                    };
                }
                self.expr(*body, FREE, if sort { Reads::Type } else { Reads::Value });
            }
            Item::Theorem(h, ty, body) => {
                self.header(h);
                if let Expr::Block(stmts, tail) = &ast[*ty].kind && self.kind(self.first(*ty)) != Kind::LBrace {
                    // `theorem t: let x := e; P`
                    for &s in stmts {
                        if let Stmt::Eval(x) = ast.stmts[s.0 as usize].kind { self.expr(x, FREE, Reads::Claim); } else { self.stmt(s); }
                    }
                    if let Some(t) = tail { self.expr(*t, FREE, Reads::Claim); }
                } else { self.expr(*ty, FREE, Reads::Claim); }
                let at = self.first(*body) - 1;
                let end = self.last(*body) + 1;
                if matches!(self.kind(at), Kind::Assign | Kind::Define) && self.kind(end) == Kind::Semi && self.may("proof") {
                    let block = matches!(ast[*body].kind, Expr::Block(..)) && self.kind(self.first(*body)) == Kind::LBrace;
                    self.put(at, if block { "" } else { "{ " });
                    self.put(end, if block { "" } else { " }" });
                }
                self.expr(*body, FREE, Reads::Value);
            }
            Item::Axiom(h, ty) => { self.header(h); self.expr(*ty, FREE, Reads::Claim); }
            Item::Inductive(h, sort, ctors) => {
                self.header(h);
                if let Some(s) = sort { self.expr(*s, FREE, Reads::Type); }
                for c in ctors {
                    self.params(&c.kind.params);
                    if let Some(r) = c.kind.result { self.expr(r, FREE, Reads::Type); }
                }
            }
            Item::Struct(h, sort, fields) | Item::Coinductive(h, sort, fields) => {
                self.header(h);
                if let Some(s) = sort { self.expr(*s, FREE, Reads::Type); }
                let methods: Vec<_> = ast.syntax.iter().filter_map(|n| match n {
                    Surface::Method(n, ps, ty) if fields.iter().any(|f| f.kind.name == *n) => Some((n.span.start, ps, *ty)),
                    _ => None,
                }).collect();
                for f in fields {
                    if let Some((_, ps, ty)) = methods.iter().find(|m| m.0 == f.kind.name.span.start) {
                        self.params(ps);
                        self.expr(*ty, FREE, Reads::Type);
                    // `f(x: A): B` was read as a function type, and has none of its tokens.
                    } else if ast.syntax.iter().any(|n| matches!(n, Surface::Signature(n) if *n == f.kind.name)) {
                        if let Expr::Call(_, args) = &ast[f.kind.value].kind && let Expr::Lambda(ps, body) = &ast[args[0].kind.value].kind {
                            self.params(ps);
                            self.expr(*body, FREE, Reads::Type);
                        }
                    } else { self.expr(f.kind.value, FREE, Reads::Type); }
                    if let Some(&(_, value)) = ast.defaults.iter().find(|d| d.0 == f.kind.value) { self.expr(value, FREE, Reads::Value); }
                }
            }
            _ => {}
        }
    }

    fn finished(&self) -> String {
        let mut out = String::with_capacity(self.source.len());
        let mut end = 0;
        for (i, t) in self.ast.tokens.iter().enumerate() {
            let gap = &self.source[end..t.span.start as usize];
            let edit = self.edits.get(&i);
            // The spaces between two tokens that are gone go with them.
            let gone = |i: usize| self.edits.get(&i).is_some_and(|e| e.text.as_deref() == Some("") && e.before.is_empty() && e.after.is_empty());
            if !(i > 0 && gone(i - 1) && gone(i) && gap.trim().is_empty()) { out.push_str(gap); }
            if let Some(e) = edit { out.push_str(&e.before); }
            out.push_str(edit.and_then(|e| e.text.as_deref()).unwrap_or(&self.source[t.span]));
            if let Some(e) = edit { out.push_str(&e.after); }
            end = t.span.end as usize;
        }
        out.push_str(&self.source[end..]);
        out
    }
}

struct Ranged {
    /// The tokens from the start of `i < n → P` to `i`.
    first: usize,
    var: usize,
    between: usize,
    end: Option<usize>,
    bound: ExprId,
    rest: ExprId,
}

fn power(op: Binary) -> (u8, u8) {
    use Binary::*;
    match op {
        Arrow => (1, 1), Iff => (2, 3), Disj => (3, 3), Or => (3, 4), Conj => (4, 4), And => (4, 5),
        Eq | Ne | Lt | Le | Gt | Ge | Divides => (5, 6),
        Add | Sub => (10, 11), Mul | Div | Rem => (11, 12), Then | Compose => (12, 13),
    }
}

fn library(sources: &[String]) -> Library {
    let mut found = Library::default();
    let asts: Vec<_> = sources.iter().map(|s| (s, parse_file(s))).collect();
    let none = HashSet::new();
    for (source, ast) in &asts {
        let empty = Library::default();
        let r = Respell::new(ast, source, &none, &[], &empty);
        for d in &ast.decls {
            let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &d.kind.item else { continue };
            let explicit = h.params.iter().filter(|p| p.kind.mode == Mode::Explicit && !p.kind.generic && !p.kind.braced);
            let takes = explicit.take(64).enumerate().filter(|(_, p)| r.sort(p.kind.ty)).fold(0, |all, (i, _)| all | 1 << i);
            if takes != 0 { *found.takes.entry(ast[h.name.kind].to_owned()).or_default() |= takes; }
        }
    }
    loop {
        let mut more = HashSet::new();
        for (source, ast) in &asts {
            let r = Respell::new(ast, source, &none, &[], &found);
            let known = &found.claims;
            for d in &ast.decls {
                if let Item::Fn(h, ty, body) = &d.kind.item && matches!(ast[r.group(*ty)].kind, Expr::Sort(_)) {
                    let mut x = *body;
                    while let Expr::Block(stmts, Some(tail)) = &ast[x].kind && stmts.is_empty() { x = *tail; }
                    if r.claims(x) && !known.contains(ast[h.name.kind]) { more.insert(ast[h.name.kind].to_owned()); }
                }
                if let Item::Struct(h, _, fields) = &d.kind.item && !fields.is_empty() && fields.iter().all(|f| r.claims(f.kind.value)) && !known.contains(ast[h.name.kind]) {
                    more.insert(ast[h.name.kind].to_owned());
                }
            }
        }
        if more.is_empty() { return found }
        found.claims.extend(more);
    }
}

fn sources_in(dir: &std::path::Path, out: &mut Vec<String>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() { sources_in(&path, out); }
        else if path.extension().is_some_and(|e| e == "hthr") { out.push(std::fs::read_to_string(path).unwrap()); }
    }
}

/// The rules of the first pass, and those of `--shorten`.
pub const SPELLING: [&str; 17] = ["generalizing", "truth", "list", "pair", "range", "equal", "logic", "exists", "forall", "pattern", "define", "proof", "lambda", "cons", "bool", "iff", "nat"];
pub const SHORTER: [&str; 4] = ["values", "holes", "types", "tuple"];

/// The parameters in a table for `--shorten`, by the last part of the function's name.
pub fn listed(table: &str) -> HashMap<String, HashSet<String>> {
    let mut found: HashMap<String, HashSet<String>> = HashMap::new();
    for line in table.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let [_, name, param] = line.split('\t').take(3).collect::<Vec<_>>()[..] else { panic!("{line}") };
        found.entry(name.rsplit("::").next().unwrap().into()).or_default().insert(param.into());
    }
    found
}

/// The new text of a file, formatted.
pub fn rewritten(source: &str, without: &[String], known: &Library) -> String {
    let (ast, none) = (parse_file(source), HashSet::new());
    assert!(ast.errors.is_empty(), "{}", ast.errors[0].describe(source));
    let mut r = Respell::new(&ast, source, &none, without, known);
    for &root in &ast.roots { r.declaration(root); }
    let text = r.finished();
    format_source(&text).unwrap_or_else(|e| panic!("{}: {text}", e.describe(&text)))
}

fn main() {
    let (mut files, mut out, mut skip, mut library) = (vec![], None, HashMap::<usize, HashSet<String>>::new(), vec![]);
    let (mut without, mut implicit) = (SHORTER.map(str::to_owned).to_vec(), HashMap::new());
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--out" => out = args.next(),
            "--shorten" => {
                without = SPELLING.map(str::to_owned).into();
                implicit = listed(&std::fs::read_to_string(args.next().unwrap()).unwrap());
            }
            "--without" => without.extend(args.next().unwrap().split(',').map(str::to_owned)),
            "--lib" => sources_in(args.next().unwrap().as_ref(), &mut library),
            "--skip" => for line in std::fs::read_to_string(args.next().unwrap()).unwrap().lines() {
                let (file, rest) = line.split_once(' ').unwrap();
                skip.entry(file.parse().unwrap()).or_default().insert(rest.into());
            },
            _ => files.push(a),
        }
    }
    let mut known = self::library(&library);
    known.implicit = implicit;
    let none = HashSet::new();
    for (n, file) in files.iter().enumerate() {
        let source = std::fs::read_to_string(file).unwrap();
        let ast = parse_file(&source);
        if let Some(e) = ast.errors.first() {
            eprintln!("{file}: {}", e.describe(&source));
            if let Some(dir) = &out { std::fs::write(format!("{dir}/{n}.hthr"), &source).unwrap(); }
            continue
        }
        let mut r = Respell::new(&ast, &source, skip.get(&n).unwrap_or(&none), &without, &known);
        for &root in &ast.roots { r.declaration(root); }
        let text = r.finished();
        let new = match format_source(&text) {
            Ok(new) => new,
            Err(e) => {
                eprintln!("{file}: the new text can't be read: {}", e.describe(&text));
                text
            }
        };
        let Some(dir) = &out else {
            if new != source { std::fs::write(file, new).unwrap(); }
            continue
        };
        let after = parse_file(&new);
        for (&decl, (start, rules)) in &r.counts {
            if rules.is_empty() { continue }
            let start = after.decls.get(decl).map_or(*start, |d| d.span.start) as usize;
            let line = new[..start.min(new.len())].matches('\n').count() + 1;
            let rules: Vec<_> = rules.iter().map(|(rule, n)| format!("{rule}={n}")).collect();
            println!("{n}\t{decl}\t{line}\t{}\t{}", r.names.get(&decl).map_or("", |n| n), rules.join(","));
        }
        std::fs::write(format!("{dir}/{n}.hthr"), new).unwrap();
    }
}

fn iff(old: &str) -> Option<&'static str> {
    match old { "iff_refl" => Some("Iff::refl"), "iff_sym" => Some("Iff::symm"), "iff_trans" => Some("Iff::trans"), _ => None }
}
