use crate::*;
use crate::notation;
use super::*;

impl<'a> Printer<'a> {
    pub(crate) fn new(m: &'a Module, a: &'a mut Arena, ast: Option<&'a s::Ast<'a>>, scope: Vec<String>) -> Self {
        Self { m, a, ast, scope, types: HashMap::default(), signs: HashMap::default(), signatures: HashMap::default(), names: HashMap::default(), decide: None, shows: None, meanings: None, left: 0, deep: 0, max: 0, full: false, message: false, tests: false, tested: vec![], statement: false, in_full: false, halves: vec![], level_found: vec![], level_checks: vec![], unnamed_proofs: vec![] }
    }

    /// The text of a term. If it is longer than `length`, leave out what is
    /// deepest inside it.
    pub(crate) fn show(&mut self, t: E, length: usize) -> String { self.show_as(t, length, false) }

    pub(crate) fn show_as(&mut self, t: E, length: usize, known: bool) -> String {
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
    pub(crate) fn statement(&mut self, mut t: E, instance: impl Fn(usize) -> bool) -> String {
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

    pub(crate) fn write(&mut self, text: impl Into<String>) -> String {
        let text = text.into();
        self.left = self.left.saturating_sub(text.len());
        text
    }

    pub(crate) fn term(&mut self, t: E, level: u8, known: bool) -> String {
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
    pub(crate) fn value(&mut self, t: E, level: u8, known: bool) -> String {
        self.in_full = !known;
        self.term(t, level, known)
    }

    /// `x`, if this is the claim `x = true` and `x` alone says it. For a
    /// variable that would be hard to read, and `&&` is no proposition.
    pub(crate) fn test(&mut self, t: E) -> Option<E> {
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
    pub(crate) fn node(&mut self, t: E, known: bool) -> (u8, String) {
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

    pub(crate) fn form(&mut self, name: &str, args: &[(E, bool)]) -> String {
        let mut text = self.write(name);
        text.push('(');
        for (i, &(x, known)) in args.iter().enumerate() {
            if i != 0 { text += ", " }
            text += &self.value(x, 0, known);
        }
        text.push(')');
        text
    }

    pub(crate) fn at_level(&mut self, name: &str, l: u32) -> String {
        if l == 0 { return self.write(name) }
        let l = self.level(l);
        self.write(format!("{name}.[{l}]"))
    }

    pub(crate) fn level(&mut self, l: u32) -> String {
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

    pub(crate) fn name(&mut self, id: u32) -> Option<Rc<str>> {
        let m = self.m;
        self.names.entry(id).or_insert_with(|| m.declared_name(id).map(Rc::from)).clone()
    }

    pub(crate) fn global(&mut self, id: u32) -> String {
        let text = match self.name(id) {
            Some(name) => self.m.spelling(id, &name, !name.contains("::") && self.scope.iter().any(|x| **x == *name)),
            // Where a class has the sign `*`, a product is written `Mul(a, b)`.
            None => match self.m.arith_op(id) {
                Some(op) => match op { "+" => "Add", "*" => "Mul", "<=" => "Le", _ => "Lt" }.into(),
                None => format!("#{id}"),
            },
        };
        self.write(text)
    }

    pub(crate) fn is(&mut self, id: u32, home: &str, name: &str) -> bool {
        self.name(id).is_some_and(|n| *n == *name) && self.m.origin(id).is_none_or(|m| m == home)
    }

    pub(crate) fn hint(&self, x: E) -> Option<String> {
        let name = self.ast?[self.a.labelled(x)?].to_owned();
        (!name.starts_with(['$', '_', ':'])).then_some(name)
    }

    /// Bring a variable into scope, under a name that nothing in scope has.
    pub(crate) fn bind(&mut self, hint: Option<String>, ty: E, used: bool) -> String {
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
    pub(crate) fn unnamed(&mut self, ty: Option<E>) {
        let at = self.scope.len();
        if let Some(ty) = ty { self.types.insert(at, ty); } else { self.types.remove(&at); }
        self.scope.push("_".into());
    }

    pub(crate) fn mentions(&self, t: E, i: u32) -> bool {
        let (mut todo, mut seen) = (vec![(t, i)], HashSet::default());
        while let Some((t, i)) = todo.pop() {
            if self.a.bound(t) <= i || !seen.insert((t, i)) { continue }
            let node = self.a.get(t);
            if node == Var(i) { return true }
            let _ = node.map(|x, by| { todo.push((x, i + by)); Ok(x) });
        }
        false
    }

    pub(crate) fn same(&mut self, x: E, y: E) -> bool { self.a.alike(x, y).unwrap_or(false) }

    // Types and functions

    /// What a function gives for the variable of a new binder. It can be a name, as `P` in `∃ x, P(x)`.
    pub(crate) fn under_binder(&mut self, f: E) -> Option<E> {
        if let Lam(_, body) = self.a.get(f) { return Some(body) }
        let (f, x) = (self.a.shift(f, 1).ok()?, self.a.put(Var(0)).ok()?);
        self.a.put(App(f, x)).ok()
    }

    /// `∀ i < n, P` and `∃ i < n, P`, also with `<=` and `∈`. In `body`, `Var(0)`
    /// is the variable, or a proof of the test after it if it has one (`proof`).
    pub(crate) fn each(&mut self, sign: &str, hint: Option<String>, ty: E, test: E, body: E, proof: bool) -> Option<String> {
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
    pub(crate) fn knowing(&mut self, _test: E, body: E, power: u8) -> Option<String> {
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

    pub(crate) fn is_unnamed_proof(&self, x: E) -> bool {
        if self.full || self.unnamed_proofs.is_empty() { return false }
        let x = match self.a.get(x) { MkSquash(_, inner) => inner, _ => x };
        let Var(i) = self.a.get(x) else { return false };
        self.scope.len().checked_sub(i as usize + 1).is_some_and(|at| self.unnamed_proofs.iter().any(|e| e.0 == at))
    }

    pub(crate) fn arrow(&mut self, t: E, a: E, b: E) -> (u8, String) {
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

    pub(crate) fn sigma(&mut self, t: E, a: E, b: E) -> (u8, String) {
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
    pub(crate) fn by_points(&mut self, body: E) -> bool {
        if !self.mentions(body, 0) { return true }
        match self.calculated(body) {
            Some(("+" | "-" | "*" | "/" | "%", given)) => given.into_iter().all(|x| self.by_points(x)),
            Some(("^", given)) => self.by_points(given[0]) && !self.mentions(given[1], 0),
            Some(_) => false,
            None => matches!(self.a.get(body), App(f, x) if self.a.get(x) == Var(0) && !self.mentions(f, 0)),
        }
    }

    /// An operator, a quotient or a power, with its operands.
    pub(crate) fn calculated(&mut self, t: E) -> Option<(&'static str, Vec<E>)> {
        if let Some((op, given)) = self.operation(t) {
            if op == "*" && let Some((declared::INVERSE, over)) = self.operation(given[1]) { return Some(("/", vec![given[0], over[0]])) }
            return Some((op, given))
        }
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let n = if self.m.symbol_of(id) == Some("^") { self.signature(id)?.domains.len() } else { return None };
        let &[.., x, y] = &args[..] else { return None };
        (args.len() == n).then(|| ("^", vec![x, y]))
    }

    pub(crate) fn pointwise(&mut self, body: E) -> (u8, String) {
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
    pub(crate) fn sign(&mut self, t: E) -> Option<String> {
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

    pub(crate) fn lambda(&mut self, mut t: E, known: bool) -> String {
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

    pub(crate) fn equation(&mut self, carrier: E, x: E, y: E, op: &str) -> (u8, String) {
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

    pub(crate) fn spine(&mut self, t: E, known: bool) -> (u8, String) {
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
                if args.len() < 2 && let Some(op) = self.m.arith_op(id) {
                    let kind = match op { "+" => Binary::Add, "*" => Binary::Mul, "<=" => Binary::Le, _ => Binary::Lt };
                    let plain = self.m.designated(&kind).is_none();
                    if args.is_empty() && known && plain { return (ATOM, self.write(format!("({op})"))) }
                    let prim = match op { "+" => "Add", "*" => "Mul", "<=" => "Le", _ => "Lt" };
                    let start = self.scope.len();
                    let out = if let [x] = args[..] {
                        let first = if plain { self.term(x, powers(op).1, true) } else { self.value(x, 0, true) };
                        let y = self.bind(None, E::NAT, true);
                        let body = if plain { format!("{first} {op} {y}") } else { format!("{prim}({first}, {y})") };
                        format!("λ ({y}: Nat) => {body}")
                    } else {
                        let [x, y] = [0, 1].map(|_| self.bind(None, E::NAT, true));
                        let body = if plain { format!("{x} {op} {y}") } else { format!("{prim}({x}, {y})") };
                        format!("λ ({x}: Nat, {y}: Nat) => {body}")
                    };
                    self.scope.truncate(start);
                    return (0, out)
                }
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
    pub(crate) fn summed(&mut self, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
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
    pub(crate) fn notation(&mut self, symbol: &str, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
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

    pub(crate) fn applied(&mut self, head: String, args: &[(E, bool)]) -> String {
        if args.is_empty() { return head }
        if let &[(x, true)] = args && let Some(sign) = self.sign(x) { return format!("{head}({sign})") }
        // Any proof in bars does as well as another. Whoever reads a statement again needs one that is found.
        let hidden = |p: &Self, x| !p.full && !p.statement && !matches!(p.a.get(p.a.solved(x)), Meta(_)) && p.a.in_bars(p.m, x);
        let args: Vec<_> = args.iter().map(|&(x, known)| if hidden(self, x) || self.is_unnamed_proof(x) { "_".into() } else { self.value(x, 0, known) }).collect();
        format!("{head}({})", args.join(", "))
    }

    /// `xs.len()`, for a function that stands in the namespace of the type of its first argument.
    pub(crate) fn by_dot(&mut self, id: u32, args: &[E], shown: &[(usize, bool)]) -> Option<String> {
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

    pub(crate) fn call(&mut self, id: u32, ls: u32, args: &[E], known: bool) -> String {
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

    pub(crate) fn signature(&mut self, id: u32) -> Option<Rc<Signature>> {
        if let Some(found) = self.signatures.get(&id) { return Some(found.clone()) }
        let ty = self.m.arena().decl_type(id).ok()?;
        let arity = self.m.arity(id);
        let ls = (0..arity).map(|i| self.a.levels.put(k::LevelExpr::param(i))).collect::<Result<_>>().ok()?;
        let ls = self.a.levels.list(ls).ok()?;
        let mut result = self.a.import_raw(self.m, ty, ls, 0).ok()?;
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
    pub(crate) fn universes(&self, t: E) -> u64 {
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
    pub(crate) fn at_levels(&mut self, id: u32, ls: u32, args: usize, known: bool) -> String {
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
    pub(crate) fn shown(&mut self, id: u32, args: &[E], known: bool) -> Shown {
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
    pub(crate) fn found_again(&mut self, id: u32, args: &[E]) -> usize {
        let m = self.m;
        let Some(defaults) = m.defaults.get(&id).filter(|x| x.len() == args.len()) else { return 0 };
        defaults.iter().zip(args).rev().take_while(|(d, x)| d.tactic.is_some() && self.is_nameless(**x)).count()
    }

    /// Whether this is a call of something without a name, as the lemmas of
    /// `omega` and lifted `#proof/` theorems are.
    pub(crate) fn is_nameless(&mut self, mut t: E) -> bool {
        loop {
            match self.a.get(t) {
                App(f, _) | Lam(_, f) | MkSquash(_, f) => t = f,
                Global(id, _) => return self.m.lifted_name(id).is_some()
                    || (self.name(id).is_none() && self.m.arith_op(id).is_none() && self.m.projection(id).is_none()),
                Meta(_) => return true,
                _ => return false,
            }
        }
    }

    /// Whether a term has its type from its own text, whatever it is.
    pub(crate) fn tells(&self, x: E) -> bool {
        match self.a.head_of(x) {
            Var(_) => true,
            Global(id, _) => self.m.built_by(id).is_none() && self.m.modes.get(&id).is_none_or(|modes| modes.iter().all(|p| p.mode == Mode::Explicit)),
            _ => false,
        }
    }

    /// Whether `id` (or the definition it transparently unfolds to) has a rigid
    /// constructor/type head rather than eliminating or matching on an argument.
    fn rigid_head(&self, mut id: u32) -> bool {
        let db = self.m.arena();
        for _ in 0..8 {
            if self.m.recursors.contains_key(&id) || self.m.projection(id).is_some() { return false }
            let Some(&Some(mut body)) = self.m.definitions.get(id as usize) else { return true };
            loop {
                let Some(node) = db.view(body) else { return false };
                match node.tag {
                    k1_arena::Tag::Lam => { let Some(b) = node.children().nth(1) else { return false }; body = b }
                    k1_arena::Tag::App => { let Some(f) = node.children().next() else { return false }; body = f }
                    k1_arena::Tag::Const => { id = node.operands[0]; break }
                    k1_arena::Tag::Pi | k1_arena::Tag::Sigma | k1_arena::Tag::Id
                    | k1_arena::Tag::SEq | k1_arena::Tag::Squash | k1_arena::Tag::Succ => return true,
                    _ => return false,
                }
            }
        }
        false
    }

    /// Whether comparing something with this type always finds the variable.
    pub(crate) fn determines(&self, t: E, i: u32) -> bool {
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
                        Global(id, _) if !self.m.names_type(id) || self.rigid_head(id) => todo.extend(args.into_iter().map(|x| (x, i, under))),
                        Var(_) => todo.extend(args.into_iter().map(|x| (x, i, under))),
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

}
