//! What the operators, number literals and `xs[i]` mean. On `Nat` they are its
//! arithmetic. On another type they come from an instance of a class in
//! `std::num::operators`, and the term is what the instance says: `x + y` on
//! words is `BitVec::add(x, y)`, with no sign of the instance. A class can also
//! declare operators itself (`declared.rs`), and those come first. A type with
//! neither can still have the operators of `std::algebra`.
use super::*;

pub(super) const HOME: &str = "std::num::operators";
const NAT: &str = "std::num::nat";
const BOOL: &str = "std::core::bool";

/// The class and the method for a symbol.
pub(super) const OPERATORS: [(&str, &str, &str); 13] = [
    ("+", "Add", "add"), ("-", "Sub", "sub"), ("*", "Mul", "mul"), ("/", "Div", "div"), ("%", "Rem", "rem"),
    ("<", "Order", "lt"), ("<=", "Order", "le"), ("&", "Bits", "both"), ("|", "Bits", "either"), ("^", "Bits", "differ"),
    ("<<", "Shift", "left"), (">>", "Shift", "right"), ("neg", "Neg", "neg"),
];

fn meaning(symbol: &str) -> (&'static str, &'static str) {
    let (_, class, method) = OPERATORS.iter().find(|o| o.0 == symbol).unwrap();
    (class, method)
}

/// The symbol, and whether the operands trade places.
fn arithmetic(op: Binary) -> Option<(&'static str, bool)> {
    Some(match op {
        Binary::Add => ("+", false), Binary::Sub => ("-", false), Binary::Mul => ("*", false),
        Binary::Div => ("/", false), Binary::Rem => ("%", false),
        Binary::Lt => ("<", false), Binary::Le => ("<=", false), Binary::Gt => ("<", true), Binary::Ge => ("<=", true),
        _ => return None,
    })
}

/// What `xs[i]` or `xs[i] := v` comes to, from an instance.
struct Access { item: E, bound: E, run: E }

impl Elab<'_, '_> {
    /// The operator that a call such as `x & y` was parsed from.
    pub(super) fn bit_operator(&self, i: Index) -> Option<(&'static str, Index, Index)> {
        let X::Call(h, args) = &self.ast[i].kind else { return None };
        let [a, b] = args.as_slice() else { return None };
        let name = self.name(*h)?;
        let symbol = linked::BIT_OPERATORS.iter().find(|s| **s == name)?;
        self.module.designated_call(self.ast, *h).is_none().then_some((symbol, a.kind.value, b.kind.value))
    }

    /// `xs[i]`, which a call of a declaration named `Index` is not.
    pub(super) fn element(&self, i: Index) -> Option<(Index, Index)> {
        let X::Call(h, args) = &self.ast[i].kind else { return None };
        let [a, b] = args.as_slice() else { return None };
        (self.name(*h)? == "Index" && self.ast.syntax.iter().any(|s| matches!(s, s::Surface::Index(x) if *x == i)))
            .then_some((a.kind.value, b.kind.value))
    }

    /// Whether only numbers are written here, so that nothing tells their type.
    pub(super) fn only_numbers(&self, i: Index) -> bool {
        match self.ast[i].kind {
            X::Nat(_) => true,
            X::Group(x) | X::Unary(s::Unary::Neg, x) => self.only_numbers(x),
            _ => self.number_operator(i).is_some_and(|(count, a, b)| self.only_numbers(a) && (count || self.only_numbers(b))),
        }
    }

    /// The operands of an operator that gives a number. If the flag is set, the
    /// second one is a count with a type of its own.
    pub(super) fn number_operator(&self, i: Index) -> Option<(bool, Index, Index)> {
        if let X::Binary(op, a, b) = self.ast[i].kind { return arithmetic(op).filter(|(s, _)| !s.starts_with('<')).map(|_| (false, a, b)) }
        self.bit_operator(i).map(|(s, a, b)| (s.len() == 2 || s == "^", a, b))
    }

    pub(super) fn has_numbers(&mut self, t: E) -> Result<bool> { Ok(self.operator_instance("Literal", &[t])?.is_some()) }

    /// Whether this is a proposition that could be asked for as a `Bool`.
    fn compares(&self, i: Index) -> bool {
        match self.ast[i].kind {
            X::Group(x) | X::Unary(s::Unary::Not, x) => self.compares(x),
            X::Binary(Binary::And | Binary::Or, a, b) => self.compares(a) || self.compares(b),
            X::Binary(op, ..) => matches!(op, Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge),
            _ => false,
        }
    }

    /// A comparison where a `Bool` is expected is the test of it.
    pub(super) fn tested_bit(&mut self, i: Index, expected: Option<E>, d: usize) -> Result<Option<(E, E)>> {
        if !self.compares(i) { return Ok(None) }
        if let Some(t) = expected {
            let t = self.a.whnf(self.module, t, d)?;
            let Global(id, _) = self.a.get(t) else { return Ok(None) };
            if self.module.library(BOOL, "Bool") != Some(id) { return Ok(None) }
        }
        let c = self.condition(i, d)?;
        Ok(Some(c.answer()))
    }

    /// An instance of one of the operator classes.
    pub(super) fn operator_instance(&mut self, class: &str, args: &[E]) -> Result<Option<(E, E)>> {
        let Some(id) = self.module.library(HOME, &format!("Operator::{class}")) else { return Ok(None) };
        let head = self.a.put(Global(id, 0))?;
        let goal = self.a.apply(head, args)?;
        let mark = self.a.mark();
        match self.algebra_instance(goal) {
            Ok(found) => Ok(Some((found, self.a.zonk(goal)?))),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => { self.a.rollback(mark); Ok(None) }
        }
    }

    /// A field of an instance: what it was given, and not the way to it.
    pub(super) fn revealed(&mut self, (instance, class): (E, E), field: &str, d: usize) -> Result<E> {
        let (x, _) = self.project(instance, class, field)?;
        self.opened(x, d)
    }

    /// Replace the fields of known instances by what they are.
    fn opened(&mut self, x: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let node = self.a.get(x);
        if let App(f, instance) = node && let Global(id, _) = self.a.head_of(f)
            && let Some(&(of, _)) = self.module.observations.get(&id) && let family = &self.module.families[&of] && family.class && family.eta
            && self.a.head_args(f).1.len() == family.params.len()
        {
            let built = self.a.whnf(self.module, instance, d)?;
            if let (Global(ctor, _), fields) = self.a.head_args(built) && self.module.built_by(ctor) == Some(of) {
                let at = family.params.len() + (id - of - 2) as usize;
                return self.opened(fields[at], d + 1);
            }
        }
        let node = node.map(|child, _| self.opened(child, d + 1))?;
        let x = self.a.put(node)?;
        if matches!(node, App(..)) { self.a.beta(x) } else { Ok(x) }
    }

    /// `method` of `class` at this type, with the operands.
    pub(super) fn operator_at(&mut self, class: &str, method: &str, carrier: E, operands: &[E], d: usize) -> Result<Option<E>> {
        let Some(found) = self.operator_instance(class, &[carrier])? else { return Ok(None) };
        let f = self.revealed(found, method, d)?;
        let x = self.a.apply(f, operands)?;
        self.a.beta(x).map(Some)
    }

    pub(super) fn is_nat(&mut self, t: E, d: usize) -> Result<bool> {
        if t == E::NAT { return Ok(true) }
        let t = self.a.whnf(self.module, t, d)?;
        // Nothing has said what it is, so it is a number.
        if self.a.open_head(t) { return Ok(self.a.attempt(self.module, t, E::NAT, true).is_ok()) }
        Ok(self.a.get(t) == Nat)
    }

    /// Two operands of one type. The first that isn't only numbers tells it.
    fn operands(&mut self, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E, E)> {
        let numbers = [a, b].map(|x| self.only_numbers(x));
        if numbers == [true, true] {
            let t = expected.unwrap_or(E::NAT);
            return Ok((self.check(a, t, d)?, self.check(b, t, d)?, t))
        }
        let (first, second) = if numbers[0] { (b, a) } else { (a, b) };
        // Some terms only elaborate for a type that is known. Nested operators
        // would try all of this again.
        let nested = matches!(self.ast[super::strip_groups(self.ast, first)].kind, X::Binary(..));
        let (x, t) = if nested { self.infer(first, d)? } else {
            match self.tried(|el| el.infer(first, d))? {
                Ok(found) => found,
                Err(e) => match self.tried(|el| el.check(first, expected.unwrap_or(E::NAT), d))? {
                    Ok(x) => (x, expected.unwrap_or(E::NAT)),
                    Err(_) => return Err(e),
                }
            }
        };
        let t = self.a.zonk(t)?;
        let t = if self.is_nat(t, d)? { E::NAT } else { t };
        // The other operand can tell the type of a number.
        let y = if t == E::NAT && self.guess_of(first).is_some() && !self.only_numbers(second) && self.guess_of(second).is_none()
            && let Ok((y, other)) = self.tried(|el| el.infer(second, d))?
        {
            self.reconsider(first, other, d)?;
            self.a.attempt(self.module, other, t, true).map_err(|e| e.at(self.ast[second].span))?;
            y
        } else { self.check(second, t, d)? };
        Ok(if numbers[0] { (y, x, t) } else { (x, y, t) })
    }

    /// `+ - * / %` and the comparisons.
    pub(super) fn arithmetic(&mut self, op: Binary, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let (symbol, swap) = arithmetic(op).ok_or("unsupported expression")?;
        let relation = symbol.starts_with('<');
        let (low, high) = if swap { (b, a) } else { (a, b) };
        if symbol == "<=" && let Some(x) = self.bars(low) { return self.within(x, high, d) }
        if self.module.operations().is_none() && !self.has_algebra() && !self.has_declared() && matches!(symbol, "*" | "<" | "<=") {
            return Err(omega::MISSING_ARITHMETIC.into())
        }
        if relation && self.only_numbers(a) && self.only_numbers(b) && let Some(ty) = self.numbers_of(symbol)? {
            let first = match self.ast[a].kind { X::Nat(n) => self.ast[n], _ => "1" };
            return Err(tactics::err(format!("nothing here says whether these numbers are in `{ty}` or in `Nat`. Write `({first}: {ty})` or `({first}: Nat)`"))
                .at(self.ast[a].span))
        }
        let (x, y, carrier) = self.operands(a, b, expected.filter(|_| !relation), d)?;
        let given = if swap { [y, x] } else { [x, y] };
        let ty = if relation { self.a.put(Sort(0))? } else { carrier };
        if carrier == E::NAT && let Some(x) = self.nat_arithmetic(symbol, given, b, d)? { return Ok((x, ty)) }
        if carrier != E::NAT && let Some(found) = self.declared_operation(symbol, carrier, &given)? { return Ok(found) }
        self.operated(symbol, carrier, given, d).map(|x| (x, ty))
    }

    /// The operation on `Nat` with this place among the known ones.
    pub(super) fn nat_operation(&mut self, i: usize, a: Index, b: Index, d: usize) -> Result<(E, E)> {
        let ops = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?;
        let (x, y) = (self.check(a, E::NAT, d)?, self.check(b, E::NAT, d)?);
        let op = self.a.put(Global(ops[i], 0))?;
        let ty = if i < 2 { E::NAT } else { self.a.put(Sort(0))? };
        Ok((self.a.apply(op, &[x, y])?, ty))
    }

    fn nat_arithmetic(&mut self, symbol: &str, [x, y]: [E; 2], b: Index, d: usize) -> Result<Option<E>> {
        let id = match symbol {
            "+" | "*" | "<=" | "<" => {
                let i = ["+", "*", "<=", "<"].iter().position(|s| *s == symbol).unwrap();
                match self.module.operations() {
                    Some(ops) => Some(ops[i]),
                    None if self.has_algebra() => None,
                    // Structural addition, recursive in the right argument.
                    None if symbol == "+" => {
                        let motive = self.a.put(Lam(E::NAT, E::NAT))?;
                        let ih = self.a.put(Var(0))?;
                        let next = self.a.put(Succ(ih))?;
                        let step = self.a.put(Lam(E::NAT, next))?;
                        let step = self.a.put(Lam(E::NAT, step))?;
                        return self.a.put(ElimNat(motive, x, step, y)).map(Some)
                    }
                    None => return Err(omega::MISSING_ARITHMETIC.into()),
                }
            }
            "-" if matches!(self.ast[b].kind, X::Nat(n) if self.ast[n] == "1") => return self.predecessor(x, d).map(|p| Some(p.0)),
            "-" => self.module.library(NAT, "sub").or_else(|| self.module.known("sub")),
            "/" => self.module.library(NAT, "div"),
            "%" => self.module.library(NAT, "mod"),
            _ => None,
        };
        let Some(id) = id else { return Ok(None) };
        let f = self.a.put(Global(id, 0))?;
        self.a.apply(f, &[x, y]).map(Some)
    }

    /// An operator on a type other than `Nat`.
    fn operated(&mut self, symbol: &str, carrier: E, given: [E; 2], d: usize) -> Result<E> {
        let (class, method) = meaning(symbol);
        if let Some(x) = self.operator_at(class, method, carrier, &given, d)? { return Ok(x) }
        let field = if matches!(method, "add" | "mul" | "le" | "lt" | "sub") { Some(method) } else { None };
        if self.has_algebra() && let Some(field) = field && let Some((f, _)) = self.algebra_op(carrier, field)? {
            return self.a.apply(f, &given)
        }
        Err(self.no_operator(symbol, class, carrier))
    }

    fn no_operator(&mut self, symbol: &str, class: &str, carrier: E) -> Box<Error> {
        if self.has_declared() && self.module.library(HOME, &format!("Operator::{class}")).is_none() {
            return self.meaningless(if symbol == "neg" { "-" } else { symbol }, carrier)
        }
        let ty = self.format_local(carrier, self.ctx.len());
        tactics::err(format!("`{symbol}` has no meaning on `{ty}`. Give it one with an instance of `Operator::{class}` from `{HOME}`"))
    }

    /// `x & y`, `x | y`, `x ^ y`, `x << n` and `x >> n`.
    pub(super) fn bitwise(&mut self, symbol: &'static str, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        if symbol == "^" && let Some(found) = self.power(a, b, expected, d)? { return Ok(found) }
        let (x, y, carrier) = if symbol.len() == 2 {
            let (x, t) = if self.only_numbers(a) && let Some(t) = expected { (self.check(a, t, d)?, t) } else { self.infer(a, d)? };
            (x, self.position(b, d)?, t)
        } else { self.operands(a, b, expected, d)? };
        self.operated(symbol, carrier, [x, y], d).map(|x| (x, carrier))
    }

    /// `x ^ n` in a type with a multiplication. On words `^` is the exclusive or.
    fn power(&mut self, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<Option<(E, E)>> {
        let (x, t) = if self.only_numbers(a) { let t = expected.unwrap_or(E::NAT); (self.check(a, t, d)?, t) } else { self.infer(a, d)? };
        let t = self.a.zonk(t)?;
        if self.operator_instance("Bits", &[t])?.is_some() { return Ok(None) }
        let n = self.check(b, E::NAT, d)?;
        if self.is_nat(t, d)? {
            let id = self.module.library(NAT, "pow").ok_or_else(|| tactics::err("`x ^ n` on `Nat` needs `std::num::nat`"))?;
            let f = self.a.put(Global(id, 0))?;
            return Ok(Some((self.a.apply(f, &[x, n])?, E::NAT)))
        }
        let f = self.notation("^", "Semiring::pow", t)?;
        Ok(Some((self.a.apply(f, &[x, n])?, t)))
    }

    /// A function of the library that a symbol stands for, at this type.
    fn notation(&mut self, symbol: &str, name: &str, carrier: E) -> Result<E> {
        const CLASSES: &str = "std::algebra::ring::classes";
        if self.module.library(CLASSES, name).is_none() { return Err(tactics::err(format!("`{symbol}` needs `{name}` from `{CLASSES}`"))) }
        let (f, ty) = self.law_at((CLASSES, name), carrier)?;
        let Pi(class, _) = self.a.get(ty) else { return Err("notation arity".into()) };
        match self.algebra_instance(class) {
            Ok(instance) => Ok(self.a.put(App(f, instance))?),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => {
                let ty = self.format_local(carrier, self.ctx.len());
                Err(tactics::err(format!("`{symbol}` needs a type with an instance of `Semiring`, and `{ty}` has none here")))
            }
        }
    }

    /// `∑ i < n, f(i)` and `∏ i < n, f(i)`.
    pub(super) fn repeated(&mut self, i: Index, d: usize) -> Result<Option<(E, E)>> {
        let X::Call(h, args) = &self.ast[i].kind else { return Ok(None) };
        let X::Path(path) = &self.ast[*h].kind else { return Ok(None) };
        let [_, bound, body] = args.as_slice() else { return Ok(None) };
        if self.ast[path[0].kind] != "MonoidRel" { return Ok(None) }
        let Some(op) = self.ast.syntax.iter().find_map(|s| match s { s::Surface::Range(x, op) if *x == i => Some(self.ast[op.kind]), _ => None })
            else { return Ok(None) };
        let (bound, body) = (bound.kind.value, body.kind.value);
        let n = self.check(bound, E::NAT, d)?;
        let (f, ty) = self.infer(body, d)?;
        let ty = self.a.zonk(ty)?;
        let Pi(_, item) = self.a.get(ty) else { return Err("the term of a sum".into()) };
        let zero = self.a.put(Lit(0))?;
        let item = self.a.sub(item, zero)?;
        let g = self.notation(op, if op == "∑" { "Semiring::sum" } else { "Semiring::prod" }, item)?;
        Ok(Some((self.a.apply(g, &[n, f])?, item)))
    }

    /// `|x|` was written here.
    fn bars(&self, i: Index) -> Option<Index> {
        let X::Call(h, args) = &self.ast[i].kind else { return None };
        let [x] = args.as_slice() else { return None };
        (self.name(*h)? == "|x|").then_some(x.kind.value)
    }

    /// `|x| <= e`, which is `Bound(x, e)`.
    fn within(&mut self, x: Index, e: Index, d: usize) -> Result<(E, E)> {
        const HOME: (&str, &str) = ("std::algebra::bound", "Bound");
        if self.module.library(HOME.0, HOME.1).is_none() { return Err(tactics::err("`|x| <= e` needs `Bound` from `std::algebra::bound`")) }
        let (x, e, carrier) = self.operands(x, e, None, d)?;
        let (f, ty) = self.law_at(HOME, carrier)?;
        let Pi(class, _) = self.a.get(ty) else { return Err("notation arity".into()) };
        let Ok(instance) = self.algebra_instance(class) else {
            let ty = self.format_local(carrier, self.ctx.len());
            return Err(tactics::err(format!("`|x| <= e` needs an ordered ring, and `{ty}` isn't one here")))
        };
        Ok((self.a.apply(f, &[instance, x, e])?, self.a.put(Sort(0))?))
    }

    /// A count: a number, or a value that has a `Position`.
    pub(super) fn position(&mut self, i: Index, d: usize) -> Result<E> {
        if self.only_numbers(i) { return self.check(i, E::NAT, d) }
        let (x, t) = self.infer(i, d)?;
        if self.is_nat(t, d)? { return Ok(x) }
        if let Some(n) = self.operator_at("Position", "position", t, &[x], d)? { return Ok(n) }
        let ty = self.format_local(t, self.ctx.len());
        Err(tactics::err(format!("a number has to be here, and `{ty}` doesn't count as one. An instance of `Operator::Position` from `{HOME}` would say how"))
            .at(self.ast[i].span))
    }

    /// What goes down in a recursion or a loop: a number, or a value that
    /// counts as one.
    pub(super) fn measure(&mut self, i: Index, d: usize) -> Result<E> {
        let e = match self.tried(|el| el.check(i, E::NAT, d))? { Ok(x) => return Ok(x), Err(e) => e };
        self.tried(|el| el.position(i, d))?.map_err(|_| e)
    }

    pub(super) fn negated(&mut self, a: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let (x, t) = if self.only_numbers(a) && let Some(t) = expected { (self.check(a, t, d)?, t) } else { self.infer(a, d)? };
        if let Some(found) = self.declared_operation(declared::NEGATE, t, &[x])? { return Ok(found) }
        if let Some(x) = self.operator_at("Neg", "neg", t, &[x], d)? { return Ok((x, t)) }
        if self.has_algebra() {
            let (f, _) = self.algebra_op(t, "neg")?.ok_or("missing negation instance")?;
            return Ok((self.a.put(App(f, x))?, t))
        }
        Err(self.no_operator("-", "Neg", t))
    }

    /// An operator on numbers alone, where the type is expected.
    pub(super) fn numeric(&mut self, i: Index, t: E, d: usize) -> Result<Option<E>> {
        if t == E::NAT || matches!(self.ast[i].kind, X::Nat(_) | X::Group(_)) || !self.only_numbers(i) { return Ok(None) }
        let head = self.a.whnf(self.module, t, d)?;
        if self.a.open_head(head) || self.a.get(head) == Nat { return Ok(None) }
        let (x, _) = match self.ast[i].kind {
            X::Unary(_, a) => self.negated(a, Some(t), d)?,
            X::Binary(op, a, b) => self.arithmetic(op, a, b, Some(t), d)?,
            _ => {
                let (symbol, a, b) = self.bit_operator(i).unwrap();
                self.bitwise(symbol, a, b, Some(t), d)?
            }
        };
        Ok(Some(x))
    }

    /// A number written where a value of `t` is expected.
    pub(super) fn literal_of(&mut self, text: &str, t: E, d: usize) -> Result<Option<E>> {
        let head = self.a.whnf(self.module, t, d)?;
        if self.a.open_head(head) || self.a.get(head) == Nat { return Ok(None) }
        if matches!(text, "0" | "1") && let Some((x, ty)) = self.declared(text, t)? {
            self.a.attempt(self.module, ty, t, true)?;
            return Ok(Some(x))
        }
        let n = literal(text)?;
        if let Some(found) = self.operator_instance("Literal", &[t])? {
            let limit = self.revealed(found, "limit", d)?;
            let limit = self.a.whnf(self.module, limit, d)?;
            let small = match *self.a.head_args(limit).1 {
                [_, most] => {
                    let most = self.a.whnf(self.module, most, d)?;
                    match self.a.words(self.a.get(most)) {
                        // Nothing is below the limit of an empty type.
                        Some(most) => if k1_arena::nat::sub(&most, &k1_arena::nat::add(&n, &[1])).is_some() { Some(true) } else {
                            let ty = self.format_local(t, self.ctx.len());
                            let text = match k1_arena::nat::sub(&most, &[1]) {
                                Some(top) => format!("{text} is too large for `{ty}`: the largest is {}", k1_arena::nat::decimal(&top)),
                                None => format!("`{ty}` has no numbers, so {text} isn't one"),
                            };
                            return Err(tactics::err(text))
                        },
                        None => None,
                    }
                }
                _ => Some(true),
            };
            if small == Some(true) || n.is_empty() {
                let f = self.revealed(found, "literal", d)?;
                let n = self.a.number(n)?;
                let n = self.a.put(n)?;
                let x = self.a.put(App(f, n))?;
                return self.a.beta(x).map(Some)
            }
            if n[..] != [1] || !self.has_algebra() {
                let ty = self.format_local(t, self.ctx.len());
                return Err(tactics::err(format!("whether {text} fits in `{ty}` depends on the size, which isn't known here. \
                    Say how to make it, as in `BitVec::ofNat({text})`")))
            }
        }
        // A numeral from 2 up is the class's function from `Nat`, used at it.
        if !matches!(n[..], [] | [1]) && let Some((f, ty)) = self.declared(declared::NUMERAL, t)? {
            let n = self.a.number(n)?;
            let n = self.a.put(n)?;
            let (x, ty) = self.apply_declared(f, ty, &[n])?;
            self.a.attempt(self.module, ty, t, true)?;
            return self.a.beta(x).map(Some)
        }
        if self.has_algebra() && matches!(text, "0" | "1") && self.a.is_ground(t)
            && let Some((v, ty)) = self.algebra_op(t, if text == "0" { "zero" } else { "one" })? {
            self.a.attempt(self.module, ty, t, true)?;
            return Ok(Some(v))
        }
        // A type variable is no number type unless a class says so.
        if matches!(self.a.get(head), Var(_)) && self.has_declared() {
            let ty = self.format_local(t, self.ctx.len());
            let class = match text { "0" => "Zero", "1" => "One", _ => "Semiring" };
            return Err(tactics::err(format!("`{ty}` has no number {text}: that takes an instance of `{class}`")))
        }
        Ok(None)
    }

    /// The instance of `Index` or `Store` for this container and index.
    fn access(&mut self, class: &str, names: [&str; 2], xs: (E, E), at: Index, i: Index, d: usize) -> Result<(Access, E)> {
        if !self.pending.is_empty() { self.resolve_known()?; }
        let (i, index) = if self.only_numbers(i) { (self.check(i, E::NAT, d)?, E::NAT) } else { self.infer(i, d)? };
        let sort = self.a.put(Sort(0))?;
        let item = self.implicit(sort)?;
        let (carrier, index) = (self.a.zonk(xs.1)?, self.a.zonk(index)?);
        let Some(found) = self.operator_instance(class, &[carrier, index, item])? else {
            if self.module.library(HOME, "Operator::Index").is_none() {
                return Err(tactics::err(format!("`xs[i]` needs `{HOME}`. Add `import std::word;`")))
            }
            let [xs, i] = [carrier, index].map(|t| self.format_local(t, self.ctx.len()));
            return Err(tactics::err(format!("`{xs}` has no elements by a `{i}`. Give it some with an instance of `Operator::{class}`")).at(self.ast[at].span))
        };
        let mut parts = [E::NAT; 2];
        for (part, name) in parts.iter_mut().zip(names) {
            let f = self.revealed(found, name, d)?;
            let x = self.a.apply(f, &[xs.0, i])?;
            *part = self.a.beta(x)?;
        }
        Ok((Access { item: self.a.zonk(item)?, bound: parts[0], run: parts[1] }, i))
    }

    /// `xs[i]`.
    pub(super) fn indexed(&mut self, xs: Index, i: Index, d: usize) -> Result<(E, E)> {
        let value = self.infer(xs, d)?;
        let (found, _) = self.access("Index", ["within", "get"], value, xs, i, d)?;
        let proof = self.in_range(found.bound, i, d)?;
        let x = self.a.put(App(found.run, proof))?;
        Ok((self.a.beta(x)?, found.item))
    }

    /// The new value of `xs` after `xs[i] := v`, for `v` of the type it takes.
    pub(super) fn stored(&mut self, xs: Index, i: Index, v: &mut dyn FnMut(&mut Self, E) -> Result<E>, d: usize) -> Result<E> {
        let names = ["room", "put"];
        let old = self.infer(xs, d)?;
        let (mut found, _) = self.access("Store", names, old, xs, i, d)?;
        let v = v(self, found.item)?;
        // Finding the value can change what is around it.
        let now = self.infer(xs, d)?;
        if now.0 != old.0 { (found, _) = self.access("Store", names, now, xs, i, d)?; }
        let proof = self.in_range(found.bound, i, d)?;
        let x = self.a.apply(found.run, &[v, proof])?;
        self.a.beta(x)
    }

    fn in_range(&mut self, bound: E, i: Index, d: usize) -> Result<E> {
        let bound = self.a.zonk(bound)?;
        self.by_call("omega", &[], bound, d).map_err(|mut e| {
            if e.message.starts_with("omega: ") { e.message = format!("nothing here shows that this position is in range: {}", &e.message[7..]) }
            e.at(self.ast[i].span)
        })
    }
}
