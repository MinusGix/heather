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
    ("<", "Order", "lt"), ("<=", "Order", "le"), ("&", "Bits", "both"), ("|", "Bits", "either"), ("⊕", "Bits", "differ"),
    ("<<", "Shift", "left"), (">>", "Shift", "right"), ("neg", "Neg", "neg"),
];

pub(super) fn meaning(symbol: &str) -> Option<(&'static str, &'static str)> {
    let symbol = if symbol == declared::NEGATE { "neg" } else { symbol };
    OPERATORS.iter().find(|o| o.0 == symbol).map(|&(_, class, method)| (class, method))
}

/// The symbol, and whether the operands trade places.
fn arithmetic(op: Binary) -> Option<(&'static str, bool)> {
    Some(match op {
        Binary::Add => ("+", false), Binary::Sub => ("-", false), Binary::Mul => ("*", false),
        Binary::Div => ("/", false), Binary::Rem => ("%", false),
        Binary::Divides => ("∣", false),
        Binary::Lt => ("<", false), Binary::Le => ("<=", false), Binary::Gt => ("<", true), Binary::Ge => ("<=", true),
        _ => return None,
    })
}

/// Whether this operator of [arithmetic] makes a proposition.
pub(super) fn relates(symbol: &str) -> bool { symbol.starts_with('<') || symbol == "∣" }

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
            // Its type is the one that its place wants.
            _ if self.raised(i).is_some() => true,
            _ if let Some(notation::Written::Repeated { body, .. }) = self.notated(i) => matches!(self.ast[body].kind, X::Lambda(_, x) if self.only_numbers(x)),
            _ => self.number_operator(i).is_some_and(|(count, a, b)| self.only_numbers(a) && (count || self.only_numbers(b))),
        }
    }

    /// The operands of an operator that gives a number. If the flag is set, the
    /// second one is a count with a type of its own.
    pub(super) fn number_operator(&self, i: Index) -> Option<(bool, Index, Index)> {
        if let X::Binary(op, a, b) = self.ast[i].kind { return arithmetic(op).filter(|(s, _)| !relates(s)).map(|_| (false, a, b)) }
        if let Some(notation::Written::Power(x, n)) = self.notated(i) { return Some((true, x, n)) }
        self.bit_operator(i).map(|(s, a, b)| (s.len() == 2, a, b))
    }

    pub(super) fn has_numbers(&mut self, t: E) -> Result<bool> { Ok(self.operator_instance("Literal", &[t])?.is_some()) }

    /// Whether this is a proposition that could be asked for as a `Bool`.
    fn compares(&self, i: Index) -> bool {
        match self.ast[i].kind {
            X::Group(x) | X::Unary(s::Unary::Not, x) => self.compares(x),
            X::Binary(Binary::And | Binary::Or, a, b) => self.compares(a) || self.compares(b),
            X::Binary(op, ..) => matches!(op, Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge | Binary::Divides),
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
        self.instance_in(HOME, class, args)
    }

    /// The same for one that is declared in another module.
    pub(super) fn instance_in(&mut self, home: &str, class: &str, args: &[E]) -> Result<Option<(E, E)>> {
        Ok(self.instance_in_from(home, class, args)?.map(|(x, class, _)| (x, class)))
    }

    /// The same, with the instances that it is made of.
    pub(super) fn operator_instance_from(&mut self, class: &str, args: &[E]) -> Result<Option<(E, E, Vec<u32>)>> {
        self.instance_in_from(HOME, class, args)
    }

    fn instance_in_from(&mut self, home: &str, class: &str, args: &[E]) -> Result<Option<(E, E, Vec<u32>)>> {
        self.instance_in_from_levels(home, class, None, args)
    }

    fn instance_in_from_levels(&mut self, home: &str, class: &str, levels: Option<u32>, args: &[E]) -> Result<Option<(E, E, Vec<u32>)>> {
        let Some(id) = self.module.library(home, &format!("Operator::{class}")) else { return Ok(None) };
        // A type can have an instance in it that is still to be found, such as
        // the order of a `FinSet<A>`. In an arm of a `match` no comparison can
        // tell it, since the arm has a constructor for the variable.
        // One can need another, so go on as long as some are found.
        while !self.pending.is_empty() {
            let mut open = false;
            for &arg in args {
                if self.a.unsolved(arg)? != 0 { open = true; break }
            }
            if !open || !self.resolve_known()? { break }
        }
        let mark = self.a.mark();
        let ls = match levels {
            Some(ls) if self.a.levels.args(ls).len() == self.module.arity(id) as usize => ls,
            _ => self.a.levels.fresh_args(self.module.arity(id))?,
        };
        let head = self.a.put(Global(id, ls))?;
        let goal = self.a.apply(head, args)?;
        match self.instance_from(goal) {
            Ok((found, by)) => Ok(Some((found, self.a.zonk(goal)?, by))),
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
    pub(super) fn opened(&mut self, x: E, d: usize) -> Result<E> { self.opened_in(x, &mut HashMap::default(), d) }

    fn opened_in(&mut self, x: E, done: &mut HashMap<E, E>, d: usize) -> Result<E> {
        if let Some(&y) = done.get(&x) { return Ok(y) }
        self.a.tick(d)?;
        let node = self.a.get(x);
        let y = if let Some(field) = self.given_field(x, d)? { self.opened_in(field, done, d + 1)? } else {
            let node = node.map(|child, _| self.opened_in(child, done, d + 1))?;
            if node == self.a.get(x) { x } else {
                let y = self.a.put(node)?;
                if matches!(node, App(..)) { self.a.beta(y)? } else { y }
            }
        };
        done.insert(x, y);
        Ok(y)
    }

    /// What a known instance has for this field.
    fn given_field(&mut self, x: E, d: usize) -> Result<Option<E>> {
        let App(f, instance) = self.a.get(x) else { return Ok(None) };
        let Global(id, _) = self.a.head_of(f) else { return Ok(None) };
        let Some(&(of, _)) = self.module.observations.get(&id) else { return Ok(None) };
        let family = &self.module.families[&of];
        if !family.class || !family.eta || self.a.head_args(f).1.len() != family.params.len() { return Ok(None) }
        let at = family.params.len() + (id - of - 2) as usize;
        let built = self.a.whnf(self.module, instance, d)?;
        let (Global(ctor, _), fields) = self.a.head_args(built) else { return Ok(None) };
        Ok((self.module.built_by(ctor) == Some(of)).then(|| fields[at]))
    }

    /// `method` of `class` at this type, with the operands.
    pub(super) fn operator_at(&mut self, class: &str, method: &str, carrier: E, operands: &[E], d: usize) -> Result<Option<E>> {
        let cache_key = if self.locals.is_empty() && !self.module.lacks_import() {
            self.closed_term(carrier)?.map(|ck| (class.to_owned(), method.to_owned(), ck))
        } else { None };
        let f = if let Some(ref key) = cache_key && let Some(cached) = self.a.questions.operators.operator_methods.get(key).cloned() {
            match cached {
                Some(expr) => self.a.proof(self.module, &expr, &mut HashMap::default(), 0)?,
                None => return Ok(None),
            }
        } else {
            let found = self.operator_instance(class, &[carrier])?;
            let f = match found {
                Some(found) => Some(self.revealed(found, method, d)?),
                None => None,
            };
            if let Some(key) = cache_key && !self.module.lacks_import() {
                match f {
                    None => { self.a.questions.operators.operator_methods.insert(key, None); }
                    Some(f) => if let Some(expr) = self.closed_term(f)? {
                        self.a.questions.operators.operator_methods.insert(key, Some(expr));
                    }
                }
            }
            let Some(f) = f else { return Ok(None) };
            f
        };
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
    pub(super) fn operands(&mut self, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E, E)> {
        let numbers = [a, b].map(|x| self.only_numbers(x));
        if numbers == [true, true] {
            let t = expected.unwrap_or(E::NAT);
            return Ok((self.check(a, t, d)?, self.check(b, t, d)?, t))
        }
        let turned = self.second_tells(a, b);
        let (first, second) = if turned { (b, a) } else { (a, b) };
        let (x, t) = self.first_operand(first, expected, d)?;
        let y = self.other_operand(first, t, second, None, d)?;
        Ok(if turned { (y, x, t) } else { (x, y, t) })
    }

    /// Whether `b` says what the type is, because `a` is a literal: `2 + x`,
    /// and `[1] + m` for a multiset `m`. But `[x, ..rest]` is a list as `rest` is.
    pub(super) fn second_tells(&self, a: Index, b: Index) -> bool {
        !self.only_numbers(b) && (self.only_numbers(a) || self.only_listed(a) && !self.has_rest(a) && !self.only_listed(b))
    }

    /// The operand that says what the type is.
    pub(super) fn first_operand(&mut self, first: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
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
        Ok((x, if self.is_nat(t, d)? { E::NAT } else { t }))
    }

    /// The operand that has the type `t` of `first`. It can be there already.
    pub(super) fn other_operand(&mut self, first: Index, t: E, second: Index, known: Option<(E, E)>, d: usize) -> Result<E> {
        // It can tell the type of a number.
        if t == E::NAT && self.guess_of(first).is_some() && !self.only_numbers(second) && self.guess_of(second).is_none()
            && let Some((y, other)) = match known { None => self.tried(|el| el.infer(second, d))?.ok(), known => known }
        {
            self.reconsider(first, other, d)?;
            self.a.attempt(self.module, other, t, true).map_err(|e| e.at(self.ast[second].span))?;
            return Ok(y)
        }
        if let Some((y, other)) = known && self.tried(|el| el.a.attempt(el.module, other, t, true))?.is_ok() { return Ok(y) }
        self.check(second, t, d).map_err(|e| self.could_go_up_first(first, t, second, e, d))
    }

    /// `+ - * / %` and the comparisons.
    pub(super) fn arithmetic(&mut self, op: Binary, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let (symbol, swap) = arithmetic(op).ok_or("unsupported expression")?;
        let relation = relates(symbol);
        let (low, high) = if swap { (b, a) } else { (a, b) };
        if symbol == "<=" && let Some(x) = self.bars(low) { return self.within(x, high, d) }
        if self.module.operations().is_none() && !self.has_declared() && matches!(symbol, "*" | "<" | "<=") {
            return Err(omega::MISSING_ARITHMETIC.into())
        }
        if relation && self.only_numbers(a) && self.only_numbers(b) && let Some(ty) = self.numbers_of(symbol)? {
            let first = match self.ast[a].kind { X::Nat(n) => self.ast[n], _ => "1" };
            return Err(tactics::err(format!("nothing here says whether these numbers are in `{ty}` or in `Nat`. Write `({first}: {ty})` or `({first}: Nat)`"))
                .at(self.ast[a].span))
        }
        if let Some(found) = self.pointwise(symbol, [a, b], expected, d)? { return Ok(found) }
        let (x, y, carrier) = if symbol != two_types::TIMES { self.operands(a, b, expected.filter(|_| !relation), d)? } else {
            match self.factors(a, b, expected, d)? { Ok(found) => return Ok(found), Err(operands) => operands }
        };
        self.operate(symbol, carrier, if swap { [y, x] } else { [x, y] }, b, d)
    }

    pub(super) fn expected_pointwise(&mut self, op: Binary, a: Index, b: Index, t: E, d: usize) -> Result<Option<(E, E)>> {
        let Some((symbol, _)) = arithmetic(op) else { return Ok(None) };
        self.pointwise(symbol, [a, b], Some(t), d)
    }

    pub(super) fn operate(&mut self, symbol: &str, carrier: E, given: [E; 2], b: Index, d: usize) -> Result<(E, E)> {
        let ty = if relates(symbol) { self.a.put(Sort(0))? } else { carrier };
        if carrier == E::NAT && let Some(x) = self.nat_arithmetic(symbol, given, b, d)? { return Ok((x, ty)) }
        let mut found = if carrier == E::NAT && symbol != "∣" { None } else { self.meaning_of(symbol, carrier, d)? };
        if let Some(m) = &mut found { m.apply(self, &given)?; }
        if symbol == "/" { found = self.quotient(found, given, carrier, b, d)?; }
        if let Some(m) = found { return Ok((m.f, ty)) }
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
        let Some((class, method)) = meaning(symbol) else {
            let ty = self.format_local(carrier, self.ctx.len());
            return Err(tactics::err(match self.module.library(NAT, "Divisibility") {
                None => format!("`∣` needs `import {NAT};`"),
                Some(_) => format!("`∣` has no meaning on `{ty}`. Give it one with an instance of `Divisibility` from `{NAT}`"),
            }))
        };
        if let Some(x) = self.operator_at(class, method, carrier, &given, d)? { return Ok(x) }
        Err(self.no_operator(symbol, class, carrier))
    }

    fn no_operator(&mut self, symbol: &str, class: &str, carrier: E) -> Box<Error> {
        if self.has_declared() && self.module.library(HOME, &format!("Operator::{class}")).is_none() {
            return self.meaningless(if symbol == "neg" { "-" } else { symbol }, carrier)
        }
        let head = match self.a.head_of(carrier) { Global(id, _) => instance::Head::Global(id), _ => instance::Head::Any };
        self.module.missing.no_instance_named(class, &[head]);
        let ty = self.format_local(carrier, self.ctx.len());
        if symbol == "|" && self.declared("∣", carrier).is_ok_and(|found| found.is_some()) {
            return tactics::err(format!("`|` joins bits, and `{ty}` has none. For \"divides\" write `∣` (U+2223)"))
        }
        // Nobody can declare an instance for a type that can be any.
        if class == "Order" && matches!(self.a.get(carrier), Var(_)) && self.module.known("Order").is_some() {
            return tactics::err(format!("`{symbol}` has no meaning on `{ty}`. Add `Order` to `{ty}`"))
        }
        tactics::err(format!("`{symbol}` has no meaning on `{ty}`. Give it one with an instance of `Operator::{class}` from `{HOME}`"))
    }

    /// `x & y`, `x | y`, `x ⊕ y`, `x << n` and `x >> n`.
    pub(super) fn bitwise(&mut self, symbol: &'static str, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let (x, y, carrier) = if symbol.len() == 2 {
            let (x, t) = if self.only_numbers(a) && let Some(t) = expected { (self.check(a, t, d)?, t) } else { self.infer(a, d)? };
            (x, self.position(b, d)?, t)
        } else { self.operands(a, b, expected, d)? };
        self.operated(symbol, carrier, [x, y], d).map(|x| (x, carrier))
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
        if let Ok(x) = self.tried(|el| el.position(i, d))? { return Ok(x) }
        if let Ok(x) = self.tried(|el| el.size(i, d))? { return Ok(x) }
        self.tried(|el| el.sizes(i, d))?.map_err(|_| e)
    }

    /// `xs + ys` and `xs - ys`, of values that count as numbers.
    fn sizes(&mut self, i: Index, d: usize) -> Result<E> {
        let (symbol, a, b) = match self.ast[i].kind {
            X::Group(x) => return self.measure(x, d),
            X::Binary(Binary::Add, a, b) => ("+", a, b),
            X::Binary(Binary::Sub, a, b) => ("-", a, b),
            _ => return Err("expected a sum".into()),
        };
        let given = [self.measure(a, d)?, self.measure(b, d)?];
        self.nat_arithmetic(symbol, given, b, d)?.ok_or_else(|| "expected a sum".into())
    }

    /// The size of a value of a recursive type: how many constructors with parts
    /// of the same type it is made of. For a list that is its length. Types that
    /// are defined together count as one.
    fn size(&mut self, i: Index, d: usize) -> Result<E> {
        const WHY: &str = "expected a recursive type";
        let (x, ty) = self.infer(i, d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        let (Global(id, ls), params) = self.a.head_args(ty) else { return Err(WHY.into()) };
        let family = self.module.families.get(&id).ok_or(WHY)?;
        // A field that is a function has no end of parts.
        ensure(family.recursive() && !family.co, WHY)?;
        let members: Vec<_> = family.block().map(|id| (id, &self.module.families[&id])).collect();
        ensure(members.iter().all(|(_, f)| f.indices == 0 && f.ctors.iter().all(|c| c.children.iter().all(|c| c.2 == 0))), WHY)?;
        let zero = self.a.levels.put(k::LevelExpr::zero())?;
        let rec = self.a.levels.rec(family.rec, ls, zero)?;
        let rec = self.a.put(rec)?;
        let mut size = self.a.apply(rec, &params)?;
        for &(id, _) in &members {
            let ty = self.a.put(Global(id, ls))?;
            let ty = self.a.apply(ty, &params)?;
            let motive = self.a.put(Lam(ty, E::NAT))?;
            size = self.a.put(App(size, motive))?;
        }
        for (family, k, shape) in members.iter().flat_map(|&(_, f)| f.ctors.iter().enumerate().map(move |(k, c)| (f, k, c))) {
            let start = self.ctx.len();
            let fields = self.a.fields(self.module, family.first_ctor() + k as u32, ls, &params)?;
            self.push_fields(fields, shape.fields)?;
            for _ in &shape.children { self.ctx.push((None, E::NAT)); }
            let mut sum = self.a.put(Zero)?;
            for i in 0..shape.children.len() as u32 {
                let part = self.a.put(Var(i))?;
                sum = if i == 0 { part } else {
                    let add = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?[0];
                    let add = self.a.put(Global(add, 0))?;
                    self.a.apply(add, &[part, sum])?
                };
            }
            if !shape.children.is_empty() { sum = self.a.put(Succ(sum))?; }
            let minor = self.a.bind(&self.ctx[start..], sum)?;
            self.ctx.truncate(start);
            size = self.a.put(App(size, minor))?;
        }
        self.a.put(App(size, x))
    }

    pub(super) fn negated(&mut self, a: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let (x, t) = if self.only_numbers(a) && let Some(t) = expected { (self.check(a, t, d)?, t) } else { self.infer(a, d)? };
        self.negation(x, t, d)
    }

    pub(super) fn negation(&mut self, x: E, t: E, d: usize) -> Result<(E, E)> {
        if let Some(f) = self.negated_function(x, t, d)? { return Ok((f, t)) }
        if let Some(mut m) = self.meaning_of(declared::NEGATE, t, d)? {
            m.apply(self, &[x])?;
            return Ok((m.f, t))
        }
        Err(self.no_operator("-", "Neg", t))
    }

    /// An operator on numbers alone, where the type is expected.
    pub(super) fn numeric(&mut self, i: Index, t: E, d: usize) -> Result<Option<E>> {
        if t == E::NAT || matches!(self.ast[i].kind, X::Nat(_) | X::Group(_)) || self.raised(i).is_some() || !self.only_numbers(i) { return Ok(None) }
        let head = self.a.whnf(self.module, t, d)?;
        if self.a.open_head(head) || self.a.get(head) == Nat { return Ok(None) }
        let (x, _) = match self.ast[i].kind {
            X::Unary(_, a) => self.negated(a, Some(t), d)?,
            X::Binary(op, a, b) => self.arithmetic(op, a, b, Some(t), d)?,
            _ if let Some(w) = self.notated(i) => self.notation(i, w, Some(t), d)?,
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
        let mut found = if matches!(text, "0" | "1") { self.declared_by(text, t)? } else { None };
        // Every numeral can be the class's function from `Nat`, used at it.
        if found.as_ref().is_none_or(|m| m.is_instance()) && let Some(mut m) = self.declared_numeral(text, t)? {
            let n = literal(text)?;
            match self.has_room(text, &n, t, d) {
                Ok(()) => {
                    let n = self.a.number(n)?;
                    let n = self.a.put(n)?;
                    m.apply(self, &[n])?;
                    m.f = self.opened(m.f, d)?;
                    found = Some(match found { None => m, Some(own) => self.one_meaning(text, t, own, m)? });
                }
                // A ring has a `1` also where nobody knows whether it is `0`.
                Err(e) if found.is_none() || e.is_resource_error() => return Err(e),
                Err(_) => {}
            }
        }
        if let Some(m) = found {
            self.a.attempt(self.module, m.ty, t, true)?;
            return Ok(Some(m.f))
        }
        // A type variable is no number type unless a class says so.
        if matches!(self.a.get(head), Var(_)) && self.has_declared() {
            let ty = self.format_local(t, self.ctx.len());
            let class = match text { "0" => "Zero", "1" => "One", _ => "Semiring" };
            return Err(tactics::err(format!("`{ty}` has no number {text}: that takes an instance of `{class}`")))
        }
        Ok(None)
    }

    /// A number has to be below the limit of a type that has one.
    fn has_room(&mut self, text: &str, n: &[u64], t: E, d: usize) -> Result<()> {
        let cache_key = if self.locals.is_empty() && !self.module.lacks_import() {
            self.closed_term(t)?
        } else { None };
        let limit = if let Some(ref key) = cache_key && let Some(cached) = self.a.questions.operators.limits.get(key).cloned() {
            cached
        } else {
            let limit = match self.operator_instance("Literal", &[t])? {
                None => declared::LiteralLimit::Unlimited,
                Some(found) => {
                    let limit = self.revealed(found, "limit", d)?;
                    let limit = self.a.whnf(self.module, limit, d)?;
                    // `None`, or `Some(most)`.
                    if let [_, most] = *self.a.head_args(limit).1 {
                        let most = self.a.whnf(self.module, most, d)?;
                        match self.a.words(self.a.get(most)) {
                            Some(words) => declared::LiteralLimit::Bound(words),
                            None => declared::LiteralLimit::Unknown,
                        }
                    } else {
                        declared::LiteralLimit::Unlimited
                    }
                }
            };
            if let Some(key) = cache_key && !self.module.lacks_import() {
                self.a.questions.operators.limits.insert(key, limit.clone());
            }
            limit
        };
        let most = match limit {
            declared::LiteralLimit::Unlimited => return Ok(()),
            declared::LiteralLimit::Unknown => {
                if n.is_empty() { return Ok(()) }
                let ty = self.format_local(t, self.ctx.len());
                return Err(tactics::err(format!("whether {text} fits in `{ty}` depends on the size, which isn't known here. \
                    Say how to make it, as in `BitVec::of_nat({text})`")))
            }
            declared::LiteralLimit::Bound(most) => most,
        };
        if k1_arena::nat::sub(&most, &k1_arena::nat::add(n, &[1])).is_some() { return Ok(()) }
        let ty = self.format_local(t, self.ctx.len());
        Err(tactics::err(match k1_arena::nat::sub(&most, &[1]) {
            Some(top) => format!("{text} is too large for `{ty}`: the largest is {}", k1_arena::nat::decimal(&top)),
            None => format!("`{ty}` has no numbers, so {text} isn't one"),
        }))
    }

    /// The instance of `Index` or `Store` for this container and index.
    fn access(&mut self, class: &str, names: [&str; 2], xs: (E, E), at: Index, i: Index, d: usize) -> Result<(Access, E)> {
        if !self.pending.is_empty() { self.resolve_known()?; }
        let (i, index) = if self.only_numbers(i) { (self.check(i, E::NAT, d)?, E::NAT) } else { self.infer(i, d)? };
        let level = self.a.levels.fresh(None)?;
        let sort = self.a.put(Sort(level))?;
        let item = self.implicit(sort)?;
        let (carrier, index) = (self.a.zonk(xs.1)?, self.a.zonk(index)?);
        let c_level = match self.carrier_level(carrier, d) {
            Ok(l) => l,
            Err(e) if e.is_resource_error() => return Err(e),
            Err(_) => self.a.levels.fresh(None)?,
        };
        let i_level = if index == E::NAT { 0 } else {
            match self.carrier_level(index, d) {
                Ok(l) => l,
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => self.a.levels.fresh(None)?,
            }
        };
        let ls = self.a.levels.list(vec![c_level, i_level, level])?;
        let Some((inst, goal, _)) = self.instance_in_from_levels(HOME, class, Some(ls), &[carrier, index, item])? else {
            if self.module.library(HOME, "Operator::Index").is_none() {
                return Err(tactics::err(format!("`xs[i]` needs `{HOME}`. Add `import std::word;`")))
            }
            let [xs, i] = [carrier, index].map(|t| self.format_local(t, self.ctx.len()));
            return Err(tactics::err(format!("`{xs}` has no elements by a `{i}`. Give it some with an instance of `Operator::{class}`")).at(self.ast[at].span))
        };
        let found = (inst, goal);
        let item = self.a.zonk(item)?;
        if !self.a.levels.is_closed(level)? && let Ok(actual) = self.carrier_level(item, d) {
            self.a.levels.unify(level, actual)?;
        }
        let mut parts = [E::NAT; 2];
        for (part, name) in parts.iter_mut().zip(names) {
            let f = self.revealed(found, name, d)?;
            let x = self.a.apply(f, &[xs.0, i])?;
            *part = self.a.beta(x)?;
        }
        Ok((Access { item, bound: parts[0], run: parts[1] }, i))
    }

    /// `xs[i]`.
    pub(super) fn indexed(&mut self, xs: Index, i: Index, d: usize) -> Result<(E, E)> {
        let value = self.infer(xs, d)?;
        let (found, _) = self.access("Index", ["within", "get"], value, xs, i, d)?;
        let proof = self.inside(found.bound, i, d)?;
        let x = self.a.put(App(found.run, proof))?;
        let mut x = self.a.beta(x)?;
        // `A[i, j]` is about `i`, `j` and a proof for each, and not about the
        // pair that they came in, or about the proof of both.
        if matches!(self.ast[i].kind, X::Tuple(_)) {
            let (head, args) = self.a.head_args(x);
            let args = args.iter().map(|&y| {
                if y == value.0 { return Ok(y) }
                let y = if self.a.in_bars(self.module, y) { self.a.whnf(self.module, y, d)? } else { y };
                self.a.plain(self.module, y, d)
            }).collect::<Result<Vec<_>>>()?;
            let head = self.a.put(head)?;
            x = self.a.apply(head, &args)?;
        }
        Ok((x, found.item))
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
        let proof = self.inside(found.bound, i, d)?;
        let x = self.a.apply(found.run, &[v, proof])?;
        self.a.beta(x)
    }

    /// A proof in bars that there is such a place. A hypothesis that says this,
    /// with or without bars, is a shorter term than what `omega` finds.
    fn inside(&mut self, bound: E, i: Index, d: usize) -> Result<E> {
        let mut bound = self.a.zonk(bound)?;
        if matches!(self.ast[i].kind, X::Tuple(_)) { bound = self.a.plain(self.module, bound, d)?; }
        match self.known_place(bound)? {
            Some((proof, true)) => Ok(proof),
            Some((proof, false)) => self.a.put(MkSquash(bound, proof)),
            None => {
                let proof = self.inside_without_bars(bound, i, d)?;
                self.a.put(MkSquash(bound, proof))
            }
        }
    }

    /// The same without bars. A place in a matrix is two numbers, and each half of
    /// `i < m ∧ j < n` has its own proof.
    fn inside_without_bars(&mut self, bound: E, i: Index, d: usize) -> Result<E> {
        if let Some((_, [p, q])) = self.both_parts(bound, d)? {
            let (left, right) = (self.inside_without_bars(p, i, d)?, self.inside_without_bars(q, i, d)?);
            return Ok(self.known_call("std::core::logic", "And::mk", &[(left, p), (right, q)])?.0)
        }
        match self.known_place(bound)? {
            Some((proof, false)) => return Ok(proof),
            Some((proof, true)) => {
                let barred = self.a.put(Squash(bound))?;
                if let Some(proof) = self.across_bars((proof, barred), bound, d)? { return Ok(proof) }
            }
            None => {}
        }
        self.in_range(bound, i, d)
    }

    /// A hypothesis that says this, and whether it says so in bars.
    fn known_place(&mut self, bound: E) -> Result<Option<(E, bool)>> {
        if self.a.unsolved(bound)? != 0 { return Ok(None) }
        for depth in 1..=self.ctx.len() {
            if self.renamed(depth) { continue }
            let ty = self.ctx[depth - 1].1;
            let k = (self.ctx.len() - depth) as u32;
            let (ty, barred) = if let Squash(claim) = self.a.get(self.a.solved(ty)) { (claim, true) } else { (ty, false) };
            if !self.same_relation(ty, bound) || self.a.unsolved(ty)? != 0 { continue }
            let ty = self.a.shift(ty, k + 1)?;
            let ty = self.a.zonk(ty)?;
            if ty == bound || self.peeked(|el| Ok(el.equate(ty, bound).is_ok()))? { return Ok(Some((self.a.put(Var(k))?, barred))) }
        }
        Ok(None)
    }

    fn in_range(&mut self, bound: E, i: Index, d: usize) -> Result<E> {
        let mut bound = self.a.zonk(bound)?;
        // Unconditional writes (`room := λ _ _ => Unit`) need no proof.
        if let Unit(level) = self.a.get(bound) { return self.a.put(Triv(level)) }
        // Of `(i, j).fst < m`, only `i < m` is worth telling.
        if matches!(self.ast[i].kind, X::Tuple(_)) { bound = self.a.plain(self.module, bound, d)?; }
        // A place that belongs to one container, as `Index(xs)` or `Key(m)` does, is only for that one: `ys = xs`.
        // Exclude `Nat` and `Bool` (`m.has(k) = true` is a membership check, not a container mismatch).
        let bool_id = self.module.library(BOOL, "Bool");
        let is_bool = match self.a.get(bound) {
            Id(ty, _, _) => matches!(self.a.get(ty), Global(id, _) if bool_id == Some(id)),
            _ => false,
        };
        let own = if let Id(ty, a, b) = self.a.get(bound) && ty != E::NAT && !is_bool { Some((ty, a, b)) } else { None };
        if let Id(ty, a, b) = self.a.get(bound) && ty != E::NAT && self.peeked(|el| Ok(el.equate(a, b).is_ok()))? {
            self.equate(a, b)?;
            return self.a.put(Refl(ty, a))
        }
        // For `Bool` bounds (e.g. `m.has(k) = true` or `m.get(k).is_some() = true`), try `ground`.
        if is_bool && self.module.known("ground").is_some()
            && let Ok(proof) = self.tried(|el| el.by_call("ground", &[], bound, d))?
        {
            return Ok(proof)
        }
        self.by_call("omega", &[], bound, d).map_err(|mut e| {
            if let Some((ty, a, b)) = own && e.message.starts_with("omega: ") {
                let [here, home] = [a, b].map(|x| self.format_local(x, self.ctx.len()));
                e.message = format!("this position is one in `{home}`, and here it is used for `{here}`");
                let is_list = matches!(self.a.head_args(ty).0, Global(id, _) if self.module.library("std::data::list::core", "List") == Some(id));
                let has_index = self.module.library("std::data::list::index", "Index::follow").is_some();
                let has_key = self.module.library("std::data::map::key", "Key::follow").is_some();
                if is_list && has_index {
                    e.message += ". `i.follow()` is what became of a position `i` in a list that has changed";
                } else if !is_list && has_key {
                    e.message += ". `k.follow()` is what became of a key `k` in a map that has changed";
                } else if has_index {
                    e.message += ". `i.follow()` is what became of a position `i` in a list that has changed";
                }
            } else if e.message.starts_with("omega: ") { e.message = format!("nothing here shows that this position is in range: {}", &e.message[7..]) }
            e.at(self.ast[i].span)
        })
    }
}
