//! The operators that a class gives a meaning to:
//!
//! ```text
//! class Ring<A> { zero as 0: A, neg as -: A → A, add as +: A → A → A, … }
//! ```
//!
//! `x + y` takes its class from the type of `x`. A class given for that type
//! in the context comes first, the innermost one before the others. For a type
//! such as `Rat` it is the class that has an instance.
use super::*;
use heather_syntax_v2::Kind;
use k1_arena::check::{FieldDecl, IndDecl};

/// How a table row says that a class declares an operator.
const DECLARED: &str = "as ";
pub(super) const NEGATE: &str = "unary -";

fn binary(op: Binary) -> Option<&'static str> {
    Some(match op {
        Binary::Add => "+", Binary::Sub => "-", Binary::Mul => "*", Binary::Div => "/", Binary::Rem => "%",
        Binary::Lt | Binary::Gt => "<", Binary::Le | Binary::Ge => "<=",
        _ => return None,
    })
}

/// The method that `std::algebra` names for an operator.
fn algebra_field(op: &str) -> Option<&'static str> {
    Some(match op {
        "+" => "add", "*" => "mul", "-" => "sub", "<" => "lt", "<=" => "le", NEGATE => "neg", "0" => "zero", "1" => "one",
        _ => return None,
    })
}

impl Module {
    /// The operators written beside a class's fields, as `add as +: A → A → A`.
    pub(super) fn written_operators(&self, ast: &s::Ast<'_>, item: &Item, class: bool, projections: &[String], block: &IndDecl)
        -> Result<Vec<(String, usize)>>
    {
        let Item::Struct(header, _, fields) = item else { return Ok(vec![]) };
        let mut found: Vec<(String, usize)> = vec![];
        for note in &ast.syntax {
            let s::Surface::Alias(name, op) = note else { continue };
            if !fields.iter().any(|f| f.kind.name.span == name.span) { continue }
            let refuse = |e: &'static str| Err(Box::<Error>::from(e).at(op.span));
            if !class { return refuse("only a class can give an operator a meaning") }
            if header.params.len() != 1 { return refuse("a class with an operator has one type parameter") }
            let position = projections.iter().position(|f| f == ast[name.kind]).ok_or("unknown field")?;
            let mut operands = 0;
            if let FieldDecl::Plain(ty) = &block.ctors[0].fields[position] {
                let ty = self.db.borrow().export(*ty)?;
                let mut ty = &ty;
                while let k::Node::Pi(_, rest) = &**ty { operands += 1; ty = rest; }
            }
            let op = match (ast[op.kind], operands) {
                ("-", 1) => NEGATE,
                (op, n) => match shown(op) {
                    Some((_, m)) if m == n => op,
                    Some(_) => return refuse("this field takes a different number of values than the operator"),
                    None => return refuse("a class can't give this operator a meaning"),
                }
            };
            if found.iter().any(|(o, _)| o == op) { return refuse("another field already has this operator") }
            found.push((op.into(), position));
        }
        Ok(found)
    }

    pub(super) fn declare_operators(&mut self, id: u32, operators: Vec<(String, usize)>) {
        if operators.is_empty() { return }
        let family = self.families.get_mut(&id).unwrap();
        for (op, field) in &operators {
            self.delta.designations.push(registry::DesignationRow {
                op: format!("{DECLARED}{op}"), class_sym: family.owner.clone(),
                method_sym: format!("{}::{}", family.owner, family.projections[*field]),
            });
        }
        family.operators = operators;
        self.operator_classes.push(id);
    }

    /// The rows of the classes that the operators in a source can mean.
    pub fn declared_rows<'a>(token: &str) -> impl Iterator<Item = &'a str> {
        let rows: &[&str] = match token {
            "+" => &["as +"], "-" => &["as -", "as unary -", "as +"], "*" => &["as *"], "/" => &["as /"], "%" => &["as %"],
            "<" | ">" => &["as <"], "<=" | ">=" | "≤" | "≥" => &["as <="], "≈" => &["as ≈"], "0" => &["as 0"], "1" => &["as 1"],
            _ => &[],
        };
        rows.iter().copied()
    }

    /// Whether a table row declares an operator with its class.
    pub fn declares(row: &registry::DesignationRow) -> bool { row.op.starts_with(DECLARED) }

    /// Keep the classes that the source knows. See [Module::scope_operators].
    pub fn scope_operator_classes(&mut self, known: impl Fn(u32) -> bool) {
        self.hidden_classes = self.operator_classes.iter().copied().filter(|&id| !known(id)).collect();
    }

    pub(super) fn has_operators(&self) -> bool { !self.operator_classes.is_empty() }
}

impl Elab<'_, '_> {
    pub(super) fn has_operators(&self) -> bool { self.has_declared() || self.has_algebra() }

    pub(super) fn has_declared(&self) -> bool { !self.symbols.is_empty() || self.module.has_operators() }

    /// Note that a field of the class being declared gives an operator its
    /// meaning, once the field is in the context.
    pub(super) fn declare_symbol(&mut self, field: s::Name) {
        let Some(op) = self.ast.syntax.iter().find_map(|note| match note {
            s::Surface::Alias(name, op) if name.span == field.span => Some(self.ast[op.kind]),
            _ => None,
        }) else { return };
        let at = self.ctx.len() - 1;
        let one = matches!(self.a.get(self.ctx[at].1), Pi(_, rest) if !matches!(self.a.get(rest), Pi(..)));
        self.symbols.push((if op == "-" && one { NEGATE } else { op }.into(), at));
    }

    /// Whether this call was written `x ≈ y`.
    pub(super) fn written_approx(&self, head: Index) -> bool {
        let start = self.ast[head].span.start;
        let i = self.ast.tokens.partition_point(|t| t.span.start < start);
        self.ast.tokens.get(i).is_some_and(|t| t.span.start == start && t.kind == Kind::Approx)
    }

    /// The operation that an operator names at a type, with its type.
    fn declared(&mut self, op: &str, carrier: E) -> Result<Option<(E, E)>> {
        if !self.has_declared() { return Ok(None) }
        let carrier = self.a.zonk(carrier)?;
        if !self.a.is_ground(carrier) { return Ok(None) }
        // The class being declared is for its first parameter.
        if let Some(&(_, at)) = self.symbols.iter().find(|s| s.0 == op)
            && self.a.get(carrier) == Var(self.ctx.len() as u32 - 1)
        {
            let i = (self.ctx.len() - 1 - at) as u32;
            return Ok(Some((self.a.put(Var(i))?, self.a.shift(self.ctx[at].1, i + 1)?)))
        }
        if let Some(found) = self.declared_here(op, carrier)? { return Ok(Some(found)) }
        self.declared_instance(op, carrier)
    }

    // From a class in the context, or one that it extends.
    fn declared_here(&mut self, op: &str, carrier: E) -> Result<Option<(E, E)>> {
        let method = |f: &nominal::Family| f.operators.iter().find(|o| o.0 == op).map(|o| f.projections[o.1].clone());
        for i in 0..self.ctx.len() as u32 {
            let ty = self.ctx[self.ctx.len() - 1 - i as usize].1;
            let (Global(id, _), args) = self.a.head_args(ty) else { continue };
            let [a] = args[..] else { continue };
            if !self.module.families.get(&id).is_some_and(|f| f.class) { continue }
            let a = self.a.shift(a, i + 1)?;
            match self.a.attempt(self.module, a, carrier, false) {
                Ok(()) => {}
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => continue,
            }
            let (value, ty) = (self.a.put(Var(i))?, self.a.shift(ty, i + 1)?);
            if let Some(field) = method(&self.module.families[&id]) { return self.project(value, ty, &field).map(Some) }
            let Some((value, ty)) = self.a.inherited(self.module, value, ty, |_, f| method(f).is_some())? else { continue };
            let Global(id, _) = self.a.head_args(ty).0 else { continue };
            let field = method(&self.module.families[&id]).unwrap();
            return self.project(value, ty, &field).map(Some)
        }
        Ok(None)
    }

    // From an instance. The result is the function that the instance names, so
    // `x + y` on `Rat` is `radd(x, y)`, as if it had been written that way.
    fn declared_instance(&mut self, op: &str, carrier: E) -> Result<Option<(E, E)>> {
        let mut classes: Vec<_> = self.module.operator_classes.iter()
            .filter(|id| !self.module.hidden_classes.contains(id))
            .filter_map(|id| {
                let f = &self.module.families[id];
                let (_, field) = f.operators.iter().find(|o| o.0 == op)?;
                Some((f.owner.clone(), *id, *field))
            }).collect();
        classes.sort();
        let mut found: Option<(String, (E, E))> = None;
        for (owner, id, field) in classes {
            let mark = self.a.mark();
            let levels = match self.module.arity(id) {
                0 => vec![],
                1 => vec![self.carrier_level(carrier, 0)?],
                _ => continue,
            };
            let ls = self.a.levels.list(levels)?;
            let head = self.a.put(Global(id, ls))?;
            let ty = self.a.put(App(head, carrier))?;
            let value = match self.algebra_instance(ty) {
                Ok(value) => value,
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => { self.a.rollback(mark); continue }
            };
            let name = self.module.families[&id].projections[field].clone();
            let (mut method, ty) = self.project(value, ty, &name)?;
            let built = self.a.whnf(self.module, value, 0)?;
            let (head, args) = self.a.head_args(built);
            if let Global(c, _) = head && self.module.built_by(c) == Some(id)
                && let Some(&given) = args.get(1 + field)
                && matches!(self.a.head_args(given).0, Global(..)) { method = given; }
            match &found {
                None => found = Some((owner, (method, ty))),
                Some((other, (first, _))) => match self.a.attempt(self.module, *first, method, false) {
                    Ok(()) => {}
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => return Err(tactics::err(format!("`{}` has two meanings here, from `{other}` and `{owner}`", spelled(op)))),
                }
            }
        }
        Ok(found.map(|f| f.1))
    }

    /// What `-x`, `0` or `1` means at a type.
    pub(super) fn operator_at(&mut self, op: &str, carrier: E) -> Result<Option<(E, E)>> {
        if let Some(found) = self.declared(op, carrier)? { return Ok(Some(found)) }
        if !self.has_algebra() { return Ok(None) }
        self.arithmetic_field(carrier, algebra_field(op).unwrap())
    }

    pub(super) fn negation(&mut self, x: Index, d: usize) -> Result<(E, E)> {
        let (x, carrier) = self.infer(x, d)?;
        let Some((neg, _)) = self.operator_at(NEGATE, carrier)? else { return Err(self.meaningless("-", carrier)) };
        Ok((self.a.put(App(neg, x))?, carrier))
    }

    /// `x op y`, once both are known. `None` if no class declares `op` here.
    pub(super) fn declared_binary(&mut self, op: Binary, x: E, y: E, carrier: E) -> Result<Option<(E, E)>> {
        let symbol = binary(op).unwrap();
        if let Some((f, t)) = self.declared(symbol, carrier)? { return self.apply_declared(f, t, x, y).map(Some) }
        // A class with `+` and a prefix `-` has subtraction too.
        if op == Binary::Sub && let Some((neg, _)) = self.declared(NEGATE, carrier)?
            && let Some((add, t)) = self.declared("+", carrier)? {
            let y = self.a.put(App(neg, y))?;
            return self.apply_declared(add, t, x, y).map(Some)
        }
        Ok(None)
    }

    fn apply_declared(&mut self, f: E, mut t: E, x: E, y: E) -> Result<(E, E)> {
        for v in [x, y] {
            t = self.a.whnf(self.module, t, 0)?;
            let Pi(_, rest) = self.a.get(t) else { return Err("operator arity".into()) };
            t = self.a.sub(rest, v)?;
        }
        Ok((self.a.apply(f, &[x, y])?, t))
    }

    /// Whether this is written with numbers alone, such as `1`, `-1` or `1 + 1`.
    pub(super) fn is_number(&self, mut x: Index) -> bool {
        loop {
            match self.ast[x].kind {
                X::Unary(heather_syntax_v2::Unary::Neg, y) | X::Group(y) => x = y,
                X::Binary(Binary::Add | Binary::Sub | Binary::Mul, a, b) if self.is_number(b) => x = a,
                X::Nat(_) => return true,
                _ => return false,
            }
        }
    }

    /// Two operands of one type. A number takes the type of the other side.
    pub(super) fn operands(&mut self, a: Index, b: Index, d: usize) -> Result<(E, E, E)> {
        Ok(if self.is_number(a) {
            let (y, ty) = self.infer(b, d)?;
            (self.check(a, ty, d)?, y, ty)
        } else {
            let (x, ty) = self.infer(a, d)?;
            (x, self.check(b, ty, d)?, ty)
        })
    }

    /// `x ≈ y` from a class. Otherwise the `Same` in scope may
    /// mean it, and the error is for when it doesn't.
    pub(super) fn similar(&mut self, a: Index, b: Index, d: usize) -> Result<std::result::Result<(E, E), Option<Box<Error>>>> {
        let mut found = false;
        let mut read = false;
        let mut missing = None;
        let result = self.tried(|el| {
            let (left, right) = if el.is_number(a) { (b, a) } else { (a, b) };
            let (x, carrier) = el.infer(left, d)?;
            read = true;
            let Some((f, t)) = el.declared("≈", carrier)? else {
                if carrier != E::NAT { missing = Some(el.meaningless("≈", carrier)); }
                return Err("no class".into())
            };
            found = true;
            let y = el.check(right, carrier, d)?;
            let (x, y) = if left == a { (x, y) } else { (y, x) };
            el.apply_declared(f, t, x, y)
        })?;
        match result {
            Ok(term) => Ok(Ok(term)),
            Err(e) if found => Err(e),
            Err(e) => Ok(Err(if read { missing } else { Some(e) })),
        }
    }

    pub(super) fn meaningless(&mut self, op: &str, carrier: E) -> Box<Error> {
        let ty = self.format_local(carrier, self.ctx.len());
        tactics::err(format!("no class gives `{op}` a meaning for `{ty}`"))
    }

    /// `P ∧ Q`, `P ∨ Q` and `P ↔ Q`, as the library's `And`, `Or` and `Iff`.
    pub(super) fn connective(&mut self, op: Binary, a: Index, b: Index, d: usize) -> Result<Option<(E, E)>> {
        let (name, symbol, test) = match op {
            Binary::Conj => ("And", "∧", "&&"), Binary::Disj => ("Or", "∨", "||"), _ => ("Iff", "↔", "=="),
        };
        let Some(id) = self.module.library("std::core::logic", name) else {
            return if op == Binary::Iff { Ok(None) } else { Err(tactics::err(format!("`{symbol}` needs `{name}` from `std::core::logic`"))) }
        };
        let (mut f, mut t) = self.global(id, None)?;
        for side in [a, b] {
            let (x, ty) = self.infer(side, d)?;
            let ty = self.a.whnf(self.module, ty, d)?;
            if !matches!(self.a.get(ty), Sort(_)) {
                let ty = self.format_local(ty, self.ctx.len());
                return Err(tactics::err(format!("`{symbol}` joins propositions, and this is a `{ty}`. For `Bool` write `{test}`")).at(self.ast[side].span))
            }
            if !self.pending.is_empty() { self.resolve_known()?; }
            let Pi(domain, rest) = self.a.get(t) else { return Err("connective arity".into()) };
            self.a.attempt(self.module, domain, ty, true)?;
            f = self.a.put(App(f, x))?;
            t = self.a.sub(rest, x)?;
        }
        Ok(Some((f, t)))
    }
}

/// How an operator is written, and how many values it takes.
pub(super) fn shown(op: &str) -> Option<(&'static str, usize)> {
    Some(match op {
        NEGATE => ("-", 1), "0" => ("0", 0), "1" => ("1", 0),
        "+" => ("+", 2), "-" => ("-", 2), "*" => ("*", 2), "/" => ("/", 2), "%" => ("%", 2),
        "<" => ("<", 2), "<=" => ("<=", 2), "≈" => ("≈", 2),
        _ => return None,
    })
}

fn spelled(op: &str) -> &str { op.strip_prefix("unary ").unwrap_or(op) }
