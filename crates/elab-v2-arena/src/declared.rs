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

/// How a table row says that a class or a function declares an operator.
pub(super) const DECLARED: &str = "as ";
pub(super) const NEGATE: &str = "unary -";
/// `of_nat as 2: Nat → A` gives every numeral from 2 up its meaning.
pub(super) const NUMERAL: &str = "2";
pub(super) const INVERSE: &str = "⁻¹";

/// An operation with its type, and the class and field that it comes from.
type Declared = Option<((E, E), Option<(u32, usize)>)>;

impl Module {
    /// The operator that a field written `as op` has, and how many values it takes.
    pub(super) fn field_operator<'a>(&self, op: &'a str, field: &FieldDecl) -> (&'a str, usize) {
        let mut operands = 0;
        if let FieldDecl::Plain(ty) = field {
            let db = self.db.borrow();
            let mut ty = *ty;
            while let Some(n) = db.view(ty) && n.tag == k1_arena::Tag::Pi && let Some(rest) = n.children().nth(1) { operands += 1; ty = rest; }
        }
        (if (op, operands) == ("-", 1) { NEGATE } else { op }, operands)
    }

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
            if header.params.iter().filter(|p| p.kind.mode != Mode::Inst).count() != 1 { return refuse("a class with an operator has one type parameter") }
            let position = projections.iter().position(|f| f == ast[name.kind]).ok_or("unknown field")?;
            let op = match self.field_operator(ast[op.kind], &block.ctors[0].fields[position]) {
                (NEGATE, _) => NEGATE,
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

    /// Tell the modules that import this one.
    pub(super) fn declare_operators(&mut self, class: &nominal::Member) {
        for (op, field) in &class.operators {
            self.delta.designations.push(registry::DesignationRow {
                op: format!("{DECLARED}{op}"), class_sym: class.name.clone(),
                method_sym: format!("{}::{}", class.name, class.projections[*field]),
            });
        }
    }

    /// The rows of the classes that the operators in a source can mean.
    pub fn declared_rows<'a>(token: &str) -> impl Iterator<Item = &'a str> {
        let rows: &[&str] = match token {
            "+" => &["as +"], "-" => &["as -", "as unary -", "as +"], "*" => &["as *"], "/" => &["as /", "as ⁻¹", "as *"], "⁻" => &["as ⁻¹"], "%" => &["as %"],
            "<" | ">" => &["as <"], "<=" | ">=" | "≤" | "≥" => &["as <="], "≈" => &["as ≈"], "0" => &["as 0"], "1" => &["as 1"],
            "^" => &["as ^"], "∑" => &["as ∑"], "∏" => &["as ∏"], "|" => &["as |_| <="], "++" => &["as ++"],
            _ if token.starts_with(|c: char| c.is_ascii_digit()) => &["as 2"],
            _ => &[],
        };
        rows.iter().copied()
    }

    /// Whether a table row declares an operator with its class.
    pub fn declares(row: &registry::DesignationRow) -> bool { row.op.starts_with(DECLARED) }

    /// Keep the classes that the source knows. See [Module::scope_operators].
    pub fn scope_operator_classes(&mut self, known: impl Fn(u32) -> bool) {
        self.hidden_classes = self.operator_classes.iter().copied().chain(self.notations.iter().map(|n| n.1)).filter(|&id| !known(id)).collect();
    }

    fn declares_operators(&self) -> bool { !self.operator_classes.is_empty() }
}

impl Elab<'_, '_> {
    pub(super) fn has_declared(&self) -> bool { !self.symbols.is_empty() || self.module.declares_operators() }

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
    pub(super) fn declared(&mut self, op: &str, carrier: E) -> Result<Option<(E, E)>> { Ok(self.declared_by(op, carrier)?.map(|found| found.0)) }

    /// The same, with the class that says so and its field, except in that class.
    fn declared_by(&mut self, op: &str, carrier: E) -> Result<Declared> {
        if !self.has_declared() { return Ok(None) }
        let carrier = self.a.zonk(carrier)?;
        if !self.a.is_ground(carrier) { return Ok(None) }
        // The class being declared is for its first parameter.
        if let Some(&(_, at)) = self.symbols.iter().find(|s| s.0 == op)
            && self.a.get(carrier) == Var(self.ctx.len() as u32 - 1)
        {
            let i = (self.ctx.len() - 1 - at) as u32;
            return Ok(Some(((self.a.put(Var(i))?, self.a.shift(self.ctx[at].1, i + 1)?), None)))
        }
        if let Some(found) = self.declared_here(op, carrier)? { return Ok(Some(found)) }
        self.declared_instance(op, carrier)
    }

    // From a class in the context, or one that it extends.
    fn declared_here(&mut self, op: &str, carrier: E) -> Result<Declared> {
        let method = |f: &nominal::Family| f.operators.iter().find(|o| o.0 == op).map(|o| (f.projections[o.1].clone(), o.1));
        for i in 0..self.ctx.len() as u32 {
            let ty = self.ctx[self.ctx.len() - 1 - i as usize].1;
            let (Global(id, _), args) = self.a.head_args(ty) else { continue };
            let Some(&a) = args.first() else { continue };
            if !self.module.families.get(&id).is_some_and(|f| f.class) { continue }
            let a = self.a.shift(a, i + 1)?;
            match self.a.attempt(self.module, a, carrier, false) {
                Ok(()) => {}
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => continue,
            }
            let (value, ty) = (self.a.put(Var(i))?, self.a.shift(ty, i + 1)?);
            if let Some((name, field)) = method(&self.module.families[&id]) { return Ok(Some((self.project(value, ty, &name)?, Some((id, field))))) }
            let Some((value, ty)) = self.a.inherited(self.module, value, ty, |_, f| method(f).is_some())? else { continue };
            let Global(id, _) = self.a.head_of(ty) else { continue };
            let (name, field) = method(&self.module.families[&id]).unwrap();
            return Ok(Some((self.project(value, ty, &name)?, Some((id, field)))))
        }
        Ok(None)
    }

    /// A type in the context that has its own numbers and gives this operator a
    /// meaning, so that `0 < 2` could be about it.
    pub(super) fn numbers_of(&mut self, op: &str) -> Result<Option<String>> {
        for i in 0..self.ctx.len() as u32 {
            let ty = self.ctx[self.ctx.len() - 1 - i as usize].1;
            let (Global(id, _), args) = self.a.head_args(ty) else { continue };
            let (Some(&a), true) = (args.first(), self.module.families.get(&id).is_some_and(|f| f.class)) else { continue };
            let a = self.a.shift(a, i + 1)?;
            if !matches!(self.a.get(a), Var(_)) { continue }
            if self.declared_here(op, a)?.is_some() && self.declared_here(NUMERAL, a)?.is_some() { return Ok(Some(self.format_local(a, self.ctx.len()))) }
        }
        Ok(None)
    }

    // From an instance. The result is the function that the instance names, so
    // `x + y` on `Rat` is `radd(x, y)`, as if it had been written that way.
    fn declared_instance(&mut self, op: &str, carrier: E) -> Result<Declared> {
        let mut classes: Vec<_> = self.module.operator_classes.iter()
            .filter(|id| !self.module.hidden_classes.contains(id))
            .filter_map(|id| {
                let f = &self.module.families[id];
                let (_, field) = f.operators.iter().find(|o| o.0 == op)?;
                Some((f.owner.clone(), *id, *field))
            }).collect();
        classes.sort();
        #[allow(clippy::type_complexity)]
        let mut found: Option<(String, (E, E), (u32, usize))> = None;
        for (owner, id, field) in classes {
            let mark = self.a.mark();
            let levels = match self.module.arity(id) {
                0 => vec![],
                1 => vec![self.carrier_level(carrier, 0)?],
                _ => continue,
            };
            let ls = self.a.levels.list(levels)?;
            let (value, ty) = match self.instance_at(id, ls, carrier) {
                Ok(value) => value,
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => { self.a.rollback(mark); continue }
            };
            let name = self.module.families[&id].projections[field].clone();
            let (mut method, ty) = self.project(value, ty, &name)?;
            let built = self.a.whnf(self.module, value, 0)?;
            let (head, args) = self.a.head_args(built);
            if let Global(c, _) = head && self.module.built_by(c) == Some(id)
                && let Some(&given) = args.get(self.module.families[&id].params.len() + field)
                && matches!(self.a.head_of(given), Global(..)) { method = given; }
            match &found {
                None => found = Some((owner, (method, ty), (id, field))),
                Some((other, (first, _), _)) => match self.a.attempt(self.module, *first, method, false) {
                    Ok(()) => {}
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => return Err(tactics::err(format!("`{}` has two meanings here, from `{other}` and `{owner}`", spelled(op)))),
                }
            }
        }
        Ok(found.map(|f| (f.1, Some(f.2))))
    }

    // An instance of a class for a type, once what the class needs is found.
    fn instance_at(&mut self, class: u32, levels: u32, carrier: E) -> Result<(E, E)> {
        let kind = self.module.db.borrow().decl_type(class).map_err(|_| "invalid class")?;
        let mut kind = self.a.import(self.module, kind, levels, 0)?;
        let mut ty = self.a.put(Global(class, levels))?;
        let mut arg = carrier;
        while let Pi(_, rest) = self.a.get(kind) {
            ty = self.a.put(App(ty, arg))?;
            kind = self.a.sub(rest, arg)?;
            if let Pi(need, _) = self.a.get(kind) { arg = self.algebra_instance(need)?; }
        }
        Ok((self.algebra_instance(ty)?, ty))
    }

    /// What `x op y` or `-x` is, if a class declares it for this type.
    pub(super) fn declared_operation(&mut self, op: &str, carrier: E, given: &[E]) -> Result<Option<(E, E)>> {
        if let Some((f, t)) = self.declared(op, carrier)? { return self.apply_declared(f, t, given).map(Some) }
        // A class with `+` and a prefix `-` has subtraction too.
        if op == "-" && let Some((neg, _)) = self.declared(NEGATE, carrier)?
            && let Some((add, t)) = self.declared("+", carrier)? {
            // The type's own subtraction comes first.
            if let Some(x) = self.operator_at("Sub", "sub", carrier, given, 0)? { return Ok(Some((x, carrier))) }
            let y = self.a.put(App(neg, given[1]))?;
            return self.apply_declared(add, t, &[given[0], y]).map(Some)
        }
        Ok(None)
    }

    /// `x⁻¹`. The class says what has to be known about `x`, and which tactic
    /// finds it: `inv as ⁻¹(x: A, h: x < 0 ∨ 0 < x := by positivity): A`.
    pub(super) fn inverse(&mut self, (x, carrier): (E, E), at: Index, d: usize) -> Result<Option<(E, E)>> {
        let Some(((mut f, mut t), of)) = self.declared_by(INVERSE, carrier)? else { return Ok(None) };
        let Some((class, field)) = of else {
            return Err(tactics::err("`⁻¹` can't be used in the class that declares it. Write the field and its proof").at(self.ast[at].span))
        };
        (f, t) = self.apply_declared(f, t, &[x])?;
        let family = &self.module.families[&class];
        for arg in family.called.iter().find(|c| c.0 == field).map_or(&[][..], |c| &c.1).iter().skip(1) {
            t = self.a.whnf(self.module, t, 0)?;
            let Pi(claim, rest) = self.a.get(t) else { break };
            if !self.pending.is_empty() { self.resolve_known()?; }
            let claim = self.a.zonk(claim)?;
            let proof = match arg.tactic.as_deref() {
                None => self.proof_from_scope(at, (claim, rest.into()), Some(&arg.name))?,
                Some(tactic) if self.a.unsolved(claim)? > 0 => self.proved_later(at, (claim, rest.into()), tactic.into())?,
                Some(tactic) => {
                    self.module.asked.set(true);
                    self.by_call(tactic, &[], claim, d).map_err(|e| if e.is_resource_error() { e } else { e.at(self.ast[at].span) })?
                }
            };
            (f, t) = self.apply_declared(f, t, &[proof])?;
        }
        Ok(Some((f, t)))
    }

    /// `x / y` is `x * y⁻¹`, as `x - y` is `x + -y`.
    pub(super) fn quotient(&mut self, [x, y]: [E; 2], carrier: E, at: Index, d: usize) -> Result<Option<(E, E)>> {
        let Some((mul, t)) = self.declared("*", carrier)? else { return Ok(None) };
        let Some((y, _)) = self.inverse((y, carrier), at, d)? else { return Ok(None) };
        self.apply_declared(mul, t, &[x, y]).map(Some)
    }

    pub(super) fn apply_declared(&mut self, f: E, mut t: E, given: &[E]) -> Result<(E, E)> {
        for &v in given {
            t = self.a.whnf(self.module, t, 0)?;
            let Pi(_, rest) = self.a.get(t) else { return Err("operator arity".into()) };
            t = self.a.sub(rest, v)?;
        }
        Ok((self.a.apply(f, given)?, t))
    }

    /// `x ≈ y` from a class. Otherwise the `Same` in scope may
    /// mean it, and the error is for when it doesn't.
    #[allow(clippy::type_complexity)]
    pub(super) fn similar(&mut self, a: Index, b: Index, d: usize) -> Result<std::result::Result<(E, E), Option<Box<Error>>>> {
        let mut found = false;
        let mut read = false;
        let mut missing = None;
        let result = self.tried(|el| {
            let (left, right) = if el.only_numbers(a) { (b, a) } else { (a, b) };
            let (x, carrier) = el.infer(left, d)?;
            read = true;
            let Some((f, t)) = el.declared("≈", carrier)? else {
                if carrier != E::NAT { missing = Some(el.meaningless("≈", carrier)); }
                return Err("no class".into())
            };
            found = true;
            let y = el.check(right, carrier, d)?;
            let (x, y) = if left == a { (x, y) } else { (y, x) };
            el.apply_declared(f, t, &[x, y])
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
        NEGATE => ("-", 1), "0" => ("0", 0), "1" => ("1", 0), NUMERAL => (NUMERAL, 1),
        "+" => ("+", 2), "-" => ("-", 2), "*" => ("*", 2), "/" => ("/", 2), "%" => ("%", 2),
        "<" => ("<", 2), "<=" => ("<=", 2), "≈" => ("≈", 2),
        // The number, and the proof that it has an inverse.
        INVERSE => (INVERSE, 2),
        _ => return None,
    })
}

fn spelled(op: &str) -> &str { op.strip_prefix("unary ").unwrap_or(op) }
