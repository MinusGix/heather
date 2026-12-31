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
/// The symbol for an operation that is a parameter. The parser makes `x ⋄ y` a call of it.
pub(super) const DIAMOND: &str = "⋄";

/// An operation with its type.
pub(super) struct Meaning {
    pub f: E,
    pub ty: E,
    /// The class that declares it and its field, except in that class.
    field: Option<(u32, usize)>,
    /// The instances that say so. There are none if the context does.
    pub by: Vec<u32>,
}

impl Meaning {
    /// What these say: an instance, or a function that declares a symbol.
    pub fn from((f, ty): (E, E), by: Vec<u32>) -> Self { Self { f, ty, field: None, by } }

    /// Whether it is from an instance, and not from the context.
    pub fn is_instance(&self) -> bool { !self.by.is_empty() }

    pub fn apply(&mut self, el: &mut Elab<'_, '_>, given: &[E]) -> Result<()> {
        let (x, ty) = el.apply_declared(self.f, self.ty, given)?;
        (self.f, self.ty) = (el.a.beta(x)?, ty);
        Ok(())
    }
}

/// Closed/ground operator meaning stored independent of arena node IDs so it
/// survives solver rollbacks within a declaration.
#[derive(Clone)]
pub(super) struct CachedMeaning {
    pub f: k::Expr,
    pub ty: k::Expr,
    pub field: Option<(u32, usize)>,
    pub by: Vec<u32>,
}

/// Cached numeric literal upper bound for a closed/ground carrier type.
#[derive(Clone)]
pub(super) enum LiteralLimit {
    Unlimited,
    Unknown,
    Bound(Vec<u64>),
}

type ArenaStamp = (usize, usize, usize, usize, usize, usize);
type LocalDeclaredKey = (String, usize, Vec<(usize, E)>);
type LocalDeclaredEntry = (ArenaStamp, Option<(usize, E, E, Option<(u32, usize)>, Vec<u32>)>);
type InverseProofKey = (String, [u64; 2], Vec<E>);
type InverseProofEntry = (ArenaStamp, E, E);

/// Declaration-local cache for closed/ground operator and literal lookups when
/// no local instances or operator shadows are in scope.
#[derive(Default)]
pub(super) struct OpCache {
    pub declared: HashMap<(String, Option<String>, k::Expr), Option<CachedMeaning>>,
    pub local_declared: HashMap<LocalDeclaredKey, LocalDeclaredEntry>,
    pub inverse_proofs: HashMap<InverseProofKey, InverseProofEntry>,
    pub meanings: HashMap<(String, k::Expr), Option<CachedMeaning>>,
    pub limits: HashMap<k::Expr, LiteralLimit>,
    pub operator_methods: HashMap<(String, String, k::Expr), Option<k::Expr>>,
}

impl OpCache {
    pub(super) fn clear(&mut self) {
        self.declared.clear();
        self.local_declared.clear();
        self.inverse_proofs.clear();
        self.meanings.clear();
        self.limits.clear();
        self.operator_methods.clear();
    }

    pub(super) fn prune(&mut self, n: usize, t: usize, le: usize, ls: usize, lt: usize, ll: usize) {
        let valid = |s: &ArenaStamp| s.0 <= n && s.1 <= t && s.2 <= le && s.3 <= ls && s.4 <= lt && s.5 <= ll;
        if !self.local_declared.is_empty() {
            self.local_declared.retain(|_, v| valid(&v.0));
        }
        if !self.inverse_proofs.is_empty() {
            self.inverse_proofs.retain(|_, v| valid(&v.0));
        }
    }
}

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
            "<" | ">" => &["as <"], "<=" | ">=" | "≤" | "≥" => &["as <="], "≈" => &["as ≈"], "#" => &["as #"], "0" => &["as 0"], "1" => &["as 1"],
            "^" => &["as ^"], "∑" => &["as ∑"], "∏" => &["as ∏"], "|" => &["as |_| <=", "as ∣"], "++" => &["as ++"], "∣" => &["as ∣"], "ᵀ" => &["as ᵀ"],
            "∈" | "∉" => &["as ∈"], "∪" => &["as ∪"], "∩" => &["as ∩"], "∖" => &["as ∖"], "⊆" => &["as ⊆"],
            "↑" => &["as ↑", "as 2"],
            "ℤ" => &["as ℤ"], "ℚ" => &["as ℚ"], "ℝ" => &["as ℝ"], "ℂ" => &["as ℂ"],
            _ if token.starts_with(|c: char| c.is_ascii_digit()) => &["as 2"],
            _ => &[],
        };
        rows.iter().copied()
    }

    /// Whether a table row declares an operator with its class.
    pub fn declares(row: &registry::DesignationRow) -> bool { row.op.starts_with(DECLARED) }

    fn declares_operators(&self) -> bool { !self.operator_classes.is_empty() }
}

impl Elab<'_, '_> {
    pub(super) fn has_declared(&self) -> bool { !self.symbols.is_empty() || !self.signs.is_empty() || self.module.declares_operators() }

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

    /// Note that the parameter which has just come into the context is written
    /// `op as ⋄: A → A → A`, or with an operator.
    pub(super) fn declare_sign_of(&mut self, name: s::Name) -> Result<()> {
        // The next word is `as` then. A file has many notes, and hardly any of them are about parameters.
        let after = self.ast.tokens.partition_point(|t| t.span.start < name.span.end);
        if !self.ast.tokens.get(after).is_some_and(|t| t.kind == Kind::Ident && t.span.end - t.span.start == 2) { return Ok(()) }
        let Some(sign) = self.ast.syntax.iter().find_map(|note| match note {
            s::Surface::Alias(n, op) if n.span == name.span => Some(*op),
            _ => None,
        }) else { return Ok(()) };
        let (at, op) = (self.ctx.len() - 1, self.ast[sign.kind]);
        let mut domains = vec![];
        let mut ty = self.ctx[at].1;
        while let Pi(domain, rest) = { let t = self.a.whnf(self.module, ty, 0)?; self.a.get(t) } { domains.push(domain); ty = rest; }
        let refuse = |why: String| Err(tactics::err(why).at(sign.span));
        if op == DIAMOND {
            if domains.len() != 2 { return refuse(format!("`{DIAMOND}` stands between two values, and `{}` takes {}", self.ast[name.kind], domains.len())) }
            self.signs.push((DIAMOND, at));
            return Ok(())
        }
        let (op, takes) = match shown(if op == "-" && domains.len() == 1 { NEGATE } else { op }) {
            Some(("-", 1)) => (NEGATE, 1),
            Some((op, 2)) if op != INVERSE => (op, 2),
            _ => return refuse(format!("a parameter can't be written `{op}`. It can be `{DIAMOND}`, or an operator such as `+` or `<`")),
        };
        if domains.len() != takes { return refuse(format!("`{op}` takes {takes} values, and `{}` takes {}", self.ast[name.kind], domains.len())) }
        if let [x, y] = domains[..] {
            let x = self.a.shift(x, 1)?;
            if !self.a.equal_within(self.module, x, y) { return refuse(format!("`{op}` joins two values of one type, and those of `{}` have two. Write `as {DIAMOND}`", self.ast[name.kind])) }
        }
        self.signs.push((op, at));
        Ok(())
    }

    /// The parameter that is this operator for values of a type.
    fn declared_parameter(&mut self, op: &str, carrier: E) -> Result<Option<Meaning>> {
        for i in (0..self.signs.len()).rev() {
            let (sign, at) = self.signs[i];
            if sign != op || at >= self.ctx.len() { continue }
            // A match can have moved it.
            let Some((i, ty)) = self.ctx[at].0.and_then(|name| self.local(name)) else { continue };
            let ty = self.a.shift(ty, i as u32 + 1)?;
            let head = self.a.whnf(self.module, ty, 0)?;
            let Pi(domain, _) = self.a.get(head) else { continue };
            match self.a.attempt(self.module, domain, carrier, false) {
                Ok(()) => return Ok(Some(Meaning { f: self.a.put(Var(i as u32))?, ty: head, field: None, by: vec![] })),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => {}
            }
        }
        Ok(None)
    }

    /// Whether this call was written `x ≈ y`.
    pub(super) fn written_approx(&self, head: Index) -> bool {
        let start = self.ast[head].span.start;
        let i = self.ast.tokens.partition_point(|t| t.span.start < start);
        self.ast.tokens.get(i).is_some_and(|t| t.span.start == start && t.kind == Kind::Approx)
    }

    /// The operation that an operator names at a type, with its type.
    pub(super) fn declared(&mut self, op: &str, carrier: E) -> Result<Option<(E, E)>> {
        Ok(self.declared_by(op, carrier)?.map(|found| (found.f, found.ty)))
    }

    pub(super) fn declared_by(&mut self, op: &str, carrier: E) -> Result<Option<Meaning>> {
        if !self.has_declared() { return Ok(None) }
        let carrier = self.a.zonk(carrier)?;
        if !self.a.is_ground(carrier) { return Ok(None) }
        if let Some(found) = self.declared_parameter(op, carrier)? { return Ok(Some(found)) }
        // The class being declared is for its first parameter.
        if let Some(&(_, at)) = self.symbols.iter().find(|s| s.0 == op)
            && self.a.get(carrier) == Var(self.ctx.len() as u32 - 1)
        {
            let i = (self.ctx.len() - 1 - at) as u32;
            return Ok(Some(Meaning { f: self.a.put(Var(i))?, ty: self.a.shift(self.ctx[at].1, i + 1)?, field: None, by: vec![] }))
        }
        let local_key = if self.signs.is_empty() && self.symbols.is_empty() && !self.module.lacks_import()
            && let Var(v) = self.a.get(carrier)
            && let Some(var_level) = self.ctx.len().checked_sub(1 + v as usize)
        {
            self.local_declared_key(op, var_level)
        } else { None };
        if let Some(ref key) = local_key
            && let Some((_, cached)) = self.a.questions.operators.local_declared.get(key).cloned()
        {
            return cached.map(|(base_len, f, ty, field, by)| {
                let shift = (self.ctx.len() - base_len) as u32;
                let (f, ty) = if shift > 0 {
                    (self.a.shift(f, shift)?, self.a.shift(ty, shift)?)
                } else { (f, ty) };
                Ok(Meaning { f, ty, field, by })
            }).transpose()
        }
        let meta_slots_before = self.a.slots.len();
        let stamp_before = self.a.arena_stamp();
        let found = match self.declared_here(op, carrier)? {
            Some(found) => Some(found),
            None => self.declared_instance(op, carrier, None)?,
        };
        if let Some(key) = local_key && !self.module.lacks_import()
            && !self.a.touched_before(meta_slots_before, stamp_before.1, stamp_before.3, stamp_before.4)
        {
            let base_len = key.2.last().map_or(key.1 + 1, |&(lvl, _)| (lvl + 1).max(key.1 + 1));
            match &found {
                None => {
                    let stamp = self.a.arena_stamp();
                    self.a.questions.operators.local_declared.insert(key, (stamp, None));
                }
                Some(m) if self.a.is_ground(m.f) && self.a.is_ground(m.ty) => {
                    let shift = (self.ctx.len() - base_len) as u32;
                    if !self.a.has_free_below(m.f, shift)? && !self.a.has_free_below(m.ty, shift)? {
                        let (mut f, mut ty) = (m.f, m.ty);
                        if shift > 0 {
                            let zero = self.a.put(Zero)?;
                            for _ in 0..shift {
                                f = self.a.sub(f, zero)?;
                                ty = self.a.sub(ty, zero)?;
                            }
                        }
                        let stamp = self.a.arena_stamp();
                        self.a.questions.operators.local_declared.insert(key, (stamp, Some((base_len, f, ty, m.field, m.by.clone()))));
                    }
                }
                Some(_) => {}
            }
        }
        Ok(found)
    }

    fn local_declared_key(&self, op: &str, var_level: usize) -> Option<LocalDeclaredKey> {
        let mut entries = Vec::new();
        for lvl in 0..self.ctx.len() {
            let ty = self.ctx[lvl].1;
            let keep = lvl == var_level
                || self.locals.contains(&lvl)
                || matches!(self.a.head_of(ty), Global(id, _) if self.module.families.get(&id).is_some_and(|f| f.class));
            if !keep { continue }
            if !self.a.is_ground(ty) { return None }
            entries.push((lvl, ty));
        }
        Some((op.to_owned(), var_level, entries))
    }

    /// The function from `Nat` that gives this numeral. One of a class that also
    /// says what `0` or `1` is doesn't count for that number.
    pub(super) fn declared_numeral(&mut self, text: &str, carrier: E) -> Result<Option<Meaning>> {
        match self.declared_by(NUMERAL, carrier)? {
            Some(m) if m.is_instance() && matches!(text, "0" | "1") => self.declared_instance(NUMERAL, carrier, Some(text)),
            found => Ok(found),
        }
    }

    // From a class in the context, or one that it extends.
    fn declared_here(&mut self, op: &str, carrier: E) -> Result<Option<Meaning>> {
        let given = |(f, ty), field| Ok(Some(Meaning { f, ty, field: Some(field), by: vec![] }));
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
            if let Some((name, field)) = method(&self.module.families[&id]) { return given(self.project(value, ty, &name)?, (id, field)) }
            let Some((value, ty)) = self.a.inherited(self.module, value, ty, |_, f| method(f).is_some())? else { continue };
            let Global(id, _) = self.a.head_of(ty) else { continue };
            let (name, field) = method(&self.module.families[&id]).unwrap();
            return given(self.project(value, ty, &name)?, (id, field))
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

    /// Export a closed, ground, level-closed term for declaration-local operator caching.
    pub(super) fn closed_term(&mut self, x: E) -> Result<Option<k::Expr>> {
        self.a.closed_kernel_expr(x)
    }

    fn cache_meaning(&mut self, m: &Meaning) -> Result<Option<CachedMeaning>> {
        let Some(f) = self.closed_term(m.f)? else { return Ok(None) };
        let Some(ty) = self.closed_term(m.ty)? else { return Ok(None) };
        Ok(Some(CachedMeaning { f, ty, field: m.field, by: m.by.clone() }))
    }

    fn restore_meaning(&mut self, m: &CachedMeaning) -> Result<Meaning> {
        let mut memo = HashMap::default();
        let f = self.a.proof(self.module, &m.f, &mut memo, 0)?;
        let ty = self.a.proof(self.module, &m.ty, &mut memo, 0)?;
        Ok(Meaning { f, ty, field: m.field, by: m.by.clone() })
    }

    fn has_class_in_ctx(&self) -> bool {
        self.ctx.iter().any(|&(_, ty)| matches!(self.a.head_of(ty), Global(id, _) if self.module.families.get(&id).is_some_and(|f| f.class)))
    }

    // From an instance. The result is the function that the instance names, so
    // `x + y` on `Rat` is `radd(x, y)`, as if it had been written that way.
    fn declared_instance(&mut self, op: &str, carrier: E, unless: Option<&str>) -> Result<Option<Meaning>> {
        let cache_key = if self.locals.is_empty() && !self.module.lacks_import() {
            self.closed_term(carrier)?.map(|ck| (op.to_owned(), unless.map(str::to_owned), ck))
        } else { None };
        if let Some(ref key) = cache_key && let Some(cached) = self.a.questions.operators.declared.get(key).cloned() {
            return cached.as_ref().map(|m| self.restore_meaning(m)).transpose()
        }
        let mut classes: Vec<_> = self.module.operator_classes.iter()
            .filter(|id| self.module.knows(**id))
            .filter_map(|id| {
                let f = &self.module.families[id];
                let (_, field) = f.operators.iter().find(|o| o.0 == op)?;
                Some((f.owner.clone(), *id, *field))
            }).collect();
        classes.sort();
        let mut found = None;
        for (_, id, field) in classes {
            let mark = self.a.mark();
            let levels = match self.module.arity(id) {
                0 => vec![],
                1 => vec![self.carrier_level(carrier, 0)?],
                _ => { self.a.rollback(mark); continue }
            };
            let ls = self.a.levels.list(levels)?;
            let (value, ty, by) = match self.instance_at(id, ls, carrier) {
                Ok(value) => value,
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => { self.a.rollback(mark); continue }
            };
            let says = |f: &nominal::Family| f.operators.iter().any(|o| Some(&*o.0) == unless);
            if unless.is_some() && (says(&self.module.families[&id]) || self.a.inherited(self.module, value, ty, |_, f| says(f))?.is_some()) {
                self.a.rollback(mark);
                continue
            }
            let name = self.module.families[&id].projections[field].clone();
            let (mut f, ty) = self.project(value, ty, &name)?;
            let built = self.a.whnf(self.module, value, 0)?;
            let (head, args) = self.a.head_args(built);
            if let Global(c, _) = head && self.module.built_by(c) == Some(id)
                && let Some(&given) = args.get(self.module.families[&id].params.len() + field)
                && matches!(self.a.head_of(given), Global(..)) { f = given; }
            let new = Meaning { f, ty, field: Some((id, field)), by };
            found = Some(match found {
                None => new,
                Some(old) => {
                    let (chosen, kept_old) = self.pick_meaning(op, carrier, old, new)?;
                    if kept_old && (cache_key.is_some() || self.a.knows_levels(carrier)?) { self.a.rollback(mark); }
                    chosen
                }
            });
        }
        if let Some(key) = cache_key && !self.module.lacks_import() {
            match &found {
                None => { self.a.questions.operators.declared.insert(key, None); }
                Some(m) => if let Some(cached) = self.cache_meaning(m)? {
                    self.a.questions.operators.declared.insert(key, Some(cached));
                }
            }
        }
        Ok(found)
    }

    /// Which of two meanings to take. The context comes first, and then what
    /// this file declares. Others have to be the same, as with two instances
    /// of one class, and then it is the older one.
    pub(super) fn one_meaning(&mut self, op: &str, carrier: E, x: Meaning, y: Meaning) -> Result<Meaning> {
        self.pick_meaning(op, carrier, x, y).map(|(m, _)| m)
    }

    fn pick_meaning(&mut self, op: &str, carrier: E, x: Meaning, y: Meaning) -> Result<(Meaning, bool)> {
        if !x.is_instance() || self.of_this_file(&x) && !self.of_this_file(&y) { return Ok((x, true)) }
        if !y.is_instance() || self.of_this_file(&y) && !self.of_this_file(&x) { return Ok((y, false)) }
        self.same_meaning_pick(op, carrier, x, y)
    }

    fn of_this_file(&self, x: &Meaning) -> bool { x.by.first().is_some_and(|&id| self.module.names.own(id)) }

    fn same_meaning(&mut self, op: &str, carrier: E, x: Meaning, y: Meaning) -> Result<Meaning> {
        self.same_meaning_pick(op, carrier, x, y).map(|(m, _)| m)
    }

    fn same_meaning_pick(&mut self, op: &str, carrier: E, x: Meaning, y: Meaning) -> Result<(Meaning, bool)> {
        let (a, b) = (&x.by, &y.by);
        if !self.a.equal_within(self.module, x.f, y.f) {
            let ty = self.format_local(carrier, self.ctx.len());
            let [a, b] = [a, b].map(|by| {
                // The part of an instance has no name of its own.
                let named = by.iter().find(|id| !self.module.global_name(**id).starts_with(['$', '#']));
                self.instance_name(*named.unwrap_or(&by[0]))
            });
            return Err(instance::two_meanings(format!("`{}` has two meanings on `{ty}`, {a} and {b}, and they aren't equal by computing", spelled(op))))
        }
        Ok(if self.module.age_of(b) < self.module.age_of(a) { (y, false) } else { (x, true) })
    }

    // An instance of a class for a type, once what the class needs is found.
    fn instance_at(&mut self, class: u32, levels: u32, carrier: E) -> Result<(E, E, Vec<u32>)> {
        let kind = self.module.db.borrow().decl_type(class).map_err(|_| "invalid class")?;
        let mut kind = self.a.import(self.module, kind, levels, 0)?;
        let mut ty = self.a.put(Global(class, levels))?;
        let (mut arg, mut needs) = (carrier, vec![]);
        while let Pi(_, rest) = self.a.get(kind) {
            ty = self.a.put(App(ty, arg))?;
            kind = self.a.sub(rest, arg)?;
            if let Pi(need, _) = self.a.get(kind) {
                let (x, by) = self.instance_from(need)?;
                arg = x;
                needs.extend(by);
            }
        }
        let (x, mut by) = self.instance_from(ty)?;
        by.extend(needs);
        Ok((x, ty, by))
    }

    /// What an operator is at a type: from a class that declares it, or from the
    /// class that `std::num::operators` has for it.
    pub(super) fn meaning_of(&mut self, op: &str, carrier: E, d: usize) -> Result<Option<Meaning>> {
        let cache_key = if self.locals.is_empty() && self.signs.is_empty() && self.symbols.is_empty()
            && !self.has_class_in_ctx() && !self.module.lacks_import()
        {
            self.closed_term(carrier)?.map(|ck| (op.to_owned(), ck))
        } else { None };
        if let Some(ref key) = cache_key && let Some(cached) = self.a.questions.operators.meanings.get(key).cloned() {
            return cached.as_ref().map(|m| self.restore_meaning(m)).transpose()
        }
        let mut found = self.declared_by(op, carrier)?;
        if found.as_ref().is_some_and(|m| !m.is_instance()) { return Ok(found) }
        if let Some((class, method)) = operators::meaning(op) {
            let mark = self.a.mark();
            if let Some((instance, class, by)) = self.operator_instance_from(class, &[carrier])? {
                let (f, ty) = self.project(instance, class, method)?;
                let usual = Meaning::from((self.opened(f, d)?, ty), by);
                found = Some(match found {
                    None => usual,
                    Some(declared) => {
                        let (chosen, kept_declared) = self.pick_meaning(op, carrier, declared, usual)?;
                        if kept_declared && (cache_key.is_some() || (self.a.is_ground(carrier) && self.a.knows_levels(carrier)?)) {
                            self.a.rollback(mark);
                        }
                        chosen
                    }
                });
            }
            if op == "-" && let Some(made) = self.subtraction(carrier)? {
                found = Some(self.own_or_made(op, carrier, found, made)?);
            }
        }
        if let Some(key) = cache_key && !self.module.lacks_import() {
            match &found {
                None => { self.a.questions.operators.meanings.insert(key, None); }
                Some(m) => if let Some(cached) = self.cache_meaning(m)? {
                    self.a.questions.operators.meanings.insert(key, Some(cached));
                }
            }
        }
        Ok(found)
    }

    /// `made` is `x + -y`, `x * y⁻¹`, or a function for every type of a class.
    /// One that is about this type alone comes before that. Where one could know the other without it, an
    /// import would change what is meant, so then they have to be the same.
    pub(super) fn own_or_made(&mut self, op: &str, carrier: E, own: Option<Meaning>, made: Meaning) -> Result<Meaning> {
        let Some(own) = own else { return Ok(made) };
        if self.comes_first(&own, &made.by, carrier)? { return Ok(own) }
        if !made.is_instance() { return Ok(made) }
        self.same_meaning(op, carrier, own, made)
    }

    /// Whether nobody who has the type and `others` can be without this meaning,
    /// which goes before theirs.
    fn comes_first(&mut self, own: &Meaning, others: &[u32], carrier: E) -> Result<bool> {
        if !own.is_instance() || self.of_this_file(own) { return Ok(true) }
        let known = [others, &self.a.mentioned(carrier)?].concat();
        Ok(!others.is_empty() && self.module.bring(&known, &own.by))
    }

    /// A class with `+` and a prefix `-` has subtraction too.
    fn subtraction(&mut self, carrier: E) -> Result<Option<Meaning>> {
        let Some(neg) = self.declared_by(NEGATE, carrier)? else { return Ok(None) };
        let Some(add) = self.declared_by("+", carrier)? else { return Ok(None) };
        let [add_f, neg_f] = [add.f, neg.f].map(|f| self.a.shift(f, 2));
        let (x, y) = (self.a.put(Var(1))?, self.a.put(Var(0))?);
        let y = self.a.put(App(neg_f?, y))?;
        let mut f = self.a.apply(add_f?, &[x, y])?;
        for lift in [1, 0] {
            let of = self.a.shift(carrier, lift)?;
            f = self.a.put(Lam(of, f))?;
        }
        Ok(Some(Meaning::from((f, add.ty), [add.by, neg.by].concat())))
    }

    /// `x⁻¹`. The class says what has to be known about `x`, and which tactic
    /// finds it: `inv as ⁻¹(x: A, h: x < 0 ∨ 0 < x := by positivity): A`.
    pub(super) fn inverse(&mut self, (x, carrier): (E, E), at: Index, d: usize) -> Result<Option<(E, E)>> {
        let Some(inverse) = self.declared_by(INVERSE, carrier)? else { return Ok(None) };
        self.inverse_of(x, &inverse, at, d).map(Some)
    }

    fn inverse_of(&mut self, x: E, &Meaning { mut f, ty: mut t, field, .. }: &Meaning, at: Index, d: usize) -> Result<(E, E)> {
        let Some((class, field)) = field else {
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
                    let proof_key = if self.lets.is_empty() && self.signs.is_empty() && self.symbols.is_empty()
                        && !self.module.lacks_import() && self.ctx.len() <= 32
                        && self.a.is_ground(claim)
                        && self.ctx.iter().all(|&(_, cty)| self.a.is_ground(cty))
                    {
                        let fp = self.a.fingerprint(claim, &mut HashMap::default(), 0)?;
                        let ctx_tys: Vec<E> = self.ctx.iter().map(|&(_, cty)| cty).collect();
                        Some((tactic.to_owned(), fp, ctx_tys))
                    } else { None };
                    if let Some(ref key) = proof_key
                        && let Some((_, cached_claim, cached_proof)) = self.a.questions.operators.inverse_proofs.get(key).copied()
                        && self.a.alike(claim, cached_claim)?
                    {
                        cached_proof
                    } else {
                        let meta_slots_before = self.a.slots.len();
                        let stamp_before = self.a.arena_stamp();
                        let p = self.by_call(tactic, &[], claim, d).map_err(|e| if e.is_resource_error() { e } else { e.at(self.ast[at].span) })?;
                        if let Some(key) = proof_key && !self.module.lacks_import()
                            && self.a.is_ground(p)
                            && !self.a.touched_before(meta_slots_before, stamp_before.1, stamp_before.3, stamp_before.4)
                        {
                            let stamp_after = self.a.arena_stamp();
                            self.a.questions.operators.inverse_proofs.insert(key, (stamp_after, claim, p));
                        }
                        p
                    }
                }
            };
            (f, t) = self.apply_declared(f, t, &[proof])?;
        }
        Ok((f, t))
    }

    /// `x / y` is `x * y⁻¹`, as `x - y` is `x + -y`. This gives the value, and
    /// `own` is the one of the type's own division.
    pub(super) fn quotient(&mut self, own: Option<Meaning>, [x, y]: [E; 2], carrier: E, at: Index, d: usize) -> Result<Option<Meaning>> {
        let Some(mul) = self.declared_by("*", carrier)? else { return Ok(own) };
        let Some(inverse) = self.declared_by(INVERSE, carrier)? else { return Ok(own) };
        let by = [&mul.by[..], &inverse.by].concat();
        if let Some(m) = &own && self.comes_first(m, &by, carrier)? { return Ok(own) }
        let (y, _) = match self.tried(|el| el.inverse_of(y, &inverse, at, d))? {
            Ok(found) => found,
            Err(e) if own.is_none() || e.wants_more() => return Err(e),
            // Without the proof that `y` has an inverse, there is only the own one.
            Err(_) => return Ok(own),
        };
        let quotient = self.apply_declared(mul.f, mul.ty, &[x, y])?;
        self.own_or_made("/", carrier, own, Meaning::from(quotient, by)).map(Some)
    }

    pub(super) fn apply_declared(&mut self, f: E, mut t: E, given: &[E]) -> Result<(E, E)> {
        for &v in given {
            t = self.a.whnf(self.module, t, 0)?;
            let Pi(_, rest) = self.a.get(t) else { return Err("operator arity".into()) };
            t = self.a.sub(rest, v)?;
        }
        Ok((self.a.apply(f, given)?, t))
    }

    /// `x # y` from a class.
    pub(super) fn declared_binary(&mut self, op: &str, a: Index, b: Index, d: usize) -> Result<(E, E)> {
        let (left, right) = if self.only_numbers(a) { (b, a) } else { (a, b) };
        let (x, carrier) = self.infer(left, d)?;
        let Some((f, t)) = self.declared(op, carrier)? else {
            return Err(self.meaningless(op, carrier))
        };
        let y = self.check(right, carrier, d)?;
        let (x, y) = if left == a { (x, y) } else { (y, x) };
        self.apply_declared(f, t, &[x, y])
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

    /// `P ∧ Q`, `P ∨ Q` and `P ↔ Q`, as the library's `And`, `Or` and `Iff`
    /// (falling back to an in-scope declaration when `std::core::logic` is not loaded).
    pub(super) fn connective(&mut self, op: Binary, a: Index, b: Index, d: usize) -> Result<Option<(E, E)>> {
        let (name, symbol) = match op { Binary::Conj => ("And", "∧"), Binary::Disj => ("Or", "∨"), _ => ("Iff", "↔") };
        let Some(id) = self.module.library("std::core::logic", name).or_else(|| self.module.lookup(name)) else {
            return if op == Binary::Iff { Ok(None) } else { Err(tactics::err(format!("`{symbol}` needs `{name}` from `std::core::logic`"))) }
        };
        let (mut f, mut t) = self.global(id, None)?;
        for side in [a, b] {
            let part = self.type_or_test(side, &format!("`{symbol}` joins propositions"), "", d)?;
            (f, t) = self.given((f, t), part)?;
        }
        Ok(Some((f, t)))
    }

    /// One side of `∧`, `×` and the others, with its sort. A test stands for
    /// what it says. The two texts are what is said about anything else.
    fn type_or_test(&mut self, side: Index, what: &str, hint: &str, d: usize) -> Result<(E, E)> {
        let (mut x, ty) = self.infer(side, d)?;
        let mut ty = self.a.whnf(self.module, ty, d)?;
        if !matches!(self.a.get(ty), Sort(_)) {
            let Some(claim) = self.as_claim(side, x, ty, d)? else {
                let ty = self.format_local(ty, self.ctx.len());
                return Err(tactics::err(format!("{what}, and this is a `{ty}`{hint}")).at(self.ast[side].span))
            };
            let level = self.carrier_level(claim, d)?;
            (x, ty) = (claim, self.a.put(Sort(level))?);
        }
        if !self.pending.is_empty() { self.resolve_known()?; }
        Ok((x, ty))
    }

    /// `A × B`, as the library's `Pair` (falling back to an in-scope `Pair`
    /// when `std::core::pair` is not loaded).
    pub(super) fn product(&mut self, sides: [Index; 2], d: usize) -> Result<(E, E)> {
        let Some(id) = self.module.library(PAIR, "Pair").or_else(|| self.module.lookup("Pair")) else { return Err(tactics::err("`×` needs `Pair` from `std::core::pair`")) };
        let mut pair = self.global(id, None)?;
        for side in sides {
            let part = self.type_or_test(side, "`×` joins two types to the type of a pair", ". A product of numbers is written with `*`", d)?;
            pair = self.given(pair, part)?;
        }
        Ok(pair)
    }

    fn given(&mut self, (f, t): (E, E), (x, ty): (E, E)) -> Result<(E, E)> {
        let Pi(domain, rest) = self.a.get(t) else { return Err("connective arity".into()) };
        self.a.attempt(self.module, domain, ty, true)?;
        Ok((self.a.put(App(f, x))?, self.a.sub(rest, x)?))
    }

    /// What `∃ i < n, P` says of `i`: `i < n ∧ P`. If something in `P` uses the
    /// proof that `i < n`, as `xs[i]` does, it is `∃ inside: i < n, P`.
    pub(super) fn within_range(&mut self, family: Index, d: usize) -> Result<(E, E)> {
        let X::Lambda(ps, body) = &self.ast[family].kind else { return Err("the range of `∃`".into()) };
        let (test, body) = (ps[0].kind.ty, *body);
        if self.may_leave_out(body) && let Some(found) = self.with_range((test, body), d)? { return Ok(found) }
        self.connective(Binary::Conj, test, body, d)?.ok_or_else(|| "expected `And`".into())
    }

    /// The same, read with the proof in scope. There is no result if that fails,
    /// or if something in it is still open, which could be the proof.
    fn with_range(&mut self, (test, body): (Index, Index), d: usize) -> Result<Option<(E, E)>> {
        let ids = ["And", "Exists"].map(|name| self.module.library("std::core::logic", name));
        let [Some(and), Some(exists)] = ids else { return Ok(None) };
        let (known, open) = (self.facts.len(), self.a.open_count());
        let found = self.tried(|el| {
            let outer = std::mem::take(&mut el.unfilled);
            let (test, sort) = el.type_or_test(test, "`∃` joins propositions", "", d)?;
            let test = el.a.zonk(test)?;
            ensure(el.a.unsolved(test)? == 0, "the range of `∃`")?;
            let (start, choices) = (el.ctx.len(), el.choices.len());
            let (nothing, mut parts) = (el.a.put(super::solve::Node::Triv(0))?, None);
            el.assuming(&[(nothing, test)], None, |el| {
                let (x, t) = el.type_or_test(body, "`∃` joins propositions", "", d)?;
                // What it leaves out can't be found later, without this fact.
                for group in el.groups()? { el.fill(&group, false)?; }
                el.resolve_known()?;
                let (x, t) = (el.a.zonk(x)?, el.a.zonk(t)?);
                ensure(el.a.unsolved(x)? == 0 && el.a.open_count() == open, "the range of `∃`")?;
                parts = Some((x, t, el.a.depends_on(x, 0, 0)?));
                Ok(nothing)
            })?;
            el.unfilled = outer;
            el.locals.retain(|&i| i < start);
            // Those would be about the proof that was put in for the fact.
            el.choices.truncate(choices);
            let (x, t, used) = parts.ok_or("the range of `∃`")?;
            let second = if used { (el.a.put(Lam(test, x))?, el.a.put(Pi(test, t))?) } else { (el.a.sub(x, nothing)?, el.a.sub(t, nothing)?) };
            let f = el.global(if used { exists } else { and }, None)?;
            let f = el.given(f, (test, sort))?;
            el.given(f, second)
        })?;
        self.facts.truncate(known);
        Ok(found.ok())
    }
}

/// How an operator is written, and how many values it takes.
pub(super) fn shown(op: &str) -> Option<(&'static str, usize)> {
    Some(match op {
        NEGATE => ("-", 1), "0" => ("0", 0), "1" => ("1", 0), NUMERAL => (NUMERAL, 1),
        "+" => ("+", 2), "-" => ("-", 2), "*" => ("*", 2), "/" => ("/", 2), "%" => ("%", 2),
        "<" => ("<", 2), "<=" => ("<=", 2), "≈" => ("≈", 2), "#" => ("#", 2), "∣" => ("∣", 2),
        // The number, and the proof that it has an inverse.
        INVERSE => (INVERSE, 2),
        _ => return None,
    })
}

pub(super) fn spelled(op: &str) -> &str { op.strip_prefix("unary ").unwrap_or(op) }
