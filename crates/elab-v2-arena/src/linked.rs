//! Registry directives publish metadata only. A linked operator is an
//! ordinary projection from a deferred dictionary goal.
use super::*;
use registry::{DesignationRow, RegistryRow};

/// Opt-in so projects defining logical And/Or retain their existing slots.
pub const OPERATOR_PRELUDE: &str = "
    class Not(A: Sort) { not: A -> A }
    class And(A: Sort) { and: A -> A -> A }
    class Or(A: Sort) { or: A -> A -> A }
    class Ord(A: Sort) { le: A -> A -> Sort }
";

// The parser turns these into calls headed by the symbol.
const BIT_OPERATORS: [&str; 5] = ["&", "|", "^", "<<", ">>"];

impl Module {
    pub(super) fn operator(&self, symbol: &str) -> Option<(u32, &str)> {
        if let Some((id, method)) = self.links.get(symbol) && !self.unlinked.iter().any(|s| s == symbol) {
            return Some((*id, method));
        }
        let (class, method) = match symbol {
            "!" => ("Not", "not"), "&&" => ("And", "and"),
            "||" => ("Or", "or"), "<=" => ("Ord", "le"),
            _ => return None,
        };
        let id = self.lookup(class)?;
        self.families.get(&id)?.projections.iter().any(|f| f == method).then_some((id, method))
    }

    /// Keep the operators whose class `known` accepts. A module is replayed
    /// beside others that may have given `+` a meaning it never saw.
    pub fn scope_operators(&mut self, known: impl Fn(u32) -> bool) {
        self.unlinked = self.links.iter().filter(|(_, (class, _))| !known(*class)).map(|(op, _)| op.clone()).collect();
        self.scope_operator_classes(known);
    }

    pub fn registry_delta(&self) -> &RegistryDelta { &self.delta }
    pub fn registry_reads(&self) -> RegistryReads { self.reads.borrow().clone() }

    /// Forget the reads of an attempt that is made again.
    pub fn restore_reads(&mut self, reads: RegistryReads) { *self.reads.get_mut() = reads; }

    /// Begin a new export boundary without dropping the imported scope.
    pub fn take_registry(&mut self) -> (RegistryDelta, RegistryReads) {
        (std::mem::take(&mut self.delta), self.reads.take())
    }

    pub(super) fn head_name(&self, head: instance::Head) -> String {
        match head {
            instance::Head::Global(id) => self.head_names.borrow_mut().entry(id)
                .or_insert_with(|| self.global_name(id)).clone(),
            instance::Head::Nat => "Nat".into(),
            instance::Head::Literal(n) => n.to_string(),
            instance::Head::Any => "_".into(),
        }
    }

    pub(super) fn register_entry(&mut self, ast: &s::Ast<'_>, table: s::Name, path: &[s::Name]) -> Result<()> {
        let target = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        let id = self.resolve_global(&target, "unknown register target")?;
        self.db.get_mut().decl_type(id).map_err(|_| "untyped register target")?;
        let head = self.global_name(id);
        let table = ast[table.kind].to_owned();
        if self.register_typed(&table, &head, id)? { return Ok(()) }
        self.settled()?;
        let payload_hash = sha::digest(head.as_bytes());
        if table == "native" { self.registrations.native.push(id); }
        self.delta.entries.push(RegistryRow { table, head, decl_id: id, priority: 0, payload_hash });
        Ok(())
    }

    pub(super) fn link(&mut self, ast: &s::Ast<'_>, op: s::Name, path: &[s::Name]) -> Result<()> {
        let op = ast[op.kind];
        ensure(matches!(op, "+" | "-" | "*" | "/" | "%" | "<" | "<=" | "==" | "!" | "&&" | "||" | "≫" | "∘")
            || BIT_OPERATORS.contains(&op), "unsupported designation")?;
        ensure(path.len() >= 2, "expected Class::method")?;
        let (method, owner) = path.split_last().unwrap();
        let name = owner.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        let class = self.resolve_global(&name, "unknown designation class")?;
        let family = self.families.get(&class).ok_or("expected class dictionary")?;
        let method = ast[method.kind];
        ensure(family.projections.iter().any(|f| f == method), "unknown designation method")?;
        let class_sym = self.global_name(class);
        let method_sym = format!("{class_sym}::{method}");
        ensure(self.links.get(op).is_none_or(|(c, m)| *c == class && m == method),
            "conflicting designation")?;
        self.settled()?;
        self.links.insert(op.into(), (class, method.into()));
        self.delta.designations.push(DesignationRow { op: op.into(), class_sym, method_sym });
        Ok(())
    }

    /// The class method for a call such as `x & y`.
    pub(super) fn designated_call(&self, ast: &s::Ast<'_>, head: Index) -> Option<(u32, &str)> {
        let X::Path(path) = &ast[head].kind else { return None };
        let [name] = path.as_slice() else { return None };
        let symbol = ast[name.kind];
        if BIT_OPERATORS.contains(&symbol) { self.operator(symbol) } else { None }
    }

    pub(super) fn designated(&self, op: &Binary) -> Option<(u32, &str)> {
        let symbol = match op {
            Binary::Then => "≫", Binary::Compose => "∘",
            Binary::Add => "+", Binary::Sub => "-", Binary::Mul => "*",
            Binary::And => "&&", Binary::Or => "||",
            Binary::Lt => "<", Binary::Le => "<=", Binary::Eq => "==",
            Binary::Div => "/", Binary::Rem => "%",
            _ => return None,
        };
        self.operator(symbol)
    }
}

impl Elab<'_, '_> {
    pub(super) fn linked_call<const N: usize>(&mut self, class: u32, method: &str, operands: [Index; N], d: usize)
        -> Result<(E, E)>
    {
        let (mut ty, mut kind) = self.global(class, None)?;
        for _ in &self.module.families[&class].params {
            let Pi(domain, rest) = self.a.get(kind) else { return Err("class arity".into()) };
            let arg = self.implicit(domain)?;
            ty = self.a.put(App(ty, arg))?;
            kind = self.a.sub(rest, arg)?;
        }
        let dictionary = self.defer(ty)?;
        let (f, t) = self.project(dictionary, ty, method)?;
        let args = operands.map(|value| s::Node {
            span: self.ast[value].span, kind: s::Arg { name: None, value },
        });
        self.positional(f, t, &args, &[], d)
    }
}

fn fmt_operator(op: Binary) -> &'static str {
    match op {
        Binary::Add => "+", Binary::Sub => "-", Binary::Mul => "*", Binary::Div => "/", Binary::Rem => "%",
        Binary::Lt => "<", Binary::Le => "<=", Binary::Gt => ">", _ => ">=",
    }
}

impl Elab<'_, '_> {
    pub(super) fn predecessor(&mut self, x: E, d: usize) -> Result<(E, E)> {
        let motive = self.a.put(Lam(E::NAT, E::NAT))?;
        let z = self.a.put(Zero)?;
        let pred = self.a.put(Var(1))?;
        let step = self.a.put(Lam(E::NAT, pred))?;
        let step = self.a.put(Lam(E::NAT, step))?;
        let term = self.a.put(ElimNat(motive, z, step, x))?;
        Ok((self.a.whnf(self.module, term, d)?, E::NAT))
    }

    pub(super) fn arithmetic_field(&mut self, carrier: E, field: &str) -> Result<Option<(E, E)>> {
        // Rat's canonical dictionary uses rSame. Keep its operation heads
        // visible to the setoid producers, without changing the meaning of ==.
        if let Global(id, _) = self.a.get(carrier)
            && self.module.known("Rat") == Some(id)
            && self.module.known("rationalCommRing").is_some()
        {
            let name = match field {
                "le" => "rLe", "lt" => "rLt", "neg" => "rneg", "sub" => "rsub",
                "add" => "radd", "mul" => "rmul", "one" => "rone", "zero" => "rzero",
                _ => return Ok(None),
            };
            if let Some(op) = self.module.known(name) {
                return self.global(op, None).map(Some);
            }
        }
        self.algebra_op(carrier, field)
    }

    // Designations take precedence. Otherwise the first nonliteral operand
    // determines the dictionary, including when the dictionary is a binder.
    pub(super) fn algebra_binary(&mut self, op: Binary, a: Index, b: Index, d: usize)
        -> Result<(E, E)>
    {
        let (x, y, carrier) = self.operands(a, b, d)?;
        let (field, slot) = match op {
            Binary::Add => ("add", 0),
            Binary::Mul => ("mul", 1),
            Binary::Le | Binary::Ge => ("le", 2),
            Binary::Lt | Binary::Gt => ("lt", 3),
            Binary::Sub => ("sub", 4),
            Binary::Div => ("/", 5),
            _ => ("%", 5),
        };
        let carrier = self.a.zonk(carrier)?;
        let (x, y) = if matches!(op, Binary::Gt | Binary::Ge) { (y, x) } else { (x, y) };
        // Preserve the exact operation heads installed by omega and NatOrder.
        let f = if carrier == E::NAT && slot < 4 && let Some(ops) = self.module.operations() {
            self.a.put(Global(ops[slot], 0))?
        } else if carrier == E::NAT && op == Binary::Sub
            && matches!(self.ast[b].kind, X::Nat(n) if self.ast[n] == "1")
        {
            return self.predecessor(x, d);
        } else if carrier == E::NAT && op == Binary::Sub && let Some(sub) = self.module.known("sub") {
            self.a.put(Global(sub, 0))?
        } else {
            if carrier != E::NAT && let Some(term) = self.declared_binary(op, x, y, carrier)? { return Ok(term) }
            let found = if slot < 5 { self.arithmetic_field(carrier, field)? } else { None };
            let Some((f, _)) = found else {
                return Err(self.meaningless(fmt_operator(op), carrier))
            };
            f
        };
        let ty = if matches!(slot, 2 | 3) { self.a.put(Sort(0))? } else { carrier };
        Ok((self.a.apply(f, &[x, y])?, ty))
    }
}
