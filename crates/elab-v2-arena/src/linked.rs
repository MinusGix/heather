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

/// How a table row says that only its own module has the operator.
const PRIVATE: &str = "priv ";

// The parser turns these into calls headed by the symbol.
pub(super) const BIT_OPERATORS: [&str; 5] = ["&", "|", "⊕", "<<", ">>"];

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

    /// Keep the operators and the instances that `known` accepts. A module is
    /// replayed beside others that may have given `+` a meaning it never saw.
    pub fn scope_operators(&mut self, known: impl Fn(u32) -> bool) {
        self.unlinked = self.links.iter().filter(|(_, (class, _))| !known(*class)).map(|(op, _)| op.clone()).collect();
        self.unknown = self.operator_classes.iter().copied().chain(self.notations.iter().map(|n| n.1)).chain(self.instances.ids())
            .filter(|&id| !known(id)).collect();
    }

    /// Whether the source here can use an instance or an operator of this
    /// declaration. What is private serves only the module that declares it.
    pub(super) fn knows(&self, id: u32) -> bool {
        !self.unknown.contains(&id) && (!self.private.contains(&id) || self.names.own(id))
    }

    /// The module that keeps a declaration for itself.
    pub(super) fn keeper(&self, id: u32) -> Option<&str> {
        if self.private.contains(&id) && !self.names.own(id) { self.origin(id) } else { None }
    }

    /// The operator that a row is about, unless the row is for another table.
    /// The flag says that importers don't get it.
    pub fn linked_operator(row: &DesignationRow) -> Option<(&str, bool)> {
        if Self::declares(row) { return None }
        Some(row.op.strip_prefix(PRIVATE).map_or((&row.op, false), |op| (op, true)))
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
                .or_insert_with(|| self.nat_head_name(id).unwrap_or_else(|| self.global_name(id))).clone(),
            instance::Head::Fst(id) => format!(".0:{}", self.head_name(instance::Head::Global(id))),
            instance::Head::Nat => "Nat".into(),
            instance::Head::Literal(n) => n.to_string(),
            instance::Head::Any => "_".into(),
        }
    }

    pub(super) fn nat_head_name(&self, id: u32) -> Option<String> {
        let base = self.tactics.as_ref()?.omega.as_ref()?.add;
        let offset = id.checked_sub(base)?;
        ((offset as usize) < heather_k1_nat::BLOCK_LEN).then(|| format!("#nat/{offset}"))
    }

    pub(super) fn register_entry(&mut self, ast: &s::Ast<'_>, root: s::DeclId, table: s::Name, path: &[s::Name]) -> Result<()> {
        let before = self.delta.entries.len();
        self.register_here(ast, table, path)?;
        // Importers don't get to know of what is private.
        if Self::modifier(ast, root) == Some("priv") || self.delta.entries[before..].iter().any(|row| self.private.contains(&row.decl_id)) {
            self.delta.entries.truncate(before);
        }
        Ok(())
    }

    fn register_here(&mut self, ast: &s::Ast<'_>, table: s::Name, path: &[s::Name]) -> Result<()> {
        let target = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        if registry::LAWS.contains(&ast[table.kind]) { return self.register_law(ast, path, ast[table.kind], &target) }
        let id = self.resolve_global(&target, "unknown register target")?;
        if self.record_info { self.push_path_global_info(ast, path, id); }
        self.db.get_mut().decl_type(id).map_err(|_| "untyped register target")?;
        let head = self.global_name(id);
        let name = ast[table.kind];
        if self.register_typed(name, &head, id)? { return Ok(()) }
        // A new table needs a reader first.
        match name {
            "native" => {
                let ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
                if let Some(i) = tactics::hidden_parameter(&ty) {
                    return Err(tactics::err(format!("the reader could never use `{target}`: nothing says what its parameter {} is. It is a proof, and its left side wants it in bars. Write the type of the parameter as `∥…∥`", i + 1)).at(table.span))
                }
            }
            "rule" | "resource_primitive" => {}
            "grind" => return Err(tactics::err(format!("`grind` can't use `{target}`. It takes an equation whose left side is a call of a definition")).at(table.span)),
            _ => {
                let laws: String = registry::LAWS.iter().map(|l| format!("`{l}`, ")).collect();
                return Err(tactics::err(format!("`register {name}` is not supported: nothing reads it. There are {laws}`omega`, `grind`, `native`, `resource_primitive` and `tactic`")).at(table.span))
            }
        }
        self.settled()?;
        match name {
            "rule" => self.registrations.optimizer.push(id),
            "resource_primitive" => {
                if !self.registrations.resource_primitive.contains(&id) {
                    self.registrations.resource_primitive.push(id);
                }
            }
            _ => self.registrations.native.push(id),
        }
        self.delta.entries.push(RegistryRow { table: name.to_owned(), payload_hash: sha::digest(head.as_bytes()), head, decl_id: id, priority: 0 });
        Ok(())
    }

    /// Remember that a `spec fn` is only for proofs, so that `read` makes no
    /// code of it. An import brings its own rows.
    pub(super) fn mark_spec(&mut self, ast: &s::Ast<'_>, root: s::DeclId) -> Result<()> {
        let s::Item::Fn(h, ..) = &ast[root].kind.item else { return Ok(()) };
        if Self::modifier(ast, root) != Some("spec") { return Ok(()) }
        let head = self.qualified(ast[h.name.kind]);
        let decl_id = self.resolve_global(&head, "expected the `spec fn`")?;
        self.registrations.spec.push(decl_id);
        self.delta.entries.push(RegistryRow { table: "spec".into(), payload_hash: sha::digest(head.as_bytes()), head: head.into(), decl_id, priority: 0 });
        Ok(())
    }

    /// Remember an `extern C fn` declaration and its C link symbol, so `read` lowers calls
    /// to `Code::call` against a `ForeignSpec`.
    pub(super) fn mark_extern_c(&mut self, head: &str, symbol: &str, decl_id: u32) {
        let row_head = format!("{head}\0{symbol}");
        let payload_hash = sha::digest(row_head.as_bytes());
        self.registrations.extern_c.insert(decl_id, symbol.to_owned());
        self.delta.entries.push(RegistryRow {
            table: "extern_c".into(),
            head: row_head,
            decl_id,
            priority: 0,
            payload_hash,
        });
    }

    pub(super) fn link(&mut self, ast: &s::Ast<'_>, root: s::DeclId, op: s::Name, path: &[s::Name]) -> Result<()> {
        let op = ast[op.kind];
        ensure(matches!(op, "+" | "-" | "*" | "/" | "%" | "<" | "<=" | "==" | "!" | "&&" | "||" | "≫" | "∘")
            || BIT_OPERATORS.contains(&op), "unsupported designation")?;
        ensure(path.len() >= 2, "expected Class::method")?;
        let (method, owner) = path.split_last().unwrap();
        let name = owner.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        let class = self.resolve_global(&name, "unknown designation class")?;
        let family = self.families.get(&class).ok_or("expected class dictionary")?;
        let method_name = method;
        let method = ast[method.kind];
        ensure(family.projections.iter().any(|f| f == method), "unknown designation method")?;
        if self.record_info {
            self.push_path_global_info(ast, owner, class);
            self.push_member_info(method_name.span, class);
        }
        let class_sym = self.global_name(class);
        let method_sym = format!("{class_sym}::{method}");
        ensure(self.links.get(op).is_none_or(|(c, m)| *c == class && m == method),
            "conflicting designation")?;
        self.settled()?;
        self.links.insert(op.into(), (class, method.into()));
        let hidden = Self::modifier(ast, root) == Some("priv") || self.private.contains(&class);
        self.delta.designations.push(DesignationRow { op: if hidden { format!("{PRIVATE}{op}") } else { op.into() }, class_sym, method_sym });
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
        self.positional((f, t), &args, &[], None, d)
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
}
