//! Registry directives publish metadata only. A linked operator is an
//! ordinary projection from a deferred dictionary goal.
use super::*;
use registry::{DesignationRow, RegistryRow};

impl Module {
    pub fn registry_delta(&self) -> &RegistryDelta { &self.delta }
    pub fn registry_reads(&self) -> RegistryReads { self.reads.borrow().clone() }

    /// Begin a new export boundary without dropping the imported scope.
    pub fn take_registry(&mut self) -> (RegistryDelta, RegistryReads) {
        (std::mem::take(&mut self.delta), self.reads.take())
    }

    fn global_name(&self, id: u32) -> String {
        if let Some((key, _)) = self.names.short.iter().find(|(_, v)| **v == id) {
            return std::str::from_utf8(&key[..key[11] as usize]).unwrap().to_owned();
        }
        self.names.long.iter().find(|(_, v)| **v == id)
            .map_or_else(|| format!("#{id}"), |(name, _)| name.to_string())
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
        let id = self.lookup(&target).ok_or("unknown register target")?;
        self.db.decl_type(id).map_err(|_| "untyped register target")?;
        let head = self.global_name(id);
        let table = ast[table.kind].to_owned();
        let payload_hash = sha::digest(head.as_bytes());
        self.delta.entries.push(RegistryRow { table, head, decl_id: id, priority: 0, payload_hash });
        Ok(())
    }

    pub(super) fn link(&mut self, ast: &s::Ast<'_>, op: s::Name, path: &[s::Name]) -> Result<()> {
        let op = ast[op.kind];
        ensure(matches!(op, "+" | "-" | "*" | "<" | "<=" | "=="), "unsupported designation")?;
        ensure(path.len() >= 2, "expected Class::method")?;
        let (method, owner) = path.split_last().unwrap();
        let name = owner.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        let class = self.lookup(&name).ok_or("unknown designation class")?;
        let family = self.families.get(&class).ok_or("expected class dictionary")?;
        let method = ast[method.kind];
        ensure(family.projections.iter().any(|f| f == method), "unknown designation method")?;
        let class_sym = self.global_name(class);
        let method_sym = format!("{class_sym}::{method}");
        ensure(self.links.get(op).is_none_or(|(c, m)| *c == class && m == method),
            "conflicting designation")?;
        self.links.insert(op.into(), (class, method.into()));
        self.delta.designations.push(DesignationRow { op: op.into(), class_sym, method_sym });
        Ok(())
    }

    pub(super) fn designated(&self, op: &Binary) -> Option<(u32, &str)> {
        let symbol = match op {
            Binary::Add => "+", Binary::Sub => "-", Binary::Mul => "*",
            Binary::Lt => "<", Binary::Le => "<=", Binary::Eq => "==",
            _ => return None,
        };
        self.links.get(symbol).map(|(id, name)| (*id, name.as_str()))
    }
}

impl Elab<'_, '_> {
    pub(super) fn linked_call(&mut self, class: u32, method: &str, operands: [Index; 2], d: usize)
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
