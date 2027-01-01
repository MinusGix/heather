//! Checked registrations use module-local IDs, relocated on sidecar import.
use super::*;
use registry::{LAWS, RegistryRow, RegistryView, TacticEntry};

#[derive(Clone, Default)]
pub(super) struct Entries {
    pub tactics: HashMap<String, (TacticEntry, u32)>,
    // Imported modules may register different tactics under one name.
    pub ambiguous: heather_k1::hash::HashSet<String>,
    pub rules: Vec<RegistryRow>,
    /// What `read` knows: a theorem for each form, and functions with native code.
    pub native: Vec<u32>,
    /// Lists of rules for the optimizer.
    pub optimizer: Vec<u32>,
    /// The functions that are only for proofs.
    pub spec: Vec<u32>,
    /// External C functions (`extern C fn`), mapping decl_id to C link symbol name.
    pub extern_c: HashMap<u32, String>,
    /// Explicitly trusted linear-resource leaf primitives (`register resource_primitive <fn>;`).
    pub resource_primitive: Vec<u32>,
    /// Theorems about terms that `omega` can use.
    pub facts: Vec<u32>,
    /// The rules of `rw` and `positivity`, each a theorem or a law of a class.
    laws: Vec<Law>,
    /// What `positivity` knows about its rules.
    pub signs: std::sync::OnceLock<std::sync::Arc<[tactics::SignRule]>>,
    /// The rules of `rw` by the function or relation that each is about.
    pub congruences: std::sync::OnceLock<std::sync::Arc<tactics::Congruences>>,
}

#[derive(Clone, PartialEq)]
struct Law {
    tactic: Box<str>,
    /// The theorem, or the class that has this law.
    id: u32,
    field: Option<Box<str>>,
}

impl Entries {
    fn insert(&mut self, row: &RegistryRow) -> Result<()> {
        (self.signs, self.congruences) = Default::default();
        if let Some((kind, target)) = row.tactic() {
            let name = target.rsplit("::").next().unwrap();
            let entry = (kind, row.decl_id);
            if self.ambiguous.contains(name) { return Ok(()) }
            if self.tactics.insert(name.into(), entry).is_some_and(|old| old != entry) {
                self.tactics.remove(name);
                self.ambiguous.insert(name.into());
            }
        } else if row.grind_rule().is_some() {
            if !self.rules.contains(row) { self.rules.push(row.clone()); }
        } else if row.table == "native" {
            if !self.native.contains(&row.decl_id) { self.native.push(row.decl_id); }
        } else if row.table == "rule" {
            if !self.optimizer.contains(&row.decl_id) { self.optimizer.push(row.decl_id); }
        } else if row.table == "spec" {
            if !self.spec.contains(&row.decl_id) { self.spec.push(row.decl_id); }
        } else if row.table == "resource_primitive" {
            if !self.resource_primitive.contains(&row.decl_id) { self.resource_primitive.push(row.decl_id); }
        } else if let Some((_, symbol)) = row.extern_c() {
            self.extern_c.insert(row.decl_id, symbol.to_owned());
        } else if let Some((_, field)) = row.law() {
            let law = Law { tactic: row.table.as_str().into(), id: row.decl_id, field: field.map(Into::into) };
            if !self.laws.contains(&law) { self.laws.push(law); }
        } else if row.fact().is_some() {
            if !self.facts.contains(&row.decl_id) { self.facts.push(row.decl_id); }
        } else {
            return Err("invalid registration".into());
        }
        Ok(())
    }
}

impl Module {
    /// Replace the replay scope with the exact deduplicated import view.
    pub fn import_registrations(&mut self, view: &RegistryView) -> std::result::Result<(), Error> {
        let mut entries = Entries::default();
        for row in view.table("tactic").iter().chain(view.table("GrindRule"))
            .chain(view.table("grind").iter().filter(|row| row.grind_rule().is_some())).chain(view.table("native")).chain(view.table("rule")).chain(view.table("spec")).chain(view.table("resource_primitive")).chain(view.table("extern_c")).chain(view.table("omega"))
            .chain(LAWS.iter().flat_map(|t| view.table(t))) {
            let target = row.tactic().map(|t| t.1).or_else(|| row.grind_rule().map(|r| r.lemma)).or_else(|| row.fact().map(|f| f.1))
                .or_else(|| row.law().map(|l| l.0)).or_else(|| row.extern_c().map(|e| e.0)).or_else(|| matches!(&*row.table, "native" | "rule" | "spec" | "resource_primitive").then_some(&*row.head));
            if !target.is_some_and(|s| self.has_name(s, row.decl_id)) {
                return Err("invalid registered target".into());
            }
            entries.insert(row).map_err(|e| *e)?;
        }
        self.registrations = entries;
        Ok(())
    }

    /// The rules that a tactic has here. A law of a class is the function that
    /// takes it out of an instance.
    pub(super) fn laws(&self, tactic: &str) -> Vec<u32> {
        self.registrations.laws.iter().filter(|l| *l.tactic == *tactic).filter_map(|l| match &l.field {
            None => Some(l.id),
            Some(name) => self.law_of(l.id, name),
        }).collect()
    }

    fn law_of(&self, class: u32, name: &str) -> Option<u32> {
        let at = self.families.get(&class).filter(|f| f.class)?.projections.iter().position(|p| p == name)?;
        Some(class + 2 + at as u32)
    }

    /// `register rw name;`, where the name can also be that of a law in a class.
    pub(super) fn register_law(&mut self, ast: &s::Ast<'_>, path: &[s::Name], tactic: &str, target: &str) -> Result<()> {
        let (decl_id, law, head, is_law_field) = match target.rsplit_once("::").and_then(|(class, law)| Some((self.lookup(class)?, law))) {
            Some((class, name)) if self.lookup(target).is_none() && let Some(law) = self.law_of(class, name) =>
                (class, law, format!("{}\0{name}", self.global_name(class)), true),
            _ => { let id = self.resolve_global(target, "unknown register target")?; (id, id, self.global_name(id), false) }
        };
        if self.record_info {
            if is_law_field && let Some((method, owner)) = path.split_last() {
                self.push_path_global_info(ast, owner, decl_id);
                self.push_member_info(method.span, decl_id);
            } else {
                self.push_path_global_info(ast, path, decl_id);
            }
        }
        let ty = self.db.borrow().export(self.db.borrow().decl_type(law)?)?;
        self.check_rule(tactic, target, &ty)?;
        self.settled()?;
        let row = RegistryRow { table: tactic.into(), payload_hash: sha::digest(head.as_bytes()), head, decl_id, priority: 0 };
        self.registrations.insert(&row)?;
        self.delta.entries.push(row);
        Ok(())
    }

    /// The standard reflection library predates explicit registration.
    /// Recognize its checked entry signature at the exporting boundary.
    pub fn register_bool_taut(&mut self) -> std::result::Result<(), Error> {
        let Some(id) = self.lookup("bool_taut") else { return Ok(()) };
        if self.registrations.tactics.contains_key("bool_taut") { return Ok(()) }
        let Ok(mut ty) = self.db.get_mut().decl_type(id).and_then(|t| self.db.get_mut().export(t)) else { return Ok(()) };
        for name in ["SnapInfo", "KitRefs", "BoolRefs", "NatMap"] {
            let k::Node::Pi(dom, tail) = &*ty else { return Ok(()) };
            if !tactics::constant(dom).is_some_and(|i| Some(i) == self.lookup(name)) { return Ok(()) }
            ty = tail.clone();
        }
        if tactics::constant(&ty).is_some_and(|i| Some(i) == self.lookup("TautResult")) {
            self.register_typed("tactic", "bool_taut", id).map_err(|e| *e)?;
        }
        Ok(())
    }

    pub(super) fn register_typed(&mut self, table: &str, name: &str, id: u32) -> Result<bool> {
        use k::Node as N;
        let group = table.strip_prefix("grind_");
        if table == "omega" {
            let ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
            let head = format!("{}\0{name}", tactics::facts::triggers(self, id, &ty)?.join(" "));
            let payload_hash = sha::digest(head.as_bytes());
            let row = RegistryRow { table: table.into(), head, decl_id: id, priority: 0, payload_hash };
            self.registrations.insert(&row)?;
            self.delta.entries.push(row);
            return Ok(true)
        }
        if !matches!(table, "tactic" | "GrindRule" | "grind") && group.is_none() {
            return Ok(false)
        }
        let mut ty = self.db.borrow().export(self.db.borrow().decl_type(id)?)?;
        let mut arity = 0;
        while let N::Pi(_, body) = &*ty {
            ty = body.clone();
            arity += 1;
        }
        let (table, head) = if table == "tactic" {
            let result = tactics::constant(&ty).map(|i| self.global_name(i));
            let tag = match result.as_deref() {
                Some("TautResult") if arity == 4 && name == "bool_taut" => "bool",
                Some("Tac") if arity == 0 && matches!(ty.spine().1.as_slice(), [arg]
                    if tactics::constant(arg).is_some_and(|i|
                        ["Expr", "Bool"].iter().any(|name| self.lookup(name) == Some(i)))) => "program",
                _ if matches!(*ty, N::Id(..)) => "lemma",
                _ => return Err("expected tactic program or equality lemma".into()),
            };
            ("tactic", format!("{tag}\0{name}"))
        } else {
            let N::Id(_, lhs, _) = &*ty else {
                if table == "grind" { return Ok(false) }
                return Err("expected equality rule".into());
            };
            let Some(trigger) = tactics::constant(lhs) else {
                if table == "grind" { return Ok(false) }
                return Err("expected constant-headed trigger".into());
            };
            let trigger = self.global_name(trigger);
            let group = group.unwrap_or("default");
            let table = if table == "grind" { "grind" } else { "GrindRule" };
            (table, format!("{group}\0{trigger}\0{name}"))
        };
        let payload_hash = sha::digest(head.as_bytes());
        let row = RegistryRow { table: table.into(), head, decl_id: id, priority: 0, payload_hash };
        self.settled()?;
        // A registration in this module replaces imported ones.
        if let Some((_, target)) = row.tactic() {
            let name = target.rsplit("::").next().unwrap();
            self.registrations.ambiguous.remove(name);
            if self.registrations.tactics.get(name).is_some_and(|e| !self.names.own(e.1)) {
                self.registrations.tactics.remove(name);
            }
        }
        self.registrations.insert(&row)?;
        self.delta.entries.push(row);
        Ok(true)
    }
}
