//! Source names over globally numbered declarations.
//!
//! A declaration's identity is its slot. Each slot belongs to the module that
//! declared it, so two modules can use the same name. A name resolves to the
//! current module's own declaration, then to the only imported one. When
//! several imported modules supply it, using it is an error and the full
//! module path (`std::num::bounded::fits`) selects one.
use super::*;
use std::sync::Arc;

/// How the importing module sees a slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Access {
    Open,
    /// Not selected or not forwarded. Only its full module path reaches it.
    Unselected,
    Private,
    /// Open, but this module declares the same name.
    Shadowed,
}

pub(crate) type InlineName = [u8; 24];

// Keep common global names inline to offset the cost of retaining Def
// roots for conversion. The length byte distinguishes all byte strings.
#[derive(Clone, Default)]
pub(super) struct Names {
    pub demand: Option<hydration::Demand>,
    // The module that is speaking, unless it is the last one in `origins`.
    current: Option<Box<str>>,
    short: HashMap<InlineName, u32>,
    long: HashMap<Box<str>, u32>,
    // Open names with several imported origins, sorted by slot.
    clashes: HashMap<Box<str>, Vec<u32>>,
    hidden: HashMap<Box<str>, Vec<(u32, Access)>>,
    // First slot of each run of declarations from one module.
    origins: Vec<(u32, Box<str>)>,
    /// All that an imported module rests on.
    behind: Arc<HashMap<String, Arc<[String]>>>,
}

impl Names {
    pub fn inline(name: &str) -> Option<InlineName> {
        let mut key = [0; 24];
        if name.len() >= key.len() {
            return None;
        }
        key[..name.len()].copy_from_slice(name.as_bytes());
        key[23] = name.len() as u8;
        Some(key)
    }

    pub fn spelling(key: &InlineName) -> &str {
        std::str::from_utf8(&key[..key[23] as usize]).unwrap()
    }

    pub fn reserve(&mut self, n: usize) { self.short.reserve(n) }

    pub(super) fn peek(&self, name: &str) -> Option<u32> {
        match Self::inline(name) {
            Some(key) => self.short.get(&key),
            None => self.long.get(name),
        }.copied()
    }

    pub fn get(&self, name: &str) -> Option<u32> {
        let found = self.peek(name);
        if let Some(d) = &self.demand { d.name(name) }
        found
    }

    fn put(&mut self, name: &str, id: u32) -> Option<u32> {
        match Self::inline(name) {
            Some(key) => self.short.insert(key, id),
            None => self.long.insert(name.into(), id),
        }
    }

    fn clash(&self, name: &str) -> &[u32] {
        if self.clashes.is_empty() { return &[] }
        self.clashes.get(name).map_or(&[], Vec::as_slice)
    }

    fn hide(&mut self, name: &str, id: u32, access: Access) {
        if let Some(v) = self.hidden.get_mut(name) {
            v.push((id, access));
        } else {
            self.hidden.insert(name.into(), vec![(id, access)]);
        }
    }

    pub fn origin(&self, id: u32) -> Option<&str> {
        let end = self.origins.partition_point(|&(first, _)| first <= id);
        self.origins[..end].last().map(|(_, name)| &**name)
    }

    /// Without module boundaries every slot belongs to one flat module.
    pub fn own(&self, id: u32) -> bool {
        self.current().is_none_or(|current| self.origin(id) == Some(current))
    }

    fn current(&self) -> Option<&str> { self.current.as_ref().or(self.origins.last().map(|(_, name)| name)).map(|name| &**name) }

    /// How old a module is. It is younger than all that it rests on, and apart
    /// from that the order of imports has no influence.
    pub fn age<'a>(&self, module: &'a str) -> (usize, &'a str) {
        if self.current() == Some(module) { return (usize::MAX, module) }
        let known = self.behind.get(module).map(|all| all.len());
        (known.or_else(|| self.origins.iter().position(|(_, name)| **name == *module)).unwrap_or(usize::MAX), module)
    }

    /// Whether whoever imports one of these has the other too. What this module
    /// imports isn't tied to it: another import would change that.
    pub fn brings(&self, modules: &[&str], other: &str) -> bool {
        modules.iter().any(|m| *m == other || self.behind.get(*m).is_some_and(|all| all.iter().any(|name| name == other)))
    }

    /// A local declaration takes precedence over any import of that name.
    pub fn insert(&mut self, name: &str, id: u32) {
        if let Some(access) = self.demand.as_ref().and_then(|d| d.access(id)) {
            match access {
                Access::Open => self.admit(name, id),
                other => self.hide(name, id, other),
            }
            return
        }
        if let Some(old) = self.put(name, id) { self.hide(name, old, Access::Shadowed) }
        if !self.clashes.is_empty() && let Some(ids) = self.clashes.remove(name) {
            for old in ids { self.hide(name, old, Access::Shadowed) }
        }
    }

    // Reopen one slot under the current module's precedence.
    fn admit(&mut self, name: &str, id: u32) {
        if !self.clashes.is_empty() && self.clashes.contains_key(name) {
            if self.own(id) { self.insert(name, id); return }
            let ids = self.clashes.get_mut(name).unwrap();
            ids.push(id);
            ids.sort_unstable();
            return
        }
        if let Some(key) = Self::inline(name) {
            use std::collections::hash_map::Entry;
            let (old, own_old, own_id) = match self.short.entry(key) {
                Entry::Vacant(v) => { v.insert(id); return }
                Entry::Occupied(o) => {
                    let old = *o.get();
                    (old, self.own(old), self.own(id))
                }
            };
            match (own_old, own_id) {
                (true, false) => self.hide(name, id, Access::Shadowed),
                (false, true) => { self.short.insert(key, id); self.hide(name, old, Access::Shadowed) }
                _ => {
                    self.short.remove(&key);
                    self.clashes.insert(name.into(), vec![old.min(id), old.max(id)]);
                }
            }
            return
        }
        let Some(old) = self.long.get(name).copied() else {
            self.long.insert(name.into(), id);
            return
        };
        match (self.own(old), self.own(id)) {
            (true, false) => self.hide(name, id, Access::Shadowed),
            (false, true) => { self.long.insert(name.into(), id); self.hide(name, old, Access::Shadowed) }
            _ => {
                self.long.remove(name);
                self.clashes.insert(name.into(), vec![old.min(id), old.max(id)]);
            }
        }
    }

    fn rescope(&mut self, access: impl Fn(u32) -> Access) {
        let mut moved = Vec::new();
        self.short.retain(|key, id| {
            let keep = access(*id) == Access::Open;
            if !keep { moved.push((Self::spelling(key).into(), *id)) }
            keep
        });
        self.long.retain(|key, id| {
            let keep = access(*id) == Access::Open;
            if !keep { moved.push((key.clone(), *id)) }
            keep
        });
        for (name, ids) in std::mem::take(&mut self.clashes) {
            moved.extend(ids.into_iter().map(|id| (name.clone(), id)));
        }
        for (name, ids) in std::mem::take(&mut self.hidden) {
            moved.extend(ids.into_iter().map(|(id, _)| (name.clone(), id)));
        }
        for (name, id) in moved {
            match access(id) {
                Access::Open => self.admit(&name, id),
                other => self.hide(&name, id, other),
            }
        }
    }

    pub fn expect(&mut self, module: &str, runs: Vec<(u32, String)>, demand: hydration::Demand) {
        self.origins = runs.into_iter().map(|(first, name)| (first, name.into())).collect();
        self.current = Some(module.into());
        self.demand = Some(demand);
    }

    /// The module that expects imports starts its own slots.
    pub fn begin(&mut self, first: u32) {
        if let Some(name) = self.current.take() { self.origins.push((first, name)) }
    }

    /// A declaration of another module, if it is loaded.
    pub fn imported(&self, home: &str, name: &str) -> Option<u32> {
        self.reachable(name).find(|&id| self.origin(id) == Some(home))
    }

    // Every slot with this name that the module may mention in some form.
    fn reachable(&self, name: &str) -> impl Iterator<Item = u32> {
        self.peek(name).into_iter().chain(self.clash(name).iter().copied())
            .chain(self.hidden.get(name).into_iter().flatten()
                .filter(|h| h.1 != Access::Private).map(|h| h.0))
    }

    // `std::num::bounded::fits` names one module's declaration directly.
    fn qualified(&self, path: &str) -> Option<u32> {
        if !path.contains("::") { return None }
        self.origins.iter().find_map(|(_, module)| {
            let name = path.strip_prefix(&**module)?.strip_prefix("::")?;
            self.reachable(name).find(|&id| self.origin(id) == Some(module))
        })
    }

    pub fn name(&self, id: u32) -> Option<&str> {
        self.short.iter().find(|(_, v)| **v == id).map(|(key, _)| Self::spelling(key))
            .or_else(|| self.long.iter().find(|(_, v)| **v == id).map(|(name, _)| &**name))
            .or_else(|| self.clashes.iter().find(|(_, v)| v.contains(&id)).map(|(name, _)| &**name))
            .or_else(|| self.hidden.iter().find(|(_, v)| v.iter().any(|h| h.0 == id)).map(|(name, _)| &**name))
    }
}

enum Found { One(u32), Many, Absent }

impl Module {
    /// Start (or resume) a module's declarations. Earlier slots from other
    /// modules become imports, which this module's names may shadow.
    pub fn enter(&mut self, module: &str) {
        if self.names.origins.last().is_none_or(|(_, name)| **name != *module) {
            self.names.origins.push((self.count as u32, module.into()));
        }
    }

    /// Say what each import rests on. Of two instances that are the same, the
    /// one from the older module is taken.
    pub fn rest_on(&mut self, behind: Arc<HashMap<String, Arc<[String]>>>) { self.names.behind = behind; }

    /// The module that declared a slot.
    pub fn origin(&self, id: u32) -> Option<&str> { self.names.origin(id) }

    /// Switch source lookup between import scopes without moving kernel slots.
    pub fn import_scope(&mut self, access: impl Fn(u32) -> Access) { self.names.rescope(access) }

    // Only the current module's own names collide with a new declaration.
    pub(super) fn declared(&self, name: &str) -> bool {
        self.names.peek(name).is_some_and(|id| self.names.own(id))
    }

    pub(super) fn fresh(&self, name: &str) -> Result<()> {
        if self.declared(name) { return Err(tactics::err(format!("`{name}` is already declared in this module"))) }
        // These have slots of their own, though only the syntax for them finds them.
        let Some((owner, part)) = name.rsplit_once("::") else { return Ok(()) };
        let Some(family) = self.names.peek(owner).filter(|&id| self.names.own(id)).and_then(|id| self.families.get(&id)) else { return Ok(()) };
        if family.projections.iter().any(|p| p == part) {
            return Err(tactics::err(format!("`{owner}` has a field `{part}`, so nothing else can be called `{name}`")))
        }
        if part == if family.co { "corec" } else { "rec" } && !family.eta {
            return Err(tactics::err(format!("`{name}` is the recursion that comes with `{owner}`, so nothing else can have this name")))
        }
        Ok(())
    }

    /// The same for the parts that a type is about to get.
    pub(super) fn fresh_parts(&self, ast: &s::Ast<'_>, root: s::DeclId) -> Result<()> {
        let twice = |at: s::Name| Err(tactics::err(format!("every type has a `{0}` of its own already. Choose another name than `{0}`", ast[at.kind])).at(at.span));
        let (h, parts) = match &ast[root].kind.item {
            Item::Mutual(ids) => return ids.iter().try_for_each(|&id| self.fresh_parts(ast, id)),
            Item::Struct(h, _, fields) => {
                if let Some(f) = fields.iter().find(|f| ast[f.kind.name.kind] == "mk") { return twice(f.kind.name) }
                (h, nominal::parents(ast, h).iter().map(|p| p.0).chain(fields.iter().map(|f| f.kind.name.kind)).map(|n| ast[n]).collect())
            }
            Item::Coinductive(h, _, fields) => (h, fields.iter().map(|f| ast[f.kind.name.kind]).chain(["corec"]).collect()),
            Item::Inductive(h, _, cs) => {
                if let Some(c) = cs.iter().find(|c| ast[c.kind.name.kind] == "rec" && ast.shares_name(c.kind.name)) { return twice(c.kind.name) }
                (h, vec!["rec"])
            }
            _ => return Ok(()),
        };
        let owner = self.qualified(ast[h.name.kind]);
        match parts.into_iter().find(|part| self.declared(&format!("{owner}::{part}"))) {
            Some(part) => Err(tactics::err(format!("`{owner}::{part}` is already declared in this module, and `{owner}` would have a part with that name")).at(h.name.span)),
            None => Ok(()),
        }
    }

    fn find(&self, name: &str) -> Found {
        match self.names.get(name) {
            Some(id) => Found::One(id),
            None if self.names.clash(name).is_empty() => Found::Absent,
            None => Found::Many,
        }
    }

    /// Whether this module would have declared the name, if that hadn't failed.
    fn left_out(&self, name: &str) -> bool { !self.declared(name) && self.missing.has_name(name) }

    // Search enclosing namespaces from the inside out. An ambiguous inner
    // name must not fall through to an unrelated outer declaration.
    fn search(&self, name: &str) -> (Found, Cow<'_, str>) {
        // ASCII operator symbols (e.g. `&`, `<<`, `:`) cannot be declared as
        // namespace-qualified identifiers; avoid polluting `asked` with `Scope::&`.
        let can_scope = name.bytes().next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_' || b >= 0x80);
        if can_scope {
            let mut scope = self.scope.as_str();
            while let Some(parent) = scope.strip_suffix("::") {
                let key = format!("{scope}{name}");
                let found = self.find(&key);
                if self.left_out(&key) { return (Found::Absent, key.into()) }
                if !matches!(found, Found::Absent) { return (found, key.into()) }
                scope = parent.rfind("::").map_or("", |i| &parent[..i + 2]);
            }
        }
        (if self.left_out(name) { Found::Absent } else { self.find(name) }, Cow::Owned(name.to_owned()))
    }

    /// Whether a name will mean `own`, once that is declared. It is the full
    /// name of a declaration in the scope that is open now.
    pub(super) fn will_mean(&self, name: &str, own: &str) -> bool {
        if !own.ends_with(name) { return false }
        let mut scope = self.scope.as_str();
        loop {
            let key = format!("{scope}{name}");
            if key == own { return true }
            let Some(parent) = scope.strip_suffix("::") else { return false };
            if !matches!(self.find(&key), Found::Absent) { return false }
            scope = parent.rfind("::").map_or("", |i| &parent[..i + 2]);
        }
    }

    /// The type that a constructor builds.
    pub(super) fn built_by(&self, id: u32) -> Option<u32> {
        let end = self.constructors.partition_point(|&(first, _)| first <= id);
        self.constructors[..end].last().map(|&(_, owner)| owner).filter(|owner| self.families[owner].has_constructor(id))
    }

    pub fn lookup(&self, name: &str) -> Option<u32> {
        if let Some(target) = self.generating && let Some(id) = self.means_here(target, name) { return Some(id) }
        match self.search(name).0 {
            Found::One(id) => Some(id),
            Found::Many => None,
            Found::Absent => self.names.qualified(name).or_else(|| self.type_with_sign(name)),
        }
    }

    /// Look up an already-canonical or module-qualified name without prepending
    /// enclosing `namespace` scopes.
    pub(super) fn lookup_unscoped(&self, name: &str) -> Option<u32> {
        if let Some(target) = self.generating && let Some(id) = self.means_here(target, name) { return Some(id) }
        if self.left_out(name) { return None }
        match self.find(name) {
            Found::One(id) => Some(id),
            Found::Many => None,
            Found::Absent => self.names.qualified(name).or_else(|| self.type_with_sign(name)),
        }
    }

    /// Explain why a name with visible candidates did not resolve. An owner
    /// can be ambiguous too, as in `Word::zero`.
    pub(super) fn ambiguity(&self, path: &str) -> Option<Box<Error>> {
        let mut name = path;
        loop {
            if let (Found::Many, key) = self.search(name) {
                let homes: Vec<_> = self.names.clash(&key).iter()
                    .map(|&id| self.origin(id).unwrap_or("?")).collect();
                let list = homes.iter().map(|m| format!("`{m}`")).collect::<Vec<_>>().join(" and ");
                let home = homes[0];
                return Some(tactics::err(format!("`{name}` is ambiguous: declared by {list}. Write \
                    `{home}::{key}`, or choose one with `import {home}::{{{key}}};`")));
            }
            name = &name[..name.rfind("::")?];
        }
    }

    pub(super) fn resolve_global(&self, name: &str, missing: &'static str) -> Result<u32> {
        self.lookup(name).ok_or_else(|| self.ambiguity(name).unwrap_or_else(|| missing.into()))
    }

    /// Tactics recognize the library's own carriers and lemmas. Prefer the
    /// earliest declaration, so a client's `Int` or `add` cannot displace it.
    pub(super) fn known(&self, name: &str) -> Option<u32> {
        let found = self.lookup_unscoped(name);
        if self.names.clashes.is_empty() && self.names.hidden.is_empty() { return found }
        self.names.clash(name).iter().copied()
            .chain(self.names.hidden.get(name).into_iter().flatten()
                .filter(|h| h.1 == Access::Shadowed).map(|h| h.0))
            .chain(found).min()
    }

    /// A declaration of one library module, whether or not its name is in
    /// scope. A program without module boundaries can declare it itself.
    pub(super) fn library(&self, home: &str, name: &str) -> Option<u32> {
        self.names.imported(home, name)
            .or_else(|| self.names.get(name).filter(|&id| self.origin(id).is_none()))
    }

    /// Whether this slot is that declaration. Unlike [Self::library] it asks no import for
    /// anything, so it can be used while those are loaded.
    pub(super) fn is_library(&self, id: u32, home: &str, name: &str) -> bool {
        self.names.imported(home, name) == Some(id) || self.names.peek(name) == Some(id) && self.origin(id).is_none()
    }

    /// Whether the source spelling can refer to this slot, given a type that
    /// already determines which declaration is meant.
    pub(super) fn denotes(&self, name: &str, id: u32) -> bool {
        self.lookup(name) == Some(id) || self.names.clash(name).contains(&id)
    }

    pub(super) fn has_name(&self, name: &str, id: u32) -> bool {
        self.names.peek(name) == Some(id) || self.names.clash(name).contains(&id)
            || self.names.hidden.get(name).is_some_and(|v| v.iter().any(|h| h.0 == id))
    }

    // Methods are declared under the type's name. With several types of that
    // name, use the ones declared beside this type.
    pub(super) fn method(&self, owner: Option<u32>, key: &str) -> Option<u32> {
        if self.left_out(key) { return None }
        if let Some(home) = owner.and_then(|id| self.origin(id))
            && (!self.names.clashes.is_empty() || !self.names.hidden.is_empty())
            && let Some(id) = self.names.reachable(key).find(|&id| self.origin(id) == Some(home))
            && self.names.peek(key) != Some(id)
        {
            return Some(id)
        }
        self.names.get(key).or_else(|| self.lookup(key))
    }

    /// The record and the position of the field that a projection gives.
    pub(super) fn projection(&self, id: u32) -> Option<(u32, usize)> {
        let &(family, _) = self.observations.get(&id)?;
        // A record has its constructor before the projections.
        Some((family, (id - family - if self.families[&family].co { 1 } else { 2 }) as usize))
    }

    /// The name that a stored module has for this slot.
    pub(super) fn global_name(&self, id: u32) -> String {
        if let Some(name) = self.names.name(id) { return name.to_owned() }
        // Projections and recursors are written in other ways, so no scope has them.
        let part = if let Some((family, field)) = self.projection(id) {
            let family = &self.families[&family];
            Some((family, family.projections[field].as_str()))
        } else {
            self.recursors.get(&id).map(|of| &self.families[of]).map(|family| (family, if family.co { "corec" } else { "rec" }))
        };
        part.map_or_else(|| format!("#{id}"), |(family, name)| format!("{}::{name}", family.owner))
    }

    /// The shortest spelling that resolves to this slot here.
    pub(super) fn display_name(&self, id: u32) -> Option<String> {
        let name = self.names.name(id)?;
        if self.names.peek(name) == Some(id) { return Some(name.to_owned()) }
        Some(self.origin(id).map_or_else(|| name.to_owned(), |module| format!("{module}::{name}")))
    }

    /// The source name declared for a slot, if it has one.
    pub fn declared_name(&self, id: u32) -> Option<&str> { self.names.name(id) }

    /// Every slot's declared name, indexed by slot id.
    pub fn declared_names(&self) -> Vec<Option<&str>> {
        let mut out: Vec<Option<&str>> = vec![None; self.count];
        for (key, &id) in &self.names.short {
            if let Some(slot) = out.get_mut(id as usize) { *slot = Some(Names::spelling(key)); }
        }
        for (name, &id) in &self.names.long {
            if let Some(slot) = out.get_mut(id as usize) { *slot = Some(name); }
        }
        for (name, ids) in &self.names.clashes {
            for &id in ids {
                if let Some(slot) = out.get_mut(id as usize) { *slot = Some(name); }
            }
        }
        for (name, ids) in &self.names.hidden {
            for &(id, _) in ids {
                if let Some(slot) = out.get_mut(id as usize) { *slot = Some(name); }
            }
        }
        out
    }

    /// Whether a slot was declared `priv`.
    pub fn is_private(&self, id: u32) -> bool { self.private.contains(&id) }

    /// Constructor slots of an inductive, struct, or class type, if `id` is one.
    pub fn family_ctors(&self, id: u32) -> Option<std::ops::Range<u32>> {
        let f = self.families.get(&id).filter(|f| !f.co)?;
        Some(f.first_ctor..f.first_ctor + f.ctors.len() as u32)
    }

    /// The name of a proof theorem lifted out of a definition, if `id` is one.
    pub fn lifted_name(&self, id: u32) -> Option<&str> {
        self.names.name(id).filter(|n| n.contains("#proof/"))
    }

    /// Whether a global has this name, seen from here. Printing asks this, so
    /// unlike a lookup it doesn't make a driver load anything.
    pub(super) fn is_taken(&self, name: &str) -> bool { self.names.peek(name).is_some() || !self.names.clash(name).is_empty() }

    /// How to write the name of a slot here: as it is, unless a local, a nearer
    /// declaration or another import has that name.
    pub(super) fn spelling(&self, id: u32, name: &str, hidden: bool) -> String {
        let mut scope = self.scope.as_str();
        let found = loop {
            let key = format!("{scope}{name}");
            if self.is_taken(&key) { break self.names.peek(&key) }
            let Some(outer) = scope.strip_suffix("::") else { break None };
            scope = &outer[..outer.rfind("::").map_or(0, |i| i + 2)];
        };
        match self.origin(id) {
            Some(module) if hidden || found != Some(id) => format!("{module}::{name}"),
            _ => name.to_owned(),
        }
    }

    /// Say which declarations a rejected name could have meant.
    pub(super) fn withheld(&self, name: &str) -> Option<Box<Error>> {
        if primitive::is_builtin(name) { return None }
        let entries = self.names.hidden.get(name)?;
        let mut message = format!("name `{name}` is private or not exported");
        if let Some(&(id, _)) = entries.iter().find(|h| h.1 != Access::Private)
            && let Some(module) = self.origin(id) {
            message.push_str(&format!(" here. Its full path is `{module}::{name}`"));
        }
        Some(tactics::err(message))
    }
}
