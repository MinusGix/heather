//! Before/after workspace name-resolution model for collision & shadowing checks
//! (adapted from `crates/syntax-v2/examples/rename.rs`).
use crate::DeclKind;
use crate::workspace::{FileEntry, WorkspaceSnapshot, qualifier_of};
use heather_syntax_v2::{Ast, DeclId, Expr, Item, Name, Pattern, Span, Stmt, Surface};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Found {
    One(usize),
    Many,
    Absent,
}

#[derive(Clone, Debug)]
struct SymEntry {
    old_name: String,
    owner: Option<String>,
    private: bool,
}

/// Resolved module-level name visibility across the workspace, either before or
/// after a set of renames.
pub struct ScopeView {
    modules: Vec<String>,
    mod_index: HashMap<String, usize>,
    /// Current name (old or new) of each symbol ID.
    names: Vec<String>,
    /// Owning module index for each symbol ID.
    owners: Vec<usize>,
    /// Owning type for constructor/field/generated-member symbol IDs (if any).
    member_owners: Vec<Option<String>>,
    /// Name -> all symbol IDs with that name.
    named: HashMap<String, Vec<usize>>,
    /// Full `module::name` -> symbol ID.
    full_paths: HashMap<String, usize>,
    /// Module index -> selectively imported symbol IDs.
    chosen: Vec<BTreeSet<usize>>,
    /// Module index -> openly imported symbol IDs.
    open: Vec<BTreeSet<usize>>,
    /// `(module, old_name)` -> symbol ID.
    key_to_id: HashMap<(String, String), usize>,
    /// Duplicate declarations detected within a single module.
    pub duplicate_decls: Vec<(String, String, String, String)>,
}

impl ScopeView {
    /// Build a visibility view across all files loaded in `snapshot`.
    /// `renames` maps `(module, old_qualified_name) -> new_qualified_name`.
    pub fn build(
        snapshot: &WorkspaceSnapshot,
        renames: &BTreeMap<(String, String), String>,
        after: bool,
    ) -> Self {
        let entries: Vec<&FileEntry> = snapshot.all_files().collect();
        let modules: Vec<String> = entries.iter().map(|e| e.module.clone()).collect();
        let mod_index: HashMap<String, usize> = modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.clone(), i))
            .collect();

        let mut syms: Vec<SymEntry> = Vec::new();
        let mut first: Vec<usize> = Vec::with_capacity(entries.len());
        let mut names = Vec::new();
        let mut owners = Vec::new();
        let mut named: HashMap<String, Vec<usize>> = HashMap::new();
        let mut full_paths: HashMap<String, usize> = HashMap::new();
        let mut key_to_id: HashMap<(String, String), usize> = HashMap::new();
        let mut duplicate_decls = Vec::new();

        for (mod_i, entry) in entries.iter().enumerate() {
            first.push(syms.len());
            let mut per_mod_raw: Vec<(String, Option<String>, bool)> = Vec::new();
            for d in &entry.decls {
                match d.kind {
                    DeclKind::Struct | DeclKind::Class => {
                        per_mod_raw.push((d.qualified.clone(), None, d.private));
                        per_mod_raw.push((format!("{}::mk", d.qualified), Some(d.qualified.clone()), d.private));
                    }
                    DeclKind::Coinductive => {
                        per_mod_raw.push((d.qualified.clone(), None, d.private));
                        per_mod_raw.push((format!("{}::corec", d.qualified), Some(d.qualified.clone()), d.private));
                    }
                    DeclKind::Inductive => {
                        per_mod_raw.push((d.qualified.clone(), None, d.private));
                        per_mod_raw.push((format!("{}::rec", d.qualified), Some(d.qualified.clone()), d.private));
                    }
                    DeclKind::Constructor => {
                        per_mod_raw.push((d.qualified.clone(), d.owner_qualified.clone(), d.private));
                        if d.bare_ctor {
                            let bare = format!("{}{}", d.ns_prefix, d.name);
                            if bare != d.qualified {
                                per_mod_raw.push((bare, d.owner_qualified.clone(), d.private));
                            }
                        }
                    }
                    DeclKind::Field => {
                        per_mod_raw.push((d.qualified.clone(), d.owner_qualified.clone(), d.private));
                    }
                    DeclKind::Fn | DeclKind::Method | DeclKind::Theorem | DeclKind::Axiom | DeclKind::Constant => {
                        per_mod_raw.push((d.qualified.clone(), None, d.private));
                        if d.has_equation {
                            per_mod_raw.push((format!("{}_eq", d.qualified), None, d.private));
                        }
                    }
                }
            }

            let mut seen_old = BTreeSet::new();
            for (old_name, owner, private) in per_mod_raw {
                if !seen_old.insert(old_name.clone()) {
                    continue;
                }
                let effective = if after {
                    renames
                        .get(&(entry.module.clone(), old_name.clone()))
                        .cloned()
                        .unwrap_or_else(|| old_name.clone())
                } else {
                    old_name.clone()
                };
                let id = syms.len();
                let list = named.entry(effective.clone()).or_default();
                if let Some(&prev_id) = list.iter().find(|&&k| owners[k] == mod_i) {
                    duplicate_decls.push((
                        entry.module.clone(),
                        syms[prev_id].old_name.clone(),
                        old_name.clone(),
                        effective.clone(),
                    ));
                }
                list.push(id);
                full_paths.insert(format!("{}::{effective}", entry.module), id);
                key_to_id.insert((entry.module.clone(), old_name.clone()), id);
                names.push(effective);
                owners.push(mod_i);
                syms.push(SymEntry {
                    old_name,
                    owner,
                    private,
                });
            }
        }

        // Compute public exported sets per module (handles `export import` facades
        // and transitive non-facade re-exports).
        let mut public: Vec<Option<BTreeSet<usize>>> = vec![None; entries.len()];
        let mut visiting: Vec<bool> = vec![false; entries.len()];
        for i in 0..entries.len() {
            compute_public(
                i,
                &entries,
                &first,
                &syms,
                &names,
                &named,
                &mod_index,
                &mut visiting,
                &mut public,
            );
        }

        let mut chosen = Vec::with_capacity(entries.len());
        let mut open = Vec::with_capacity(entries.len());
        for entry in &entries {
            let (c, o) = compute_imported(entry.imports.iter(), &syms, &names, &mod_index, &public);
            chosen.push(c);
            open.push(o);
        }

        let member_owners: Vec<Option<String>> = syms.into_iter().map(|s| s.owner).collect();

        Self {
            modules,
            mod_index,
            names,
            owners,
            member_owners,
            named,
            full_paths,
            chosen,
            open,
            key_to_id,
            duplicate_decls,
        }
    }

    /// True if `a` and `b` denote the same symbol, including bare vs.
    /// type-qualified aliases of the same constructor (`SEmpty` vs `SegTree::SEmpty`).
    pub fn same_symbol(&self, a: usize, b: usize) -> bool {
        if a == b {
            return true;
        }
        self.owners[a] == self.owners[b]
            && self.member_owners[a].is_some()
            && self.member_owners[a] == self.member_owners[b]
            && self.names[a].rsplit("::").next() == self.names[b].rsplit("::").next()
    }

    pub fn symbol_id(&self, module: &str, old_name: &str) -> Option<usize> {
        self.key_to_id
            .get(&(module.to_owned(), old_name.to_owned()))
            .copied()
    }

    pub fn name_of(&self, id: usize) -> &str {
        &self.names[id]
    }

    pub fn module_of(&self, id: usize) -> &str {
        &self.modules[self.owners[id]]
    }

    /// True if `sym_id` is defined in `module` or visible there via selective/open imports.
    pub fn is_visible(&self, module: &str, sym_id: usize) -> bool {
        let Some(&mod_i) = self.mod_index.get(module) else {
            return false;
        };
        self.owners[sym_id] == mod_i
            || self.chosen[mod_i].contains(&sym_id)
            || self.open[mod_i].contains(&sym_id)
    }

    fn find_in_module(&self, mod_i: usize, name: &str) -> Found {
        let Some(all) = self.named.get(name) else {
            return Found::Absent;
        };
        if let Some(&id) = all.iter().find(|&&id| self.owners[id] == mod_i) {
            return Found::One(id);
        }
        for set in [&self.chosen[mod_i], &self.open[mod_i]] {
            let mut hits = all.iter().filter(|&&id| set.contains(&id));
            if let Some(&id) = hits.next() {
                return if hits.next().is_some() {
                    Found::Many
                } else {
                    Found::One(id)
                };
            }
        }
        Found::Absent
    }

    /// Resolve `spelling` in `module` inside namespace stack `scope`.
    pub fn resolve(&self, module: &str, scope: &[String], spelling: &str) -> Found {
        let Some(&mod_i) = self.mod_index.get(module) else {
            return Found::Absent;
        };
        for n in (0..=scope.len()).rev() {
            let candidate = if n == 0 {
                spelling.to_owned()
            } else {
                format!("{}::{spelling}", scope[..n].join("::"))
            };
            let found = self.find_in_module(mod_i, &candidate);
            if found != Found::Absent {
                return found;
            }
        }
        self.full_paths
            .get(spelling)
            .map_or(Found::Absent, |&id| Found::One(id))
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_public(
    i: usize,
    entries: &[&FileEntry],
    first: &[usize],
    syms: &[SymEntry],
    names: &[String],
    named: &HashMap<String, Vec<usize>>,
    mod_index: &HashMap<String, usize>,
    visiting: &mut [bool],
    public: &mut [Option<BTreeSet<usize>>],
) {
    if public[i].is_some() || visiting[i] {
        return;
    }
    visiting[i] = true;
    let entry = entries[i];
    let facade = entry.imports.iter().any(|im| im.export);
    let passed: Vec<_> = entry
        .imports
        .iter()
        .filter(|im| im.export || !facade)
        .collect();
    for im in &passed {
        if let Some(dep) = &im.resolved_module
            && let Some(&j) = mod_index.get(dep)
        {
            compute_public(j, entries, first, syms, names, named, mod_index, visiting, public);
        }
    }
    let (mut all, mut open) = compute_imported(passed.into_iter(), syms, names, mod_index, public);
    // Selectively chosen names hide conflicting open imports of the same name.
    let chosen_snapshot: Vec<usize> = all.iter().copied().collect();
    for id in chosen_snapshot {
        if let Some(same_named) = named.get(&names[id]) {
            for &k in same_named {
                if !all.contains(&k) {
                    open.remove(&k);
                }
            }
        }
    }
    all.extend(open);
    let end = first.get(i + 1).copied().unwrap_or(syms.len());
    for id in first[i]..end {
        if let Some(same_named) = named.get(&names[id]) {
            for &k in same_named {
                all.remove(&k);
            }
        }
        if !syms[id].private {
            all.insert(id);
        }
    }
    visiting[i] = false;
    public[i] = Some(all);
}

fn compute_imported<'a>(
    imports: impl Iterator<Item = &'a crate::workspace::ImportInfo>,
    syms: &[SymEntry],
    names: &[String],
    mod_index: &HashMap<String, usize>,
    public: &[Option<BTreeSet<usize>>],
) -> (BTreeSet<usize>, BTreeSet<usize>) {
    let mut chosen = BTreeSet::new();
    let mut open = BTreeSet::new();
    for im in imports {
        let Some(dep) = &im.resolved_module else { continue };
        let Some(&j) = mod_index.get(dep) else { continue };
        let Some(from) = public[j].as_ref() else { continue };
        if im.selections.is_empty() {
            open.extend(from.iter().copied());
            continue;
        }
        for &id in from {
            let d = &syms[id];
            let cur_name = &names[id];
            let selected = im.selections.iter().any(|(sel, _, _)| {
                *sel == d.old_name
                    || *sel == *cur_name
                    || d.owner.as_deref() == Some(sel.as_str())
                    || d.old_name
                        .strip_prefix(sel.as_str())
                        .is_some_and(|r| r.starts_with("::"))
                    || cur_name
                        .strip_prefix(sel.as_str())
                        .is_some_and(|r| r.starts_with("::"))
            });
            if selected {
                chosen.insert(id);
            }
        }
    }
    (chosen, open)
}

/// Namespace scope enclosing byte offset `pos` (including any `Surface::Qualifier`
/// on the enclosing declaration header).
pub fn enclosing_scope_at(ast: &Ast<'_>, pos: u32) -> Vec<String> {
    fn walk(ast: &Ast<'_>, roots: &[DeclId], pos: u32, scope: &mut Vec<String>) -> bool {
        for &id in roots {
            let decl = &ast[id];
            if pos < decl.span.start || pos > decl.span.end {
                continue;
            }
            match &decl.kind.item {
                Item::Namespace(ns, children) => {
                    let ns_name = ast[ns.kind];
                    let pushed = ns_name != "section";
                    if pushed {
                        scope.push(ns_name.to_owned());
                    }
                    walk(ast, children, pos, scope);
                    return true;
                }
                Item::Mutual(children) => {
                    walk(ast, children, pos, scope);
                    return true;
                }
                Item::Fn(h, ..)
                | Item::Theorem(h, ..)
                | Item::Axiom(h, ..)
                | Item::Struct(h, ..)
                | Item::Inductive(h, ..)
                | Item::Coinductive(h, ..) => {
                    for q in qualifier_of(ast, h.name) {
                        scope.push(ast[q.kind].to_owned());
                    }
                    return true;
                }
                _ => return true,
            }
        }
        false
    }
    let mut scope = Vec::new();
    walk(ast, &ast.roots, pos, &mut scope);
    scope
}

/// All local variable binder scopes in an AST: `name -> Vec<(from_byte, to_byte)>`.
pub struct LocalScopes {
    scopes: HashMap<String, Vec<(u32, u32)>>,
}

impl LocalScopes {
    pub fn collect(ast: &Ast<'_>) -> Self {
        let mut names: Vec<(Name, u32, u32)> = Vec::new();
        let add_params =
            |names: &mut Vec<(Name, u32, u32)>,
             ps: &[heather_syntax_v2::Node<heather_syntax_v2::Param>],
             end: u32| {
                names.extend(
                    ps.iter()
                        .map(|p| (p.kind.name, ast[p.kind.ty].span.end.max(p.kind.name.span.end), end)),
                );
            };
        for d in &ast.decls {
            let end = d.span.end;
            match &d.kind.item {
                Item::Fn(h, ..)
                | Item::Theorem(h, ..)
                | Item::Axiom(h, ..)
                | Item::Struct(h, ..)
                | Item::Inductive(h, ..)
                | Item::Coinductive(h, ..) => add_params(&mut names, &h.params, end),
                _ => {}
            }
            if let Item::Struct(_, _, fields) | Item::Coinductive(_, _, fields) = &d.kind.item {
                names.extend(fields.iter().map(|f| (f.kind.name, ast[f.kind.value].span.end, end)));
            }
            if let Item::Inductive(_, _, ctors) = &d.kind.item {
                for c in ctors {
                    add_params(&mut names, &c.kind.params, c.span.end);
                }
            }
        }
        let add_pat = |names: &mut Vec<(Name, u32, u32)>, pat: heather_syntax_v2::PatId, end: u32| {
            let (from, mut todo) = (ast[pat].span.start, vec![pat]);
            while let Some(p) = todo.pop() {
                match &ast[p].kind {
                    Pattern::Path(path, None) if let [n] = path.as_slice() => {
                        names.push((*n, from, end));
                    }
                    Pattern::Path(_, Some(ps)) | Pattern::Tuple(ps) => todo.extend(ps),
                    Pattern::Field(_, p) => todo.push(*p),
                    _ => {}
                }
            }
        };
        for e in &ast.exprs {
            match &e.kind {
                Expr::Lambda(ps, body) => add_params(&mut names, ps, ast[*body].span.end),
                Expr::If { capture: Some(n), .. } => names.push((*n, n.span.end, e.span.end)),
                Expr::Match(_, _, _, arms) => {
                    for arm in arms {
                        let end = ast[arm.kind.body].span.end;
                        add_pat(&mut names, arm.kind.pat, end);
                        for &h in arm.kind.ih.iter().flatten() {
                            add_pat(&mut names, h, end);
                        }
                    }
                }
                Expr::Block(stmts, tail) => {
                    let end = tail.map_or(e.span.end, |t| ast[t].span.end).max(e.span.end);
                    for &s in stmts {
                        match &ast[s].kind {
                            Stmt::Bind { name, value, .. } => {
                                names.push((*name, ast[*value].span.end, end));
                            }
                            Stmt::For { capture, body, .. } => {
                                names.push((*capture, capture.span.end, ast[*body].span.end));
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        for &(id, name) in &ast.equations {
            names.push((name, name.span.end, ast[id].span.end));
        }
        for s in &ast.syntax {
            match s {
                Surface::WithinFor(id, n, _) | Surface::WithinUntyped(id, n) => {
                    names.push((*n, n.span.end, ast[*id].span.end));
                }
                Surface::Section(id, ps) => {
                    add_params(&mut names, ps, ast[*id].span.end);
                }
                Surface::NamedTuple(id, ps) => {
                    add_params(&mut names, ps, ast[*id].span.end);
                }
                Surface::Method(_, ps, body) => {
                    add_params(&mut names, ps, ast[*body].span.end);
                }
                _ => {}
            }
        }
        let mut scopes: HashMap<String, Vec<(u32, u32)>> = HashMap::new();
        for (n, from, to) in names {
            scopes
                .entry(ast[n.kind].to_owned())
                .or_default()
                .push((from, to));
        }
        Self { scopes }
    }

    pub fn is_local_in_scope(&self, name: &str, at: Span) -> bool {
        self.scopes.get(name).is_some_and(|ranges| {
            ranges
                .iter()
                .any(|&(from, to)| from <= at.start && at.end <= to)
        })
    }
}
