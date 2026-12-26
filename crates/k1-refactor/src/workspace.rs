//! Workspace snapshot: source inventory, overlays, declarations, and forward +
//! reverse transitive import graph built on `heather_k1_modules::files::Roots`.
use crate::{DeclKind, RefactorError};
use heather_k1_modules::files::{self, Roots};
use heather_syntax_v2::{Ast, DeclId, Header, Item, Name, Span, Surface, parse_file, parse_imports};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

/// One declaration, constructor, or field parsed from a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclInfo {
    /// Leaf identifier name (e.g. `len`, `x`, `Some`).
    pub name: String,
    /// Module-local qualified name (e.g. `List::len`, `Point::x`, `Option::Some`).
    pub qualified: String,
    /// Enclosing `namespace` block prefix with trailing `::`, or empty.
    pub ns_prefix: String,
    /// Header qualifier prefix (from `fn Point::len`) without trailing `::`, if any.
    pub header_qualifier: Option<String>,
    /// Full header name span including any `Surface::Qualifier` (e.g. `Point::len`).
    pub qualified_name_span: Span,
    /// Leaf identifier span (e.g. `len`).
    pub name_span: Span,
    /// Full declaration / ctor / field span.
    pub full_span: Span,
    /// Owner type/namespace leaf name (e.g. `Point` for `Point::x` or `Point::dist`).
    pub owner: Option<String>,
    /// Owner type's module-local qualified name (e.g. `Geo::Point` for `Geo::Point::x`).
    pub owner_qualified: Option<String>,
    pub kind: DeclKind,
    pub private: bool,
    /// Whether this constructor is also published under its bare name (not shared).
    pub bare_ctor: bool,
    /// Whether this function/theorem has a generated `_eq` equation.
    pub has_equation: bool,
    /// First explicit non-generic parameter's type head name (if any), for `--to-method`.
    pub first_explicit_param_type: Option<String>,
    /// Number of explicit non-generic parameters (for `--to-method`).
    pub explicit_param_count: usize,
}

/// One `import` statement parsed from a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportInfo {
    /// Resolved target module name (if resolution succeeded).
    pub resolved_module: Option<String>,
    /// Resolved target file path (if resolution succeeded).
    pub resolved_path: Option<PathBuf>,
    /// Raw module path as written (`a::b`, `self::c`).
    pub raw_path: String,
    /// Whether this is `export import`.
    pub export: bool,
    /// Span of the import declaration.
    pub span: Span,
    /// Selective items `import m::{ A, B::c }` as `(full_selected_name, full_span, leaf_span)`.
    pub selections: Vec<(String, Span, Span)>,
}

/// One file known to a [`WorkspaceSnapshot`].
#[derive(Clone, Debug)]
pub struct FileEntry {
    pub path: PathBuf,
    pub module: String,
    pub text: String,
    pub in_library: bool,
    pub imports: Vec<ImportInfo>,
    pub import_errors: Vec<(Span, String)>,
    pub parse_errors: Vec<(Span, String)>,
    pub decls: Vec<DeclInfo>,
}

/// Consistent view of a workspace's `.hthr` files, unsaved overlays, forward
/// imports, and reverse transitive importers.
#[derive(Clone)]
pub struct WorkspaceSnapshot {
    pub roots: Roots,
    pub cache: PathBuf,
    pub overlays: BTreeMap<PathBuf, String>,
    files: BTreeMap<PathBuf, FileEntry>,
    modules: BTreeMap<String, PathBuf>,
    /// Module -> direct imported module names (in source order).
    forward_imports: BTreeMap<String, Vec<String>>,
    /// Module -> direct importer module names.
    reverse_imports: BTreeMap<String, BTreeSet<String>>,
    /// Workspace modules (excluding external library modules unless root IS library).
    workspace_modules: BTreeSet<String>,
}

impl WorkspaceSnapshot {
    /// Load a workspace snapshot from `roots`, optional `extra_roots`, optional
    /// in-memory `overlays` (taking precedence over disk), and `cache` directory.
    pub fn load(
        roots: Roots,
        cache: PathBuf,
        overlays: BTreeMap<PathBuf, String>,
        extra_roots: &[PathBuf],
    ) -> Result<Self, RefactorError> {
        let mut canon_overlays = BTreeMap::new();
        for (p, text) in overlays {
            let cp = canonical_or_raw(&p);
            canon_overlays.insert(cp, text);
        }

        let mut initial_paths = BTreeSet::new();
        walk_hthr(roots.start(), &mut initial_paths);
        for extra in extra_roots {
            if extra.is_dir() {
                walk_hthr(extra, &mut initial_paths);
            } else if extra.extension().is_some_and(|e| e == "hthr") {
                initial_paths.insert(canonical_or_raw(extra));
            }
        }
        for p in canon_overlays.keys() {
            initial_paths.insert(p.clone());
        }

        let mut snap = Self {
            roots,
            cache,
            overlays: canon_overlays,
            files: BTreeMap::new(),
            modules: BTreeMap::new(),
            forward_imports: BTreeMap::new(),
            reverse_imports: BTreeMap::new(),
            workspace_modules: BTreeSet::new(),
        };

        let mut queue: VecDeque<PathBuf> = initial_paths.into_iter().collect();
        while let Some(path) = queue.pop_front() {
            let canon = canonical_or_raw(&path);
            if snap.files.contains_key(&canon) {
                continue;
            }
            let text = match snap.overlays.get(&canon) {
                Some(t) => t.clone(),
                None => match fs::read_to_string(&canon) {
                    Ok(t) => t,
                    Err(_) => continue,
                },
            };
            let entry = parse_file_entry(&snap.roots, canon.clone(), text);
            let mod_name = entry.module.clone();
            if !entry.in_library {
                snap.workspace_modules.insert(mod_name.clone());
            }
            let mut deps = Vec::new();
            for imp in &entry.imports {
                if let Some(dep_path) = &imp.resolved_path
                    && !snap.files.contains_key(dep_path)
                {
                    queue.push_back(dep_path.clone());
                }
                if let Some(dep_mod) = &imp.resolved_module {
                    deps.push(dep_mod.clone());
                    snap.reverse_imports
                        .entry(dep_mod.clone())
                        .or_default()
                        .insert(mod_name.clone());
                }
            }
            snap.forward_imports.insert(mod_name.clone(), deps);
            snap.modules.insert(mod_name, canon.clone());
            snap.files.insert(canon, entry);
        }

        Ok(snap)
    }

    /// Ensure a specific file (e.g. a library file referenced by path) is loaded.
    pub fn ensure_file(&mut self, path: &Path) -> Result<PathBuf, RefactorError> {
        let canon = canonical_or_raw(path);
        if self.files.contains_key(&canon) {
            return Ok(canon);
        }
        let text = match self.overlays.get(&canon) {
            Some(t) => t.clone(),
            None => fs::read_to_string(&canon)
                .map_err(|e| RefactorError::Io(format!("{}: {e}", canon.display())))?,
        };
        let mut queue = VecDeque::from([canon.clone()]);
        let mut first_text = Some(text);
        while let Some(p) = queue.pop_front() {
            let cp = canonical_or_raw(&p);
            if self.files.contains_key(&cp) {
                continue;
            }
            let txt = if let Some(t) = first_text.take() {
                t
            } else if let Some(t) = self.overlays.get(&cp) {
                t.clone()
            } else {
                match fs::read_to_string(&cp) {
                    Ok(t) => t,
                    Err(_) => continue,
                }
            };
            let entry = parse_file_entry(&self.roots, cp.clone(), txt);
            let mod_name = entry.module.clone();
            if !entry.in_library {
                self.workspace_modules.insert(mod_name.clone());
            }
            let mut deps = Vec::new();
            for imp in &entry.imports {
                if let Some(dep_path) = &imp.resolved_path && !self.files.contains_key(dep_path) {
                    queue.push_back(dep_path.clone());
                }
                if let Some(dep_mod) = &imp.resolved_module {
                    deps.push(dep_mod.clone());
                    self.reverse_imports
                        .entry(dep_mod.clone())
                        .or_default()
                        .insert(mod_name.clone());
                }
            }
            self.forward_imports.insert(mod_name.clone(), deps);
            self.modules.insert(mod_name, cp.clone());
            self.files.insert(cp, entry);
        }
        Ok(canon)
    }

    pub fn file(&self, path: &Path) -> Option<&FileEntry> {
        self.files.get(&canonical_or_raw(path))
    }

    pub fn file_text(&self, path: &Path) -> Option<&str> {
        self.file(path).map(|f| f.text.as_str())
    }

    pub fn module_file(&self, module: &str) -> Option<&FileEntry> {
        let path = self.modules.get(module)?;
        self.files.get(path)
    }

    pub fn module_path(&self, module: &str) -> Option<&PathBuf> {
        self.modules.get(module)
    }

    pub fn all_files(&self) -> impl Iterator<Item = &FileEntry> {
        self.files.values()
    }

    pub fn workspace_files(&self) -> impl Iterator<Item = &FileEntry> {
        self.workspace_modules
            .iter()
            .filter_map(|m| self.module_file(m))
    }

    pub fn workspace_modules(&self) -> &BTreeSet<String> {
        &self.workspace_modules
    }

    /// Direct imports of `module`.
    pub fn imports_of(&self, module: &str) -> &[String] {
        self.forward_imports.get(module).map_or(&[], Vec::as_slice)
    }

    /// All transitive reverse importers of `module` (workspace modules only unless
    /// `include_library` is true; does NOT include `module` itself).
    pub fn importers_of(&self, module: &str, include_library: bool) -> BTreeSet<String> {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        if let Some(direct) = self.reverse_imports.get(module) {
            for m in direct {
                if visited.insert(m.clone()) {
                    queue.push_back(m.clone());
                }
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(parents) = self.reverse_imports.get(&cur) {
                for p in parents {
                    if visited.insert(p.clone()) {
                        queue.push_back(p.clone());
                    }
                }
            }
        }
        if !include_library {
            visited.retain(|m| self.workspace_modules.contains(m));
        }
        visited
    }

    /// Whether importing `from_module` can reach `target_module` through direct
    /// or re-exported (`export import` or non-facade) imports.
    pub fn reaches_via_export(&self, from_module: &str, target_module: &str) -> bool {
        if from_module == target_module {
            return true;
        }
        let mut visited = BTreeSet::from([from_module.to_owned()]);
        let mut queue = VecDeque::from([from_module.to_owned()]);
        while let Some(cur) = queue.pop_front() {
            let Some(entry) = self.module_file(&cur) else { continue };
            let facade = entry.imports.iter().any(|i| i.export);
            for imp in &entry.imports {
                if facade && !imp.export {
                    continue;
                }
                let Some(dep) = &imp.resolved_module else { continue };
                if dep == target_module {
                    return true;
                }
                if visited.insert(dep.clone()) {
                    queue.push_back(dep.clone());
                }
            }
        }
        false
    }

    /// Collect `files::Source` in topological postorder (imports before users)
    /// for `target_modules` and all their transitive dependencies.
    pub fn sources_for(&self, target_modules: &[String]) -> Result<Vec<files::Source>, RefactorError> {
        let mut state: BTreeMap<String, u8> = BTreeMap::new(); // 1 = visiting, 2 = done
        let mut order: Vec<files::Source> = Vec::new();
        let mut stack: Vec<String> = Vec::new();

        fn visit(
            snap: &WorkspaceSnapshot,
            module: &str,
            state: &mut BTreeMap<String, u8>,
            stack: &mut Vec<String>,
            order: &mut Vec<files::Source>,
        ) -> Result<(), RefactorError> {
            match state.get(module).copied() {
                Some(2) => return Ok(()),
                Some(1) => {
                    let mut chain: Vec<&str> = stack.iter().map(String::as_str).collect();
                    chain.push(module);
                    return Err(RefactorError::BrokenFile {
                        path: snap.module_path(module).cloned().unwrap_or_default(),
                        message: format!("import cycle: {}", chain.join(" -> ")),
                    });
                }
                _ => {}
            }
            let Some(entry) = snap.module_file(module) else {
                return Err(RefactorError::NotFound(format!("module `{module}` not found in workspace")));
            };
            if let Some((span, msg)) = entry.import_errors.first() {
                return Err(RefactorError::BrokenFile {
                    path: entry.path.clone(),
                    message: files::diagnostic(&files::label(&entry.path), &entry.text, *span, msg),
                });
            }
            state.insert(module.to_owned(), 1);
            stack.push(module.to_owned());
            let mut dep_names = Vec::new();
            for imp in &entry.imports {
                if let Some(dep) = &imp.resolved_module {
                    dep_names.push(dep.clone());
                    visit(snap, dep, state, stack, order)?;
                }
            }
            stack.pop();
            state.insert(module.to_owned(), 2);
            order.push(files::Source {
                path: entry.path.clone(),
                text: entry.text.clone(),
                name: entry.module.clone(),
                imports: dep_names,
                library: entry.in_library,
                refused: entry.import_errors.clone(),
            });
            Ok(())
        }

        for m in target_modules {
            visit(self, m, &mut state, &mut stack, &mut order)?;
        }
        Ok(order)
    }

    /// Match `--in <file-or-module>` filter against loaded modules.
    pub fn filter_modules(&self, in_filter: &str) -> Vec<String> {
        // 1. Exact file path match (relative or canonical).
        let as_path = Path::new(in_filter);
        let candidates_path = [
            canonical_or_raw(as_path),
            canonical_or_raw(&self.roots.start().join(as_path)),
        ];
        for p in &candidates_path {
            if let Some(entry) = self.files.get(p) {
                return vec![entry.module.clone()];
            }
        }
        // 2. Exact module name match.
        if self.modules.contains_key(in_filter) {
            return vec![in_filter.to_owned()];
        }
        // 3. Suffix match on module name (e.g. `list` matching `std::data::list::list`).
        let suffix = format!("::{in_filter}");
        let mut matched: Vec<String> = self
            .modules
            .keys()
            .filter(|m| m.ends_with(&suffix) || m.as_str() == in_filter)
            .cloned()
            .collect();
        matched.sort();
        matched
    }
}

pub fn canonical_or_raw(path: &Path) -> PathBuf {
    if let Ok(canon) = path.canonicalize() {
        return canon;
    }
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name())
        && !parent.as_os_str().is_empty()
        && let Ok(canon_parent) = parent.canonicalize()
    {
        return canon_parent.join(name);
    }
    path.to_path_buf()
}

fn walk_hthr(dir: &Path, out: &mut BTreeSet<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else { continue };
        if matches!(name, ".git" | "target" | "node_modules" | ".dev" | ".claude" | "vendor") {
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&path) else { continue };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            walk_hthr(&path, out);
        } else if path.extension().is_some_and(|e| e == "hthr") {
            out.insert(canonical_or_raw(&path));
        }
    }
}

fn parse_file_entry(roots: &Roots, path: PathBuf, text: String) -> FileEntry {
    let module = roots.module_name(&path);
    let in_library = roots.in_library(&path);
    let imp_ast = parse_imports(&text);
    let mut imports = Vec::new();
    let mut import_errors = Vec::new();
    for &id in &imp_ast.roots {
        let decl = &imp_ast[id];
        let Item::Import(parts) = &decl.kind.item else { continue };
        let names: Vec<&str> = parts.iter().map(|n| imp_ast[n.kind]).collect();
        let raw_path = names.join("::");
        let selections = imp_ast
            .selections
            .iter()
            .find(|(d, _)| *d == id)
            .map(|(_, sel_names)| {
                sel_names
                    .iter()
                    .map(|&n| {
                        let qual = qualifier_of(&imp_ast, n);
                        let mut full = String::new();
                        for q in qual {
                            full.push_str(imp_ast[q.kind]);
                            full.push_str("::");
                        }
                        full.push_str(imp_ast[n.kind]);
                        let start = qual.first().map_or(n.span.start, |q| q.span.start);
                        (full, Span { start, end: n.span.end }, n.span)
                    })
                    .collect()
            })
            .unwrap_or_default();
        match roots.resolve_import_path(&path, &names) {
            Ok(resolved_path) => {
                let resolved_module = roots.module_name(&resolved_path);
                imports.push(ImportInfo {
                    resolved_module: Some(resolved_module),
                    resolved_path: Some(resolved_path),
                    raw_path,
                    export: decl.kind.public,
                    span: decl.span,
                    selections,
                });
            }
            Err(reason) => {
                import_errors.push((decl.span, reason));
                imports.push(ImportInfo {
                    resolved_module: None,
                    resolved_path: None,
                    raw_path,
                    export: decl.kind.public,
                    span: decl.span,
                    selections,
                });
            }
        }
    }
    let full_ast = parse_file(&text);
    let parse_errors: Vec<(Span, String)> = full_ast
        .errors
        .iter()
        .map(|e| (e.span, e.describe(&text)))
        .collect();
    let decls = collect_decls_from_ast(&full_ast, &text);
    FileEntry {
        path,
        module,
        text,
        in_library,
        imports,
        import_errors,
        parse_errors,
        decls,
    }
}

pub fn qualifier_of<'a>(ast: &'a Ast<'_>, name: Name) -> &'a [Name] {
    ast.syntax
        .iter()
        .find_map(|s| match s {
            Surface::Qualifier(n, parts) if *n == name => Some(parts.as_slice()),
            _ => None,
        })
        .unwrap_or(&[])
}

fn is_class_decl(ast: &Ast<'_>, id: DeclId) -> bool {
    ast.syntax.iter().any(|s| matches!(s, Surface::Class(d, _) if *d == id))
}

fn is_private_decl(ast: &Ast<'_>, id: DeclId) -> bool {
    ast.syntax
        .iter()
        .any(|s| matches!(s, Surface::Modifier(d, m) if *d == id && ast[m.kind] == "priv"))
}

fn is_receiver_fn(ast: &Ast<'_>, h: &Header) -> bool {
    h.params.iter().any(|p| {
        ast.syntax
            .iter()
            .any(|s| matches!(s, Surface::Receiver(n) if *n == p.kind.name))
    })
}

fn type_head_from_expr(ast: &Ast<'_>, text: &str, id: heather_syntax_v2::ExprId) -> Option<String> {
    let sp = ast[id].span;
    let slice = text.get(sp.start as usize..sp.end as usize)?.trim();
    type_head_name(slice)
}

/// Extract the head type name (last segment before `<` / `(` / whitespace) of a
/// printed or source type expression, e.g. `Space<Nat>` -> `Space`, `&mut Space` -> `Space`.
pub fn type_head_name(ty: &str) -> Option<String> {
    let mut s = ty.trim();
    while let Some(rest) = s.strip_prefix("&mut").or_else(|| s.strip_prefix('&')) {
        s = rest.trim_start();
    }
    let end = s
        .find(|c: char| !heather_syntax_v2::in_name(c) && c != ':')
        .unwrap_or(s.len());
    let short = s[..end].trim_matches(':').rsplit("::").next()?;
    (!short.is_empty()).then(|| short.to_owned())
}

fn explicit_param_info(ast: &Ast<'_>, text: &str, h: &Header) -> (Option<String>, usize) {
    let mut explicit = h
        .params
        .iter()
        .filter(|p| !p.kind.generic && matches!(p.kind.mode, heather_syntax_v2::Mode::Explicit | heather_syntax_v2::Mode::Mut));
    let first = explicit.next();
    let count = usize::from(first.is_some()) + explicit.count();
    let head = first.and_then(|p| type_head_from_expr(ast, text, p.kind.ty));
    (head, count)
}

/// Collect all declarations, constructors, and fields from an already-parsed AST.
pub fn collect_decls_from_ast(ast: &Ast<'_>, text: &str) -> Vec<DeclInfo> {
    let mut out = Vec::new();
    collect_decls_in(ast, text, &ast.roots, "", &mut out);
    out
}

fn collect_decls_in(
    ast: &Ast<'_>,
    text: &str,
    roots: &[DeclId],
    ns_prefix: &str,
    out: &mut Vec<DeclInfo>,
) {
    for &id in roots {
        let decl = &ast[id];
        match &decl.kind.item {
            Item::Namespace(ns, children) => {
                let ns_name = ast[ns.kind];
                let next_ns = if ns_name == "section" {
                    ns_prefix.to_owned()
                } else {
                    format!("{ns_prefix}{ns_name}::")
                };
                collect_decls_in(ast, text, children, &next_ns, out);
            }
            Item::Mutual(ids) => collect_decls_in(ast, text, ids, ns_prefix, out),
            Item::Fn(h, _, _) => {
                let name = ast[h.name.kind];
                if decl.kind.instance && name == "instance" {
                    continue;
                }
                let qparts = qualifier_of(ast, h.name);
                let qual_str: String = qparts.iter().map(|n| format!("{}::", ast[n.kind])).collect();
                let header_qualifier = (!qparts.is_empty()).then(|| {
                    qparts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
                });
                let qstart = qparts.first().map_or(h.name.span.start, |q| q.span.start);
                let qualified_name_span = Span { start: qstart, end: h.name.span.end };
                let qualified = format!("{ns_prefix}{qual_str}{name}");
                let owner_qualified = qualified.rsplit_once("::").map(|(o, _)| o.to_owned());
                let owner = owner_qualified.as_deref().map(|o| o.rsplit("::").next().unwrap_or(o).to_owned());
                let kind = if is_receiver_fn(ast, h) || header_qualifier.is_some() {
                    DeclKind::Method
                } else if h.params.is_empty()
                    && ast.syntax.iter().any(|s| matches!(s, Surface::Definition(d) if *d == id))
                {
                    DeclKind::Constant
                } else {
                    DeclKind::Fn
                };
                let (first_explicit_param_type, explicit_param_count) = explicit_param_info(ast, text, h);
                out.push(DeclInfo {
                    name: name.to_owned(),
                    qualified,
                    ns_prefix: ns_prefix.to_owned(),
                    header_qualifier,
                    qualified_name_span,
                    name_span: h.name.span,
                    full_span: decl.span,
                    owner,
                    owner_qualified,
                    kind,
                    private: is_private_decl(ast, id),
                    bare_ctor: false,
                    has_equation: ast.has_equation(id),
                    first_explicit_param_type,
                    explicit_param_count,
                });
            }
            Item::Theorem(h, _, _) => {
                let name = ast[h.name.kind];
                if decl.kind.instance && name == "instance" {
                    continue;
                }
                let qparts = qualifier_of(ast, h.name);
                let qual_str: String = qparts.iter().map(|n| format!("{}::", ast[n.kind])).collect();
                let header_qualifier = (!qparts.is_empty()).then(|| {
                    qparts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
                });
                let qstart = qparts.first().map_or(h.name.span.start, |q| q.span.start);
                let qualified_name_span = Span { start: qstart, end: h.name.span.end };
                let qualified = format!("{ns_prefix}{qual_str}{name}");
                let owner_qualified = qualified.rsplit_once("::").map(|(o, _)| o.to_owned());
                let owner = owner_qualified.as_deref().map(|o| o.rsplit("::").next().unwrap_or(o).to_owned());
                let (first_explicit_param_type, explicit_param_count) = explicit_param_info(ast, text, h);
                out.push(DeclInfo {
                    name: name.to_owned(),
                    qualified,
                    ns_prefix: ns_prefix.to_owned(),
                    header_qualifier,
                    qualified_name_span,
                    name_span: h.name.span,
                    full_span: decl.span,
                    owner,
                    owner_qualified,
                    kind: DeclKind::Theorem,
                    private: is_private_decl(ast, id),
                    bare_ctor: false,
                    has_equation: false,
                    first_explicit_param_type,
                    explicit_param_count,
                });
            }
            Item::Axiom(h, _) => {
                let name = ast[h.name.kind];
                let qparts = qualifier_of(ast, h.name);
                let qual_str: String = qparts.iter().map(|n| format!("{}::", ast[n.kind])).collect();
                let header_qualifier = (!qparts.is_empty()).then(|| {
                    qparts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
                });
                let qstart = qparts.first().map_or(h.name.span.start, |q| q.span.start);
                let qualified_name_span = Span { start: qstart, end: h.name.span.end };
                let qualified = format!("{ns_prefix}{qual_str}{name}");
                let owner_qualified = qualified.rsplit_once("::").map(|(o, _)| o.to_owned());
                let owner = owner_qualified.as_deref().map(|o| o.rsplit("::").next().unwrap_or(o).to_owned());
                let (first_explicit_param_type, explicit_param_count) = explicit_param_info(ast, text, h);
                out.push(DeclInfo {
                    name: name.to_owned(),
                    qualified,
                    ns_prefix: ns_prefix.to_owned(),
                    header_qualifier,
                    qualified_name_span,
                    name_span: h.name.span,
                    full_span: decl.span,
                    owner,
                    owner_qualified,
                    kind: DeclKind::Axiom,
                    private: is_private_decl(ast, id),
                    bare_ctor: false,
                    has_equation: false,
                    first_explicit_param_type,
                    explicit_param_count,
                });
            }
            Item::Inductive(h, _, ctors) => {
                let ty_name = ast[h.name.kind];
                let qparts = qualifier_of(ast, h.name);
                let qual_str: String = qparts.iter().map(|n| format!("{}::", ast[n.kind])).collect();
                let header_qualifier = (!qparts.is_empty()).then(|| {
                    qparts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
                });
                let qstart = qparts.first().map_or(h.name.span.start, |q| q.span.start);
                let qualified_name_span = Span { start: qstart, end: h.name.span.end };
                let ty_qual = format!("{ns_prefix}{qual_str}{ty_name}");
                let owner_qualified = ty_qual.rsplit_once("::").map(|(o, _)| o.to_owned());
                let owner = owner_qualified.as_deref().map(|o| o.rsplit("::").next().unwrap_or(o).to_owned());
                let private = is_private_decl(ast, id);
                out.push(DeclInfo {
                    name: ty_name.to_owned(),
                    qualified: ty_qual.clone(),
                    ns_prefix: ns_prefix.to_owned(),
                    header_qualifier,
                    qualified_name_span,
                    name_span: h.name.span,
                    full_span: decl.span,
                    owner,
                    owner_qualified,
                    kind: DeclKind::Inductive,
                    private,
                    bare_ctor: false,
                    has_equation: false,
                    first_explicit_param_type: None,
                    explicit_param_count: 0,
                });
                for c in ctors {
                    let cname = ast[c.kind.name.kind];
                    let bare_ctor = !ast.shares_name(c.kind.name);
                    out.push(DeclInfo {
                        name: cname.to_owned(),
                        qualified: format!("{ty_qual}::{cname}"),
                        ns_prefix: ns_prefix.to_owned(),
                        header_qualifier: None,
                        qualified_name_span: c.kind.name.span,
                        name_span: c.kind.name.span,
                        full_span: c.span,
                        owner: Some(ty_name.to_owned()),
                        owner_qualified: Some(ty_qual.clone()),
                        kind: DeclKind::Constructor,
                        private,
                        bare_ctor,
                        has_equation: false,
                        first_explicit_param_type: None,
                        explicit_param_count: 0,
                    });
                }
            }
            Item::Struct(h, _, fields) | Item::Coinductive(h, _, fields) => {
                let ty_name = ast[h.name.kind];
                let qparts = qualifier_of(ast, h.name);
                let qual_str: String = qparts.iter().map(|n| format!("{}::", ast[n.kind])).collect();
                let header_qualifier = (!qparts.is_empty()).then(|| {
                    qparts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
                });
                let qstart = qparts.first().map_or(h.name.span.start, |q| q.span.start);
                let qualified_name_span = Span { start: qstart, end: h.name.span.end };
                let ty_qual = format!("{ns_prefix}{qual_str}{ty_name}");
                let owner_qualified = ty_qual.rsplit_once("::").map(|(o, _)| o.to_owned());
                let owner = owner_qualified.as_deref().map(|o| o.rsplit("::").next().unwrap_or(o).to_owned());
                let private = is_private_decl(ast, id);
                let kind = if matches!(decl.kind.item, Item::Coinductive(..)) {
                    DeclKind::Coinductive
                } else if is_class_decl(ast, id) {
                    DeclKind::Class
                } else {
                    DeclKind::Struct
                };
                out.push(DeclInfo {
                    name: ty_name.to_owned(),
                    qualified: ty_qual.clone(),
                    ns_prefix: ns_prefix.to_owned(),
                    header_qualifier,
                    qualified_name_span,
                    name_span: h.name.span,
                    full_span: decl.span,
                    owner,
                    owner_qualified,
                    kind,
                    private,
                    bare_ctor: false,
                    has_equation: false,
                    first_explicit_param_type: None,
                    explicit_param_count: 0,
                });
                for f in fields {
                    let fname = ast[f.kind.name.kind];
                    out.push(DeclInfo {
                        name: fname.to_owned(),
                        qualified: format!("{ty_qual}::{fname}"),
                        ns_prefix: ns_prefix.to_owned(),
                        header_qualifier: None,
                        qualified_name_span: f.kind.name.span,
                        name_span: f.kind.name.span,
                        full_span: f.span,
                        owner: Some(ty_name.to_owned()),
                        owner_qualified: Some(ty_qual.clone()),
                        kind: DeclKind::Field,
                        private,
                        bare_ctor: false,
                        has_equation: false,
                        first_explicit_param_type: None,
                        explicit_param_count: 0,
                    });
                }
            }
            Item::Import(_) | Item::Register(_, _) | Item::LinkedDesignation(_, _) => {}
        }
    }
}

/// Convert 1-indexed `(line, col)` (Unicode scalar column, matching `files::position`)
/// into a UTF-8 byte offset within `source`.
pub fn line_col_to_byte(source: &str, line: usize, col: usize) -> Result<u32, RefactorError> {
    if line == 0 || col == 0 {
        return Err(RefactorError::InvalidTarget(format!(
            "line and column must be 1-indexed, got {line}:{col}"
        )));
    }
    let mut offset = 0usize;
    for (idx, chunk) in source.split_inclusive('\n').enumerate() {
        if idx + 1 == line {
            let content = chunk.strip_suffix('\n').unwrap_or(chunk);
            let content = content.strip_suffix('\r').unwrap_or(content);
            let mut cur_col = 1usize;
            for (byte_i, _) in content.char_indices() {
                if cur_col == col {
                    return Ok((offset + byte_i) as u32);
                }
                cur_col += 1;
            }
            if cur_col == col {
                return Ok((offset + content.len()) as u32);
            }
            return Err(RefactorError::InvalidTarget(format!(
                "column {col} is past the end of line {line} (length {})",
                cur_col - 1
            )));
        }
        offset += chunk.len();
    }
    Err(RefactorError::InvalidTarget(format!(
        "line {line} is out of range"
    )))
}

/// Convert UTF-8 byte offset into 1-indexed `(line, col)`.
pub fn byte_to_line_col(source: &str, byte: u32) -> (usize, usize) {
    files::position(source, byte as usize)
}
