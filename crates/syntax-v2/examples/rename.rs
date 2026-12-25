//! Rename declarations of a Heather source tree and every use of them.
//!
//!     cargo run --release -p heather-syntax-v2 --example rename -- \
//!         [--root DIR] [--also FILE]... [--list] RULE...
//!
//! A rule is one of
//!
//! - `Regex` moves each `Regex_name` into the namespace, as `Regex::name`,
//! - `Step=LoopStep` moves each `Step_name` to `LoopStep::name`,
//! - `H=fH_` replaces the prefix, giving `fH_name`,
//! - `Old_name=New::name` renames one declaration,
//! - `map==List::map` renames the declaration `map` that stands in no namespace, and not `map_id`.
//!   The word can be anything in a comment, so comments stay as they are.
//!
//! `@path` after a rule limits it to the declarations of modules whose name
//! contains `path`. `--also` adds a file outside the root whose uses should
//! follow, and `--list` prints the new names without writing anything.
//!
//! Names are resolved the way `crates/elab-v2-arena/src/names.rs` does it,
//! before and after the change. A use whose meaning would change is written
//! with a longer path, even if the declaration it names was not renamed: the
//! body of `Regex::step` sees `Regex::map` before the list function `map`.
use heather_syntax_v2::{lex, parse_file, Ast, DeclId, Expr, Item, Kind, Name, Pattern, Span, Stmt, Surface};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// A declaration: the indices of its file and of itself in that file.
type Id = (usize, usize);

struct Declared {
    name: String,
    /// The last segment in the header, if the source spells one.
    header: Option<Span>,
    /// The type whose selection also brings this name.
    owner: Option<String>,
    private: bool,
}

struct Import {
    module: String,
    export: bool,
    selection: Option<Vec<String>>,
}

struct Region {
    span: Span,
    scope: Vec<String>,
    binders: HashSet<String>,
}

struct Use {
    segments: Vec<(Span, String)>,
    region: usize,
}

struct Source {
    path: PathBuf,
    module: String,
    text: String,
    imports: Vec<Import>,
    selections: Vec<(String, Name, String)>,
    declared: Vec<Declared>,
    regions: Vec<Region>,
    uses: Vec<Use>,
    idents: Vec<Span>,
}

struct Rule {
    old: String,
    new: String,
    whole: bool,
    /// The name is all there is, without a namespace around it.
    alone: bool,
    within: String,
}

fn spelled(ast: &Ast<'_>, path: &[Name]) -> String {
    path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
}

fn qualifier<'a>(ast: &'a Ast<'_>, name: Name) -> &'a [Name] {
    ast.syntax.iter().find_map(|s| match s {
        Surface::Qualifier(n, path) if *n == name => Some(path.as_slice()),
        _ => None,
    }).unwrap_or_default()
}

fn within(outer: Span, inner: Span) -> bool { outer.start <= inner.start && inner.end <= outer.end }

impl Source {
    fn read(path: &Path, module: &str) -> Self {
        let text = std::fs::read_to_string(path).unwrap();
        let ast = parse_file(&text);
        if let Some(e) = ast.errors.first() { panic!("{}: {}", path.display(), e.describe(&text)) }
        let mut out = Source { path: path.into(), module: module.into(), text: String::new(), imports: vec![],
            selections: vec![], declared: vec![], regions: vec![], uses: vec![], idents: vec![] };
        for &root in &ast.roots { out.declare(&ast, root, &[]) }
        out.regions.sort_by_key(|r| r.span.start);
        out.binders(&ast);
        out.collect(&ast, &text);
        out.idents = ast.tokens.iter().filter(|t| t.kind == Kind::Ident).map(|t| t.span).collect();
        drop(ast);
        out.text = text;
        out
    }

    fn declare(&mut self, ast: &Ast<'_>, id: DeclId, scope: &[String]) {
        let decl = &ast[id];
        let private = ast.syntax.iter().any(|s| matches!(s, Surface::Modifier(d, n) if *d == id && ast[n.kind] == "priv"));
        let mut inner = scope.to_vec();
        let mut add = |name: String, header, owner: Option<&String>|
            self.declared.push(Declared { name, header, owner: owner.cloned(), private });
        let full = |scope: &[String], name: &str| {
            let mut all = scope.to_vec();
            all.push(name.to_owned());
            all.join("::")
        };
        match &decl.kind.item {
            Item::Import(path) => {
                let selection = ast.selections.iter().find(|(d, _)| *d == id).map(|(_, names)| names);
                let module = spelled(ast, path);
                for &n in selection.into_iter().flatten() {
                    let mut all = qualifier(ast, n).to_vec();
                    all.push(n);
                    self.selections.push((module.clone(), n, spelled(ast, &all)));
                }
                self.imports.push(Import { module, export: decl.kind.public,
                    selection: selection.map(|names| names.iter().map(|&n| {
                        let mut all = qualifier(ast, n).to_vec();
                        all.push(n);
                        spelled(ast, &all)
                    }).collect()) });
                return
            }
            // A section's parameters are bound in all of its declarations.
            Item::Namespace(n, items) => {
                if ast[n.kind] != "section" { inner.push(ast[n.kind].to_owned()) }
                for &i in items { self.declare(ast, i, &inner) }
                return
            }
            Item::Mutual(items) => {
                for &i in items { self.declare(ast, i, scope) }
                return
            }
            Item::Register(..) | Item::LinkedDesignation(..) => {}
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => {
                inner.extend(qualifier(ast, h.name).iter().map(|n| ast[n.kind].to_owned()));
                if !decl.kind.instance || ast[h.name.kind] != "instance" {
                    let name = full(&inner, ast[h.name.kind]);
                    if ast.has_equation(id) {
                        add(format!("{name}_eq"), None, None);
                    }
                    add(name, Some(h.name.span), None);
                }
            }
            Item::Inductive(h, _, ctors) => {
                inner.extend(qualifier(ast, h.name).iter().map(|n| ast[n.kind].to_owned()));
                let name = full(&inner, ast[h.name.kind]);
                add(format!("{name}::rec"), None, Some(&name));
                for c in ctors {
                    if ast.shares_name(c.kind.name) {
                        add(format!("{name}::{}", ast[c.kind.name.kind]), None, Some(&name));
                    } else {
                        add(full(&inner, ast[c.kind.name.kind]), Some(c.kind.name.span), Some(&name));
                    }
                }
                add(name, Some(h.name.span), None);
            }
            Item::Struct(h, _, fields) | Item::Coinductive(h, _, fields) => {
                inner.extend(qualifier(ast, h.name).iter().map(|n| ast[n.kind].to_owned()));
                let name = full(&inner, ast[h.name.kind]);
                for f in fields { add(format!("{name}::{}", ast[f.kind.name.kind]), None, Some(&name)) }
                add(format!("{name}::mk"), None, Some(&name));
                add(name, Some(h.name.span), None);
            }
        }
        self.regions.push(Region { span: decl.span, scope: inner, binders: HashSet::new() });
    }

    /// A module with `export` lines passes on only those. Any other module
    /// passes on everything it imports.
    fn passed_on(&self) -> impl Iterator<Item = &Import> {
        let facade = self.imports.iter().any(|i| i.export);
        self.imports.iter().filter(move |i| i.export || !facade)
    }

    fn region(&self, span: Span) -> Option<usize> {
        let i = self.regions.partition_point(|r| r.span.start <= span.start).checked_sub(1)?;
        within(self.regions[i].span, span).then_some(i)
    }

    fn binders(&mut self, ast: &Ast<'_>) {
        let mut names: Vec<Name> = vec![];
        for d in &ast.decls {
            if let Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) | Item::Struct(h, ..)
                | Item::Inductive(h, ..) | Item::Coinductive(h, ..) = &d.kind.item {
                names.extend(h.params.iter().map(|p| p.kind.name));
            }
            // A later parameter or field type can mention an earlier one.
            if let Item::Struct(_, _, fields) | Item::Coinductive(_, _, fields) = &d.kind.item {
                names.extend(fields.iter().map(|f| f.kind.name));
            }
            if let Item::Inductive(_, _, ctors) = &d.kind.item {
                names.extend(ctors.iter().flat_map(|c| c.kind.params.iter().map(|p| p.kind.name)));
            }
        }
        for e in &ast.exprs {
            match &e.kind {
                Expr::Lambda(params, _) => names.extend(params.iter().map(|p| p.kind.name)),
                Expr::If { capture: Some(n), .. } => names.push(*n),
                _ => {}
            }
        }
        for s in &ast.stmts {
            if let Stmt::Bind { name, .. } | Stmt::For { capture: name, .. } = &s.kind { names.push(*name) }
        }
        for p in &ast.patterns {
            match &p.kind {
                Pattern::Path(path, None) if let [n] = path.as_slice() => names.push(*n),
                Pattern::Field(n, _) => names.push(*n),
                _ => {}
            }
        }
        for s in &ast.syntax {
            match s {
                Surface::WithinFor(_, n, _)
                    | Surface::WithinUntyped(_, n) => names.push(*n),
                Surface::Invert(_, ns) => names.extend(ns),
                Surface::Section(_, params) | Surface::NamedTuple(_, params) | Surface::Method(_, params, _) =>
                    names.extend(params.iter().map(|p| p.kind.name)),
                _ => {}
            }
        }
        for n in names {
            if let Some(i) = self.region(n.span) { self.regions[i].binders.insert(ast[n.kind].to_owned()); }
        }
    }

    fn collect(&mut self, ast: &Ast<'_>, text: &str) {
        let mut paths: Vec<&[Name]> = vec![];
        for d in &ast.decls {
            if let Item::Register(_, p) | Item::LinkedDesignation(_, p) = &d.kind.item { paths.push(p) }
        }
        for e in &ast.exprs {
            if let Expr::Path(p) | Expr::Corec { target: p, .. } = &e.kind { paths.push(p) }
        }
        for p in &ast.patterns {
            if let Pattern::Path(path, args) = &p.kind && (args.is_some() || path.len() > 1) { paths.push(path) }
        }
        for s in &ast.syntax {
            if let Surface::Unfolding(_, p) = s { paths.push(p) }
        }
        let mut seen = HashSet::new();
        for p in paths {
            // Skip the heads that notation stands for.
            if p.iter().any(|n| &text[n.span] != ast[n.kind]) || !seen.insert(p[0].span.start) { continue }
            let Some(region) = self.region(p[0].span) else { continue };
            self.uses.push(Use { segments: p.iter().map(|n| (n.span, ast[n.kind].to_owned())).collect(), region });
        }
    }
}

/// A set of declarations.
#[derive(Clone)]
struct Set(Vec<u64>);

impl Set {
    fn has(&self, i: usize) -> bool { self.0[i / 64] >> (i % 64) & 1 == 1 }
    fn add(&mut self, i: usize) { self.0[i / 64] |= 1 << (i % 64) }
    fn drop(&mut self, i: usize) { self.0[i / 64] &= !(1 << (i % 64)) }
    fn join(&mut self, other: &Set) { for (a, b) in self.0.iter_mut().zip(&other.0) { *a |= b } }
    fn iter(&self) -> impl Iterator<Item = usize> {
        self.0.iter().enumerate().flat_map(|(w, &bits)| (0..64).filter(move |b| bits >> b & 1 == 1).map(move |b| w * 64 + b))
    }
}

#[derive(PartialEq, Clone, Copy, Debug)]
enum Found { One(usize), Many, Absent }

/// What names mean in every module, before or after the change.
#[derive(Default)]
struct View {
    names: Vec<String>,
    owners: Vec<usize>,
    named: HashMap<String, Vec<usize>>,
    /// The declarations that a full module path names.
    paths: HashMap<String, usize>,
    /// Per module: the names chosen by an import, and those of plain imports.
    chosen: Vec<Set>,
    open: Vec<Set>,
}

impl View {
    fn find(&self, file: usize, name: &str) -> Found {
        let Some(all) = self.named.get(name) else { return Found::Absent };
        if let Some(&i) = all.iter().find(|&&i| self.owners[i] == file) { return Found::One(i) }
        for set in [&self.chosen[file], &self.open[file]] {
            let mut hits = all.iter().filter(|&&i| set.has(i));
            if let Some(&i) = hits.next() { return if hits.next().is_some() { Found::Many } else { Found::One(i) } }
        }
        Found::Absent
    }

    fn resolve(&self, file: usize, scope: &[String], name: &str) -> Found {
        for n in (0..=scope.len()).rev() {
            let found = if n == 0 { self.find(file, name) } else { self.find(file, &format!("{}::{name}", scope[..n].join("::"))) };
            if found != Found::Absent { return found }
        }
        self.paths.get(name).map_or(Found::Absent, |&i| Found::One(i))
    }
}

struct Project {
    files: Vec<Source>,
    /// The new full name of each renamed declaration.
    renamed: HashMap<Id, String>,
}

impl Project {
    fn view(&self, new: bool) -> View {
        let mut v = View::default();
        let mut first = vec![];
        for (i, f) in self.files.iter().enumerate() {
            first.push(v.names.len());
            for (j, d) in f.declared.iter().enumerate() {
                let name = if new { self.renamed.get(&(i, j)).unwrap_or(&d.name) } else { &d.name };
                let id = v.names.len();
                let all = v.named.entry(name.clone()).or_default();
                if let Some(&old) = all.iter().find(|&&k| v.owners[k] == i) {
                    eprintln!("{}: both `{}` and `{}` are now `{name}`", f.module, f.declared[old - first[i]].name, d.name);
                }
                all.push(id);
                v.paths.insert(format!("{}::{name}", f.module), id);
                v.names.push(name.clone());
                v.owners.push(i);
            }
        }
        let empty = Set(vec![0; v.names.len().div_ceil(64)]);
        let index: HashMap<&str, usize> = self.files.iter().enumerate().map(|(i, f)| (&*f.module, i)).collect();
        let mut public = vec![None; self.files.len()];
        for i in 0..self.files.len() { self.export(i, &v, &first, &index, &empty, &mut public) }
        for f in &self.files {
            let (chosen, open) = self.imported(f.imports.iter(), &first, &index, &empty, &public);
            v.chosen.push(chosen);
            v.open.push(open);
        }
        v
    }

    fn export(&self, i: usize, v: &View, first: &[usize], index: &HashMap<&str, usize>, empty: &Set, public: &mut Vec<Option<Set>>) {
        if public[i].is_some() { return }
        let f = &self.files[i];
        for im in f.passed_on() {
            if let Some(&j) = index.get(&*im.module) { self.export(j, v, first, index, empty, public) }
        }
        let (mut all, mut open) = self.imported(f.passed_on(), first, index, empty, public);
        // A name chosen with `import m::{name}` hides the same name from
        // other imports, and the module's own declarations hide both.
        for id in all.iter() { for &k in &v.named[&v.names[id]] { if !all.has(k) { open.drop(k) } } }
        all.join(&open);
        for (j, d) in f.declared.iter().enumerate() {
            for &k in &v.named[&v.names[first[i] + j]] { all.drop(k) }
            if !d.private { all.add(first[i] + j) }
        }
        public[i] = Some(all);
    }

    fn imported<'a>(&self, imports: impl Iterator<Item = &'a Import>, first: &[usize], index: &HashMap<&str, usize>,
        empty: &Set, public: &[Option<Set>]) -> (Set, Set)
    {
        let (mut chosen, mut open) = (empty.clone(), empty.clone());
        for im in imports {
            let Some(from) = index.get(&*im.module).and_then(|&j| public[j].as_ref()) else { continue };
            let Some(names) = &im.selection else { open.join(from); continue };
            for id in from.iter() {
                let file = first.partition_point(|&k| k <= id) - 1;
                let d = &self.files[file].declared[id - first[file]];
                if names.iter().any(|n| *n == d.name || d.owner.as_ref() == Some(n)
                    || d.name.strip_prefix(n.as_str()).is_some_and(|r| r.starts_with("::"))) { chosen.add(id) }
            }
        }
        (chosen, open)
    }
}

fn module_files(root: &Path) -> Vec<PathBuf> {
    let mut out = vec![];
    let mut dirs = vec![root.to_path_buf()];
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()) {
            if e.is_dir() { dirs.push(e) } else if e.extension().is_some_and(|x| x == "hthr") { out.push(e) }
        }
    }
    out.sort();
    out
}

fn main() {
    let mut root = PathBuf::from("lib");
    let (mut also, mut rules, mut list) = (vec![], vec![], false);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--root" => root = args.next().expect("--root DIR").into(),
            "--also" => also.push(PathBuf::from(args.next().expect("--also FILE"))),
            "--list" => list = true,
            _ => {
                let (rule, within) = a.split_once('@').unwrap_or((&a, ""));
                let alone = rule.contains("==");
                let (old, new) = match rule.split_once('=') {
                    Some((old, new)) if alone => (old.to_owned(), new[1..].to_owned()),
                    Some((old, new)) if old.contains('_') => (old.to_owned(), new.to_owned()),
                    Some((old, new)) if new.ends_with('_') => (format!("{old}_"), new.to_owned()),
                    Some((old, new)) => (format!("{old}_"), format!("{new}::")),
                    None => (format!("{rule}_"), format!("{rule}::")),
                };
                rules.push(Rule { alone, whole: alone || rule.split('=').next().unwrap().contains('_'), old, new, within: within.into() });
            }
        }
    }
    let mut files = vec![];
    for p in module_files(&root) {
        let name = p.strip_prefix(&root).unwrap().with_extension("");
        let module = name.iter().map(|s| s.to_str().unwrap()).collect::<Vec<_>>().join("::");
        files.push(Source::read(&p, &module));
    }
    for p in &also { files.push(Source::read(p, &format!("({})", p.display()))) }
    for f in &mut files {
        let module = f.module.clone();
        let fix = |m: &str| -> String {
            let mut base: Vec<&str> = module.split("::").collect();
            base.pop();
            let mut m = m;
            if let Some(rest) = m.strip_prefix("self::") { m = rest } else {
                let mut any = false;
                while let Some(rest) = m.strip_prefix("super::") { base.pop(); m = rest; any = true }
                if !any { return m.to_owned() }
            }
            base.push(m);
            base.join("::")
        };
        for i in &mut f.imports { i.module = fix(&i.module) }
        for s in &mut f.selections { s.0 = fix(&s.0) }
    }
    let mut p = Project { files, renamed: HashMap::new() };

    for (i, f) in p.files.iter().enumerate() {
        for (j, d) in f.declared.iter().enumerate() {
            let (scope, last) = d.name.rsplit_once("::").map_or(("", d.name.as_str()), |(s, l)| (s, l));
            let Some(rule) = rules.iter().find(|r| f.module.contains(&r.within)
                && (!r.alone || scope.is_empty())
                && if r.whole { last == r.old || last == format!("{}_eq", r.old) } else { last.len() > r.old.len() && last.starts_with(&r.old) })
            else { continue };
            if d.header.is_none() && !d.name.ends_with("_eq") { continue }
            let new = format!("{}{}", rule.new, &last[rule.old.len()..]);
            // `Regex_step` inside `namespace Regex` needs no second prefix.
            let mut full = new.clone();
            if !scope.is_empty() {
                let near = scope.rsplit("::").next().unwrap();
                full = match new.strip_prefix(&format!("{near}::")) {
                    Some(rest) => format!("{scope}::{rest}"),
                    None => format!("{scope}::{new}"),
                };
            }
            let last = full.rsplit("::").next().unwrap();
            if lex(last)[0].kind != Kind::Ident { eprintln!("`{}` cannot become `{full}`: `{last}` is a keyword", d.name) }
            // Constructors `T::mk` and projections `T::field` follow their type.
            for (k, m) in f.declared.iter().enumerate().filter(|(_, m)| m.owner.as_ref() == Some(&d.name)) {
                let Some(member) = m.name.strip_prefix(&format!("{}::", d.name)) else { continue };
                p.renamed.insert((i, k), format!("{full}::{member}"));
            }
            p.renamed.insert((i, j), full);
        }
    }
    if list {
        let rows: BTreeSet<_> = p.renamed.iter().map(|(&(i, j), new)| (&p.files[i].module, &p.files[i].declared[j].name, new)).collect();
        for (module, old, new) in rows { println!("{old}\t{new}\t{module}") }
        return
    }

    let before = p.view(false);
    let after = p.view(true);
    // Comments can only follow names that mean one thing.
    let mut words: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for (&(i, j), new) in &p.renamed { words.entry(&p.files[i].declared[j].name).or_default().insert(new); }
    let mut spoken = words.clone();
    spoken.retain(|word, _| !rules.iter().any(|r| r.alone && r.old == *word));
    let mut ids = vec![];
    for (i, f) in p.files.iter().enumerate() { ids.extend((0..f.declared.len()).map(|j| (i, j))) }
    let (mut changed, mut longer) = (0, 0);
    for (i, f) in p.files.iter().enumerate() {
        let mut edits: BTreeMap<u32, (u32, String)> = BTreeMap::new();
        for (j, d) in f.declared.iter().enumerate() {
            let (Some(new), Some(span)) = (p.renamed.get(&(i, j)), d.header) else { continue };
            let scope = d.name.rsplit_once("::").map_or(String::new(), |(s, _)| format!("{s}::"));
            edits.insert(span.start, (span.end, new[scope.len()..].to_owned()));
        }
        for (module, name, full) in &f.selections {
            let hit = p.renamed.iter().find(|&(&(k, j), _)| p.files[k].declared[j].name == *full && reaches(&p, module, k));
            if let Some((_, new)) = hit {
                let start = name.span.end - full.len() as u32;
                edits.insert(start, (name.span.end, new.clone()));
            }
        }
        for u in &f.uses {
            let r = &f.regions[u.region];
            let name = u.segments.iter().map(|s| s.1.as_str()).collect::<Vec<_>>().join("::");
            let Found::One(id) = before.resolve(i, &r.scope, &name) else {
                if words.contains_key(name.as_str()) { eprintln!("{}: `{name}` does not resolve", f.path.display()) }
                continue
            };
            let local = u.segments.len() == 1 && r.binders.contains(&name);
            let new_scope = scope_after(&p, i, u.region);
            let same = |n: &str| after.resolve(i, &new_scope, n) == Found::One(id);
            let renamed = p.renamed.get(&ids[id]);
            let old = &before.names[id];
            if local {
                if renamed.is_some() { eprintln!("{}: `{name}` is also a local name in this declaration", f.path.display()) }
                continue
            }
            // The elaborator knows a recursive call by the bare name.
            let itself = ids[id].0 == i && f.declared[ids[id].1].header.is_some_and(|h| within(r.span, h));
            if itself && let Some(full) = renamed {
                let bare = full.rsplit("::").next().unwrap().to_owned();
                if r.binders.contains(&bare) { eprintln!("{}: `{full}` calls itself but also binds `{bare}`", f.path.display()) }
                edits.insert(u.segments[0].0.start, (u.segments.last().unwrap().0.end, bare));
                continue
            }
            let new = match renamed {
                None if same(&name) => continue,
                Some(full) => {
                    // Keep a shorter spelling that the source already used.
                    let cut = old.len() - name.len().min(old.len());
                    let short = (old.ends_with(&name) && full.starts_with(&old[..cut])).then(|| full[cut..].to_owned());
                    [short, Some(full.clone())].into_iter().flatten().find(|n| same(n))
                }
                None => Some(old.clone()).filter(|n| same(n)),
            }.unwrap_or_else(|| {
                longer += 1;
                let n = format!("{}::{}", p.files[ids[id].0].module, after.names[id]);
                eprintln!("{}: `{name}` in `{}` needs `{n}`{}", f.path.display(), new_scope.join("::"), if same(&n) { "" } else { " (does not resolve)" });
                n
            });
            edits.insert(u.segments[0].0.start, (u.segments.last().unwrap().0.end, new));
        }
        for &span in &f.idents {
            let word = &f.text.as_str()[span];
            if words.contains_key(word) && edits.range(..=span.start).next_back().is_none_or(|(_, e)| e.0 < span.end)
                && !f.uses.iter().any(|u| u.segments.iter().any(|s| s.0 == span)) {
                eprintln!("{}:{}: `{word}` is not a use this tool understands", f.path.display(), f.text[..span.start as usize].lines().count());
            }
        }
        let mut out = String::with_capacity(f.text.len());
        let mut at = 0;
        for (start, (end, new)) in edits {
            out.push_str(&f.text[at..start as usize]);
            out.push_str(&new);
            at = end as usize;
        }
        out.push_str(&f.text[at..]);
        let out = comments(&out, &spoken);
        if out != f.text {
            changed += 1;
            std::fs::write(&f.path, out).unwrap();
        }
    }
    println!("{} names, {changed} files, {longer} uses need a module path", p.renamed.len());
}

fn reaches(p: &Project, module: &str, file: usize) -> bool {
    p.files[file].module == module || p.files.iter().find(|f| f.module == module)
        .is_some_and(|f| f.passed_on().any(|i| reaches(p, &i.module, file)))
}

/// The namespaces around a declaration once it has its new name.
fn scope_after(p: &Project, file: usize, region: usize) -> Vec<String> {
    let r = &p.files[file].regions[region];
    p.files[file].declared.iter().position(|d| d.header.is_some_and(|h| within(r.span, h)))
        .and_then(|j| p.renamed.get(&(file, j)))
        .map_or_else(|| r.scope.clone(), |n| {
            let mut s: Vec<_> = n.split("::").map(str::to_owned).collect();
            s.pop();
            s
        })
}

fn comments(text: &str, words: &HashMap<&str, BTreeSet<&str>>) -> String {
    text.split_inclusive('\n').map(|line| {
        let Some(at) = line.find("//") else { return line.to_owned() };
        let mut out = line[..at].to_owned();
        let mut word = String::new();
        for c in line[at..].chars().chain(['\0']) {
            if c.is_alphanumeric() || c == '_' || c == '\'' { word.push(c); continue }
            match words.get(word.as_str()) {
                Some(new) if new.len() == 1 => out.push_str(new.first().unwrap()),
                _ => out.push_str(&word),
            }
            word.clear();
            if c != '\0' { out.push(c) }
        }
        out
    }).collect()
}
