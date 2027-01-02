#![forbid(unsafe_code)]
//! Checked flat and nominal modules in elab-v2-arena's flat namespace. Imports
//! retain the transitive slot closure in postorder within each arithmetic phase.
//! Explicit exports narrow the forwarded names without changing those slots.
//! Ambiguous names are errors.
//! Cache integrity assumes local writers: checksums detect damage, not forgery.
use heather_trace as trace;
use heather_k1::hash::{HashMap, HashSet};
use heather_elab_v2_arena::{Called, Wrong, strict, Access, BlockForm, Form, Learned, LeftOut, Module, Lends, ResourceSig, default_tactic, derive_wire};
use heather_k1::{self as k, Decl, Expr, Node, wire};
use heather_syntax_v2::{self as s, Item};
use std::{collections::{BTreeMap, BTreeSet}, fs, io::{self, Result}, path::{Path, PathBuf}, sync::{Arc, OnceLock}, time::Duration};
pub mod editor;
mod failures;
pub use failures::{Failures, failures};
pub mod files;
mod folder;
pub use folder::{LibraryLock, folder, lock_library};
mod nominal;
mod lazy;
mod answers;
mod content;
mod symbol;
pub use symbol::Symbol;
use symbol::{Names, Slots, Symbols};
pub use lazy::{Client, Elaborated, Number, ResourceFnSummary, ResourceSummary, Statements};
pub use heather_elab_v2_arena::{registry, ReachableCall, Warning};
mod registry_cache;
use heather_elab_v2_arena::sha;
mod reference;
pub use reference::{Report, reference, reference_where};
mod pack;
mod receipt;
mod schedule;
mod seen;
mod storage;
mod together;
pub use registry::{
    DesignationRow, InstanceRow, RegistryDelta, RegistryReads, RegistryRow, RegistryView,
};
pub use answers::{keep, kept};
pub use sha::digest;
pub use schedule::map;
use content::Contents;
use schedule::Finished;
use seen::Seen;
use sha::Sha256;
use together::{Crew, Turn, Walker};
pub use storage::{LazyRegistryView, Linked, Segment, prune_registry_sidecars};

pub type Hash = [u8; 32];
type Modules = BTreeMap<String, Segment>;

/// An external function axiom declared with `extern <abi> fn <name> [as "<symbol>"]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternFnDecl {
    /// Module-relative qualified Heather name (e.g. `c_add` or `Foo::c_add`).
    pub name: String,
    /// ABI identifier written after `extern` (e.g. `"C"`).
    pub abi: String,
    /// Linker symbol name (unquoted `as "..."`, or the bare Heather name by default).
    pub symbol: String,
}

/// What the source of a module declares, without what is generated from it.
#[derive(Clone, Debug, Default)]
pub struct Declared {
    pub count: usize,
    /// Ephemeral `test theorem` declarations in this module.
    pub tests: usize,
    pub axioms: Vec<String>,
    /// External function declarations (`extern C fn ...`), which are also recorded in `axioms`.
    pub extern_fns: Vec<ExternFnDecl>,
    /// Number of kernel `Decl::Axiom` entries verified in the compiled segment.
    pub kernel_axioms: usize,
}

fn collect_extern_fns(ast: &s::Ast<'_>, ids: &[s::DeclId], scope: &str, out: &mut Vec<ExternFnDecl>) {
    for &id in ids {
        match &ast[id].kind.item {
            Item::Namespace(n, inner) => {
                let next = if ast[n.kind] == "section" {
                    scope.to_owned()
                } else {
                    format!("{scope}{}::", ast[n.kind])
                };
                collect_extern_fns(ast, inner, &next, out);
            }
            Item::Mutual(inner) => collect_extern_fns(ast, inner, scope, out),
            Item::Axiom(h, _) => {
                if let Some((abi, sym)) = ast.extern_fn(id) {
                    let qualifier: String = Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                    let bare = ast[h.name.kind];
                    let symbol = sym.and_then(|s| s::extern_symbol_str(ast[s.kind]).ok()).unwrap_or(bare);
                    out.push(ExternFnDecl {
                        name: format!("{scope}{qualifier}{bare}"),
                        abi: ast[abi.kind].to_owned(),
                        symbol: symbol.to_owned(),
                    });
                }
            }
            _ => {}
        }
    }
}

impl Declared {
    fn of(ast: &s::Ast<'_>) -> Self {
        let mut found = Self::default();
        for (i, decl) in ast.decls.iter().enumerate() {
            let id = s::DeclId(i as u32);
            match &decl.kind.item {
                Item::Import(_) | Item::Namespace(..) | Item::Mutual(_) | Item::Register(..)
                | Item::LinkedDesignation(..) => continue,
                Item::Inductive(..) if ast.arguments_of(id).is_some() => continue,
                Item::Theorem(..) if ast.is_test(id) => {
                    found.tests += 1;
                    continue
                }
                // `generate ext(P);` has the syntax of an axiom. The kernel checks what it makes.
                Item::Axiom(..) if !matches!(derive_wire::request(ast, id), Ok(None)) => {}
                Item::Axiom(h, _) => found.axioms.push(ast[h.name.kind].to_owned()),
                _ => {}
            }
            found.count += 1;
        }
        collect_extern_fns(ast, &ast.roots, "", &mut found.extern_fns);
        found
    }
}

#[derive(Debug, Default)]
pub struct Build {
    /// Every module, except after `check_files`.
    pub modules: Modules,
    /// Only misses enter the elaborator. Hits are the complement.
    pub checked: BTreeSet<String>,
    pub batches: Vec<Vec<String>>,
    pub declared: BTreeMap<String, Declared>,
    /// What each file writes differently than agreed, in its order.
    pub warnings: BTreeMap<String, Vec<Warning>>,
    /// How long each of `modules` took, whether checked or read from the cache.
    pub times: BTreeMap<String, Duration>,
    /// Nobody deletes the results while they are in use.
    _folders: Option<folder::Folders>,
}

#[derive(Debug)]
pub struct Signature {
    pub name: String,
    pub univ_params: u16,
    /// What was checked under this name. See `content.rs`.
    pub content: Hash,
    /// All that an importer sees: the content, and how to call it.
    pub interface: Hash,
    pub unfolding: Option<Hash>,
    pub proof: Option<Hash>,
    module_opaque: bool,
    axiom: bool,
    may_be_class_alias: bool,
}

impl Signature {
    pub fn reducible(&self) -> bool { self.unfolding.is_some() }
    pub fn is_theorem(&self) -> bool { self.proof.is_some() && !self.module_opaque }
    pub fn is_axiom(&self) -> bool { self.axiom }
    /// Whether an importer looks at its body. A tactic written in Heather
    /// looks at proofs.
    fn opens(&self, live: bool) -> bool { self.reducible() || live && self.proof.is_some() }
}

fn invalid(e: impl std::fmt::Debug) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}"))
}

/// A rejected source range of the module that is being built.
#[derive(Debug)]
struct Refusal {
    span: s::Span,
    message: String,
    notes: Vec<(s::Span, String)>,
    /// Rejected while encoding the checked module for storage, which `editor::every_error` does not run.
    storage: bool,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.message) }
}
impl std::error::Error for Refusal {}

fn refuse(span: s::Span, message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, Refusal { span, message: message.into(), notes: Vec::new(), storage: false })
}

fn refuse_storage(span: s::Span, message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, Refusal { span, message: message.into(), notes: Vec::new(), storage: true })
}

fn rejected(e: heather_elab_v2_arena::Error) -> io::Error {
    let message = e.to_string();
    io::Error::new(io::ErrorKind::InvalidData, Refusal { span: e.span, message, notes: e.notes, storage: false })
}

// Callers print the result as is, with the location first when there is one.
fn render(name: &str, e: io::Error, project: &impl Sources) -> io::Error {
    if e.get_ref().is_some_and(|e| e.is::<Placed>()) { return e }
    let at = |unit: &Unit<'_>, r: &Refusal| files::diagnostic_with_notes(&unit.label, unit.source, r.span, &r.message, &r.notes);
    let message = match e.get_ref().and_then(|e| e.downcast_ref::<Refusal>()) {
        Some(r) => at(project.unit(name), r),
        None => format!("{}: error: cannot build module: {e}", project.label(name)),
    };
    io::Error::new(e.kind(), message)
}

fn field(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend((bytes.len() as u64).to_le_bytes());
    out.extend(bytes);
}

fn token_bytes(source: &str, tokens: &[s::Token]) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut prev_end = None;
    for (i, t) in tokens.iter().enumerate() {
        field(&mut bytes, source[t.span].as_bytes());
        // syntax-v2 recognizes generic arguments only at an adjacent '<'.
        if t.kind == s::Kind::Lt {
            bytes.push((prev_end == Some(t.span.start)) as u8);
            // In a let binding only adjacent '<' and '-' form a bind arrow.
            bytes.push(tokens.get(i + 1).is_some_and(|next|
                next.kind == s::Kind::Minus && t.span.end == next.span.start) as u8);
        }
        prev_end = Some(t.span.end);
    }
    bytes
}

/// Name, kind and frontend facts of a declaration.
type Row = (String, u8, Hash);
type Output = Vec<(Decl, Option<Decl>)>;

// Closed tactic blocks have no source names. Use one reserved namespace
// across independently compiled siblings, regardless of installation offset.
fn symbol(module: &str, name: &str) -> Symbol {
    let module = if name.starts_with('#') { "#tactics" } else { module };
    Symbol::new(module, name)
}

// Stored as an opaque definition, opened only for the owner's own checks.
const MODULE_OPAQUE: u8 = 6;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Filter {
    pub export: bool,
    pub selection: Option<BTreeSet<String>>,
}

impl Filter {
    /// What an import statement lets through.
    fn of(ast: &s::Ast<'_>, id: s::DeclId) -> Self {
        let selection = ast.selections.iter().find(|(root, _)| *root == id).map(|(_, names)| {
            names.iter().map(|name| {
                let prefix = ast.syntax.iter().find_map(|item| match item {
                    s::Surface::Qualifier(n, path) if n == name => Some(path.as_slice()),
                    _ => None,
                }).unwrap_or_default();
                prefix.iter().chain([name]).map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
            }).collect()
        });
        Self { export: ast[id].kind.public, selection }
    }
}

/// Shape of a non-block, non-mutual declaration's emitted rows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TermsKind { Plain, Opaque, Measured, ExternLen }

/// How to import a root from its checked declarations.
enum Shape {
    /// The form is that of the main function (and its `_eq` when `Opaque` or `Measured`).
    Terms(Form, TermsKind),
    Block(BlockForm),
    /// Functions or theorems that call each other, with a form for each row.
    Together(Vec<Form>),
}

const LATE_IMPORT: &str = "imports must come before the first declaration";

struct Unit<'a> {
    label: String,
    declared: Declared,
    import_spans: Vec<s::Span>,
    filters: Vec<Filter>,
    private: BTreeSet<String>,
    source: &'a str,
    /// Every name in the text, once.
    symbols: Vec<&'a str>,
    /// Names occurring outside `test theorem` declarations, for non-test cache keys.
    non_test_symbols: Vec<&'a str>,
    imports: Vec<String>,
    // Name, kind and frontend facts (including named/implicit parameters).
    rows: Vec<Row>,
    widths: Vec<usize>,
    forms: HashMap<usize, Shape>,
    /// Source spans of `test theorem` declarations, sorted by start.
    test_spans: Vec<s::Span>,
    /// Hash of all non-test tokens in the source.
    tokens: Hash,
    /// Hash of tokens, positions, and scopes of `test theorem` declarations.
    test_tokens: Hash,
    derives: Vec<derive_wire::Request>,
    /// The declarations whose calls can run a tactic, by the last part of
    /// their names, and which. Also fields of classes, and their operators.
    runs: Vec<(&'a str, Vec<String>)>,
}

impl Unit<'_> {
    fn has_tests(&self) -> bool { !self.test_spans.is_empty() }
}

/// Whether `span` lies completely inside one of the sorted non-overlapping `skip` spans.
pub(crate) fn in_spans(span: s::Span, skip: &[s::Span]) -> bool {
    if skip.is_empty() { return false }
    let i = skip.partition_point(|s| s.end <= span.start);
    skip.get(i).is_some_and(|s| s.start <= span.start && span.end <= s.end)
}

/// Symbols appearing outside `skip_spans` (and optionally outside `import` lines).
pub(crate) fn symbols_outside<'a>(source: &str, ast: &s::Ast<'a>, skip_spans: &[s::Span], skip_imports: bool) -> HashSet<&'a str> {
    if !skip_imports && skip_spans.is_empty() {
        return ast.symbols.iter().copied().collect();
    }
    let import_end = if skip_imports {
        ast.decls.iter().filter(|d| matches!(d.kind.item, Item::Import(_))).map(|d| d.span.end).max().unwrap_or(0)
    } else { 0 };
    let is_skipped = |span: s::Span| {
        (skip_imports && span.end <= import_end) || in_spans(span, skip_spans)
    };
    let mut skip: HashSet<&str> = HashSet::default();
    let mut kept: HashSet<&str> = HashSet::default();
    for t in &ast.tokens {
        if t.kind == s::Kind::Eof { break }
        if is_skipped(t.span) {
            skip.insert(&source[t.span]);
        } else {
            kept.insert(&source[t.span]);
        }
    }
    for e in &ast.exprs {
        let target = if is_skipped(e.span) { &mut skip } else { &mut kept };
        match &e.kind {
            s::Expr::Path(path) => for n in path { target.insert(ast[n.kind]); }
            s::Expr::Project(_, n) => { target.insert(ast[n.kind]); }
            s::Expr::Corec { target: path, fields, .. } => {
                for n in path { target.insert(ast[n.kind]); }
                for f in fields { target.insert(ast[f.kind.name.kind]); }
            }
            _ => {}
        }
    }
    ast.symbols.iter().copied().filter(|name| kept.contains(name) || !skip.contains(name)).collect()
}

/// The tactics that calls in this source can run without mentioning them.
fn implied<'a>(source: &str, ast: &s::Ast<'_>, deps: &'a [Import<'_>], skip_spans: &[s::Span]) -> HashSet<&'a str> {
    implied_by(source, ast, deps.iter().flat_map(|d| &d.segment.meta.runs).map(|(h, ts)| (h.as_str(), ts.as_ref())), skip_spans)
}

fn implied_by<'a>(source: &str, ast: &s::Ast<'_>, runs: impl Iterator<Item = (&'a str, &'a [String])>, skip_spans: &[s::Span]) -> HashSet<&'a str> {
    let mut runs = runs.peekable();
    let mut found = HashSet::default();
    if runs.peek().is_none() { return found }
    let mut names = symbols_outside(source, ast, skip_spans, false);
    if ast.exprs.iter().any(|e| !in_spans(e.span, skip_spans) && matches!(e.kind, s::Expr::Binary(s::Binary::Div, ..))) { names.insert("/"); }
    for (_, tactics) in runs.filter(|r| names.contains(r.0)) { found.extend(tactics.iter().map(String::as_str)); }
    found
}

// Keep a root per publication boundary, including inside namespaces.
// Rewrap each leaf so arena lookup and helper installation retain its scope.
fn scoped_ast(source: &str) -> s::Ast<'_> {
    fn visit(ast: &mut s::Ast<'_>, id: s::DeclId, path: &mut Vec<s::Name>) {
        if let Item::Namespace(name, children) = &ast[id].kind.item {
            path.push(*name);
            for child in children.clone() { visit(ast, child, path) }
            path.pop();
        } else {
            let span = ast[id].span;
            let mut root = id;
            for &name in path.iter().rev() {
                let item = Item::Namespace(name, vec![root]);
                root = s::DeclId(ast.decls.len() as u32);
                ast.decls.push(s::Node { span, kind: s::Decl { public: false, instance: false, item } });
            }
            ast.roots.push(root);
        }
    }
    let mut ast = s::parse_file(source);
    ast.splice_sections();
    ast.add_rules();
    ast.join_recursions(source);
    for root in std::mem::take(&mut ast.roots) { visit(&mut ast, root, &mut Vec::new()) }
    ast
}

fn leaf(ast: &s::Ast<'_>, mut id: s::DeclId) -> (String, s::DeclId) {
    let mut scope = String::new();
    while let Item::Namespace(name, children) = &ast[id].kind.item {
        scope.push_str(ast[name.kind]);
        scope.push_str("::");
        id = children[0];
    }
    for n in Module::qualifier(ast, id) {
        scope.push_str(ast[n.kind]);
        scope.push_str("::");
    }
    (scope, id)
}

impl<'a> Unit<'a> {
    fn parse(source: &'a str) -> Result<Self> { Self::parse_in(source, &[]) }

    fn parse_in(source: &'a str, slots: &[Symbol]) -> Result<Self> {
        let ast = scoped_ast(source);
        if let Some(e) = ast.errors.first() {
            return Err(refuse(e.span, e.describe(source)))
        }
        if let Some((span, message)) = ast.unread().into_iter().next() { return Err(refuse(span, message)) }
        let mut import_spans = Vec::new();
        let mut imports = Vec::new();
        let mut filters = Vec::new();
        let mut private = BTreeSet::new();
        let mut rows: Vec<Row> = Vec::new();
        let mut widths = Vec::new();
        let mut forms = HashMap::default();
        let mut derives = Vec::new();
        let mut runs = Vec::new();
        let mut test_spans = Vec::new();
        let mut test_positions = Vec::new();
        let mut test_names = Vec::new();
        let defaults: HashMap<_, _> = ast.defaults.iter().copied().collect();
        // What callers see of a header besides the type, as in the name and the
        // default of a parameter.
        let headed = |tag: u8, public: bool, instance: bool, hidden: bool, opaque: bool, h: &s::Header, lends: Option<&Lends>, resources: Option<&ResourceSig>, extern_fn: Option<(s::Name, Option<s::Name>)>| {
            let mut facts = vec![tag, public as u8, instance as u8, hidden as u8, opaque as u8];
            // Defaults refer to universes by name, callers supply them by position.
            facts.extend((h.universes.len() as u64).to_le_bytes());
            for u in &h.universes { field(&mut facts, ast[u.kind].as_bytes()); }
            for p in &h.params {
                facts.push(p.kind.mode as u8);
                field(&mut facts, ast[p.kind.name.kind].as_bytes());
                // Callers insert omitted arguments. Hash token boundaries and spelling,
                // independent of trivia, source offsets and parser-local expression IDs.
                if let Some(&value) = defaults.get(&p.kind.ty) {
                    facts.push(1);
                    let span = ast[value].span;
                    let start = ast.tokens.partition_point(|t| t.span.start < span.start);
                    let end = ast.tokens.partition_point(|t| t.span.start < span.end);
                    field(&mut facts, &token_bytes(source, &ast.tokens[start..end]));
                } else { facts.push(0); }
            }
            if let Some(lends) = lends { field(&mut facts, &lends.facts()); }
            if let Some(res) = resources {
                facts.push(1);
                field(&mut facts, &res.facts());
            } else { facts.push(0); }
            if let Some((abi, sym)) = extern_fn {
                facts.push(1);
                field(&mut facts, ast[abi.kind].as_bytes());
                field(&mut facts, sym.map_or(b"".as_slice(), |s| ast[s.kind].as_bytes()));
            } else { facts.push(0); }
            // Whether callers are warned about `f` or about `f()`.
            facts.push((tag != 2 && Called::of(&ast, h) == Called::Bare) as u8);
            digest(&facts)
        };
        let given = |h: &s::Header| -> Vec<s::ExprId> { h.params.iter().filter_map(|p| defaults.get(&p.kind.ty).copied()).collect() };
        let form_of = |h: &s::Header, function: bool, lends, resources, instance, private, opaque| {
            let params = h.params.iter().map(|p| (p.kind.mode, ast[p.kind.name.kind].to_owned())).collect();
            Form { params, generic: h.params.partition_point(|p| p.kind.generic), lends, resources, instance, private, opaque, equation: None, notation: Module::notation_of(&ast, h), called: function.then(|| Called::of(&ast, h)) }
        };
        for &id in &ast.roots {
            let (scope, id) = leaf(&ast, id);
            let decl = &ast[id];
            let modifier = Module::modifier(&ast, id);
            if modifier == Some("test") {
                if let Item::Theorem(h, ..) = &decl.kind.item {
                    test_names.push((format!("{scope}{}", ast[h.name.kind]), h.name.span));
                }
                test_spans.push(decl.span);
                test_positions.push((widths.len(), scope));
                widths.push(0);
                continue
            }
            let hidden = modifier == Some("priv");
            let (h, tag) = match &decl.kind.item {
                Item::Import(p) => {
                    if !scope.is_empty() || !widths.is_empty() { return Err(refuse(decl.span, LATE_IMPORT)) }
                    filters.push(Filter::of(&ast, id));
                    import_spans.push(decl.span);
                    imports.push(p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
                    continue
                }
                Item::Register(..) | Item::LinkedDesignation(..) => {
                    widths.push(0);
                    continue
                }
                // A request that isn't one is refused where it is elaborated.
                Item::Axiom(..) if derive_wire::request(&ast, id).is_err() => {
                    widths.push(0);
                    continue
                }
                Item::Axiom(..) if let Ok(Some(mut req)) = derive_wire::request(&ast, id) => {
                    // Generators publish under the resolved family, even
                    // when the request is nested inside a different scope.
                    let mut prefix = scope.as_str();
                    while let Some(parent) = prefix.strip_suffix("::") {
                        let target = format!("{prefix}{}", req.target);
                        if rows.iter().any(|row| row.0 == target) || slots.iter().any(|s| s.name == target) {
                            req.target = target;
                            break
                        }
                        prefix = parent.rfind("::").map_or("", |i| &parent[..i + 2]);
                    }
                    let tag = if req.kind == "ext" { 2 } else { 1 };
                    rows.push((req.name(), tag, digest(req.kind.as_bytes())));
                    forms.insert(widths.len(), Shape::Terms(Form { instance: req.kind != "ext", ..Form::default() }, TermsKind::Plain));
                    widths.push(1);
                    derives.push(req);
                    continue
                }
                Item::Axiom(h, _) => (h, 0),
                Item::Fn(h, ..) if modifier == Some("interface") => (h, MODULE_OPAQUE),
                Item::Fn(h, ..) => (h, 1),
                Item::Theorem(h, ..) => (h, 2),
                Item::Mutual(ids) if ast.is_recursion(id) => {
                    let mut members = vec![];
                    for &id in ids {
                        let (decl, modifier) = (&ast[id], Module::modifier(&ast, id));
                        if ast.is_opaque(id) { return Err(refuse(decl.span, "`opaque fn` cannot have `decreases`")) }
                        let hidden = modifier == Some("priv");
                        let (h, tag, lends, resources) = match &decl.kind.item {
                            Item::Fn(h, result, _) => (h, if modifier == Some("interface") { MODULE_OPAQUE } else { 1 }, Lends::of(&ast, &h.params, *result), ResourceSig::of(&ast, id, &h.params)),
                            Item::Theorem(h, ..) => (h, 2, None, None),
                            _ => return Err(refuse(decl.span, "unsupported declaration")),
                        };
                        let facts = headed(tag, decl.kind.public, false, hidden, false, h, lends.as_ref(), resources.as_ref(), None);
                        let tactics: Vec<_> = given(h).into_iter().filter_map(|x| Some(default_tactic(&ast, x)?.to_owned())).collect();
                        if !tactics.is_empty() { runs.push((ast[h.name.kind], tactics)); }
                        let own: String = Module::qualifier(&ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                        members.push((format!("{scope}{own}{}", ast[h.name.kind]), tag, facts, form_of(h, matches!(decl.kind.item, Item::Fn(..)), lends, resources, false, hidden, false)));
                    }
                    let (theorem, count) = (members[0].1 == 2, members.len() as u32);
                    // What they share is hidden if all of them are.
                    let tag = members.iter().map(|m| m.1).min().unwrap_or(1);
                    let shared = Form { private: members.iter().all(|m| m.3.private), ..Form::default() };
                    let facts = digest(&members.iter().flat_map(|m| m.2).collect::<Vec<_>>());
                    let all = format!("{}#all", members[0].0);
                    let ends = [("#step", tag, None), ("", tag, Some(2)), ("#agrees", 2, None), ("_eq", 2, None)];
                    let mut made: Vec<(Row, Form)> = ends[usize::from(theorem)..if theorem { 2 } else { 4 }].iter()
                        .map(|&(end, tag, equation)| ((format!("{all}{end}"), tag, facts), Form { equation: equation.filter(|_| !theorem), ..shared.clone() })).collect();
                    made.extend(members.iter().map(|(name, tag, facts, form)| ((name.clone(), *tag, *facts), Form { equation: (!theorem).then_some(count), ..form.clone() })));
                    if !theorem {
                        made.extend(members.iter().map(|(name, _, facts, form)| ((format!("{name}_eq"), 2, *facts), Form { lends: None, notation: None, called: None, ..form.clone() })));
                    }
                    let hide = |name: &str| members.iter().any(|m|
                        (m.3.private && name == m.0)
                        || ((m.3.private || m.1 == MODULE_OPAQUE) && name.strip_prefix(&*m.0) == Some("_eq"))
                    ) || (shared.private || tag == MODULE_OPAQUE) && name.starts_with(&all);
                    private.extend(made.iter().map(|m| &m.0.0).filter(|name| hide(name)).cloned());
                    let (new, all): (Vec<_>, Vec<_>) = made.into_iter().unzip();
                    forms.insert(widths.len(), Shape::Together(all));
                    widths.push(new.len());
                    rows.extend(new);
                    continue
                }
                Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..) | Item::Mutual(_) => {
                    // The entire nominal declaration is public, including constructor
                    // argument modes, names, defaults and ordered universe binders.
                    let start = ast.tokens.partition_point(|t| t.span.start < decl.span.start);
                    let end = ast.tokens.partition_point(|t| t.span.start < decl.span.end);
                    let tokens = &ast.tokens[start..end];
                    if let Item::Struct(_, _, fields) = &decl.kind.item {
                        for (field, tactics) in Module::field_tactics(&ast, fields) {
                            let op = ast.syntax.iter().find_map(|s| if let s::Surface::Alias(n, op) = s && n.span == field.span { Some(ast[op.kind]) } else { None });
                            // `x / y` is `x * y⁻¹`.
                            let names = [Some(ast[field.kind]), op, (op == Some("⁻¹")).then_some("/")];
                            for name in names.into_iter().flatten() { runs.push((name, tactics.clone())); }
                        }
                    }
                    let path = Module::qualifier(&ast, id);
                    let facts = if let Some(members) = ast.arguments_of(id) {
                        // Only the parameters say what is in it.
                        let headers = members.iter().filter_map(|&id| match &ast[id].kind.item { Item::Fn(h, ..) | Item::Theorem(h, ..) => Some(h), _ => None });
                        let mut facts = vec![];
                        for h in headers {
                            facts.extend((h.params.len() as u64).to_le_bytes());
                            for p in &h.params {
                                let span = ast[p.kind.ty].span;
                                let [start, end] = [span.start, span.end].map(|at| ast.tokens.partition_point(|t| t.span.start < at));
                                facts.push(p.kind.mode as u8);
                                field(&mut facts, ast[p.kind.name.kind].as_bytes());
                                field(&mut facts, &token_bytes(source, &ast.tokens[start..end]));
                            }
                        }
                        digest(&facts)
                    } else if let Some(first) = path.first() {
                        // The scope is already part of each slot name. Exclude
                        // just the prefix and its separators from nominal facts.
                        let i = tokens.partition_point(|t| t.span.start < first.span.start);
                        let mut canonical = tokens.to_vec();
                        canonical.drain(i..i + 2 * path.len());
                        digest(&token_bytes(source, &canonical))
                    } else {
                        digest(&token_bytes(source, tokens))
                    };
                    let (tag, names) = nominal::names(&ast, id)?;
                    forms.insert(widths.len(), Shape::Block(BlockForm::of(&ast, &scope, id)));
                    widths.push(names.len());
                    for (i, name) in names.into_iter().enumerate() {
                        if hidden { private.insert(format!("{scope}{name}")); }
                        rows.push((format!("{scope}{name}"), if i == 0 { tag } else { nominal::GENERATED }, facts));
                    }
                    continue
                }
                _ => return Err(refuse(decl.span, "unsupported declaration")),
            };
            let extern_fn = ast.extern_fn(id);
            let is_fn = matches!(decl.kind.item, Item::Fn(..)) || extern_fn.is_some();
            let lends = match &decl.kind.item {
                Item::Fn(h, result, _) if !decl.kind.instance => Lends::of(&ast, &h.params, *result),
                Item::Axiom(h, result) if extern_fn.is_some() => Lends::of(&ast, &h.params, *result),
                _ => None,
            };
            let resources = if is_fn && !decl.kind.instance {
                ResourceSig::of(&ast, id, &h.params)
            } else {
                None
            };
            let name = if decl.kind.instance && ast[h.name.kind] == "instance"
                && ast.syntax.iter().any(|s| matches!(s, s::Surface::Instance(root) if *root == id)) {
                // Another declaration before it is no reason for another name.
                format!("$instance{}", rows.iter().filter(|row| row.0.starts_with("$instance")).count())
            } else { format!("{scope}{}", ast[h.name.kind]) };
            let opaque = matches!(decl.kind.item, Item::Fn(..)) && ast.is_opaque(id);
            let measured = ast.has_equation(id);
            if opaque && measured {
                return Err(refuse(decl.span, "`opaque fn` cannot have `decreases`"));
            }
            if hidden { private.insert(name.clone()); }
            let facts = headed(tag, decl.kind.public, decl.kind.instance, hidden, opaque, h, lends.as_ref(), resources.as_ref(), extern_fn);
            // The loops in a function are declarations of their own.
            let before = rows.len();
            if let Item::Fn(_, _, body) = &decl.kind.item && !decl.kind.instance {
                for (i, inner) in Module::loop_names(&ast, *body).into_iter().enumerate() {
                    let row = format!("{name}::{inner}");
                    if hidden || tag == MODULE_OPAQUE { private.insert(row.clone()); }
                    rows.push((row, if i % 2 == 0 { tag } else { 2 }, facts));
                }
            }
            let loops = rows.len() - before;
            let tactics: Vec<_> = given(h).into_iter().filter_map(|x| Some(default_tactic(&ast, x)?.to_owned())).collect();
            if !tactics.is_empty() { runs.push((ast[h.name.kind], tactics)); }
            let extern_len = extern_fn.is_some() && lends.is_some();
            let kind = if measured { TermsKind::Measured }
                else if opaque { TermsKind::Opaque }
                else if extern_len { TermsKind::ExternLen }
                else { TermsKind::Plain };
            forms.insert(widths.len(), Shape::Terms(form_of(h, is_fn, lends, resources, decl.kind.instance, hidden, opaque || extern_len), kind));
            if measured {
                if hidden || tag == MODULE_OPAQUE {
                    private.insert(format!("{name}#step"));
                    private.insert(format!("{name}#agrees"));
                    private.insert(format!("{name}_eq"));
                }
                // These four slots belong to this function, unlike the shared Acc prelude.
                widths.push(loops + 4);
                rows.push((format!("{name}#step"), tag, facts));
                rows.push((name.clone(), tag, facts));
                rows.push((format!("{name}#agrees"), 2, facts));
                rows.push((format!("{name}_eq"), 2, facts));
            } else if opaque {
                private.insert(format!("{name}#def"));
                if hidden { private.insert(format!("{name}_eq")); }
                widths.push(loops + 3);
                rows.push((format!("{name}#def"), 2, facts));
                rows.push((name.clone(), tag, facts));
                rows.push((format!("{name}_eq"), 2, facts));
            } else if extern_len {
                private.insert(format!("{name}#raw"));
                if hidden { private.insert(format!("{name}_len")); }
                widths.push(loops + 3);
                rows.push((format!("{name}#raw"), 0, facts));
                rows.push((name.clone(), 1, facts));
                rows.push((format!("{name}_len"), 2, facts));
            } else {
                widths.push(loops + 1);
                rows.push((name, tag, facts));
            }
        }
        if !test_names.is_empty() {
            let row_names: HashSet<&str> = rows.iter().map(|r| r.0.as_str()).collect();
            let mut seen_tests = HashSet::default();
            for (name, span) in &test_names {
                if row_names.contains(name.as_str()) || !seen_tests.insert(name.as_str()) {
                    return Err(refuse(*span, format!("`{name}` is already declared in this module")));
                }
            }
        }
        test_spans.sort_unstable_by_key(|s| s.start);
        let end = ast.tokens.partition_point(|t| t.kind != s::Kind::Eof);
        let all_tokens = &ast.tokens[..end];
        let (tokens, test_tokens, non_test_symbols) = if test_spans.is_empty() {
            (digest(&token_bytes(source, all_tokens)), [0; 32], ast.symbols.clone())
        } else {
            let mut kept_tokens = Vec::with_capacity(all_tokens.len());
            let mut dropped_tokens = Vec::new();
            for &t in all_tokens {
                if in_spans(t.span, &test_spans) {
                    dropped_tokens.push(t);
                } else {
                    kept_tokens.push(t);
                }
            }
            let mut test_bytes = token_bytes(source, &dropped_tokens);
            for (root_idx, scope) in &test_positions {
                test_bytes.extend((*root_idx as u64).to_le_bytes());
                field(&mut test_bytes, scope.as_bytes());
            }
            let kept_syms = symbols_outside(source, &ast, &test_spans, false);
            let non_test_symbols = ast.symbols.iter().copied().filter(|s| kept_syms.contains(s)).collect();
            (digest(&token_bytes(source, &kept_tokens)), digest(&test_bytes), non_test_symbols)
        };
        Ok(Self {
            label: String::new(), declared: Declared::of(&ast), import_spans, source,
            symbols: ast.symbols, non_test_symbols, imports, filters, private, rows, widths,
            forms, test_spans, tokens, test_tokens, derives, runs,
        })
    }

    fn ast(&self) -> s::Ast<'a> {
        let mut ast = scoped_ast(self.source);
        ast.roots.drain(..self.imports.len());
        ast
    }
}

/// Leave out a proof whose theorem is known. Helper-producing roots are
/// retained by the caller so arithmetic installations stay intact.
fn state_checked(ast: &mut s::Ast<'_>, index: usize, sig: &Signature, ty: &Expr) {
    if sig.proof.is_none() { return }
    let (_, id) = leaf(ast, ast.roots[index]);
    state(ast, id, Some((sig.univ_params, ty)));
}

/// Leave the body out of a declaration. The type that it was found to have is
/// needed if the body can narrow its universes (for functions).
fn state(ast: &mut s::Ast<'_>, id: s::DeclId, known: Option<(u16, &Expr)>) {
    // Restore proof-specialized small universes from the checked Pi
    // telescope. Each remaining inferred sort can generalize at most one
    // parameter. Keep the proof for more complex constraints (e.g. two
    // binders unified by its body). Replay still compares the entire type.
    let mut small = Vec::new();
    if let Some((univ_params, mut ty)) = known && let Item::Theorem(h, ..) | Item::Fn(h, ..) = &ast[id].kind.item {
        let mut arity = h.universes.len();
        for (i, p) in h.params.iter().enumerate() {
            let Node::Pi(domain, rest) = &**ty else { return };
            ty = rest;
            // `M` in `<M: Monoid>` is a type too, and its universe can't be
            // written beside the class. In `<n: Nat>` the domain is no sort.
            if p.kind.generic && p.kind.mode == s::Mode::Annotated && matches!(&**domain, Node::Sort(_)) { return }
            if matches!(ast[p.kind.ty].kind, s::Expr::InferredSort) {
                if matches!(&**domain, Node::Sort(l) if *l == k::LevelExpr::zero()) {
                    small.push(i);
                } else {
                    arity += 1;
                }
            }
        }
        if usize::from(univ_params) != arity { return }
    }
    let item = &mut ast.decls[id.0 as usize].kind.item;
    if let Item::Theorem(h, t, _) | Item::Fn(h, t, _) = item {
        // The declarations of a namespace share the types of its parameters,
        // so a type that changes here becomes one of its own.
        for i in small {
            let p = &mut h.params[i];
            ast.exprs.push(s::Node { span: p.span, kind: s::Expr::Sort(None) });
            p.kind.ty = s::ExprId(ast.exprs.len() as u32 - 1);
        }
        let header = s::Header { name: h.name, universes: std::mem::take(&mut h.universes),
            params: std::mem::take(&mut h.params) };
        *item = Item::Axiom(header, *t);
    }
}

/// Pre-encoded theorem declaration produced by a non-zero parallel helper walker
/// in uncompacted slot numbering, avoiding `Arc<k1::Node>` export.
#[derive(Clone)]
pub(crate) struct RemoteRow {
    pub tag: u8,
    pub univ_params: u16,
    pub sig_bytes: Vec<u8>,
    pub body_bytes: Option<Vec<u8>>,
    pub lifted_name: Option<String>,
    pub learned: Option<Learned>,
    pub too_deep: bool,
}

/// Declarations produced by elaborating one top-level AST root.
#[derive(Clone)]
pub(crate) enum RootRows {
    /// Arena-backed checked entries living in the owning `Module`'s `k1_arena::Arena`.
    Local {
        start: usize,
        batch: Vec<heather_elab_v2_arena::Checked>,
    },
    /// Pre-encoded wire rows from a parallel theorem helper worker.
    Remote {
        rows: Vec<RemoteRow>,
        binder_doms: Vec<registry_cache::RawHypDom>,
    },
}

impl RootRows {
    fn empty() -> Self {
        Self::Local { start: 0, batch: Vec::new() }
    }

    fn len(&self) -> usize {
        match self {
            Self::Local { batch, .. } => batch.iter().map(heather_elab_v2_arena::Checked::width).sum(),
            Self::Remote { rows, .. } => rows.len(),
        }
    }

    fn helper_tag(&self, idx: usize) -> Option<u8> {
        match self {
            Self::Local { batch, .. } => {
                let mut left = idx;
                for item in batch {
                    let w = item.width();
                    if left < w {
                        return Some(match item {
                            heather_elab_v2_arena::Checked::Term(t) => match t.decl {
                                k1_arena::check::Decl::Axiom(_) => 0,
                                k1_arena::check::Decl::Def(..) => 1,
                                k1_arena::check::Decl::Theorem(..) => 2,
                            },
                            heather_elab_v2_arena::Checked::Block(_) => if left == 0 { nominal::IND } else { nominal::GENERATED },
                            heather_elab_v2_arena::Checked::Coind(_) => if left == 0 { nominal::COIND } else { nominal::GENERATED },
                        });
                    }
                    left -= w;
                }
                None
            }
            Self::Remote { rows, .. } => rows.get(idx).map(|r| r.tag),
        }
    }
}

// One callback can publish many slots. Keep compact arena-backed `Checked` handles
// directly instead of eagerly exporting every declaration to `Arc<k1::Node>`.
fn elaborate(m: &mut Module, ast: &mut s::Ast<'_>) -> Result<RootRows> {
    let start = m.len();
    let mut batch = Vec::new();
    m.extend_in_place(ast, |d| batch.push(d)).map_err(rejected)?;
    let width: usize = batch.iter().map(heather_elab_v2_arena::Checked::width).sum();
    if start + width != m.len() { return Err(invalid("declaration width")) }
    Ok(RootRows::Local { start, batch })
}

fn export_roots(m: &Module, roots: &[RootRows]) -> Result<Output> {
    let _phase = trace::phase("export");
    let mut out = Vec::new();
    for root in roots {
        match root {
            RootRows::Local { start, batch } => {
                for d in m.reference_batch(*start, batch).map_err(invalid)? {
                    if let Some((_, width)) = nominal::layout(&d) {
                        let arity = nominal::arities(&d)?;
                        let mut block = Some(d);
                        let base = out.len();
                        for remaining in (1..=width).rev() {
                            let id = (*start + (out.len() - base)) as u32;
                            let root = m.arena().decl_type(id).map_err(invalid)?;
                            let ty = m.arena().export(root).map_err(invalid)?;
                            out.push((Decl::Axiom { univ_params: arity(remaining)?, ty }, block.take()));
                        }
                    } else {
                        out.push((d, None));
                    }
                }
            }
            RootRows::Remote { rows, .. } => {
                for row in rows {
                    let bytes = row.body_bytes.as_deref().unwrap_or(&row.sig_bytes);
                    let mut ds = wire::decode(bytes).map_err(invalid)?;
                    if ds.len() != 1 { return Err(invalid("expected one declaration")) }
                    out.push((ds.pop().unwrap(), None));
                }
            }
        }
    }
    Ok(out)
}

fn encode_remote_root(m: &Module, enc: &mut k1_arena::WireV2Encoder, root: RootRows) -> Result<RootRows> {
    let RootRows::Local { start, batch } = root else { return Ok(root) };
    let arena = m.arena();
    let mut rows = Vec::with_capacity(batch.len());
    let mut expr_roots = Vec::with_capacity(batch.len() * 2);
    let mut id = start as u32;
    for item in &batch {
        match item {
            heather_elab_v2_arena::Checked::Term(t) => {
                let univ_params = arena.decl_params(id).map_err(invalid)?;
                let lifted_name = m.lifted_name(id).map(str::to_owned);
                let learned = m.learned(id).map_err(rejected)?;
                let learned = (learned != Learned::default()).then_some(learned);
                let (tag, ty, body_opt, reducible) = match t.decl {
                    k1_arena::check::Decl::Axiom(ty) => (0u8, ty, None, false),
                    k1_arena::check::Decl::Def(ty, body) => (1u8, ty, Some(body), true),
                    k1_arena::check::Decl::Theorem(ty, body) => (2u8, ty, Some(body), false),
                };
                expr_roots.push(ty);
                if let Some(b) = body_opt { expr_roots.push(b); }
                let mut too_deep = false;
                let (sig_bytes, body_bytes) = if let Some(body) = body_opt {
                    let mut sig = Vec::new();
                    match enc.encode_def_and_sig(&arena, univ_params, ty, body, reducible, true, &mut Ok, &mut sig) {
                        Ok(stored) => (sig, Some(stored)),
                        Err(k::Error::Wire | k::Error::Depth) => { too_deep = true; (Vec::new(), Some(Vec::new())) }
                        Err(e) => return Err(invalid(e)),
                    }
                } else {
                    let sig = match enc.encode(&arena, &[k1_arena::WireDecl::Axiom { univ_params, ty }], true, &mut Ok) {
                        Ok(b) => b,
                        Err(k::Error::Wire | k::Error::Depth) => { too_deep = true; Vec::new() }
                        Err(e) => return Err(invalid(e)),
                    };
                    (sig, None)
                };
                rows.push(RemoteRow { tag, univ_params, sig_bytes, body_bytes, lifted_name, learned, too_deep });
                id += 1;
            }
            heather_elab_v2_arena::Checked::Block(_) | heather_elab_v2_arena::Checked::Coind(_) => {
                return Err(invalid("unexpected nominal declaration from parallel theorem worker"));
            }
        }
    }
    let mut binder_doms = Vec::new();
    if !expr_roots.is_empty() {
        let mut visited = vec![0u8; arena.nodes().len()];
        registry_cache::collect_arena_binder_doms(&arena, &expr_roots, &mut visited, &mut binder_doms);
    }
    Ok(RootRows::Remote { rows, binder_doms })
}

enum ImportRows {
    Range(std::ops::Range<usize>),
    Sparse(Vec<usize>),
}

impl ImportRows {
    fn len(&self) -> usize {
        match self {
            Self::Range(r) => r.len(),
            Self::Sparse(v) => v.len(),
        }
    }

    fn is_empty(&self) -> bool { self.len() == 0 }

    fn iter(&self) -> ImportRowsIter<'_> {
        match self {
            Self::Range(r) => ImportRowsIter::Range(r.clone()),
            Self::Sparse(v) => ImportRowsIter::Sparse(v.iter()),
        }
    }
}

enum ImportRowsIter<'a> {
    Range(std::ops::Range<usize>),
    Sparse(std::slice::Iter<'a, usize>),
}

impl Iterator for ImportRowsIter<'_> {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        match self {
            Self::Range(r) => r.next(),
            Self::Sparse(it) => it.next().copied(),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Range(r) => r.size_hint(),
            Self::Sparse(it) => it.size_hint(),
        }
    }
}

struct Import<'a> {
    project: &'a dyn Sources,
    segment: &'a Segment,
    roots: std::ops::Range<usize>,
    rows: ImportRows,
    phase: u8,
}

impl<'a> Import<'a> {
    fn forms(&self) -> Result<&'a HashMap<usize, Shape>> {
        Ok(&self.project.parse(&self.segment.name)?.forms)
    }
}

// Before `#nat/0` is installed, + elaborates to structural recursion.
// Replay sibling prefixes in that same environment, preserving dependency
// order within each phase.
pub(crate) fn is_lifted(name: &str) -> bool { name.contains("#proof/") }

fn imports<'a>(project: &'a dyn Sources, segment: &'a Segment, plan: &mut Vec<Import<'a>>) {
    for part in &segment.meta.phase_parts {
        plan.push(Import {
            project,
            segment,
            roots: part.roots.clone(),
            rows: ImportRows::Range(part.rows.clone()),
            phase: part.phase,
        });
    }
}


/// What one pass over a module found, by its roots. A walker that left early
/// has fewer.
struct Pass {
    /// The first root that it went over. There is nothing for the ones before.
    first: usize,
    roots: Vec<RootRows>,
    delta: RegistryDelta,
    reads: RegistryReads,
    test_reads: RegistryReads,
    asked: BTreeSet<Arc<str>>,
    /// What each root declares, apart from proofs of theorems. Empty for a
    /// pass that no other has to agree with.
    prints: Vec<Hash>,
    /// What each root says differently than agreed.
    warnings: Vec<Vec<Warning>>,
}

struct Compiled {
    /// The imports that were loaded.
    touched: Vec<usize>,
    restarts: usize,
    roots: Vec<RootRows>,
    /// Universe parameter arity per emitted row.
    arities: Vec<u16>,
    /// By row, for those that have any.
    learned: BTreeMap<usize, Learned>,
    warnings: Vec<Warning>,
    layout: Vec<u8>,
    delta: RegistryDelta,
    reads: RegistryReads,
    test_reads: RegistryReads,
    asked: BTreeSet<Arc<str>>,
}

fn access(open: bool, private: bool) -> Access {
    match (open, private) {
        (true, _) => Access::Open,
        (_, true) => Access::Private,
        _ => Access::Unselected,
    }
}

// Aligned with the slots of the import plan.
fn private_slots(deps: &[Import<'_>]) -> Vec<bool> {
    let total: usize = deps.iter().map(|d| d.rows.len()).sum();
    let mut out = Vec::with_capacity(total);
    for dep in deps {
        let seg = dep.segment;
        let has_priv = !seg.private.is_empty();
        let own = seg.own_symbols();
        for i in dep.rows.iter() {
            let sym = own[i];
            out.push(sym.is_lifted() || (has_priv && seg.private.contains(&sym.name)));
        }
    }
    out
}

/// The class of an operator, as the module that linked it meant it. `named`
/// has all slots with the name of that class.
fn class_of(deps: &[Import<'_>], slots: &[Symbol], row: &DesignationRow, named: &[usize]) -> Result<usize> {
    let owner = deps.iter().find(|d| d.segment.registry_delta.designations.contains(row))
        .ok_or_else(|| invalid("unknown designation"))?.segment;
    let class = owner.known_as(&row.class_sym);
    named.iter().copied().find(|&i| Some(slots[i]) == class).ok_or_else(|| invalid("unknown designation class"))
}

/// What loads the imports of a module.
trait Load {
    /// Load what the module asked for, and tell whether that was anything. The
    /// flag tells whether the module published something in spite of it.
    fn supply(&mut self, m: &mut Module, published: bool) -> Result<bool>;
    /// Which imports are loaded, as far as that matters.
    fn slots(&self) -> &[bool];
    /// Those that were compared before this one began ([Contents::check]).
    fn compared(&self) -> &[bool] { &[] }
}

/// A module on the way through its declarations, for another walker.
struct Fork {
    module: Module,
    slots: Vec<bool>,
    compared: Vec<bool>,
    /// The root that comes next.
    next: usize,
}

/// Do one step. If it asked for more imports, do just that step again, and also
/// if its error could say more.
fn attempt<T>(m: &mut Module, load: &mut dyn Load, mut step: impl FnMut(&mut Module) -> Result<T>) -> Result<T> {
    let start = m.len();
    let mut explain = false;
    loop {
        let (before, count) = (m.registry_reads(), m.asked_count());
        m.told_less();
        if explain { m.set_format_on_demand(true); }
        let result = step(m);
        if explain { m.set_format_on_demand(false); }
        // The next attempt asks again. What is asked while imports are loaded has to stay,
        // since they are loaded only once.
        let (reads, asked) = (m.registry_reads(), m.take_asked(count));
        m.restore_reads(before);
        if !load.supply(m, m.len() != start)? {
            if result.is_ok() || !m.told_less() {
                m.restore_reads(reads);
                m.restore_asked(&asked);
                return result
            }
            explain = true;
        }
        m.take_info();
    }
}

/// Go over the declarations of a module from one on, perhaps with others.
fn pass<T: Send>(unit: &Unit<'_>, first: usize, m: &mut Module, load: &mut dyn Load, walker: Option<&Walker<'_, '_, Fork, T>>, check_tests: bool, warn_unary: bool) -> Result<Pass> {
    m.warn_unary = warn_unary;
    let mut ast = unit.ast();
    let tactics = ast.roots.iter().any(|&r| {
        let id = leaf(&ast, r).1;
        (check_tests || !ast.is_test(id)) && Module::uses_tactics(&ast, ast[r].span)
    });
    let mut roots = Vec::with_capacity(unit.widths.len());
    roots.resize_with(first, RootRows::empty);
    let mut warnings = vec![vec![]; first];
    let mut test_reads = RegistryReads::default();
    for (i, root) in std::mem::take(&mut ast.roots).into_iter().enumerate().skip(first) {
        let turn = walker.map_or(Ok(Turn::Check), |w| w.turn(i))?;
        if turn == Turn::Leave { break }
        ast.roots.push(root);
        let (_, id) = leaf(&ast, root);
        let is_test = ast.is_test(id);
        if is_test && (!check_tests || turn == Turn::State) {
            ast.roots.clear();
            roots.push(RootRows::empty());
            warnings.push(vec![]);
            continue
        }
        if turn == Turn::Check && let Some(w) = walker && w.is_theorem(i) {
            w.hire(|| {
                if tactics { m.prepare_tactics(); }
                Fork { module: m.copy(), slots: load.slots().to_vec(), compared: load.compared().to_vec(), next: i }
            })
        }
        if turn == Turn::State {
            state(&mut ast, id, None);
        }
        let reads_before = is_test.then(|| m.registry_reads());
        let rows = attempt(m, load, |m| elaborate(m, &mut ast))?;
        if let Some(reads_before) = reads_before {
            let after = m.registry_reads();
            for c in after.classes { if !reads_before.classes.contains(&c) { test_reads.classes.insert(c); } }
            for t in after.tables { if !reads_before.tables.contains(&t) { test_reads.tables.insert(t); } }
            m.restore_reads(reads_before);
        }
        ast.roots.clear();
        roots.push(rows);
        warnings.push(m.take_warnings());
    }
    if unit.rows.iter().any(|row| row.0 == "bool_taut") && roots.len() == unit.widths.len() {
        attempt(m, load, |m| m.register_bool_taut().map_err(invalid))?;
    }
    let (delta, reads) = m.take_registry();
    let prints = if walker.is_none_or(Walker::alone) { vec![] } else {
        let _phase = trace::phase("compare walkers");
        let mut enc = k1_arena::WireV2Encoder::new();
        roots[first..].iter().map(|r| print_root(m, &mut enc, r)).collect::<Result<_>>()?
    };
    Ok(Pass { first, roots, delta, reads, test_reads, asked: m.asked().into_iter().collect(), prints, warnings })
}

/// What a root declares, without how its theorem is proved.
fn print_root(m: &Module, enc: &mut k1_arena::WireV2Encoder, rows: &RootRows) -> Result<Hash> {
    match rows {
        RootRows::Local { start, batch } => {
            let arena = m.arena();
            let mut decls = Vec::with_capacity(batch.len() * 2);
            let mut id = *start as u32;
            for item in batch {
                match item {
                    heather_elab_v2_arena::Checked::Term(t) => {
                        let univ_params = arena.decl_params(id).map_err(invalid)?;
                        decls.push(match t.decl {
                            k1_arena::check::Decl::Axiom(ty) | k1_arena::check::Decl::Theorem(ty, _) =>
                                k1_arena::WireDecl::Axiom { univ_params, ty },
                            k1_arena::check::Decl::Def(ty, body) =>
                                k1_arena::WireDecl::Def { univ_params, ty, body, reducible: true },
                        });
                        id += 1;
                    }
                    heather_elab_v2_arena::Checked::Block(b) => {
                        let width = item.width();
                        for k in 0..width {
                            let did = id + k as u32;
                            decls.push(k1_arena::WireDecl::Axiom {
                                univ_params: arena.decl_params(did).map_err(invalid)?,
                                ty: arena.decl_type(did).map_err(invalid)?,
                            });
                            if k == 0 { decls.push(k1_arena::WireDecl::Ind(b)); }
                        }
                        id += width as u32;
                    }
                    heather_elab_v2_arena::Checked::Coind(b) => {
                        let width = item.width();
                        for k in 0..width {
                            let did = id + k as u32;
                            decls.push(k1_arena::WireDecl::Axiom {
                                univ_params: arena.decl_params(did).map_err(invalid)?,
                                ty: arena.decl_type(did).map_err(invalid)?,
                            });
                            if k == 0 { decls.push(k1_arena::WireDecl::CoInd(b)); }
                        }
                        id += width as u32;
                    }
                }
            }
            Ok(digest(&enc.encode(&arena, &decls, true, &mut Ok).map_err(invalid)?))
        }
        RootRows::Remote { rows, .. } => {
            let mut bytes = Vec::new();
            for row in rows {
                let data = if row.tag == 1 {
                    row.body_bytes.as_deref().unwrap_or(&row.sig_bytes)
                } else {
                    &row.sig_bytes
                };
                field(&mut bytes, data);
            }
            Ok(digest(&bytes))
        }
    }
}

fn assemble(unit: &Unit<'_>, pass: Pass, m: &Module, touched: Vec<usize>, restarts: usize) -> Result<Compiled> {
    // Helpers and lifted proof theorems are emitted before the declaration
    // that produced them. Record their source boundary and kinds, including
    // roots after blocks.
    let total: usize = pass.roots.iter().map(RootRows::len).sum();
    let _first = m.len().checked_sub(total).ok_or_else(|| invalid("declaration count"))?;
    let arena = m.arena();
    let mut layout = Vec::new();
    let mut arities = Vec::with_capacity(total);
    let mut learned = BTreeMap::new();
    let mut base = 0usize;
    for (rows, &width) in pass.roots.iter().zip(&unit.widths) {
        let len = rows.len();
        let extra = len.checked_sub(width).ok_or_else(|| invalid("declaration count"))?;
        let lifted_name_at = |i: usize| -> Option<&str> {
            match rows {
                RootRows::Local { start, .. } => m.lifted_name((*start + i) as u32),
                RootRows::Remote { rows, .. } => rows[i].lifted_name.as_deref(),
            }
        };
        if extra != 0 {
            let lifted: usize = (0..len)
                .filter(|&i| lifted_name_at(i).is_some())
                .count();
            let shared = extra.checked_sub(lifted).ok_or_else(|| invalid("declaration count"))?;
            if shared != 0 {
                layout.extend(u32::try_from(base).map_err(invalid)?.to_le_bytes());
                layout.push(u8::try_from(shared).map_err(invalid)?);
                for i in 0..shared {
                    let tag = rows.helper_tag(i).ok_or_else(|| invalid("unexpected helper"))?;
                    if !matches!(tag, 1 | 2 | nominal::IND | nominal::GENERATED) {
                        return Err(invalid("unexpected helper"));
                    }
                    layout.push(tag);
                }
            }
            if lifted != 0 {
                let mut i = shared;
                while i < len {
                    let Some(name) = lifted_name_at(i) else { i += 1; continue };
                    let run_start = i;
                    let mut names = vec![name];
                    i += 1;
                    while i < len && let Some(next) = lifted_name_at(i) {
                        names.push(next);
                        i += 1;
                    }
                    for j in run_start..i {
                        if rows.helper_tag(j) != Some(2) {
                            return Err(invalid("unexpected lifted proof"));
                        }
                    }
                    layout.extend(u32::try_from(base + run_start).map_err(invalid)?.to_le_bytes());
                    layout.push(0);
                    layout.extend(u16::try_from(names.len()).map_err(invalid)?.to_le_bytes());
                    for name in names {
                        layout.extend(u16::try_from(name.len()).map_err(invalid)?.to_le_bytes());
                        layout.extend(name.as_bytes());
                    }
                }
            }
        }
        match rows {
            RootRows::Local { start, .. } => {
                for j in 0..len {
                    let id = (*start + j) as u32;
                    arities.push(arena.decl_params(id).map_err(invalid)?);
                    let found = m.learned(id).map_err(rejected)?;
                    if found != Learned::default() { learned.insert(base + j, found); }
                }
            }
            RootRows::Remote { rows, .. } => {
                for (j, r) in rows.iter().enumerate() {
                    arities.push(r.univ_params);
                    if let Some(found) = &r.learned {
                        learned.insert(base + j, found.clone());
                    }
                }
            }
        }
        base += len;
    }
    drop(arena);
    // The parameters of a `namespace` are read again for each declaration in it.
    let mut warnings: Vec<Warning> = pass.warnings.into_iter().flatten().collect();
    warnings.sort_by_key(|w| (w.brackets.start, w.brackets.end, w.head.start, w.wrong != heather_elab_v2_arena::Wrong::NoReceiver));
    warnings.dedup_by_key(|w| w.brackets);
    // The second check finds the others ([editor::every_error]).
    if strict() && let Some(w) = warnings.first() { return Err(refuse(w.span(), w.message(unit.source))) }
    Ok(Compiled { warnings, roots: pass.roots, arities, layout, learned, delta: pass.delta, reads: pass.reads, test_reads: pass.test_reads, asked: pass.asked, touched, restarts })
}

fn remap_with(term: &Expr, memo: &mut HashMap<*const Node, Expr>,
    slot: &mut impl FnMut(u32) -> k::Result<u32>) -> Result<Expr>
{
    fn visit(e: &Expr, memo: &mut HashMap<*const Node, Expr>,
        slot: &mut impl FnMut(u32) -> k::Result<u32>) -> k::Result<Expr>
    {
        let key = &**e as *const Node;
        if let Some(v) = memo.get(&key) { return Ok(v.clone()) }
        let mut node = e.map(memo, |m, child, _| visit(child, m, slot), |_, l| Ok(l.clone()))?;
        if let Node::Const(i, _) = &mut node { *i = slot(*i)? }
        let v = node.expr();
        memo.insert(key, v.clone());
        Ok(v)
    }
    visit(term, memo, slot).map_err(invalid)
}

fn remap(term: &Expr, mut slot: impl FnMut(u32) -> k::Result<u32>) -> Result<Expr> {
    remap_with(term, &mut HashMap::default(), &mut slot)
}

fn collect_constants(term: &Expr, seen: &mut HashSet<*const Node>, out: &mut BTreeSet<u32>) {
    let mut stack = vec![term];
    while let Some(e) = stack.pop() {
        if !seen.insert(&**e as *const Node) { continue }
        match &**e {
            Node::Const(i, _) => { out.insert(*i); }
            Node::Pi(a, b) | Node::Lam(a, b) | Node::App(a, b) | Node::Sigma(a, b)
            | Node::ElimEmpty(a, b) | Node::Refl(a, b) | Node::SRefl(a, b)
            | Node::ElimSEmpty(a, b) | Node::MkSquash(a, b) => stack.extend([a, b]),
            Node::Pair(a, b, c) | Node::Id(a, b, c) | Node::J(a, b, c)
            | Node::SEq(a, b, c) | Node::ElimSquash(a, b, c) => stack.extend([a, b, c]),
            Node::Fst(a) | Node::Snd(a) | Node::Squash(a) | Node::UnsquashEmpty(a) | Node::Succ(a) => stack.push(a),
            Node::ElimNat(a, b, c, d) => stack.extend([a, b, c, d]),
            Node::Var(_) | Node::Sort(_) | Node::Unit(_) | Node::Triv(_) | Node::Empty(_)
            | Node::SEmpty(_) | Node::Nat | Node::Zero | Node::NatLit(_) | Node::NatBig(_) => {}
        }
    }
}

fn relocate(owner: &Segment, slots: &[Symbol], term: &Expr) -> Result<Expr> {
    remap(term, |id| {
        let sym = owner.symbol(id).ok_or(k::Error::Unknown(id))?;
        slots.iter().position(|s| s == sym).map(|i| i as u32).ok_or(k::Error::Unknown(id))
    })
}

// Canonicalize sharing and number references by first use. Bind those
// numbers to persistent names, so unrelated local slot shifts are invisible.
fn term_hash(term: &Expr, slots: &[Symbol], arity: u16) -> Result<Hash> {
    let mut refs = Vec::new();
    let mut indices = HashMap::default();
    let ty = remap(term, |id| Ok(*indices.entry(id).or_insert_with(|| {
        refs.push(id);
        (refs.len() - 1) as u32
    })))?;
    let mut bytes = wire::encode(&[Decl::Axiom { univ_params: arity, ty }]).map_err(invalid)?;
    for &id in &refs {
        let s = slots.get(id as usize).ok_or_else(|| invalid(id))?;
        field(&mut bytes, s.module.as_bytes());
        field(&mut bytes, s.name.as_bytes());
    }
    Ok(digest(&bytes))
}

/// Part of every key in the cache: a hash of the checker's own sources, which
/// `build.rs` computes. So a change to them never meets old results.
const KEY: &[u8] = env!("CACHE_KEY").as_bytes();

/// The files of a project. Each is parsed when it is first needed.
struct Project<'a>(BTreeMap<String, File<'a>>);
struct File<'a> {
    label: String,
    /// In the library's folder, if that is another one.
    library: bool,
    /// Whether this file was requested directly, so its `test theorem`s are checked.
    entry: bool,
    source: &'a str,
    imports: Vec<String>,
    /// Imports that lead nowhere.
    refused: &'a [(s::Span, String)],
    text_hash: OnceLock<Hash>,
    unit: OnceLock<Unit<'a>>,
}

impl<'a> File<'a> {
    #[inline]
    fn text_hash(&self) -> Hash {
        *self.text_hash.get_or_init(|| digest(self.source.as_bytes()))
    }

    fn parse(&self) -> Result<&Unit<'a>> {
        if let Some(unit) = self.unit.get() { return Ok(unit) }
        let _phase = trace::phase("parse");
        if let Some((span, message)) = self.refused.first() { return Err(invalid_at(&self.label, self.source, *span, message)) }
        let mut unit = parse_unit(&self.label, self.source)?;
        unit.imports.clone_from(&self.imports);
        Ok(self.unit.get_or_init(|| unit))
    }
}
impl<'a> std::ops::Index<&str> for Project<'a> {
    type Output = Unit<'a>;
    fn index(&self, name: &str) -> &Unit<'a> { self.0[name].parse().expect("checked module parses") }
}
impl<'a> FromIterator<(String, Unit<'a>)> for Project<'a> {
    fn from_iter<T: IntoIterator<Item = (String, Unit<'a>)>>(units: T) -> Self {
        Self(units.into_iter().map(|(name, unit)| {
            (name, File { label: unit.label.clone(), library: false, entry: true, source: unit.source, imports: unit.imports.clone(), refused: &[], text_hash: OnceLock::new(), unit: unit.into() })
        }).collect())
    }
}

trait Sources: Sync {
    fn label(&self, name: &str) -> &str;
    fn entry(&self, name: &str) -> bool;
    fn source(&self, name: &str) -> &str;
    fn imports(&self, name: &str) -> &[String];
    fn refused(&self, name: &str) -> &[(s::Span, String)];
    fn unit_opt(&self, name: &str) -> Option<&Unit<'_>>;
    fn parse(&self, name: &str) -> Result<&Unit<'_>>;
    fn unit(&self, name: &str) -> &Unit<'_> {
        self.parse(name).expect("checked module parses")
    }
}
impl Sources for Project<'_> {
    fn label(&self, name: &str) -> &str { &self.0[name].label }
    fn entry(&self, name: &str) -> bool { self.0[name].entry }
    fn source(&self, name: &str) -> &str { self.0[name].source }
    fn imports(&self, name: &str) -> &[String] { &self.0[name].imports }
    fn refused(&self, name: &str) -> &[(s::Span, String)] { self.0[name].refused }
    fn unit_opt(&self, name: &str) -> Option<&Unit<'_>> { self.0[name].unit.get() }
    fn parse(&self, name: &str) -> Result<&Unit<'_>> { self.0[name].parse() }
}

struct LayeredProject<'b, 'a, 'e> {
    base: Option<&'b Project<'a>>,
    extra: &'b Project<'e>,
}
impl Sources for LayeredProject<'_, '_, '_> {
    fn label(&self, name: &str) -> &str {
        self.extra.0.get(name).map_or_else(|| self.base.expect("known module").label(name), |f| f.label.as_str())
    }
    fn entry(&self, name: &str) -> bool {
        self.extra.0.get(name).map_or_else(|| self.base.expect("known module").entry(name), |f| f.entry)
    }
    fn source(&self, name: &str) -> &str {
        self.extra.0.get(name).map_or_else(|| self.base.expect("known module").source(name), |f| f.source)
    }
    fn imports(&self, name: &str) -> &[String] {
        self.extra.0.get(name).map_or_else(|| self.base.expect("known module").imports(name), |f| f.imports.as_slice())
    }
    fn refused(&self, name: &str) -> &[(s::Span, String)] {
        self.extra.0.get(name).map_or_else(|| self.base.expect("known module").refused(name), |f| f.refused)
    }
    fn unit_opt(&self, name: &str) -> Option<&Unit<'_>> {
        self.extra.0.get(name).map_or_else(|| self.base.expect("known module").unit_opt(name), |f| f.unit.get())
    }
    fn parse(&self, name: &str) -> Result<&Unit<'_>> {
        match self.extra.0.get(name) {
            Some(f) => { let u: &Unit<'_> = f.parse()?; Ok(u) }
            None => { let u: &Unit<'_> = self.base.expect("known module").parse(name)?; Ok(u) }
        }
    }
}

struct LayeredModules<'b, M: Finished> {
    base: Option<&'b Modules>,
    extra: &'b M,
}
impl<M: Finished> std::ops::Index<&str> for LayeredModules<'_, M> {
    type Output = Segment;
    fn index(&self, name: &str) -> &Segment {
        if let Some(base) = self.base && let Some(seg) = base.get(name) { return seg }
        &self.extra[name]
    }
}

// Selecting a carrier also selects its constructors and own members.
// Use the origin block even when the selection crosses another facade.
fn select_family(done: &impl Finished, sym: &Symbol, selected: &mut Symbols) {
    let owner = &done[sym.module.as_str()];
    for (&start, block) in &owner.blocks {
        let Decl::IndBlock(b) = block else { continue };
        let mut ctor = start + b.members.len();
        for (i, member) in b.members.iter().enumerate() {
            let end = ctor + member.ctors.len();
            if owner.local_symbol(start + i) == sym {
                selected.extend((ctor..end).map(|i| *owner.local_symbol(i)));
                let prefix = format!("{}::", sym.name);
                selected.extend(owner.own_symbols().iter()
                    .filter(|s| s.name.starts_with(&prefix)).copied());
                return
            }
            ctor = end;
        }
    }
}

// An explicit facade forwards only its export edges. Union paths by
// original symbol so a direct import can widen a diamond's selected view.
fn visibility(unit: &Unit<'_>, done: &impl Finished, slots: &[Symbol])
    -> Result<(Option<Symbols>, Symbols, Vec<String>)>
{
    let own: HashSet<&str> = unit.rows.iter().map(|r| r.0.as_str()).collect();
    let mut errors = Vec::new();
    let mut selected = BTreeSet::new();
    let track = unit.filters.iter().any(|f| f.selection.is_some());
    let (scope, hidden) = visibility_inner(
        &unit.imports, &unit.filters, &unit.import_spans, &own, done, slots,
        &mut errors, track.then_some(&mut selected),
    );
    if let Some((span, msg)) = errors.into_iter().next() {
        return Err(refuse(span, msg));
    }
    Ok((scope, hidden, selected.into_iter().collect()))
}

fn visibility_of(
    imports: &[String],
    filters: &[Filter],
    import_spans: &[s::Span],
    own: &HashSet<&str>,
    done: &impl Finished,
    slots: &[Symbol],
    errors: &mut Vec<(s::Span, String)>,
) -> (Option<Symbols>, Symbols) {
    visibility_inner(imports, filters, import_spans, own, done, slots, errors, None)
}

#[allow(clippy::too_many_arguments)]
fn visibility_inner(
    imports: &[String],
    filters: &[Filter],
    import_spans: &[s::Span],
    own: &HashSet<&str>,
    done: &impl Finished,
    slots: &[Symbol],
    errors: &mut Vec<(s::Span, String)>,
    mut chosen_names: Option<&mut BTreeSet<String>>,
) -> (Option<Symbols>, Symbols) {
    let facade = filters.iter().any(|f| f.export);
    let source = |s: &&Symbol| !s.name.starts_with(['#', '$']);
    // Importing a module gives each name the meaning it has there, so its
    // own declaration also hides an import of that name from its importers.
    let own = Names::new(own.iter().copied());
    let shadowed = || slots.iter().filter(|s| own.contains(s)).filter(source).copied();
    let mut names = Names::default();
    if !facade && filters.iter().all(|f| f.selection.is_none())
        && imports.iter().all(|dep| done[dep.as_str()].hidden.is_empty() && done[dep.as_str()].scope.is_none())
        && slots.iter().filter(source).all(|s| names.insert(s))
    { return (None, shadowed().collect()) }
    let [mut chosen, mut scope, mut shown, mut globs] = [const { Symbols::new() }; 4];
    for ((dep, filter), &span) in imports.iter().zip(filters).zip(import_spans) {
        let parent = &done[dep.as_str()];
        let mut found = Symbols::new();
        let all = if let Some(names) = &filter.selection {
            if let Some(out) = chosen_names.as_deref_mut() {
                out.extend(names.iter().cloned());
            }
            let parent_pub = parent.public();
            let mut missing = names.clone();
            {
                let table = Symbol::read_table();
                for sel_name in names {
                    for &sym in table.named(sel_name) {
                        if parent_pub.contains(&sym) {
                            missing.remove(sel_name);
                            found.insert(sym);
                        }
                    }
                }
            }
            for sym in found.list() {
                select_family(done, &sym, &mut found);
            }
            for name in missing {
                errors.push((span, format!("module `{dep}` has no importable name `{name}` (it is private or unknown)")));
            }
            found.keep(parent_pub);
            chosen.add(&found);
            &found
        } else { parent.public() };
        if filter.export && filter.selection.is_none() {
            globs.add(all);
            continue
        }
        scope.add(all);
        if !facade || filter.export { shown.add(all) }
    }
    let mut hidden: Symbols = slots.iter().copied().collect();
    hidden.remove(&shown);
    // Selecting a name settles which module supplies it here.
    if !chosen.is_empty() {
        let mut selected = Names::default();
        for sym in chosen.list() {
            if let Some(out) = chosen_names.as_deref_mut() {
                out.insert(sym.name.to_string());
            }
            selected.insert(&sym);
        }
        let lost = scope.list().into_iter().filter(|s| selected.contains(s) && !chosen.contains(s)).collect();
        scope.remove(&lost);
        hidden.add(&lost);
    }
    // A glob loses to an explicit name or another origin with that name.
    if !globs.is_empty() {
        let mut taken = own.clone();
        for sym in scope.list() { taken.insert(&sym); }
        let globs = globs.list();
        let mut clashes = Names::default();
        for sym in &globs { if !taken.insert(sym) { clashes.insert(sym); } }
        let won = globs.into_iter().filter(|s| !clashes.contains(s) || scope.contains(s)).collect();
        hidden.remove(&won);
        scope.add(&won);
    }
    hidden.extend(shadowed());
    (Some(scope), hidden)
}

/// Fast set-only visibility reconstruction for Case-A settled modules whose
/// `scope` is non-trivial (`!pin.scope_is_none`), avoiding `Vec<Symbol>` slot scans.
pub(crate) fn visibility_settled(
    module_name: &str,
    imports: &[String],
    filters: &[Filter],
    rows: &[(String, u8)],
    private: &BTreeSet<String>,
    done: &impl Finished,
    imported_set: &Symbols,
) -> Result<(Option<Symbols>, Symbols)> {
    if imports.len() != filters.len() {
        return Err(invalid("settled filter count"));
    }
    let facade = filters.iter().any(|f| f.export);
    let [mut chosen, mut scope, mut shown, mut globs] = [const { Symbols::new() }; 4];
    for (dep, filter) in imports.iter().zip(filters) {
        let parent = &done[dep.as_str()];
        let mut found = Symbols::new();
        let all = if let Some(names) = &filter.selection {
            let parent_pub = parent.public();
            let mut missing = names.clone();
            {
                let table = Symbol::read_table();
                for sel_name in names {
                    for &sym in table.named(sel_name) {
                        if parent_pub.contains(&sym) {
                            missing.remove(sel_name);
                            found.insert(sym);
                        }
                    }
                }
            }
            if !missing.is_empty() {
                return Err(invalid("missing selected import"));
            }
            for sym in found.list() {
                select_family(done, &sym, &mut found);
            }
            found.keep(parent_pub);
            chosen.add(&found);
            &found
        } else {
            parent.public()
        };
        if filter.export && filter.selection.is_none() {
            globs.add(all);
            continue;
        }
        scope.add(all);
        if !facade || filter.export {
            shown.add(all);
        }
    }
    let mut hidden = imported_set.clone();
    hidden.remove(&shown);
    if !chosen.is_empty() {
        let mut selected = Names::default();
        for sym in chosen.list() {
            selected.insert(&sym);
        }
        let lost = scope.list().into_iter().filter(|s| selected.contains(s) && !chosen.contains(s)).collect();
        scope.remove(&lost);
        hidden.add(&lost);
    }
    if !globs.is_empty() {
        let mut taken = Names::new(rows.iter().map(|(n, _)| n.as_str()));
        for sym in scope.list() {
            taken.insert(&sym);
        }
        let globs = globs.list();
        let mut clashes = Names::default();
        for sym in &globs {
            if !taken.insert(sym) {
                clashes.insert(sym);
            }
        }
        let won = globs.into_iter().filter(|s| !clashes.contains(s) || scope.contains(s)).collect();
        hidden.remove(&won);
        scope.add(&won);
    }
    {
        let table = Symbol::read_table();
        for (rname, _) in rows {
            if !rname.starts_with(['#', '$']) {
                for &s in table.named(rname) {
                    if imported_set.contains(&s) {
                        hidden.insert(s);
                    }
                }
            }
        }
    }
    for p in private {
        hidden.insert(symbol(module_name, p));
    }
    Ok((Some(scope), hidden))
}

/// The modules behind these imports, each after those that it uses.
fn import_order<'n>(imports: impl IntoIterator<Item = &'n String>, done: &impl Finished) -> Vec<String> {
    let mut seen = HashSet::default();
    let mut order = Vec::new();
    for dep in imports {
        for module in done[dep.as_str()].dependencies().iter().chain([dep]) {
            if seen.insert(module.as_str()) { order.push(module.clone()) }
        }
    }
    order
}

/// What each of these modules rests on.
fn behind(deps: &[Import<'_>]) -> Arc<HashMap<String, Arc<[String]>>> {
    Arc::new(deps.iter().map(|dep| (dep.segment.name.clone(), dep.segment.dependencies_arc())).collect())
}

struct ImportPlan<'a> {
    slots: Vec<Symbol>,
    deps: Vec<Import<'a>>,
    helpers: Vec<Symbol>,
    phase: u8,
}

fn import_plan_full<'a>(order: &[String], project: &'a impl Sources, done: &'a impl Finished)
    -> Result<ImportPlan<'a>>
{
    let mut deps = Vec::with_capacity(order.len());
    let mut cap = 0usize;
    for module in order {
        let seg = &done[module.as_str()];
        cap += seg.declarations().len();
        imports(project, seg, &mut deps);
    }
    deps.sort_by_key(|part| part.phase);
    let mut slots = Vec::with_capacity(cap);
    let mut seen_helpers = HashSet::default();
    let mut helper_syms = Vec::new();
    let mut max_phase = 0u8;
    // Use the same deduplicated row sequence for compilation and cache hits.
    for part in &mut deps {
        let seg = part.segment;
        let own = seg.own_symbols();
        if !seg.meta.has_helpers {
            if let ImportRows::Range(ref range) = part.rows {
                slots.extend_from_slice(&own[range.clone()]);
            } else {
                for i in part.rows.iter() { slots.push(own[i]); }
            }
        } else {
            let mut kept = Vec::with_capacity(part.rows.len());
            for i in part.rows.iter() {
                let sym = own[i];
                if sym.is_helper() {
                    if !seen_helpers.insert(sym.text()) { continue }
                    helper_syms.push(sym);
                    max_phase = max_phase.max(sym.phase());
                }
                kept.push(i);
                slots.push(sym);
            }
            part.rows = ImportRows::Sparse(kept);
        }
    }
    u32::try_from(slots.len()).map_err(invalid)?;
    Ok(ImportPlan { slots, deps, helpers: helper_syms, phase: max_phase })
}

fn import_plan<'a>(order: &[String], project: &'a impl Sources, done: &'a impl Finished)
    -> Result<(Vec<Symbol>, Vec<Import<'a>>)>
{
    let plan = import_plan_full(order, project, done)?;
    Ok((plan.slots, plan.deps))
}

fn import_deps_matching<'a>(
    order: &[String],
    project: &'a impl Sources,
    done: &'a impl Finished,
    expected: &[Symbol],
) -> Result<Vec<Import<'a>>> {
    let mut deps = Vec::with_capacity(order.len());
    for module in order {
        let seg = &done[module.as_str()];
        imports(project, seg, &mut deps);
    }
    deps.sort_by_key(|part| part.phase);
    let mut cursor = 0usize;
    let mut seen_helpers = HashSet::default();
    for part in &mut deps {
        let seg = part.segment;
        let own = seg.own_symbols();
        if !seg.meta.has_helpers {
            if let ImportRows::Range(ref range) = part.rows {
                let slice = &own[range.clone()];
                let end = cursor.checked_add(slice.len()).ok_or_else(|| invalid("stale import plan"))?;
                if expected.get(cursor..end) != Some(slice) {
                    return Err(invalid("stale import plan"));
                }
                cursor = end;
            } else {
                for i in part.rows.iter() {
                    if expected.get(cursor) != Some(&own[i]) {
                        return Err(invalid("stale import plan"));
                    }
                    cursor += 1;
                }
            }
        } else {
            let mut kept = Vec::with_capacity(part.rows.len());
            for i in part.rows.iter() {
                let sym = own[i];
                if sym.is_helper() && !seen_helpers.insert(sym.text()) {
                    continue;
                }
                if expected.get(cursor) != Some(&sym) {
                    return Err(invalid("stale import plan"));
                }
                cursor += 1;
                kept.push(i);
            }
            part.rows = ImportRows::Sparse(kept);
        }
    }
    if cursor != expected.len() {
        return Err(invalid("stale import plan"));
    }
    Ok(deps)
}

/// Check one module, or find it in the cache. Tells whether it was checked
/// and whether its `test theorem`s were verified (always true when none exist).
fn build_one(crew: &Crew, name: &str, project: &impl Sources, done: &impl Finished, pack: &Arc<pack::PackStore>, need_receipt_meta: bool) -> Result<(Segment, bool, bool)> {
    let planning = trace::phase("plan imports");
    let check_tests = project.entry(name);
    let unit = project.parse(name)?;
    let order = import_order(&unit.imports, done);
    // Declaration flags record the local tactic installations seen so far.
    let mut context = KEY.to_vec();
    field(&mut context, name.as_bytes());
    context.extend((unit.imports.len() as u64).to_le_bytes());
    for (dep, filter) in unit.imports.iter().zip(&unit.filters) {
        context.extend([filter.export as u8, filter.selection.is_some() as u8]);
        if let Some(names) = &filter.selection {
            context.extend((names.len() as u64).to_le_bytes());
            for name in names { field(&mut context, name.as_bytes()); }
        }
        field(&mut context, dep.as_bytes());
    }
    let ImportPlan { slots, deps, helpers: helper_syms, phase: import_phase } = import_plan_full(&order, project, done)?;
    // The arithmetic that is installed decides what `+` is made of.
    for s in &helper_syms { field(&mut context, s.name.as_bytes()) }
    context.push(import_phase);
    let mut forwarded = Vec::new();
    for dep in &unit.imports { forwarded.extend(done[dep.as_str()].interface()); }
    // Imported names are available only after planning the dependency slots.
    let mut resolved;
    let unit = if !unit.derives.is_empty() && !slots.is_empty() {
        resolved = Unit::parse_in(unit.source, &slots)?;
        resolved.imports.clone_from(&unit.imports);
        resolved.label.clone_from(&unit.label);
        &resolved
    } else { unit };
    let slot_ids = Arc::new(Slots::of(&slots));
    let registry = registry_cache::Imports::collect(&order, done, &slots, &slot_ids, &mut context)?;
    // The tactics that non-test declarations can run, also by calls that don't mention them.
    // Kept independent of `test theorem`s so `Segment::interface` / `Offer` never shift on test edits.
    let non_test_symbols: HashSet<&str> = unit.non_test_symbols.iter().copied().chain(["/"]).collect();
    let implied: BTreeSet<_> = deps.iter().flat_map(|d| &d.segment.meta.runs).filter(|run| non_test_symbols.contains(run.0.as_str())).flat_map(|run| run.1.iter()).map(String::as_str).collect();
    let runs = |name: &str| non_test_symbols.contains(name) || implied.contains(name);
    let tactics: BTreeSet<_> = registry.view.table("tactic").iter().filter_map(|row| row.tactic()?.1.rsplit("::").next()).filter(|name| runs(name)).collect();
    for name in implied.iter().chain(&tactics) { field(&mut context, name.as_bytes()) }
    // `grind` tries all that is there, and nobody knows what a tactic of the library asks for.
    let whole = runs("grind") || !tactics.is_empty();
    // An opaque proof can acquire an assumption without changing its type.
    // Live producers audit the original proof closure, so a project with
    // axioms must also pin the opaque inputs to that audit.
    let deps_have_axioms = || deps.iter().any(|d| d.segment.kernel_axioms() > 0);
    if !tactics.is_empty() && deps_have_axioms() {
        field(&mut context, b"live-assumptions/v1");
        for part in &deps {
            for i in part.rows.iter() {
                if let Some(proof) = part.segment.declarations()[i].proof { context.extend(proof); }
            }
        }
    }
    let test_context = unit.has_tests().then(|| {
        let mut extra = unit.test_tokens.to_vec();
        let all_symbols: HashSet<&str> = unit.symbols.iter().copied().chain(["/"]).collect();
        let all_implied: BTreeSet<_> = deps.iter().flat_map(|d| &d.segment.meta.runs).filter(|run| all_symbols.contains(run.0.as_str())).flat_map(|run| run.1.iter()).map(String::as_str).collect();
        let all_runs = |name: &str| all_symbols.contains(name) || all_implied.contains(name);
        let all_tactics: BTreeSet<_> = registry.view.table("tactic").iter().filter_map(|row| row.tactic()?.1.rsplit("::").next()).filter(|name| all_runs(name)).collect();
        for name in all_implied.iter().chain(&all_tactics) { field(&mut extra, name.as_bytes()) }
        let whole_with_tests = all_runs("grind") || !all_tactics.is_empty();
        if !all_tactics.is_empty() && tactics.is_empty() && deps_have_axioms() {
            field(&mut extra, b"live-assumptions/v1");
            for part in &deps {
                for i in part.rows.iter() {
                    if let Some(proof) = part.segment.declarations()[i].proof { extra.extend(proof); }
                }
            }
        }
        (extra, whole_with_tests)
    });
    // Only `whole` (`grind`/custom tactics) modules depend on the entire dependency graph structure.
    let mut whole_behind = Vec::new();
    if whole || test_context.as_ref().is_some_and(|t| t.1) {
        let mut behind: Vec<_> = order.iter().map(|dep| (dep, done[dep.as_str()].rests())).collect();
        behind.sort_unstable();
        for (dep, rests) in behind { field(&mut whole_behind, dep.as_bytes()); whole_behind.extend(rests); }
    }
    let (scope, mut hidden, mut selection_names) = visibility(unit, done, &slots)?;
    hidden.extend(unit.private.iter().map(|n| symbol(name, n)));
    let mut imported_set = Symbols::new();
    let mut direct_deps = Vec::with_capacity(unit.imports.len());
    for dep in &unit.imports {
        let dseg = &done[dep.as_str()];
        imported_set.add(&dseg.all_set);
        direct_deps.push(Arc::clone(&dseg.settled_node));
    }
    let mut targets = BTreeMap::new();
    for req in &unit.derives {
        selection_names.push(req.target.clone());
        if unit.rows.iter().any(|row| row.0 == req.target) { continue }
        if let Some(sym) = slots.iter().find(|s| s.name == req.target
            && scope.as_ref().is_none_or(|open| open.contains(s))) {
            let seg = &done[sym.module.as_str()];
            let hash = seg.declarations().iter().find(|s| s.name == sym.name)
                .ok_or_else(|| invalid("missing derivation target"))?.content;
            context.extend(hash);
            targets.insert(req.target.clone(), hash);
        }
    }
    if !unit.derives.is_empty() {
        selection_names.sort_unstable();
        selection_names.dedup();
    }
    drop(planning);
    let mut prepared_index = None;
    let (segment, checked, tests_checked) = storage::materialize(
        pack, name, unit,
        (context, forwarded, whole_behind, whole, test_context, check_tests, need_receipt_meta),
        (&Contents::new(&deps, &slots), slot_ids, scope, hidden, imported_set, direct_deps.into_boxed_slice(), selection_names),
        (order, registry, targets, import_phase),
        |slots, slot_ids, scope_ref, view, with_tests| {
            let indexing = trace::phase("index imports");
            let (prepared, index) = lazy::Index::prepare(&deps, slots, Arc::clone(slot_ids), scope_ref, view)?;
            prepared_index = Some(prepared);
            drop(indexing);
            index.compile(crew, name, unit, with_tests)
        },
    )?;
    if let Some(prepared) = prepared_index {
        let _ = segment.prepared_index.set(prepared);
    }
    Ok((segment, checked, tests_checked))
}

/// An error that has its place already. See [render].
#[derive(Debug)]
struct Placed(String);
impl std::fmt::Display for Placed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.0) }
}
impl std::error::Error for Placed {}

fn invalid_at(label: &str, source: &str, span: s::Span, message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, Placed(files::diagnostic(label, source, span, message)))
}

fn parse_unit<'a>(label: &str, source: &'a str) -> Result<Unit<'a>> {
    let mut unit = Unit::parse(source).map_err(|e| match e.get_ref().and_then(|e| e.downcast_ref::<Refusal>()) {
        Some(r) => invalid_at(label, source, r.span, &r.message),
        None => io::Error::new(e.kind(), Placed(format!("{label}: error: {e}"))),
    })?;
    unit.label = label.to_owned();
    Ok(unit)
}

/// A build with the texts that it was made from.
pub struct Opened<'a> {
    build: Build,
    project: Project<'a>,
    offers: BTreeMap<String, receipt::Offer>,
}

impl std::ops::Deref for Opened<'_> {
    type Target = Build;
    fn deref(&self) -> &Build { &self.build }
}

/// Extra modules opened on top of an already-opened [`Opened`] build without
/// re-parsing, re-reading, or re-planning the base modules.
pub struct Extended<'b, 'a, 'e> {
    base: &'b Opened<'a>,
    build: Build,
    project: Project<'e>,
}

impl std::ops::Deref for Extended<'_, '_, '_> {
    type Target = Build;
    fn deref(&self) -> &Build { &self.build }
}

impl<'a> Opened<'a> {
    /// Open additional modules (such as generated virtual units) on top of
    /// `self`, reusing its checked segments, parsed texts, and receipt offers.
    /// Modules in `extra` must not collide with `self` and may import only
    /// modules in `self` or other modules in `extra`.
    pub fn extend<'b, 'c, 'e>(&'b self, caches: impl Into<Caches<'c>>, extra: &'e [files::Source]) -> Result<Extended<'b, 'a, 'e>> {
        let extra_project = project(extra)?;
        for name in extra_project.0.keys() {
            if self.project.0.contains_key(name) {
                return Err(invalid(("duplicate module", name)))
            }
        }
        let (build, _) = build_project_on(caches.into(), &extra_project, Some(self), true, true)?;
        Ok(Extended { base: self, build, project: extra_project })
    }
}

/// Build a complete source snapshot. Publish only after joining a batch.
pub fn build(cache: &Path, sources: &[(&str, &str)]) -> Result<Build> { Ok(open(cache, sources)?.build) }

/// The same, to ask questions with.
pub fn open<'a>(cache: &Path, sources: &[(&str, &'a str)]) -> Result<Opened<'a>> {
    let mut project = Project(BTreeMap::new());
    for &(name, source) in sources {
        let imports = parse_unit(name, source)?.imports;
        let file = File { label: name.to_owned(), library: false, entry: true, source, imports, refused: &[], text_hash: OnceLock::new(), unit: OnceLock::new() };
        if project.0.insert(name.into(), file).is_some() { return Err(invalid(("duplicate", name))) }
    }
    let (build, offers) = build_project_on(cache.into(), &project, None, true, false)?;
    Ok(Opened { build, project, offers })
}

/// Build the reachable flat and nominal declarations with persistent K1DB segments.
/// Keep the number of import roots intact even when aliases coalesce.
pub fn build_file(cache: &Path, entry: &Path, root: Option<&Path>) -> Result<Build> {
    let files = files::discover(entry, root, fs::read_to_string(entry)?)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    build_files(cache, &files)
}

/// Where checked modules are kept. All projects can share those of the library.
#[derive(Clone, Copy)]
pub struct Caches<'a> { pub own: &'a Path, pub library: &'a Path }

impl<'a> From<&'a Path> for Caches<'a> {
    fn from(dir: &'a Path) -> Self { Self { own: dir, library: dir } }
}
impl<'a> From<&'a PathBuf> for Caches<'a> {
    fn from(dir: &'a PathBuf) -> Self { dir.as_path().into() }
}

/// How many of these files a check may have to look at. Imports come first.
pub fn unchecked(caches: Caches<'_>, files: &[files::Source]) -> usize {
    let own_store = receipt::ReceiptStore::open(&folder::receipts(caches.own));
    let lib_store = (caches.own != caches.library).then(|| receipt::ReceiptStore::open(&folder::receipts(caches.library)));
    if files.iter().any(|f| f.cached_hash.get().is_none()) {
        let _ = schedule::map(files, files::Source::text_hash);
    }
    let mut offers = HashMap::default();
    for file in files {
        let text = file.text_hash();
        let store = lib_store.as_ref().filter(|_| file.library).unwrap_or(&own_store);
        let old = store.get_header(&file.name);
        let imports: Option<Vec<_>> = file.imports.iter().map(|name| Some((name.as_str(), *offers.get(name.as_str())?))).collect();
        if let (Some(imports), Some(old)) = (imports, old)
            && old.text == text && (!file.entry || old.tests_checked)
            && old.matches(receipt::stamp(&file.name, text, &imports))
        {
            offers.insert(file.name.as_str(), old.offer);
        }
    }
    files.len() - offers.len()
}

/// Build a source snapshot that was already discovered. An error has every
/// error of these files in it. See [failures].
pub fn build_files<'a>(caches: impl Into<Caches<'a>>, files: &[files::Source]) -> Result<Build> { Ok(open_files(caches, files)?.build) }

/// The same, to ask questions with.
pub fn open_files<'a, 's>(caches: impl Into<Caches<'a>>, files: &'s [files::Source]) -> Result<Opened<'s>> {
    let project = project(files)?;
    let (build, offers) = build_project_on(caches.into(), &project, None, true, true)?;
    Ok(Opened { build, project, offers })
}

/// As `build_files`, but `modules` leaves out those that an earlier check
/// found correct, unless a changed one needs their declarations.
pub fn check_files<'a>(caches: impl Into<Caches<'a>>, files: &[files::Source]) -> Result<Build> {
    Ok(build_project_on(caches.into(), &project(files)?, None, false, true)?.0)
}

fn project(files: &[files::Source]) -> Result<Project<'_>> {
    let cwd = files::current_dir_canon();
    let mut project = Project(BTreeMap::new());
    for file in files {
        let entry = File {
            label: files::label_with_cwd(&file.path, cwd.as_deref()),
            library: file.library,
            entry: file.entry,
            source: &file.text,
            imports: file.imports.clone(),
            refused: &file.refused,
            text_hash: file.cached_hash.clone(),
            unit: OnceLock::new(),
        };
        if project.0.insert(file.name.clone(), entry).is_some() {
            return Err(invalid(("duplicate module", &file.path)))
        }
    }
    Ok(project)
}

fn build_project(caches: Caches<'_>, project: &Project<'_>, all: bool, every: bool) -> Result<Build> {
    Ok(build_project_on(caches, project, None, all, every)?.0)
}

fn build_project_on(caches: Caches<'_>, project: &Project<'_>, base: Option<&Opened<'_>>, all: bool, every: bool)
    -> Result<(Build, BTreeMap<String, receipt::Offer>)>
{
    let mut pending = BTreeMap::new();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut ready = Vec::new();
    for (name, file) in &project.0 {
        let mut local_deps = 0usize;
        for dep in &file.imports {
            if project.0.contains_key(dep) {
                local_deps += 1;
                users.entry(dep).or_default().push(name);
            } else if base.is_none_or(|b| !b.build.modules.contains_key(dep)) {
                return Err(invalid((name, "missing import", dep)))
            }
        }
        if local_deps == 0 { ready.push(name.clone()) }
        pending.insert(name.as_str(), local_deps);
    }
    let mut result = Build::default();
    while !ready.is_empty() {
        let batch = std::mem::take(&mut ready);
        for name in &batch {
            for user in users.get(name.as_str()).into_iter().flatten() {
                let count = pending.get_mut(user).unwrap();
                *count -= 1;
                if *count == 0 { ready.push((*user).to_owned()) }
            }
        }
        result.batches.push(batch);
    }
    let blocked: Vec<_> = pending.iter().filter(|(_, n)| **n > 0).collect();
    if !blocked.is_empty() { return Err(invalid(("import cycle blocks", blocked))) }
    let folders = folder::Folders::open(caches)?;
    let (own_store, lib_store) = {
        let _reading = trace::phase("read receipts");
        (
            receipt::ReceiptStore::open(folders.own_receipts()),
            folders.library_receipts().map(receipt::ReceiptStore::open),
        )
    };
    // A text with a receipt was parsed before. Only modules without a matching
    // receipt are parsed eagerly; settled dependencies parse lazily on demand.
    let files: Vec<_> = project.0.iter().collect();
    let read = schedule::map(&files, |(name, file)| {
        let _job = trace::job("parse", || (*name).clone());
        let reading = trace::phase("read receipts");
        let text = file.text_hash();
        let store = lib_store.as_ref().filter(|_| file.library).unwrap_or(&own_store);
        let raw = if trace::rechecks(name) { None } else { store.get(name) };
        let (old, previous) = match raw {
            Some(r) if r.text == text && (!file.entry || r.tests_checked) => (Some(r), None),
            other => (None, other),
        };
        drop(reading);
        // A worker of `schedule::run` finds an error here once more.
        if old.is_none() { file.parse().map(drop).or_else(|e| if every { Ok(()) } else { Err(e) })?; }
        Ok((name.as_str(), (text, old, previous)))
    });
    let mut receipts = HashMap::default();
    let mut failed = Vec::new();
    for (row, (name, _)) in read.into_iter().zip(&files) {
        match row {
            Ok((name, found)) => { receipts.insert(name, found); }
            Err(e) => failed.push((name.as_str(), e)),
        }
    }
    // The first in the order of imports, as for all other errors.
    if !failed.is_empty() {
        let first = result.batches.iter().flatten().find_map(|name| failed.iter().position(|(n, _)| n == name));
        return Err(failed.swap_remove(first.unwrap()).1)
    }
    let offers = schedule::run(&mut result, project, base.map(|b| (&b.project, &b.build.modules, &b.offers)), &folders, receipts, all, every)?;
    result._folders = Some(folders);
    Ok((result, offers))
}

#[test]
fn generic_adjacency_changes_source_and_default_fingerprints() {
    let tight = Unit::parse("fn pick(x: Nat := id<Nat>(0)) -> Nat { x }").unwrap();
    let spaced = Unit::parse("fn pick(x: Nat := id <Nat>(0)) -> Nat { x }").unwrap();
    assert_ne!(tight.tokens, spaced.tokens);
    assert_ne!(tight.rows[0].2, spaced.rows[0].2);
}

#[test]
fn namespace_schema() {
    let u = Unit::parse("namespace A { namespace B { inductive T { C } } fn f -> Nat { 0 } }").unwrap();
    assert_eq!(u.widths, [3, 1]);
    assert_eq!(u.rows.iter().map(|r| r.0.as_str()).collect::<Vec<_>>(),
        ["A::B::T", "A::B::C", "A::B::T::rec", "A::f"]);
    let nested = Unit::parse("namespace A::B::C { inductive T { D } fn f -> T { D } }").unwrap();
    assert_eq!(nested.widths, [3, 1]);
    assert_eq!(nested.rows.iter().map(|r| r.0.as_str()).collect::<Vec<_>>(),
        ["A::B::C::T", "A::B::C::D", "A::B::C::T::rec", "A::B::C::f"]);
    assert!(Unit::parse("namespace A { import b; }").is_err());
}
