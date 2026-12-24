#![forbid(unsafe_code)]
//! Checked flat and nominal modules in elab-v2-arena's flat namespace. Imports
//! retain the transitive slot closure in postorder within each arithmetic phase.
//! Explicit exports narrow the forwarded names without changing those slots.
//! Ambiguous names are errors.
//! Cache integrity assumes local writers: checksums detect damage, not forgery.
use heather_trace as trace;
use heather_k1::hash::{HashMap, HashSet};
use heather_elab_v2_arena::{Access, BlockForm, Form, Module, Lends, default_tactic, derive_wire};
use heather_k1::{self as k, Decl, Expr, Node, wire};
use heather_syntax_v2::{self as s, Item};
use std::{collections::{BTreeMap, BTreeSet}, fs, io::{self, Result}, path::{Path, PathBuf}, sync::OnceLock, time::Duration};
pub mod editor;
pub mod files;
mod folder;
pub use folder::folder;
mod nominal;
mod lazy;
mod symbol;
pub use symbol::Symbol;
use symbol::{Names, Symbols};
pub use lazy::{Client, Elaborated, Statements};
pub use heather_elab_v2_arena::registry;
mod registry_cache;
use heather_elab_v2_arena::sha;
mod reference;
pub use reference::{Report, reference};
mod receipt;
mod schedule;
mod storage;
mod together;
pub use registry::{
    DesignationRow, InstanceRow, RegistryDelta, RegistryReads, RegistryRow, RegistryView,
};
use receipt::Receipt;
use schedule::Finished;
use sha::{Sha256, digest};
use together::{Crew, Turn, Walker};
pub use storage::{Linked, Segment, prune_registry_sidecars};

pub type Hash = [u8; 32];
type Modules = BTreeMap<String, Segment>;

/// What the source of a module declares, without what is generated from it.
#[derive(Clone, Debug, Default)]
pub struct Declared {
    pub count: usize,
    pub axioms: Vec<String>,
}

impl Declared {
    fn of(ast: &s::Ast<'_>) -> Self {
        let mut found = Self::default();
        for (i, decl) in ast.decls.iter().enumerate() {
            match &decl.kind.item {
                Item::Import(_) | Item::Namespace(..) | Item::Mutual(_) | Item::Register(..)
                | Item::LinkedDesignation(..) => continue,
                // `generate ext(P);` has the syntax of an axiom. The kernel checks what it makes.
                Item::Axiom(..) if !matches!(derive_wire::request(ast, s::DeclId(i as u32)), Ok(None)) => {}
                Item::Axiom(h, _) => found.axioms.push(ast[h.name.kind].to_owned()),
                _ => {}
            }
            found.count += 1;
        }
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
    /// How long each of `modules` took, whether checked or read from the cache.
    pub times: BTreeMap<String, Duration>,
    /// Nobody deletes the results while they are in use.
    _folders: Option<folder::Folders>,
}

#[derive(Debug)]
pub struct Signature {
    pub name: String,
    pub univ_params: u16,
    pub ty: Expr,
    pub interface: Hash,
    pub unfolding: Option<Hash>,
    pub proof: Option<Hash>,
    module_opaque: bool,
}

impl Signature {
    pub fn reducible(&self) -> bool { self.unfolding.is_some() }
    pub fn is_theorem(&self) -> bool { self.proof.is_some() && !self.module_opaque }
    /// Whether an importer looks at its body. A tactic written in Heather
    /// looks at proofs.
    fn opens(&self, live: bool) -> bool { self.reducible() || live && self.proof.is_some() }
}

fn invalid(e: impl std::fmt::Debug) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}"))
}

/// A rejected source range. The module is the one being built, unless an
/// import failed while it was replayed for that module.
#[derive(Debug)]
struct Refusal {
    module: Option<String>,
    span: s::Span,
    message: String,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.message) }
}
impl std::error::Error for Refusal {}

fn refuse(span: s::Span, message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, Refusal { module: None, span, message: message.into() })
}

fn rejected(e: heather_elab_v2_arena::Error) -> io::Error { refuse(e.span, e.to_string()) }

fn inside(module: &str, mut e: io::Error) -> io::Error {
    if let Some(r) = e.get_mut().and_then(|e| e.downcast_mut::<Refusal>()) {
        r.module.get_or_insert_with(|| module.to_owned());
    }
    e
}

// Callers print the result as is, with the location first when there is one.
fn render(name: &str, e: io::Error, project: &Project<'_>) -> io::Error {
    let at = |unit: &Unit<'_>, r: &Refusal| files::diagnostic(&unit.label, unit.source, r.span, &r.message);
    let message = match e.get_ref().and_then(|e| e.downcast_ref::<Refusal>()) {
        Some(r) => at(&project[r.module.as_deref().unwrap_or(name)], r),
        None => format!("{}: error: cannot build module: {e}", project.0[name].label),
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

#[derive(Clone, PartialEq)]
struct Filter {
    export: bool,
    selection: Option<BTreeSet<String>>,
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

/// How to import a root from its checked declarations. With default arguments
/// it has no shape, and is elaborated again.
enum Shape {
    /// The form is that of the last one, and with the flag also of the third
    /// from the end: a function with a measure, and its equation.
    Terms(Form, bool),
    Block(BlockForm),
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
    imports: Vec<String>,
    // Name, kind and frontend facts (including named/implicit parameters).
    rows: Vec<Row>,
    widths: Vec<usize>,
    forms: HashMap<usize, Shape>,
    tokens: Hash,
    derives: Vec<derive_wire::Request>,
    /// The declarations whose calls can run a tactic, by the last part of
    /// their names, and which. Also fields of classes, and their operators.
    runs: Vec<(&'a str, Vec<String>)>,
}

/// The tactics that calls in this source can run without mentioning them.
fn implied<'a>(ast: &s::Ast<'_>, deps: &'a [Import<'_>]) -> HashSet<&'a str> {
    implied_by(ast, deps.iter().flat_map(|d| &d.unit.runs).map(|r| (r.0, &r.1)))
}

fn implied_by<'a>(ast: &s::Ast<'_>, runs: impl Iterator<Item = (&'a str, &'a Vec<String>)>) -> HashSet<&'a str> {
    let mut runs = runs.peekable();
    let mut found = HashSet::default();
    if runs.peek().is_none() { return found }
    let mut names: HashSet<_> = ast.symbols.iter().copied().collect();
    if ast.exprs.iter().any(|e| matches!(e.kind, s::Expr::Binary(s::Binary::Div, ..))) { names.insert("/"); }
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
        if let Some((span, message)) = ast.unread() { return Err(refuse(span, message)) }
        let mut import_spans = Vec::new();
        let mut imports = Vec::new();
        let mut filters = Vec::new();
        let mut private = BTreeSet::new();
        let mut rows: Vec<Row> = Vec::new();
        let mut widths = Vec::new();
        let mut forms = HashMap::default();
        let mut derives = Vec::new();
        let mut runs = Vec::new();
        let defaults: HashMap<_, _> = ast.defaults.iter().copied().collect();
        let end = ast.tokens.partition_point(|t| t.kind != s::Kind::Eof);
        let tokens = digest(&token_bytes(source, &ast.tokens[..end]));
        for &id in &ast.roots {
            let (scope, id) = leaf(&ast, id);
            let decl = &ast[id];
            let modifier = Module::modifier(&ast, id);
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
                Item::Axiom(..) if let Some(mut req) = derive_wire::request(&ast, id).map_err(|e| rejected(*e))? => {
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
                    forms.insert(widths.len(), Shape::Terms(Form::default(), false));
                    widths.push(1);
                    derives.push(req);
                    continue
                }
                Item::Axiom(h, _) => (h, 0),
                Item::Fn(h, ..) if hidden || modifier == Some("interface") => (h, MODULE_OPAQUE),
                Item::Fn(h, ..) => (h, 1),
                Item::Theorem(h, ..) => (h, 2),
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
                    let facts = if let Some(first) = path.first() {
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
                    if let Some(form) = BlockForm::of(&ast, &scope, id) { forms.insert(widths.len(), Shape::Block(form)); }
                    widths.push(names.len());
                    for (i, name) in names.into_iter().enumerate() {
                        if hidden { private.insert(format!("{scope}{name}")); }
                        rows.push((format!("{scope}{name}"), if i == 0 { tag } else { nominal::GENERATED }, facts));
                    }
                    continue
                }
                _ => return Err(refuse(decl.span, "unsupported declaration")),
            };
            let mut facts = vec![tag, decl.kind.public as u8, decl.kind.instance as u8, hidden as u8];
            // Defaults refer to universes by name, callers supply them by position.
            facts.extend((h.universes.len() as u64).to_le_bytes());
            for u in &h.universes {
                field(&mut facts, ast[u.kind].as_bytes());
            }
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
                } else {
                    facts.push(0);
                }
            }
            let lends = match &decl.kind.item {
                Item::Fn(h, result, _) if !decl.kind.instance => Lends::of(&ast, &h.params, *result),
                _ => None,
            };
            if let Some(lends) = &lends { field(&mut facts, &lends.facts()); }
            let name = if decl.kind.instance && ast[h.name.kind] == "instance"
                && ast.syntax.iter().any(|s| matches!(s, s::Surface::Instance(root) if *root == id)) {
                format!("$instance{}", rows.len())
            } else { format!("{scope}{}", ast[h.name.kind]) };
            if hidden { private.insert(name.clone()); }
            let facts = digest(&facts);
            // The loops in a function are declarations of their own.
            let before = rows.len();
            if let Item::Fn(_, _, body) = &decl.kind.item && !decl.kind.instance {
                for (i, inner) in Module::loop_names(&ast, *body).into_iter().enumerate() {
                    let row = format!("{name}::{inner}");
                    if tag == MODULE_OPAQUE { private.insert(row.clone()); }
                    rows.push((row, if i % 2 == 0 { tag } else { 2 }, facts));
                }
            }
            let loops = rows.len() - before;
            // A loop takes on the modes of the parameters that it uses.
            let explicit = h.params.iter().all(|p| p.kind.mode == s::Mode::Explicit);
            let measured = ast.syntax.iter().any(|s| matches!(s, s::Surface::Decreases(root, _) if *root == id));
            // A default that is a value has to be elaborated again.
            let given: Vec<_> = h.params.iter().enumerate()
                .filter_map(|(i, p)| Some((i, defaults.get(&p.kind.ty).map(|&x| default_tactic(&ast, x))?))).collect();
            let tactics: Vec<_> = given.iter().filter_map(|&(i, t)| Some((i, t?.to_owned()))).collect();
            if !tactics.is_empty() {
                runs.push((ast[h.name.kind], tactics.iter().map(|t| t.1.clone()).collect()));
            }
            if (loops == 0 || explicit) && given.len() == tactics.len() {
                let params = if explicit && tactics.is_empty() { vec![] } else {
                    h.params.iter().map(|p| (p.kind.mode, ast[p.kind.name.kind].to_owned())).collect()
                };
                forms.insert(widths.len(), Shape::Terms(Form { params, generic: h.params.partition_point(|p| p.kind.generic), lends, instance: decl.kind.instance, private: hidden, tactics, notation: Module::notation_of(&ast, h) }, measured));
            }
            if measured {
                if tag == MODULE_OPAQUE {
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
            } else {
                widths.push(loops + 1);
                rows.push((name, tag, facts));
            }
        }
        Ok(Self { label: String::new(), declared: Declared::of(&ast), import_spans, source, symbols: ast.symbols, imports, filters, private, rows, widths, forms, tokens, derives, runs })
    }

    /// Whether each row is a declaration of its own that no search finds.
    fn is_flat(&self) -> bool {
        self.forms.len() == self.rows.len()
            && self.forms.values().all(|form| matches!(form, Shape::Terms(form, _) if !form.instance))
    }

    fn ast(&self) -> s::Ast<'a> {
        let mut ast = scoped_ast(self.source);
        ast.roots.drain(..self.imports.len());
        ast
    }
}

// Preserve tactic dispatch when replaying arithmetic imports. Erasing a
// triggering proof would lose the lazy installation and can even change
// which arithmetic constants the elaborator chooses for its signature.
fn import_signature(ast: &mut s::Ast<'_>, index: usize, phase: u8, sig: &Signature) {
    if sig.proof.is_none() { return }
    let span = ast[ast.roots[index]].span;
    // Once omega is installed, only an order tactic can override its
    // constants. Helper-producing roots are retained by the caller.
    if (phase == 1 && Module::uses_tactics(ast, span))
        || (phase == 2 && Module::uses_order(ast, span)) { return }
    let (_, id) = leaf(ast, ast.roots[index]);
    state(ast, id, Some((sig.univ_params, &sig.ty)));
}

/// Whether the proof of a theorem can narrow its universes.
fn infers_universe(ast: &s::Ast<'_>, id: s::DeclId) -> bool {
    matches!(&ast[id].kind.item, Item::Theorem(h, ..) if h.params.iter().any(|p| matches!(ast[p.kind.ty].kind, s::Expr::InferredSort)))
}

/// Leave the body out of a declaration. The type that it was found to have is
/// needed if the body can narrow its universes.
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

// One callback can publish many slots. Export from the pre-extension
// offset so even unused universe parameters are recovered by slot.
fn elaborate(m: &mut Module, ast: &mut s::Ast<'_>, imported: bool) -> Result<Output> {
    let start = m.len();
    let mut batch = Vec::new();
    m.extend_in_place(ast, imported, |d| batch.push(d)).map_err(rejected)?;
    let _phase = (!imported).then(|| trace::phase("export"));
    exported(m, start, &batch)
}

fn exported(m: &Module, start: usize, batch: &[heather_elab_v2_arena::Checked]) -> Result<Output> {
    let mut out = Vec::with_capacity(m.len() - start);
    for d in m.reference_batch(start, batch).map_err(invalid)? {
        if let Some((_, width)) = nominal::layout(&d) {
            let arity = nominal::arities(&d)?;
            let mut block = Some(d);
            for remaining in (1..=width).rev() {
                let id = (start + out.len()) as u32;
                let root = m.arena().decl_type(id).map_err(invalid)?;
                let ty = m.arena().export(root).map_err(invalid)?;
                out.push((Decl::Axiom { univ_params: arity(remaining)?, ty }, block.take()));
            }
        } else {
            out.push((d, None));
        }
    }
    if start + out.len() != m.len() { return Err(invalid("declaration width")) }
    Ok(out)
}

struct Import<'a> {
    unit: &'a Unit<'a>,
    segment: &'a Segment,
    roots: std::ops::Range<usize>,
    rows: Vec<usize>,
    /// Rows that it would have too, if another import didn't have them already.
    dropped: Vec<usize>,
    phase: u8,
}
impl Import<'_> {
    fn new<'a>(unit: &'a Unit<'a>, segment: &'a Segment, roots: std::ops::Range<usize>, rows: std::ops::Range<usize>, phase: u8) -> Import<'a> {
        Import { unit, segment, roots, rows: rows.collect(), dropped: vec![], phase }
    }
    fn range(&self) -> std::ops::Range<usize> {
        let ends = |f: fn(&[usize]) -> Option<&usize>| [f(&self.rows), f(&self.dropped)].into_iter().flatten().copied();
        ends(|rows| rows.first()).min().unwrap_or(0)..ends(|rows| rows.last()).max().map_or(0, |i| i + 1)
    }
}

// Before either installation, + elaborates to structural recursion. Order
// supplies arithmetic until omega takes precedence. Replay sibling prefixes
// in that same environment, preserving dependency order within each phase.
fn imports<'a>(unit: &'a Unit<'a>, segment: &'a Segment, plan: &mut Vec<Import<'a>>) {
    let mut phase = segment.phase;
    let mut row = 0;
    let mut first = 0;
    let mut start = 0;
    for (root, width) in unit.widths.iter().enumerate() {
        let mut new = phase;
        let before = row;
        while *width != 0 && segment.declarations()[row].name.starts_with('#') {
            new = new.max(phase_of(&segment.declarations()[row].name));
            row += 1;
        }
        if new != phase {
            if first != root {
                plan.push(Import::new(unit, segment, first..root, start..before, phase));
            }
            first = root;
            start = before;
            phase = new;
        }
        row += width;
    }
    plan.push(Import::new(unit, segment, first..unit.widths.len(), start..row, phase));
}

fn phase_of(name: &str) -> u8 {
    if name.starts_with("#omega/") { 2 } else if name.starts_with("#order/") { 1 } else { 0 }
}

/// What one pass over a module found, by its roots. A walker that left early
/// has fewer.
struct Pass {
    /// The first root that it went over. There is nothing for the ones before.
    first: usize,
    roots: Vec<Output>,
    delta: RegistryDelta,
    reads: RegistryReads,
    /// What each root declares, apart from proofs of theorems. Empty for a
    /// pass that no other has to agree with.
    prints: Vec<Hash>,
}

struct Compiled {
    /// The imports that were loaded, unless all of them were.
    touched: Option<Vec<usize>>,
    restarts: usize,
    output: Output,
    layout: Vec<u8>,
    delta: RegistryDelta,
    reads: RegistryReads,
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
    deps.iter().flat_map(|dep| dep.rows.iter()
        .map(|&i| dep.segment.private.contains(&dep.segment.declarations()[i].name))).collect()
}

/// The operators that are linked where a root of a module stands. Its imports
/// link some, and so do the directives before that root.
fn links_before<'a>(dep: &Import<'a>, ast: &s::Ast<'_>, root: usize) -> impl Iterator<Item = &'a DesignationRow> {
    let seg = dep.segment;
    let own = ast.roots[..root].iter().filter(|&&root| matches!(ast[leaf(ast, root).1].kind.item, Item::LinkedDesignation(..))).count();
    linked(&seg.registry_view).chain(seg.registry_delta.designations.iter().filter(|row| Module::linked_operator(row).is_some()).take(own))
}

/// The operators that these modules link for others.
fn linked(view: &RegistryView) -> impl Iterator<Item = &DesignationRow> {
    view.all_designations().values().flatten().filter(|row| Module::linked_operator(row).is_some_and(|(_, private)| !private))
}

/// The class of an operator, as the module that linked it meant it. `named`
/// has all slots with the name of that class.
fn class_of(deps: &[Import<'_>], slots: &[Symbol], row: &DesignationRow, named: &[usize]) -> Result<usize> {
    let owner = deps.iter().find(|d| d.segment.registry_delta.designations.contains(row))
        .ok_or_else(|| invalid("unknown designation"))?.segment;
    let class = owner.known_as(&row.class_sym);
    named.iter().copied().find(|&i| Some(&slots[i]) == class).ok_or_else(|| invalid("unknown designation class"))
}

/// Link these operators, and no others, where all imports are loaded in order.
fn link_all<'r>(m: &mut Module, deps: &[Import<'_>], slots: &[Symbol], rows: impl Iterator<Item = &'r DesignationRow>) -> Result<()> {
    let rows = rows.map(|row| {
        let named: Vec<_> = slots.iter().enumerate().filter(|(_, s)| s.name == row.class_sym).map(|(i, _)| i).collect();
        Ok((row, class_of(deps, slots, row, &named)? as u32))
    }).collect::<Result<Vec<_>>>()?;
    m.import_links(rows.into_iter()).map_err(invalid)?;
    Ok(())
}

fn replay_imports(m: &mut Module, deps: &[Import<'_>], slots: &[Symbol], keep_proofs: bool, scoped: bool) -> Result<()> {
    // Resolve persistent symbols once per import plan, not by scanning
    // the full namespace for each constant in each declaration.
    let ids: HashMap<_, _> = slots.iter().enumerate().rev().map(|(i, s)| (s, i as u32)).collect();
    let private = private_slots(deps);
    for dep in deps {
        let seg = dep.segment;
        m.enter(&seg.name);
        m.scope_operators(|id| seg.slots.contains(&slots[id as usize]));
        if scoped {
            // Replay each source in its own scope, including its private locals.
            let visible: Symbols = seg.slots.iter().enumerate().filter_map(|(i, sym)| {
                (i >= seg.import_count() || seg.scope.as_ref().is_none_or(|s| s.contains(sym)))
                    .then_some(*sym)
            }).collect();
            m.import_scope(|id| access(visible.contains(&slots[id as usize]), private[id as usize]));
        }
        let link = |term: &Expr| remap(term, |id| {
            seg.symbol(id).and_then(|s| ids.get(s)).copied().ok_or(k::Error::Unknown(id))
        });
        let mut ast = dep.unit.ast();
        link_all(m, deps, slots, links_before(dep, &ast, dep.roots.start))?;
        ast.roots = ast.roots[dep.roots.clone()].to_vec();
        // Generated arithmetic helpers precede the source declaration.
        let mut rows = dep.rows.iter().map(|&i| &seg.declarations()[i]).peekable();
        for (i, &width) in dep.unit.widths[dep.roots.clone()].iter().enumerate() {
            if width != 0 {
                let mut installs = false;
                while rows.next_if(|sig| sig.name.starts_with('#')).is_some() {
                    installs = true;
                }
                let sig = rows.nth(width - 1).ok_or_else(|| invalid("import width"))?;
                if width == 1 && !installs && !keep_proofs { import_signature(&mut ast, i, dep.phase, sig); }
            }
        }
        // A sibling can change instance resolution in a flat namespace.
        // Check every slot and the exact block against the pinned segment.
        let rows = elaborate(m, &mut ast, true).map_err(|e| inside(&seg.name, e))?;
        if keep_proofs && dep.unit.rows.iter().any(|row| row.0 == "bool_taut") {
            m.register_bool_taut().map_err(invalid)?;
        }
        compare(seg, &dep.rows, slots, rows, link)?;
    }
    m.scope_operators(|_| true);
    Ok(())
}

fn compare(seg: &Segment, locals: &[usize], slots: &[Symbol], rows: Output,
    link: impl Fn(&Expr) -> Result<Expr> + Copy) -> Result<()> {
    if rows.len() != locals.len() { return Err(invalid("import width")) }
    for ((d, block), &i) in rows.into_iter().zip(locals) {
        let sig = &seg.declarations()[i];
        let sym = seg.local_symbol(i);
        let pinned = seg.blocks.get(&i);
        if block != pinned.map(|b| nominal::map(b, link)).transpose()? {
            return Err(invalid("nominal import changed during replay"))
        }
        let (univ_params, ty, unfolding) = match d {
            Decl::Axiom { univ_params, ty } => (univ_params, ty, None),
            Decl::Def { univ_params, ty, body, reducible: true } =>
                (univ_params, ty, Some(term_hash(&body, slots, univ_params)?)),
            Decl::Def { univ_params, ty, reducible: false, .. } if sig.proof.is_some() =>
                (univ_params, ty, None),
            _ => return Err(invalid("unexpected import")),
        };
        if univ_params != sig.univ_params || ty != link(&sig.ty)?
            || unfolding != sig.unfolding
        { return Err(invalid(("import changed during replay", sym))) }
    }
    Ok(())
}

fn compile_full(name: &str, unit: &Unit<'_>, deps: &[Import<'_>], slots: &[Symbol], prefix: Option<Module>,
    view: &RegistryView, scope: Option<&Symbols>) -> Result<(Compiled, Module)>
{
    let ast = unit.ast();
    // Live producers audit transitive assumptions. An inherited prefix
    // can already contain opaque signatures substituted for proofs.
    let implied = implied(&ast, deps);
    let live = view.table("tactic").iter().any(|row| row.tactic()
        .is_some_and(|(_, name)| { let name = name.rsplit("::").next().unwrap(); ast.symbols.contains(&name) || implied.contains(name) }));
    let mut m = with_imports(name, deps, slots, prefix.filter(|_| !live), live, view, scope)?;
    let pass = pass::<()>(unit, 0, &mut m, &mut Everything, None)?;
    Ok((assemble(unit, pass, None, 0)?, m))
}

fn with_imports(name: &str, deps: &[Import<'_>], slots: &[Symbol], prefix: Option<Module>, live: bool,
    view: &RegistryView, scope: Option<&Symbols>) -> Result<Module>
{
    let loading = trace::phase_of("load imports", "all");
    let mut m = if let Some(m) = prefix {
        m
    } else {
        let mut m = Module::with_interning(true);
        replay_imports(&mut m, deps, slots, live, scope.is_some())?;
        m
    };
    if m.len() != slots.len() { return Err(invalid("import width")) }
    drop(loading);

    m.enter(name);
    if let Some(scope) = scope {
        let private = private_slots(deps);
        m.import_scope(|id| access(scope.contains(&slots[id as usize]), private[id as usize]));
    }
    link_all(&mut m, deps, slots, linked(view))?;
    m.import_registrations(view).map_err(invalid)?;
    m.take_registry();
    Ok(m)
}

/// What loads the imports of a module.
trait Load {
    /// Load what the module asked for, and tell whether that was anything. The
    /// flag tells whether the module published something in spite of it.
    fn supply(&mut self, m: &mut Module, published: bool) -> Result<bool>;
    /// Which imports are loaded, as far as that matters.
    fn slots(&self) -> &[bool];
}

/// All of them are there.
struct Everything;
impl Load for Everything {
    fn supply(&mut self, _: &mut Module, _: bool) -> Result<bool> { Ok(false) }
    fn slots(&self) -> &[bool] { &[] }
}

/// A module on the way through its declarations, for another walker.
struct Fork {
    module: Module,
    slots: Vec<bool>,
    /// The root that comes next.
    next: usize,
}

/// Do one step. If it asked for more imports, do just that step again.
fn attempt<T>(m: &mut Module, load: &mut dyn Load, mut step: impl FnMut(&mut Module) -> Result<T>) -> Result<T> {
    let (start, reads) = (m.len(), m.registry_reads());
    loop {
        let result = step(m);
        if !load.supply(m, m.len() != start)? { return result }
        m.restore_reads(reads.clone());
    }
}

/// Go over the declarations of a module from one on, perhaps with others.
fn pass<T: Send>(unit: &Unit<'_>, first: usize, m: &mut Module, load: &mut dyn Load, walker: Option<&Walker<'_, '_, Fork, T>>) -> Result<Pass> {
    let mut ast = unit.ast();
    let tactics = Module::uses_tactics(&ast, s::Span { start: 0, end: u32::MAX });
    let mut roots = Vec::with_capacity(unit.widths.len());
    roots.resize_with(first, Vec::new);
    for (i, root) in std::mem::take(&mut ast.roots).into_iter().enumerate().skip(first) {
        let turn = walker.map_or(Ok(Turn::Check), |w| w.turn(i))?;
        if turn == Turn::Leave { break }
        ast.roots.push(root);
        let (_, id) = leaf(&ast, root);
        let open = walker.filter(|_| infers_universe(&ast, id));
        // Another one would have to wait for what an open theorem states.
        if turn == Turn::Check && open.is_none() && let Some(w) = walker {
            w.hire(|| {
                if tactics { m.prepare_tactics(); }
                Fork { module: m.copy(), slots: load.slots().to_vec(), next: i }
            })
        }
        if turn == Turn::State {
            let known = open.map(|w| w.statement(i)).transpose()?;
            state(&mut ast, id, known.as_ref().map(|(params, ty)| (*params, ty)));
        }
        let rows = attempt(m, load, |m| elaborate(m, &mut ast, false))?;
        ast.roots.clear();
        if turn == Turn::Check && let Some(w) = open && let Some((Decl::Def { univ_params, ty, .. }, _)) = rows.last() {
            w.publish(i, (*univ_params, ty.clone()));
        }
        roots.push(rows);
    }
    if unit.rows.iter().any(|row| row.0 == "bool_taut") && roots.len() == unit.widths.len() {
        attempt(m, load, |m| m.register_bool_taut().map_err(invalid))?;
    }
    let (delta, reads) = m.take_registry();
    let prints = if walker.is_none_or(Walker::alone) { vec![] } else {
        let _phase = trace::phase("compare walkers");
        roots[first..].iter().map(print).collect::<Result<_>>()?
    };
    Ok(Pass { first, roots, delta, reads, prints })
}

/// What a root declares, without how its theorem is proved.
fn print(rows: &Output) -> Result<Hash> {
    let decls: Vec<_> = rows.iter().flat_map(|(d, block)| {
        let d = match d {
            Decl::Def { univ_params, ty, reducible: false, .. } => Decl::Axiom { univ_params: *univ_params, ty: ty.clone() },
            d => d.clone(),
        };
        [Some(d), block.clone()].into_iter().flatten()
    }).collect();
    Ok(digest(&wire::encode(&decls).map_err(invalid)?))
}

fn assemble(unit: &Unit<'_>, pass: Pass, touched: Option<Vec<usize>>, restarts: usize) -> Result<Compiled> {
    // Helpers are emitted immediately before the root that requested them.
    // Record their source boundary and kinds, including roots after blocks.
    let mut output = Vec::new();
    let mut layout = Vec::new();
    for (rows, &width) in pass.roots.into_iter().zip(&unit.widths) {
        let extra = rows.len().checked_sub(width).ok_or_else(|| invalid("declaration count"))?;
        if extra != 0 {
            layout.extend(u32::try_from(output.len()).map_err(invalid)?.to_le_bytes());
            layout.push(u8::try_from(extra).map_err(invalid)?);
            for row in &rows[..extra] {
                layout.push(match row {
                    (Decl::Def { reducible: true, .. }, None) => 1,
                    (Decl::Def { reducible: false, .. }, None) => 2,
                    (Decl::Axiom { .. }, Some(Decl::IndBlock(_))) => nominal::IND,
                    (Decl::Axiom { .. }, None) => nominal::GENERATED,
                    _ => return Err(invalid("unexpected helper")),
                });
            }
        }
        output.extend(rows);
    }
    Ok(Compiled { output, layout, delta: pass.delta, reads: pass.reads, touched, restarts })
}

fn remap(term: &Expr, mut slot: impl FnMut(u32) -> k::Result<u32>) -> Result<Expr> {
    fn visit(e: &Expr, memo: &mut HashMap<Expr, Expr>,
        slot: &mut impl FnMut(u32) -> k::Result<u32>) -> k::Result<Expr>
    {
        if let Some(v) = memo.get(e) { return Ok(v.clone()) }
        let mut node = e.map(memo, |m, child, _| visit(child, m, slot), |_, l| Ok(l.clone()))?;
        if let Node::Const(i, _) = &mut node { *i = slot(*i)? }
        let v = node.expr();
        memo.insert(e.clone(), v.clone());
        Ok(v)
    }
    visit(term, &mut HashMap::default(), &mut slot).map_err(invalid)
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
    canonical_hash(slots, |slot| Ok(Decl::Axiom { univ_params: arity, ty: remap(term, slot)? }))
}

fn block_hash(block: &Decl, slots: &[Symbol]) -> Result<Hash> {
    canonical_hash(slots, |slot| nominal::map(block, |e| remap(e, &mut *slot)))
}

fn canonical_hash(slots: &[Symbol],
    link: impl FnOnce(&mut dyn FnMut(u32) -> k::Result<u32>) -> Result<Decl>) -> Result<Hash>
{
    let mut refs = Vec::new();
    let mut indices = HashMap::default();
    let decl = link(&mut |id| Ok(*indices.entry(id).or_insert_with(|| {
        refs.push(id);
        (refs.len() - 1) as u32
    })))?;
    let mut bytes = wire::encode(&[decl]).map_err(invalid)?;
    for id in refs {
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
    source: &'a str,
    imports: Vec<String>,
    unit: OnceLock<Unit<'a>>,
}

impl<'a> File<'a> {
    fn parse(&self) -> Result<&Unit<'a>> {
        if let Some(unit) = self.unit.get() { return Ok(unit) }
        let _phase = trace::phase("parse");
        let mut unit = parse_unit(&self.label, self.source)?;
        unit.imports.clone_from(&self.imports);
        Ok(self.unit.get_or_init(|| unit))
    }
}
impl<'a> std::ops::Index<&str> for Project<'a> {
    type Output = Unit<'a>;
    fn index(&self, name: &str) -> &Unit<'a> { self.0[name].unit.get().expect("a module is parsed before its users") }
}
impl<'a> FromIterator<(String, Unit<'a>)> for Project<'a> {
    fn from_iter<T: IntoIterator<Item = (String, Unit<'a>)>>(units: T) -> Self {
        Self(units.into_iter().map(|(name, unit)| {
            (name, File { label: unit.label.clone(), library: false, source: unit.source, imports: unit.imports.clone(), unit: unit.into() })
        }).collect())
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
                selected.extend(owner.slots[owner.import_count()..].iter()
                    .filter(|s| s.name.starts_with(&prefix)).cloned());
                return
            }
            ctor = end;
        }
    }
}

// An explicit facade forwards only its export edges. Union paths by
// original symbol so a direct import can widen a diamond's selected view.
fn visibility(unit: &Unit<'_>, done: &impl Finished, slots: &[Symbol])
    -> Result<(Option<Symbols>, Symbols)>
{
    let own: HashSet<&str> = unit.rows.iter().map(|r| r.0.as_str()).collect();
    let mut errors = Vec::new();
    let out = visibility_of(&unit.imports, &unit.filters, &unit.import_spans, &own, done, slots, &mut errors);
    if let Some((span, msg)) = errors.into_iter().next() {
        return Err(refuse(span, msg));
    }
    Ok(out)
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
            let mut missing = names.clone();
            for sym in parent.slots.iter().filter(|s| names.contains(&s.name) && parent.public().contains(s)) {
                missing.remove(&sym.name);
                found.insert(*sym);
                select_family(done, sym, &mut found);
            }
            for name in missing {
                errors.push((span, format!("module `{dep}` has no importable name `{name}` (it is private or unknown)")));
            }
            found.keep(parent.public());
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
        for sym in chosen.list() { selected.insert(&sym); }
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

/// The modules behind these imports, each after those that it uses.
fn import_order<'n>(imports: impl IntoIterator<Item = &'n String>, done: &impl Finished) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    for dep in imports {
        for module in done[dep.as_str()].dependencies.iter().chain([dep]) {
            if seen.insert(module.clone()) { order.push(module.clone()) }
        }
    }
    order
}

fn import_plan<'a>(order: &[String], project: &'a Project<'_>, done: &'a impl Finished)
    -> Result<(Vec<Symbol>, Vec<Import<'a>>)>
{
    let mut slots = Vec::new();
    let mut deps = Vec::new();
    for module in order {
        imports(&project[module.as_str()], &done[module.as_str()], &mut deps);
    }
    deps.sort_by_key(|part| part.phase);
    let mut helpers = BTreeSet::new();
    // Use the same deduplicated row sequence for compilation and cache hits.
    for part in &mut deps {
        let seg = part.segment;
        part.rows.retain(|&i| {
            let name = &seg.declarations()[i].name;
            let new = !name.starts_with('#') || helpers.insert(name);
            if !new { part.dropped.push(i) }
            new
        });
        slots.extend(part.rows.iter().map(|&i| *seg.local_symbol(i)));
    }
    u32::try_from(slots.len()).map_err(invalid)?;
    Ok((slots, deps))
}

fn build_one(crew: &Crew, name: &str, project: &Project<'_>, done: &impl Finished, dir: &Path,
    prefix: Option<Module>) -> Result<(Segment, Option<Module>)>
{
    let planning = trace::phase("plan imports");
    let unit = &project[name];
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
    let (slots, deps) = import_plan(&order, project, done)?;
    context.extend((deps.len() as u64).to_le_bytes());
    for part in &deps { part.segment.offer(part.range(), &part.dropped, &mut context); }
    // Ordinary flat imports have no implicit registrations, generated
    // blocks or default arguments. Pin only the rows consulted by the
    // consumer. Keep aggregate dependencies for changes in a forwarded
    // namespace, including a parent's own imported environment.
    let selective = !slots.is_empty()
        && deps.iter().all(|part| {
            let seg = part.segment;
            seg.registry_delta.is_empty() && seg.hidden.is_empty()
                && part.unit.is_flat()
                && seg.declarations().len() == part.unit.rows.len()
                && (seg.import_count() == 0 || seg.declarations().is_empty())
        });
    let mut forwarded = Vec::new();
    for dep in &unit.imports { forwarded.extend(done[dep.as_str()].interface()); }
    context.push(selective as u8);
    if selective { field(&mut context, b"flat-reads/v1"); }
    else { context.extend(&forwarded); }
    // Imported names are available only after planning the dependency slots.
    let mut resolved;
    let unit = if !unit.derives.is_empty() && !slots.is_empty() {
        resolved = Unit::parse_in(unit.source, &slots)?;
        resolved.imports.clone_from(&unit.imports);
        resolved.label.clone_from(&unit.label);
        &resolved
    } else { unit };
    let mut registry = registry_cache::Imports::collect(&order, done, &slots, unit, &mut context)?;
    if selective {
        registry.flat = Some((forwarded, deps.iter().flat_map(|dep|
            dep.rows.iter().map(|&i| &dep.segment.declarations()[i])).collect()));
    }
    // An opaque proof can acquire an assumption without changing its type.
    // Live producers audit the original proof closure, so a project with
    // axioms must also pin the opaque inputs to that audit.
    if !registry.view.table("tactic").is_empty()
        && deps.iter().any(|d| d.unit.rows.iter().any(|r| r.1 == 0))
    {
        let ast = unit.ast();
        let implied = implied(&ast, &deps);
        if registry.view.table("tactic").iter().any(|row| row.tactic()
            .is_some_and(|(_, name)| { let name = name.rsplit("::").next().unwrap(); ast.symbols.contains(&name) || implied.contains(name) })) {
            field(&mut context, b"live-assumptions/v1");
            for part in &deps {
                for &i in &part.rows {
                    if let Some(proof) = part.segment.declarations()[i].proof { context.extend(proof); }
                }
            }
        }
    }
    // Resolve imported blocks in the generator's numbering. An instance
    // insertion may move a global inside a field without changing its name.
    let (scope, mut hidden) = visibility(unit, done, &slots)?;
    let mut targets = BTreeMap::new();
    if !unit.derives.is_empty() { field(&mut context, b"k1-derive/v1"); }
    for req in &unit.derives {
        if unit.rows.iter().any(|row| row.0 == req.target) { continue }
        if let Some(sym) = slots.iter().find(|s| s.name == req.target
            && scope.as_ref().is_none_or(|open| open.contains(s))) {
            let seg = &done[sym.module.as_str()];
            let local = seg.declarations().iter().position(|s| s.name == sym.name)
                .ok_or_else(|| invalid("missing derivation target"))?;
            let block = seg.blocks.get(&local).ok_or_else(|| invalid("expected inductive target"))?;
            let Decl::IndBlock(b) = nominal::map(block, |e| relocate(seg, &slots, e))?
                else { return Err(invalid("expected inductive target")) };
            let hash = derive_wire::payload(&b).map_err(invalid)?;
            context.extend(hash);
            targets.insert(req.target.clone(), hash);
        }
    }
    // Owner arenas with local unfoldings must be replayed sealed.
    // Only inherit a sole parent's complete namespace, including
    // directives with no slots. Siblings require fresh resolution.
    let prefix = prefix.filter(|_| !selective && matches!(unit.imports.as_slice(),
        [parent] if done[parent.as_str()].slots == slots && !done[parent.as_str()].rows_opaque()));
    drop(planning);
    let (mut seg, checked) = storage::materialize(dir, name, unit, context, slots, (order, registry, targets),
        |slots, view| {
            let mut restarts = 0;
            if prefix.is_none() && !slots.is_empty() && unit.derives.is_empty() {
                let indexing = trace::phase("index imports");
                let index = lazy::Index::new(&deps, slots, scope.as_ref(), view)?;
                drop(indexing);
                if let Ok(result) = index.compile(crew, name, unit) { return Ok(result) }
                restarts = 1;
            }
            // The profile should tell when a module takes twice the time.
            let _again = (restarts != 0).then(|| trace::phase_of("start over with all imports", name));
            let (output, m) = compile_full(name, unit, &deps, slots, prefix, view, scope.as_ref())?;
            Ok((Compiled { restarts, ..output }, m))
        })?;
    hidden.extend(unit.private.iter().map(|n| symbol(name, n)));
    seg.hidden = hidden;
    seg.scope = scope;
    Ok((seg, checked))
}

fn parse_unit<'a>(label: &str, source: &'a str) -> Result<Unit<'a>> {
    let mut unit = Unit::parse(source).map_err(|e| {
        let message = match e.get_ref().and_then(|e| e.downcast_ref::<Refusal>()) {
            Some(r) => files::diagnostic(label, source, r.span, &r.message),
            None => format!("{label}: error: {e}"),
        };
        io::Error::new(e.kind(), message)
    })?;
    unit.label = label.to_owned();
    Ok(unit)
}

/// Build a complete source snapshot. Publish only after joining a batch.
pub fn build(cache: &Path, sources: &[(&str, &str)]) -> Result<Build> {
    let mut project = Project(BTreeMap::new());
    for &(name, source) in sources {
        let imports = parse_unit(name, source)?.imports;
        let file = File { label: name.to_owned(), library: false, source, imports, unit: OnceLock::new() };
        if project.0.insert(name.into(), file).is_some() { return Err(invalid(("duplicate", name))) }
    }
    build_project(cache.into(), &project, true)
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
    let receipts = schedule::map(files, |file| {
        let dir = folder::receipts(if file.library { caches.library } else { caches.own });
        (digest(file.text.as_bytes()), Receipt::read(&dir, &file.name))
    });
    let mut offers = HashMap::default();
    for (file, (text, old)) in files.iter().zip(receipts) {
        let imports: Option<Vec<_>> = file.imports.iter().map(|name| Some((name.as_str(), *offers.get(name.as_str())?))).collect();
        if let (Some(imports), Some(old)) = (imports, old)
            && old.text == text && old.matches(receipt::stamp(&file.name, text, &imports))
        {
            offers.insert(file.name.as_str(), old.offer);
        }
    }
    files.len() - offers.len()
}

/// Build a source snapshot that was already discovered.
pub fn build_files<'a>(caches: impl Into<Caches<'a>>, files: &[files::Source]) -> Result<Build> {
    build_project(caches.into(), &project(files)?, true)
}

/// As `build_files`, but `modules` leaves out those that an earlier check
/// found correct, unless a changed one needs their declarations.
pub fn check_files<'a>(caches: impl Into<Caches<'a>>, files: &[files::Source]) -> Result<Build> {
    build_project(caches.into(), &project(files)?, false)
}

fn project(files: &[files::Source]) -> Result<Project<'_>> {
    let mut project = Project(BTreeMap::new());
    for file in files {
        let entry = File { label: files::label(&file.path), library: file.library, source: &file.text, imports: file.imports.clone(), unit: OnceLock::new() };
        if project.0.insert(file.name.clone(), entry).is_some() {
            return Err(invalid(("duplicate module", &file.path)))
        }
    }
    Ok(project)
}

fn build_project(caches: Caches<'_>, project: &Project<'_>, all: bool) -> Result<Build> {
    let mut pending = BTreeMap::new();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut ready = Vec::new();
    for (name, file) in &project.0 {
        if file.imports.is_empty() { ready.push(name.clone()) }
        pending.insert(name.as_str(), file.imports.len());
        for dep in &file.imports {
            if !project.0.contains_key(dep) { return Err(invalid((name, "missing import", dep))) }
            users.entry(dep).or_default().push(name);
        }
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
    // A text with a receipt was parsed before. All others are parsed first,
    // since no module is checked while one doesn't parse.
    let files: Vec<_> = project.0.iter().collect();
    let read = schedule::map(&files, |(name, file)| {
        let _job = trace::job("parse", || (*name).clone());
        let reading = trace::phase("read receipts");
        let text = digest(file.source.as_bytes());
        let old = if trace::rechecks(name) { None } else { Receipt::read(&folders.of(file).receipts, name) }.filter(|old| old.text == text);
        drop(reading);
        if all || old.is_none() { file.parse()?; }
        Ok((name.as_str(), (text, old)))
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
    schedule::run(&mut result, project, &folders, receipts, all)?;
    result._folders = Some(folders);
    Ok(result)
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
    assert!(Unit::parse("namespace A { import b; }").is_err());
}
