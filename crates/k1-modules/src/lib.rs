//! Checked flat and nominal modules in elab-v2-arena's flat namespace. Imports
//! expose the transitive closure in postorder. Ambiguous names are errors.
//! Cache integrity assumes local writers: checksums detect damage, not forgery.
use heather_elab_v2_arena::Module;
use heather_k1::{self as k, Decl, Expr, Node, wire};
use heather_syntax_v2::{self as s, Item};
use std::{collections::{BTreeMap, BTreeSet, HashMap}, fs, io::{self, Result}, path::Path, thread};
pub mod files;
mod nominal;
mod sha;
mod storage;
use sha::{Sha256, digest};
pub use storage::Segment;

pub type Hash = [u8; 32];
type Modules = BTreeMap<String, Segment>;

#[derive(Debug, Default)]
pub struct Build {
    pub modules: Modules,
    /// Only misses enter the elaborator. Hits are the complement.
    pub checked: BTreeSet<String>,
    pub batches: Vec<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub module: String,
    pub name: String,
}

#[derive(Debug)]
pub struct Signature {
    pub name: String,
    pub univ_params: u16,
    pub ty: Expr,
    pub interface: Hash,
    pub unfolding: Option<Hash>,
    pub proof: Option<Hash>,
}

impl Signature {
    pub fn reducible(&self) -> bool { self.unfolding.is_some() }
    pub fn is_theorem(&self) -> bool { self.proof.is_some() }
}

fn invalid(e: impl std::fmt::Debug) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{e:?}"))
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

struct Unit<'a> {
    source: &'a str,
    imports: Vec<String>,
    // Name, kind and frontend facts (including named/implicit parameters).
    rows: Vec<(String, u8, Hash)>,
    tokens: Hash,
}

impl<'a> Unit<'a> {
    fn parse(source: &'a str) -> Result<Self> {
        let ast = s::parse_file(source);
        if let Some(err) = ast.errors.first() { return Err(invalid(err)) }
        let mut imports = Vec::new();
        let mut rows = Vec::new();
        let defaults: HashMap<_, _> = ast.defaults.iter().copied().collect();
        let end = ast.tokens.partition_point(|t| t.kind != s::Kind::Eof);
        let tokens = digest(&token_bytes(source, &ast.tokens[..end]));
        for &id in &ast.roots {
            let decl = &ast[id];
            let (h, tag) = match &decl.kind.item {
                Item::Import(p) => {
                    imports.push(p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
                    continue
                }
                Item::Axiom(h, _) => (h, 0),
                Item::Fn(h, ..) => (h, 1),
                Item::Theorem(h, ..) => (h, 2),
                Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..) | Item::Mutual(_) => {
                    // The entire nominal declaration is public, including constructor
                    // argument modes, names, defaults and ordered universe binders.
                    let start = ast.tokens.partition_point(|t| t.span.start < decl.span.start);
                    let end = ast.tokens.partition_point(|t| t.span.start < decl.span.end);
                    let facts = digest(&token_bytes(source, &ast.tokens[start..end]));
                    let (tag, names) = nominal::names(&ast, id)?;
                    for (i, name) in names.into_iter().enumerate() {
                        rows.push((name, if i == 0 { tag } else { nominal::GENERATED }, facts));
                    }
                    continue
                }
                _ => return Err(invalid("unsupported module item")),
            };
            let mut facts = vec![tag, decl.kind.public as u8, decl.kind.instance as u8];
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
            rows.push((ast[h.name.kind].to_owned(), tag, digest(&facts)));
        }
        Ok(Self { source, imports, rows, tokens })
    }

    fn ast(&self) -> s::Ast<'a> {
        let mut ast = s::parse_file(self.source);
        ast.roots.drain(..self.imports.len());
        ast
    }
}

// Imports need frontend parameter metadata, but never proof bodies.
fn import_signature(ast: &mut s::Ast<'_>, index: usize) {
    let item = &mut ast.decls[ast.roots[index].0 as usize].kind.item;
    if let Item::Theorem(h, t, _) = item {
        let header = s::Header { name: h.name, universes: std::mem::take(&mut h.universes),
            params: std::mem::take(&mut h.params) };
        *item = Item::Axiom(header, *t);
    }
}

// One callback can publish many slots. Export from the pre-extension
// offset so even unused universe parameters are recovered by slot.
fn elaborate(m: &mut Module, ast: &s::Ast<'_>) -> Result<Vec<(Decl, Option<Decl>)>> {
    let start = m.len();
    let mut batch = Vec::new();
    m.extend_with(ast, |d| batch.push(d)).map_err(invalid)?;
    let mut out = Vec::with_capacity(m.len() - start);
    for d in m.reference_batch(start, &batch).map_err(invalid)? {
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

fn compile(unit: &Unit<'_>, deps: &[(&Unit<'_>, &Segment)], slots: &[Symbol]) -> Result<Vec<(Decl, Option<Decl>)>> {
    let mut m = Module::default();
    for (dep, seg) in deps {
        let mut ast = dep.ast();
        for i in 0..ast.roots.len() { import_signature(&mut ast, i) }
        // A sibling can change instance resolution in a flat namespace.
        // Check every slot and the exact block against the pinned segment.
        let base = m.len();
        let rows = elaborate(&mut m, &ast)?;
        if rows.len() != seg.declarations().len() { return Err(invalid("import width")) }
        for (i, ((d, block), sig)) in rows.into_iter().zip(seg.declarations()).enumerate() {
            let pinned = seg.blocks.get(&i);
            if block != pinned.map(|b| nominal::map(b, |e| relocate(seg, slots, e))).transpose()? {
                return Err(invalid("nominal import changed during replay"))
            }
            let (univ_params, ty, unfolding) = match d {
                Decl::Axiom { univ_params, ty } => (univ_params, ty, None),
                Decl::Def { univ_params, ty, body, reducible: true } =>
                    (univ_params, ty, Some(term_hash(&body, slots, univ_params)?)),
                _ => return Err(invalid("unexpected import")),
            };
            if univ_params != sig.univ_params || ty != relocate(seg, slots, &sig.ty)?
                || unfolding != sig.unfolding || (sig.is_theorem() && dep.rows[i].1 >= nominal::IND)
            { return Err(invalid(("import changed during replay", &slots[base + i]))) }
        }
    }
    if m.len() + unit.rows.len() != slots.len() { return Err(invalid("import width")) }
    elaborate(&mut m, &unit.ast())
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
    visit(term, &mut HashMap::new(), &mut slot).map_err(invalid)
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
    let mut indices = HashMap::new();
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

type Project<'a> = BTreeMap<String, Unit<'a>>;

fn build_one(name: &str, project: &Project<'_>, done: &Modules, dir: &Path)
    -> Result<(Segment, bool)>
{
    let unit = &project[name];
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    // Arena export changes expression sharing in the serialized K1 terms.
    let mut context = b"K1DB/modules6/elab2".to_vec();
    field(&mut context, name.as_bytes());
    context.extend((unit.imports.len() as u64).to_le_bytes());
    for dep in &unit.imports {
        let seg = &done[dep];
        field(&mut context, dep.as_bytes());
        context.extend(seg.interface());
        for module in seg.dependencies.iter().chain([dep]) {
            if seen.insert(module) { order.push(module.clone()) }
        }
    }
    let mut slots = Vec::new();
    for module in order.iter().map(String::as_str).chain([name]) {
        for (sym, _, _) in &project[module].rows {
            slots.push(Symbol { module: module.to_owned(), name: sym.clone() });
        }
    }
    u32::try_from(slots.len()).map_err(invalid)?;
    let deps: Vec<_> = order.iter().map(|n| (&project[n], &done[n])).collect();
    storage::materialize(dir, unit, context, slots, order, |slots| compile(unit, &deps, slots))
}

/// Build a complete source snapshot. Publish only after joining a batch.
pub fn build(cache: &Path, sources: &[(&str, &str)]) -> Result<Build> {
    let mut project = Project::new();
    for &(name, src) in sources {
        let unit = Unit::parse(src).map_err(|e| invalid((name, e)))?;
        if project.insert(name.into(), unit).is_some() { return Err(invalid(("duplicate", name))) }
    }
    build_project(cache, &project)
}

/// Build the reachable flat and nominal declarations with persistent K1DB segments.
/// Keep the number of import roots intact even when aliases coalesce.
pub fn build_file(cache: &Path, entry: &Path, root: Option<&Path>) -> Result<Build> {
    let files = files::discover(entry, root, fs::read_to_string(entry)?)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    let mut project = Project::new();
    for file in &files {
        let mut unit = Unit::parse(&file.text).map_err(|e| invalid((&file.path, e)))?;
        unit.imports.clone_from(&file.imports);
        if project.insert(file.name.clone(), unit).is_some() {
            return Err(invalid(("duplicate module", &file.path)))
        }
    }
    build_project(cache, &project)
}

fn build_project(cache: &Path, project: &Project<'_>) -> Result<Build> {
    let mut pending = BTreeMap::new();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut ready = Vec::new();
    for (name, unit) in project {
        if unit.imports.is_empty() { ready.push(name.clone()) }
        pending.insert(name.as_str(), unit.imports.len());
        for dep in &unit.imports {
            if !project.contains_key(dep) { return Err(invalid((name, "missing import", dep))) }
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
    let dir = cache.join("segments");
    fs::create_dir_all(&dir)?;
    let width = thread::available_parallelism().map_or(2, usize::from).clamp(2, 16);
    for batch in &result.batches {
        for chunk in batch.chunks(width) {
            let jobs = thread::scope(|scope| {
                let handles: Vec<_> = chunk.iter().map(|name| scope.spawn(|| {
                    build_one(name, project, &result.modules, &dir)
                })).collect();
                handles.into_iter().map(|h| h.join()).collect::<Vec<_>>()
            });
            for (name, job) in chunk.iter().zip(jobs) {
                let (segment, checked) = job.map_err(|_| invalid((name, "worker panic")))?
                    .map_err(|e| invalid((name, e)))?;
                if checked { result.checked.insert(name.clone()); }
                result.modules.insert(name.clone(), segment);
            }
        }
    }
    Ok(result)
}

#[test]
fn generic_adjacency_changes_source_and_default_fingerprints() {
    let tight = Unit::parse("fn pick(x: Nat := id<Nat>(0)) -> Nat { x }").unwrap();
    let spaced = Unit::parse("fn pick(x: Nat := id <Nat>(0)) -> Nat { x }").unwrap();
    assert_ne!(tight.tokens, spaced.tokens);
    assert_ne!(tight.rows[0].2, spaced.rows[0].2);
}
