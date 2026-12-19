//! Checked fn/theorem/axiom modules in elab-v2's flat namespace. Imports
//! expose the transitive closure in postorder. Ambiguous names are errors.
//! Cache integrity assumes local writers: checksums detect damage, not forgery.
use heather_elab_v2::Module;
use heather_k1::{self as k, Decl, Expr, Node, wire};
use heather_syntax_v2::{self as s, Item};
use std::{collections::{BTreeMap, BTreeSet, HashMap}, fs, io::{self, Result}, path::Path, thread};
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
        let mut tokens = Vec::new();
        let mut stream = ast.tokens.iter().peekable();
        for &id in &ast.roots {
            let decl = &ast[id];
            while let Some(t) = stream.next_if(|t| t.span.start < decl.span.end) {
                field(&mut tokens, source[t.span].as_bytes());
            }
            let (h, tag) = match &decl.kind.item {
                Item::Import(p) => {
                    imports.push(p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
                    continue
                }
                Item::Axiom(h, _) => (h, 0),
                Item::Fn(h, ..) => (h, 1),
                Item::Theorem(h, ..) => (h, 2),
                _ => return Err(invalid("expected fn, theorem or axiom")),
            };
            let mut facts = vec![tag, decl.kind.public as u8, decl.kind.instance as u8];
            for p in &h.params {
                facts.push(p.kind.mode as u8);
                field(&mut facts, ast[p.kind.name.kind].as_bytes());
            }
            rows.push((ast[h.name.kind].to_owned(), tag, digest(&facts)));
        }
        Ok(Self { source, imports, rows, tokens: digest(&tokens) })
    }

    fn ast(&self) -> s::Ast<'a> {
        let mut ast = s::parse_file(self.source);
        ast.roots.drain(..self.imports.len());
        ast
    }
}

// A private Fn view retains the proof that K1 drops on publication. Only
// the original theorem enters the real environment. No later declaration
// ever observes the transparent view.
fn view(ast: &mut s::Ast<'_>, index: usize, capture: bool) {
    let item = &mut ast.decls[ast.roots[index].0 as usize].kind.item;
    if let Item::Theorem(h, t, b) = item {
        let header = s::Header { name: h.name, universes: std::mem::take(&mut h.universes),
            params: std::mem::take(&mut h.params) };
        *item = if capture { Item::Fn(header, *t, *b) } else { Item::Axiom(header, *t) };
    }
}

fn compile(unit: &Unit<'_>, deps: &[(&Unit<'_>, &Segment)], slots: &[Symbol]) -> Result<Vec<Decl>> {
    // Module::extend is the only public import API. Replay transparent
    // sources and assumption signatures, never imported proof terms.
    let imports: Vec<_> = deps.iter().map(|(dep, _)| {
        let mut ast = dep.ast();
        for i in 0..ast.roots.len() { view(&mut ast, i, false) }
        ast
    }).collect();
    let prefix = || -> Result<Module> {
        let mut m = Module::default();
        for ast in &imports { m.extend(ast).map_err(invalid)? }
        Ok(m)
    };
    let mut m = prefix()?;
    // A sibling can change instance resolution in a flat namespace.
    // Never accept a replay whose meaning differs from its pinned segment.
    let entries = deps.iter().flat_map(|(_, seg)| seg.declarations().iter().map(move |s| (*seg, s)));
    for (id, (own, sig)) in entries.enumerate() {
        let e = m.env().decl(id as u32).map_err(invalid)?;
        if e.univ_params != sig.univ_params || e.ty != relocate(own, slots, &sig.ty)?
            || match &e.kind {
                k::Kind::Def(body) => Some(term_hash(body, slots, e.univ_params)?) != sig.unfolding,
                k::Kind::Axiom => sig.reducible(),
                _ => true,
            }
        { return Err(invalid(("import changed during replay", &slots[id]))) }
    }
    let base = m.env().len();
    m.extend(&unit.ast()).map_err(invalid)?;
    let mut out = Vec::new();
    for (i, (_, tag, _)) in unit.rows.iter().enumerate() {
        let id = (base + i) as u32;
        let entry = m.env().decl(id).map_err(invalid)?;
        let (ty, univ_params) = (entry.ty.clone(), entry.univ_params);
        if *tag == 0 {
            out.push(Decl::Axiom { ty, univ_params });
            continue
        }
        let mut scratch;
        let value = if *tag == 2 {
            scratch = prefix()?;
            let mut ast = unit.ast();
            ast.roots.truncate(i + 1);
            for j in 0..=i { view(&mut ast, j, j == i) }
            scratch.extend(&ast).map_err(invalid)?;
            scratch.env().decl(id).map_err(invalid)?
        } else { entry };
        let k::Kind::Def(body) = &value.kind else { return Err(invalid("missing body")) };
        if value.ty != ty { return Err(invalid("proof signature mismatch")) }
        out.push(Decl::Def { ty, univ_params, body: body.clone(), reducible: *tag == 1 });
    }
    Ok(out)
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
    let mut refs = Vec::new();
    let mut indices = HashMap::new();
    let ty = remap(term, |id| Ok(*indices.entry(id).or_insert_with(|| {
        refs.push(id);
        (refs.len() - 1) as u32
    })))?;
    let mut bytes = wire::encode(&[Decl::Axiom { univ_params: arity, ty }]).map_err(invalid)?;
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
    let mut context = b"K1S1".to_vec();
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
    let mut pending = BTreeMap::new();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut ready = Vec::new();
    for (name, unit) in &project {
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
                    build_one(name, &project, &result.modules, &dir)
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
