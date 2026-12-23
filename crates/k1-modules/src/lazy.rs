//! The persistent layout remains the complete postorder. Only the temporary
//! checking arena is compact. Never expose its IDs to the segment writer.
use super::*;
use std::cell::RefCell;

struct Source<'a> {
    ast: s::Ast<'a>,
    roots: Vec<s::DeclId>,
}

#[derive(Clone, Copy)]
struct Row {
    part: usize,
    root: usize,
    local: usize,
    first: usize,
    width: usize,
}

pub(super) struct Index<'a> {
    deps: &'a [Import<'a>],
    slots: &'a [Symbol],
    helpers: Vec<usize>,
    sources: RefCell<HashMap<usize, Source<'a>>>,
    view: &'a RegistryView,
    // Importers may use different tactics with one name. Keep every candidate
    // so the elaborator can report the ambiguity where the name is used.
    tactics: HashMap<&'a str, Vec<&'a RegistryRow>>,
    rules: HashMap<&'a str, Vec<&'a RegistryRow>>,
    rows: Vec<Row>,
    ids: HashMap<&'a Symbol, usize>,
    names: HashMap<&'a str, Vec<usize>>,
    scope: Option<&'a BTreeSet<Symbol>>,
}

impl<'a> Index<'a> {
    pub(super) fn new(deps: &'a [Import<'a>], slots: &'a [Symbol],
        scope: Option<&'a BTreeSet<Symbol>>, view: &'a RegistryView) -> Result<Self>
    {
        let mut rows = Vec::with_capacity(slots.len());
        for (part, dep) in deps.iter().enumerate() {
            let mut locals = dep.rows.iter().copied().peekable();
            for root in dep.roots.clone() {
                let width = dep.unit.widths[root];
                if width == 0 { continue }
                while let Some(&local) = locals.peek().filter(|&&i| dep.segment.declarations()[i].name.starts_with('#')) {
                    let first = rows.len();
                    let prefix = dep.segment.declarations()[local].name.split_once('/').unwrap().0;
                    while let Some(local) = locals.next_if(|&i| dep.segment.declarations()[i].name.starts_with(prefix)) {
                        rows.push(Row { part, root, local, first, width: 0 });
                    }
                    let count = rows.len() - first;
                    for row in &mut rows[first..] { row.width = count; }
                }
                let first = rows.len();
                for local in locals.by_ref().take(width) {
                    rows.push(Row { part, root, local, first, width });
                }
                if rows.len() != first + width { return Err(invalid("import boundary")) }
            }
        }
        let mut names = HashMap::<_, Vec<_>>::default();
        let mut ids = HashMap::default();
        for (i, sym) in slots.iter().enumerate() {
            ids.insert(sym, i);
            if sym.name.starts_with('#') { continue }
            names.entry(sym.name.as_str()).or_default().push(i);
        }
        // Validate the entire namespace, including unused registrations,
        // before projecting the checked subset into a smaller numbering.
        let mut tactics = HashMap::<_, Vec<_>>::default();
        let mut rules = HashMap::<_, Vec<_>>::default();
        for row in view.table("tactic").iter().chain(view.table("GrindRule"))
            .chain(view.table("grind").iter().filter(|r| r.grind_rule().is_some())).chain(view.table("native")).chain(view.table("omega")) {
            let target = if let Some((_, name)) = row.tactic() {
                tactics.entry(name.rsplit("::").next().unwrap()).or_default().push(row);
                name
            } else if let Some(rule) = row.grind_rule() {
                rules.entry(rule.trigger).or_default().push(row);
                rule.lemma
            } else if row.table == "native" {
                row.head.as_str()
            } else if let Some((_, name)) = row.fact() {
                name
            } else { return Err(invalid("invalid registration")) };
            if slots.get(row.decl_id as usize).is_none_or(|s| s.name != target) {
                return Err(invalid("invalid registered target"))
            }
        }
        let helpers = slots.iter().enumerate().filter_map(|(i, s)| s.name.starts_with('#').then_some(i)).collect();
        Ok(Self { deps, slots, rows, ids, names, scope, helpers, tactics, rules, view, sources: RefCell::default() })
    }

    fn private(&self, i: usize) -> bool {
        self.deps[self.rows[i].part].segment.private.contains(&self.slots[i].name)
    }

    fn global(&self, owner: &Segment, id: u32) -> k::Result<usize> {
        owner.symbol(id).and_then(|s| self.ids.get(s)).copied().ok_or(k::Error::Unknown(id))
    }

    // Follow the checked wire, including private references and recursive
    // blocks. A worklist avoids recursion along long chains of definitions.
    fn close(&self, selected: &mut BTreeSet<usize>, unfold: &BTreeSet<usize>,
        full: bool, live: bool, bodies: &mut HashMap<usize, Expr>) -> Result<()> {
        let mut pending: Vec<_> = selected.iter().copied().collect();
        selected.clear();
        while let Some(i) = pending.pop() {
            if !selected.insert(i) { continue }
            let r = self.rows[i];
            if self.slots[i].name.starts_with('#') {
                selected.extend(self.helpers.iter().copied());
                continue
            }
            let dep = &self.deps[r.part];
            let seg = dep.segment;
            let sig = &seg.declarations()[r.local];
            if r.width > 1 && i == r.first { pending.extend(r.first+1..r.first+r.width); }
            else if i != r.first { pending.push(r.first); }
            let mut visit = |e: &Expr| remap(e, |id| {
                pending.push(self.global(seg, id)?);
                Ok(id)
            });
            visit(&sig.ty)?;
            if let Some(block) = seg.blocks.get(&r.local) { nominal::map(block, &mut visit)?; }
            if (sig.reducible() && (full || unfold.contains(&i) || !dep.unit.flat.contains_key(&r.root)))
                || (live && sig.proof.is_some()) {
                if let std::collections::hash_map::Entry::Vacant(e) = bodies.entry(i) {
                    e.insert(seg.import_body(r.local)?);
                }
                visit(&bodies[&i])?;
            }
        }
        Ok(())
    }

    // Slots for a source name, including a full module path to one of them.
    fn named(&self, name: &str) -> Vec<usize> {
        if let Some(ids) = self.names.get(name) { return ids.clone() }
        name.match_indices("::").filter_map(|(i, _)| {
            self.ids.get(&Symbol { module: name[..i].into(), name: name[i + 2..].into() }).copied()
        }).collect()
    }

    pub(super) fn compile(&self, name: &str, unit: &Unit<'_>) -> Result<(Compiled, Module)> {
        let (mut output, back, m) = self.within(name, unit, |m| compile_local(unit, unit.ast(), m))?;
        expand(&mut output, &back, self.slots.len())?;
        output.touched = Some(back);
        Ok((output, m))
    }

    /// Run something in a module that has just the imports it asks for. It runs
    /// again whenever it asked for more. Also returns the slots it got.
    fn within<T>(&self, name: &str, unit: &Unit<'_>, run: impl Fn(&mut Module) -> Result<T>) -> Result<(T, Vec<usize>, Module)> {
        let view = self.view;
        let ast = unit.ast();
        let mut selected = BTreeSet::new();
        // Inside `namespace A`, `x` can be `A::x`. A name that isn't found here
        // costs another round.
        let mut scopes = BTreeSet::from([String::new()]);
        for &root in &ast.roots {
            let (scope, _) = leaf(&ast, root);
            scopes.extend(scope.match_indices("::").map(|(i, _)| scope[..i + 2].to_owned()));
        }
        let mut seed = |name: &str| for scope in &scopes { selected.extend(self.named(&format!("{scope}{name}"))) };
        for name in &ast.symbols { seed(name); }
        for (name, ..) in &unit.rows { seed(name); }
        for expr in &ast.exprs {
            if let s::Expr::Path(path) = &expr.kind && path.len() > 1 {
                seed(&path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
            }
        }
        if ast.symbols.contains(&"read") { for name in Module::read_names() { seed(&name) } }
        let tokens: BTreeSet<_> = ast.tokens.iter().map(|t| &unit.source[t.span]).collect();
        for (op, class) in [("!", "Not"), ("&&", "And"), ("||", "Or"), ("<=", "Ord")] {
            if tokens.contains(op) { seed(class); }
        }
        // The lexer leaves the two halves of a shift apart.
        let shifts = [("<", "<<"), (">", ">>")].into_iter().filter(|(half, _)| tokens.contains(half)).map(|s| s.1);
        let links: Vec<_> = tokens.iter().copied().chain(shifts).flat_map(|op| view.designations(op)).collect();
        for row in &links { seed(&row.class_sym); }
        let tactics = Module::uses_tactics(&ast, s::Span { start: 0, end: u32::MAX });
        let live_rows: Vec<_> = ast.symbols.iter().filter_map(|name| self.tactics.get(name)).flatten().copied().collect();
        let live = !live_rows.is_empty();
        selected.extend(live_rows.iter().map(|r| r.decl_id as usize));
        let arithmetic = ast.exprs.iter().any(|e| matches!(e.kind,
            s::Expr::Binary(s::Binary::Add | s::Binary::Mul | s::Binary::Lt | s::Binary::Le
                | s::Binary::Gt | s::Binary::Ge, ..)));
        // A measured function or loop finds proofs about what its conditions say.
        let measured = ["decreases", "while", "for"].iter().any(|t| tokens.contains(t));
        if measured { selected.extend(Module::condition_names(|t| tokens.contains(t)).flat_map(|name| self.named(name))); }
        // What a function that lends returns.
        if tokens.contains("mut") { selected.extend(Module::condition_names(|t| t == "mut").flat_map(|name| self.named(name))); }
        if tactics || arithmetic || measured {
            selected.extend(self.helpers.iter().copied());
        }
        let mut full = tactics || live || measured;
        let mut facts = false;
        let mut unfold = BTreeSet::new();
        let mut bodies = HashMap::default();
        loop {
            self.close(&mut selected, &unfold, full, live, &mut bodies)?;
            let mut delta = RegistryDelta::default();
            delta.entries.extend(live_rows.iter().copied().cloned());
            // `read` takes whatever is registered for native code.
            if ast.symbols.contains(&"read") {
                delta.entries.extend(view.table("native").iter().cloned());
                let before = selected.len();
                selected.extend(delta.entries.iter().map(|r| r.decl_id as usize));
                if selected.len() != before { continue }
            }
            if ast.symbols.contains(&"grind") {
                for &i in &selected {
                    if let Some(entries) = self.rules.get(self.slots[i].name.as_str()) {
                        delta.entries.extend(entries.iter().copied().cloned());
                    }
                }
                let before = selected.len();
                selected.extend(delta.entries.iter().map(|r| r.decl_id as usize));
                if selected.len() != before { continue }
            }
            // `omega` takes what is registered about the terms in this module.
            if facts {
                let known: BTreeSet<_> = selected.iter().map(|&i| self.slots[i].name.as_str()).collect();
                delta.entries.extend(view.table("omega").iter()
                    .filter(|row| row.fact().is_some_and(|(mut names, _)| names.all(|n| known.contains(n)))).cloned());
                let before = selected.len();
                selected.extend(delta.entries.iter().map(|r| r.decl_id as usize));
                if selected.len() != before { continue }
            }
            let back: Vec<_> = selected.iter().copied().collect();
            let dense: HashMap<_, _> = back.iter().enumerate().map(|(i, &j)| (j, i as u32)).collect();
            let slots: Vec<_> = back.iter().map(|&i| self.slots[i].clone()).collect();
            for entry in &mut delta.entries { entry.decl_id = dense[&(entry.decl_id as usize)]; }
            let mut m = Module::with_interning(true);
            m.track_imports();
            if !facts && !view.table("omega").is_empty() { m.offer_facts(); }
            let attempt = (|| {
                let mut part = None;
                for &i in &back {
                    let r = self.rows[i];
                    if i != r.first { continue }
                    let dep = &self.deps[r.part];
                    let seg = dep.segment;
                    if part != Some(r.part) {
                        m.enter(&seg.name);
                        if self.scope.is_some() {
                            m.import_scope(|id| {
                                let s = &slots[id as usize];
                                access(s.module == seg.name || seg.scope.as_ref().map_or_else(
                                    || seg.dependencies.contains(&s.module), |scope| scope.contains(s)),
                                    self.private(back[id as usize]))
                            });
                        }
                        part = Some(r.part);
                    }
                    let link = |term: &Expr| remap(term, |id| {
                        dense.get(&self.global(seg, id)?).copied().ok_or(k::Error::Unknown(id))
                    });
                    let sig = &seg.declarations()[r.local];
                    if sig.name.starts_with('#') {
                        let start = m.len();
                        let batch = m.import_support(&sig.name).map_err(invalid)?;
                        let rows = exported(&m, start, &batch)?;
                        let locals: Vec<_> = (r.local..r.local+r.width).collect();
                        compare(seg, &locals, &slots, rows, link)?;
                    } else if let Some((params, lends)) = dep.unit.flat.get(&r.root) {
                        let ty = link(&sig.ty)?;
                        let univ_params = sig.univ_params;
                        let decl = if let Some(body) = bodies.get(&i) {
                            Decl::Def { univ_params, ty, body: link(body)?, reducible: sig.reducible() }
                        } else { Decl::Axiom { univ_params, ty } };
                        m.import_flat(&sig.name, &decl, params, lends.as_ref(), sig.reducible() && !bodies.contains_key(&i))
                            .map_err(invalid)?;
                    } else {
                        // Preserve the original AST for metadata (field names,
                        // parent projections, modes and defaults). Parse once
                        // per selected part, including across solver retries.
                        let mut sources = self.sources.borrow_mut();
                        let source = sources.entry(r.part).or_insert_with(|| {
                            let mut ast = dep.unit.ast();
                            let roots = std::mem::take(&mut ast.roots);
                            Source { ast, roots }
                        });
                        source.ast.roots.clear();
                        source.ast.roots.push(source.roots[r.root]);
                        if r.width == 1 && sig.proof.is_some() && !live {
                            // Signature specialization mutates syntax, so
                            // never share that AST with a later live audit.
                            let mut ast = dep.unit.ast();
                            ast.roots = source.ast.roots.clone();
                            import_signature(&mut ast, 0, dep.phase, sig);
                            let rows = elaborate(&mut m, &ast, true).map_err(|e| inside(&seg.name, e))?;
                            compare(seg, &[r.local], &slots, rows, link)?;
                        } else {
                            let rows = elaborate(&mut m, &source.ast, true).map_err(|e| inside(&seg.name, e))?;
                            let locals: Vec<_> = (r.local..r.local+r.width).collect();
                            compare(seg, &locals, &slots, rows, link)?;
                        }
                    }
                }
                if m.len() != back.len() { return Err(invalid("compact width")) }
                for row in &links { m.import_designation(row).map_err(invalid)?; }
                m.enter(name);
                if let Some(scope) = self.scope {
                    m.import_scope(|id| access(scope.contains(&slots[id as usize]), self.private(back[id as usize])));
                }
                m.import_registrations(&RegistryView::merge(&[&delta])).map_err(invalid)?;
                m.take_registry();
                run(&mut m)
            })();
            let more = m.wants_facts();
            facts |= more;
            let (requests, queries) = m.import_requests();
            let before = (selected.len(), unfold.len());
            for name in m.missing_imports() {
                selected.extend(self.named(&name));
            }
            unfold.extend(requests.iter().map(|&id| back[id as usize]));
            for key in queries {
                // Each request costs a round, so take what the file's other
                // operators mean on this type too.
                if key[0].starts_with("Operator::") && let Some(of) = key.get(1) {
                    for class in Module::operator_classes(|t| tokens.contains(t)) {
                        selected.extend(view.instances(&class).iter()
                            .filter(|row| row.heads.first().is_some_and(|h| h == of)).map(|row| row.decl_id as usize));
                    }
                }
                for row in view.instances(&key[0]) {
                    if row.heads.len() == key.len()-1 && row.heads.iter().zip(&key[1..])
                        .all(|(a,b)| a == "_" || b == "_" || a == b) {
                        selected.insert(row.decl_id as usize);
                    }
                }
            }
            if more || before != (selected.len(), unfold.len()) { continue }
            // Kernel conversion can request delta reduction independently of
            // elaborator WHNF (e.g. Refl). Retry with just the selected
            // definitions and their transparent dependency closure.
            if attempt.is_err() && !full && back.iter().any(|&i| {
                let r = self.rows[i];
                !bodies.contains_key(&i) && self.deps[r.part].segment.declarations()[r.local].reducible()
            }) {
                full = true;
                continue
            }
            return Ok((attempt?, back, m))
        }
    }
}

fn expand(compiled: &mut Compiled, back: &[usize], count: usize) -> Result<()> {
    let id = |i: u32| {
        let i = i as usize;
        u32::try_from(if i < back.len() { back[i] } else { count + (i - back.len()) })
            .map_err(|_| k::Error::Overflow)
    };
    let link = |term: &Expr| remap(term, id);
    for (decl, block) in &mut compiled.output {
        match decl {
            Decl::Axiom { ty, .. } => *ty = link(ty)?,
            Decl::Def { ty, body, .. } => { *ty = link(ty)?; *body = link(body)?; }
            _ => return Err(invalid("flat output")),
        }
        if let Some(d) = block { *d = nominal::map(d, link)?; }
    }
    for slot in compiled.delta.entries.iter_mut().map(|r| &mut r.decl_id)
        .chain(compiled.delta.instances.iter_mut().map(|r| &mut r.decl_id)) {
        *slot = id(*slot).map_err(invalid)?;
    }
    Ok(())
}

/// A pinned dependency snapshot for repeated, non-publishing editor checks.
/// Changing the import list or an export facade requires a new snapshot.
pub struct Client<'a> {
    name: String,
    index: Index<'a>,
    original: Unit<'a>,
}

impl Build {
    /// Prepare lookup tables once for a sequence of edits. All source and
    /// segment references come from the same build, even after file replacement.
    pub fn with_client<T>(&self, name: &str, run: impl FnOnce(&Client<'_>) -> Result<T>) -> Result<T> {
        let seg = self.modules.get(name).ok_or_else(|| invalid("missing client"))?;
        let original = Unit::parse(&seg.source)?;
        if original.filters.iter().any(|f| f.export) { return Err(invalid("expected non-exporting client")) }
        let mut project = Project::new();
        for module in &seg.dependencies {
            project.insert(module.clone(), Unit::parse(&self.modules[module].source)?);
        }
        let (slots, deps) = import_plan(&seg.dependencies, &project, &self.modules)?;
        if slots != seg.slots[..seg.import_count()] { return Err(invalid("stale import plan")) }
        let index = Index::new(&deps, &slots, seg.scope.as_ref(), &seg.registry_view)?;
        run(&Client { name: name.to_owned(), index, original })
    }
}

/// A library whose statements can be printed and elaborated again.
pub struct Statements<'a> {
    build: &'a Build,
    project: Project<'a>,
}

impl Build {
    pub fn statements(&self) -> Result<Statements<'_>> {
        let project = self.modules.iter().map(|(name, seg)| Ok((name.clone(), Unit::parse(&seg.source)?))).collect::<Result<_>>()?;
        Ok(Statements { build: self, project })
    }
}

impl Statements<'_> {
    /// Print each theorem and axiom of a module as an error there would show
    /// it, and elaborate the text in the same place.
    pub fn read_back(&self, name: &str) -> Result<Vec<(String, heather_elab_v2_arena::ReadBack)>> {
        let modules = &self.build.modules;
        let seg = modules.get(name).ok_or_else(|| invalid("missing module"))?;
        let (slots, deps) = import_plan(&seg.dependencies, &self.project, modules)?;
        let resolved;
        let unit = if self.project[name].derives.is_empty() { &self.project[name] } else {
            resolved = Unit::parse_in(&seg.source, &slots)?;
            &resolved
        };
        let states = |ast: &s::Ast<'_>, root| matches!(ast[leaf(ast, root).1].kind.item, Item::Theorem(..) | Item::Axiom(..));
        let ast = unit.ast();
        if !ast.roots.iter().any(|&root| states(&ast, root)) { return Ok(vec![]) }
        let mut parts = vec![];
        imports(unit, seg, &mut parts);
        let run = |m: &mut Module| {
            let mut ast = unit.ast();
            let roots = std::mem::take(&mut ast.roots);
            let mut rows = seg.declarations().iter().peekable();
            let mut found = vec![];
            for part in &parts {
                for i in part.roots.clone() {
                    ast.roots.push(roots[i]);
                    let width = unit.widths[i];
                    let mut installs = false;
                    if width != 0 { while rows.next_if(|sig| sig.name.starts_with('#')).is_some() { installs = true; } }
                    // Proofs take most of the time and don't matter here,
                    // unless the arithmetic of later statements comes from them.
                    let sig = if width == 0 { None } else { rows.nth(width - 1) };
                    if width == 1 && !installs && let Some(sig) = sig { import_signature(&mut ast, 0, part.phase, sig); }
                    let stated = width == 1 && states(&ast, roots[i]);
                    elaborate(m, &ast, false)?;
                    ast.roots.clear();
                    if !stated { continue }
                    let id = m.len() as u32 - 1;
                    found.push((sig.unwrap().name.clone(), m.read_back(id, &leaf(&ast, roots[i]).0).map_err(rejected)?));
                }
            }
            Ok(found)
        };
        // As when compiling, load everything where the short way fails.
        let scope = seg.scope.as_ref();
        if !slots.is_empty() && let Ok((found, ..)) = Index::new(&deps, &slots, scope, &seg.registry_view)?.within(name, unit, run) { return Ok(found) }
        run(&mut with_imports(name, &deps, &slots, None, false, &seg.registry_view, scope)?)
    }
}

impl Client<'_> {
    /// Elaborate an edit against the pinned imports. Returns the number of
    /// imported slots in the checking arena. No segment is published.
    pub fn check(&self, source: &str) -> Result<usize> {
        let unit = Unit::parse_in(source, self.index.slots)?;
        if unit.imports != self.original.imports || unit.filters != self.original.filters {
            return Err(invalid("imports changed"))
        }
        let (out, m) = if unit.derives.is_empty() && let Ok(result) = self.index.compile(&self.name, &unit) {
            result
        } else {
            compile_full(&self.name, &unit, self.index.deps, self.index.slots, None, self.index.view, self.index.scope)?
        };
        Ok(m.len() - out.output.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_output_matches_full_replay() {
        let dir = std::env::temp_dir().join(format!("k1-compact-{}", std::process::id()));
        let base = "fn unused -> Nat { 9 }
            inductive Color { Red, Blue }
            fn N::id(x: Color) -> Color { x }
            fn spare -> Nat { 0 }";
        let src = "import base; fn first -> Color { N::id(Red) }
            theorem law: first == Red = Refl();
            register simp law;";
        let build = build(&dir, &[("base", base), ("client", src)]).unwrap();
        build.with_client("client", |client| {
            let index = &client.index;
            let unit = &client.original;
            let (small, m) = index.compile("client", unit)?;
            let (all, full) = compile_full("client", unit, index.deps, index.slots, None, index.view, index.scope)?;
            assert_eq!(m.len() + 2, full.len());
            assert_eq!(small.output, all.output);
            assert_eq!(small.layout, all.layout);
            assert_eq!(small.delta, all.delta);
            assert_eq!(small.reads, all.reads);
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }
}
