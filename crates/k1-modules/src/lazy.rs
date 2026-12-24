//! Load just the imports that a module uses. Every import keeps the slot that it
//! has in the complete postorder, and the slots of the others stay vacant. So
//! what is elaborated doesn't depend on which imports were loaded, or when.
//!
//! The tokens of the source tell most of what it uses. For the rest, the
//! elaborator says what a declaration asked for, and just that one is redone.
use super::*;
use heather_elab_v2_arena::{Imports, registry::LAWS};
use std::sync::Arc;

struct Source<'a> {
    ast: s::Ast<'a>,
    roots: Vec<s::DeclId>,
    /// The modules that it can use something of.
    known: HashSet<&'a str>,
}

#[derive(Clone, Copy)]
struct Row {
    part: usize,
    root: usize,
    local: usize,
    first: usize,
    width: usize,
}

/// What the elaborator can ask for while it runs.
struct Catalog {
    ids: HashMap<Symbol, u32>,
    /// The first slot with a name, and for each slot the next one with its name.
    names: HashMap<&'static str, u32>,
    next: Vec<u32>,
    access: Vec<Access>,
    instances: HashMap<String, Vec<(Vec<String>, u32)>>,
    /// Theorems for `omega`, with the slots that each name in its term can mean.
    facts: Vec<Mentions>,
}

/// The slots that each of some names can mean, and the declaration they are for.
type Mentions = (Vec<Vec<u32>>, u32);

fn applies((names, _): &Mentions, loaded: impl Fn(u32) -> bool) -> bool {
    names.iter().all(|slots| slots.iter().any(|&s| loaded(s)))
}

const END: u32 = u32::MAX;

impl Catalog {
    fn new(slots: &[Symbol], scope: Option<&Symbols>, private: &[bool], view: &RegistryView) -> Self {
        let ids: HashMap<_, _> = slots.iter().enumerate().map(|(i, &s)| (s, i as u32)).collect();
        let mut names = HashMap::default();
        let mut next = vec![END; slots.len()];
        for (i, s) in slots.iter().enumerate().rev() {
            if s.name.starts_with('#') { continue }
            next[i] = names.insert(s.text(), i as u32).unwrap_or(END);
        }
        let access = slots.iter().zip(private).map(|(s, &private)| access(scope.is_none_or(|scope| scope.contains(s)), private)).collect();
        let instances = view.all_instances().iter().map(|(class, rows)|
            (class.clone(), rows.iter().map(|r| (r.heads.clone(), r.decl_id)).collect())).collect();
        let mut catalog = Self { ids, names, next, access, instances, facts: vec![] };
        catalog.facts = view.table("omega").iter().filter_map(|row| {
            Some((row.fact()?.0.map(|name| catalog.meanings(name)).collect(), row.decl_id))
        }).collect();
        catalog
    }

    fn meanings(&self, name: &str) -> Vec<u32> {
        let mut slots = vec![];
        self.each(name, &mut |id| slots.push(id));
        slots
    }

    // Slots for a source name, including a full module path to one of them.
    fn each(&self, name: &str, found: &mut dyn FnMut(u32)) {
        let mut id = self.names.get(name).copied().unwrap_or(END);
        if id == END {
            for (i, _) in name.match_indices("::") {
                if let Some(id) = Symbol::find(&name[..i], &name[i + 2..]).and_then(|s| self.ids.get(&s)) { found(*id) }
            }
        }
        while id != END {
            found(id);
            id = self.next[id as usize];
        }
    }
}

impl Imports for Catalog {
    fn named(&self, name: &str, found: &mut dyn FnMut(u32)) {
        self.each(name, &mut |id| if self.access[id as usize] != Access::Private { found(id) })
    }

    fn instances(&self, key: &[String], found: &mut dyn FnMut(u32)) {
        for (heads, id) in self.instances.get(&key[0]).into_iter().flatten() {
            if heads.len() == key.len() - 1 && heads.iter().zip(&key[1..]).all(|(a, b)| a == "_" || b == "_" || a == b) { found(*id) }
        }
    }

    fn classes_with(&self, member: &str, found: &mut dyn FnMut(u32)) {
        for class in self.instances.keys() { self.named(&format!("{class}::{member}"), found) }
    }

    fn facts(&self, loaded: &dyn Fn(u32) -> bool, found: &mut dyn FnMut(u32)) {
        self.facts.iter().filter(|fact| applies(fact, loaded)).for_each(|(_, id)| found(*id))
    }

    fn has_facts(&self) -> bool { !self.facts.is_empty() }

    fn access(&self, slot: u32) -> Access { self.access[slot as usize] }
}

pub(super) struct Index<'a> {
    deps: &'a [Import<'a>],
    slots: &'a [Symbol],
    helpers: Vec<usize>,
    view: &'a RegistryView,
    // Importers may use different tactics with one name. Keep every candidate
    // so the elaborator can report the ambiguity where the name is used.
    tactics: HashMap<&'a str, Vec<&'a RegistryRow>>,
    rules: HashMap<&'a str, Vec<&'a RegistryRow>>,
    rows: Vec<Row>,
    catalog: Arc<Catalog>,
    /// Instances, with their class and the types that they are for.
    instances: Vec<Mentions>,
    scope: Option<&'a Symbols>,
}

/// What has to be there before the first declaration of a text, besides the
/// names that it mentions. A declaration that needs one of those can still ask
/// for it. All of this can't come later, so an editor that goes on from an
/// earlier check compares it.
#[derive(PartialEq, Eq)]
pub(super) struct Needs {
    /// What its notation and its tactics use.
    names: BTreeSet<String>,
    /// The tokens that an import links to a class.
    operators: Vec<String>,
    /// The rows of the operators that a class declares.
    declared: BTreeSet<&'static str>,
    /// What an import registers under the name of a tactic.
    tactics: Vec<String>,
    /// Registrations to load as a whole.
    tables: Vec<&'static str>,
    pub(super) grind: bool,
    helpers: bool,
}

impl Needs {
    pub(super) fn of(source: &str, ast: &s::Ast<'_>, implied: &HashSet<&str>, view: &RegistryView) -> Self {
        let mut names = BTreeSet::new();
        let mut tables = vec![];
        let mut add = |name: &str| { names.insert(name.to_owned()); };
        let uses = |name| ast.symbols.contains(&name) || implied.contains(name);
        let (rules, reads) = (uses("rule") || uses("rules"), uses("read") || uses("rule") || uses("rules"));
        if reads { Module::read_names().for_each(|name| add(&name)); }
        if rules { Module::rule_names().for_each(|name| add(&name)); }
        if uses("ground") { Module::ground_names().for_each(&mut add); }
        if ast.exprs.iter().any(|e| matches!(e.kind, s::Expr::Nat(..))) { add("Operator::Literal"); }
        if ast.exprs.iter().any(|e| matches!(&e.kind, s::Expr::Tuple(xs) if xs.len() == 2)) { add("Pair::mk"); }
        // `positivity` asks `linarith`.
        let signs = uses("positivity");
        if uses("ring") || uses("linarith") || signs { Module::ring_names().for_each(|name| add(&name)); }
        if uses("linarith") || signs { Module::order_names().for_each(|name| add(&name)); }
        let tokens = written(source, ast, s::Span { start: 0, end: u32::MAX });
        for (op, class) in [("!", "Not"), ("&&", "And"), ("||", "Or"), ("<=", "Ord"), ("∧", "And"), ("∨", "Or"), ("↔", "Iff")] {
            if tokens.contains(op) { add(class); }
        }
        let known = |op: &&str| !view.designations(op).is_empty();
        let operators = tokens.iter().copied().filter(known).map(str::to_owned).collect();
        let declared = tokens.iter().flat_map(|token| Module::declared_rows(token)).filter(known).collect();
        // `read` takes whatever is registered for native code, and no `spec fn`.
        if reads { tables.extend(["native", "rule", "spec"]); }
        if signs { tables.push("positivity"); }
        if uses(":rw") || uses(":rw_in") {
            tables.push("rw");
            add("Setoid::same_of_eq");
        }
        let arithmetic = ast.exprs.iter().any(|e| matches!(e.kind,
            s::Expr::Binary(s::Binary::Add | s::Binary::Mul | s::Binary::Lt | s::Binary::Le
                | s::Binary::Gt | s::Binary::Ge, ..)));
        // A measured function or loop finds proofs about what its conditions say.
        let measured = ["decreases", "while", "for"].iter().any(|t| tokens.contains(t));
        if measured { Module::condition_names(|t| tokens.contains(t)).for_each(&mut add); }
        // What a function that lends returns.
        if tokens.contains("mut") { Module::condition_names(|t| t == "mut").for_each(&mut add); }
        let helpers = arithmetic || measured || !implied.is_empty() || Module::uses_tactics(ast, s::Span { start: 0, end: u32::MAX });
        let registered: HashSet<_> = view.table("tactic").iter().filter_map(|row| row.tactic()?.1.rsplit("::").next()).collect();
        let tactics = ast.symbols.iter().chain(implied).filter(|name| registered.contains(*name)).map(|&name| name.to_owned()).collect();
        Self { names, operators, declared, tactics, tables, grind: uses("grind"), helpers }
    }

    /// Whether a tactic written in Heather can run. It looks at the proofs of
    /// what it uses.
    pub(super) fn live(&self) -> bool { !self.tactics.is_empty() }
}

/// The tokens of a part of a source.
fn written<'a>(source: &'a str, ast: &s::Ast<'_>, span: s::Span) -> BTreeSet<&'a str> {
    let mut tokens: BTreeSet<_> = ast.tokens.iter().filter(|t| span.start <= t.span.start && t.span.end <= span.end).map(|t| &source[t.span]).collect();
    // The lexer leaves the two halves of a shift apart.
    for (half, shift) in [("<", "<<"), (">", ">>")] { if tokens.contains(half) { tokens.insert(shift); } }
    tokens
}

/// The imports of one module so far.
struct Loaded<'i, 'a> {
    index: &'i Index<'a>,
    /// The parts whose text is elaborated again.
    sources: HashMap<usize, Source<'a>>,
    slots: Vec<bool>,
    /// Live producers audit the proofs that they use, too.
    live: bool,
    grind: bool,
    /// Whether to bring the theorems of `omega` along with the names in them.
    facts: bool,
    /// What to begin again with. Some imports can't come late.
    restart: Option<Vec<usize>>,
}

/// What loading on demand came to.
pub(super) struct Found<T> {
    pub(super) value: T,
    pub(super) module: Module,
    pub(super) touched: Vec<usize>,
    pub(super) restarts: usize,
}

impl<'a> Index<'a> {
    pub(super) fn new(deps: &'a [Import<'a>], slots: &'a [Symbol],
        scope: Option<&'a Symbols>, view: &'a RegistryView) -> Result<Self>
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
        // Validate the entire namespace, including unused registrations,
        // before loading a part of it.
        let mut tactics = HashMap::<_, Vec<_>>::default();
        let mut rules = HashMap::<_, Vec<_>>::default();
        for row in view.table("tactic").iter().chain(view.table("GrindRule"))
            .chain(view.table("grind").iter().filter(|r| r.grind_rule().is_some())).chain(view.table("native")).chain(view.table("rule")).chain(view.table("spec")).chain(view.table("omega"))
            .chain(LAWS.iter().flat_map(|t| view.table(t))) {
            let target = if let Some((_, name)) = row.tactic() {
                tactics.entry(name.rsplit("::").next().unwrap()).or_default().push(row);
                name
            } else if let Some(rule) = row.grind_rule() {
                rules.entry(rule.trigger).or_default().push(row);
                rule.lemma
            } else if let Some((name, _)) = row.law() {
                name
            } else if matches!(&*row.table, "native" | "rule" | "spec") {
                row.head.as_str()
            } else if let Some((_, name)) = row.fact() {
                name
            } else { return Err(invalid("invalid registration")) };
            if slots.get(row.decl_id as usize).is_none_or(|s| s.name != target) {
                return Err(invalid("invalid registered target"))
            }
        }
        let helpers = slots.iter().enumerate().filter_map(|(i, s)| s.name.starts_with('#').then_some(i)).collect();
        let catalog = Arc::new(Catalog::new(slots, scope, &private_slots(deps), view));
        let instances = catalog.instances.iter().flat_map(|(class, rows)| rows.iter().map(|(heads, id)| {
            // A type that no import declares is always there.
            let types = heads.iter().filter(|head| *head != "_").map(|head| catalog.meanings(head)).filter(|slots| !slots.is_empty());
            (std::iter::once(catalog.meanings(class)).chain(types).collect(), *id)
        })).collect();
        Ok(Self { deps, slots, rows, instances, catalog, scope, helpers, tactics, rules, view })
    }

    fn global(&self, owner: &Segment, id: u32) -> k::Result<u32> {
        owner.symbol(id).and_then(|s| self.catalog.ids.get(s)).copied().ok_or(k::Error::Unknown(id))
    }

    fn named(&self, name: &str) -> Vec<usize> {
        let mut out = vec![];
        self.catalog.each(name, &mut |id| out.push(id as usize));
        out
    }

    fn class_of(&self, row: &DesignationRow) -> Result<usize> { class_of(self.deps, self.slots, row, &self.named(&row.class_sym)) }

    /// The operators that are linked for a root of an import, and that it has
    /// among its tokens, with their classes.
    fn links(&self, dep: &Import<'a>, ast: &s::Ast<'_>, root: usize) -> Result<Vec<(&'a DesignationRow, usize)>> {
        let mut rows = links_before(dep, ast, root).peekable();
        if rows.peek().is_none() { return Ok(vec![]) }
        let tokens = written(dep.unit.source, ast, ast[leaf(ast, ast.roots[root]).1].span);
        rows.filter(|row| Module::linked_operator(row).is_some_and(|(op, _)| tokens.contains(op)))
            .map(|row| Ok((row, self.class_of(row)?))).collect()
    }

    pub(super) fn compile(&self, crew: &Crew, name: &str, unit: &Unit<'_>) -> Result<(Compiled, Module)> {
        let ast = unit.ast();
        // A tactic written in Heather looks at the proofs of what it uses, and
        // `grind` uses all theorems of its module, but no axioms. The first
        // use of `omega` in a project adds declarations.
        let implied = implied(&ast, self.deps);
        let together = !ast.symbols.iter().chain(&implied).any(|name| *name == "grind" || self.tactics.contains_key(name))
            && !ast.decls.iter().any(|d| matches!(d.kind.item, Item::Register(table, _) if ast[table.kind] == "tactic"))
            && (self.slots.iter().any(|s| phase_of(&s.name) == 2) || !Module::uses_tactics(&ast, s::Span { start: 0, end: u32::MAX }));
        let theorems: Vec<_> = ast.roots.iter()
            .map(|&root| together && matches!(ast[leaf(&ast, root).1].kind.item, Item::Theorem(..))).collect();
        let (mut passes, owners) = together::run(crew, name, &theorems, |walker, fork|
            self.within(name, unit, fork, |first, m, load| pass(unit, first, m, load, Some(walker))))?;
        let others = passes.split_off(1);
        let mut first = passes.pop().unwrap();
        let agreed = others.iter().all(|o| o.value.prints.iter().zip(&first.value.prints[o.value.first..]).all(|(a, b)| a == b));
        if !agreed {
            let _again = trace::phase_of("check again on one core", name);
            first = self.within(name, unit, None, |first, m, load| pass::<()>(unit, first, m, load, None))?;
            first.restarts += 1;
        }
        let mut touched: BTreeSet<_> = first.touched.into_iter().collect();
        for (other, mine) in others.into_iter().zip(1..).filter(|_| agreed) {
            for ((rows, owner), all) in other.value.roots.into_iter().zip(&owners).zip(&mut first.value.roots) {
                if *owner == mine { *all = rows }
            }
            first.value.reads.classes.extend(other.value.reads.classes);
            first.value.reads.tables.extend(other.value.reads.tables);
            touched.extend(other.touched);
            first.restarts = first.restarts.max(other.restarts);
        }
        Ok((assemble(unit, first.value, Some(touched.into_iter().collect()), first.restarts)?, first.module))
    }

    /// Run something in a module that has just the imports it asks for. It
    /// begins at the fork, or at the first declaration.
    fn within<T>(&self, name: &str, unit: &Unit<'_>, fork: Option<Fork>, run: impl Fn(usize, &mut Module, &mut dyn Load) -> Result<T>) -> Result<Found<T>> {
        let rows = unit.rows.iter().map(|(name, ..)| name.as_str());
        self.within_text(name, unit.source, &unit.ast(), rows, fork, run)
    }

    /// What a text probably needs besides the names that it has in full. In
    /// `K.mul_le(h)` that is `OrderedRing::mul_le`, if `OrderedRing` is there too.
    /// A declaration that asks for an import later starts again, so it's worth
    /// loading a few that nothing needs.
    fn likely(&self, ast: &s::Ast<'_>) -> impl Iterator<Item = usize> {
        let words: HashSet<&str> = ast.symbols.iter().flat_map(|name| name.split("::")).collect();
        self.slots.iter().enumerate().filter(move |&(i, slot)| self.catalog.access[i] != Access::Private
            && slot.name.rsplit_once("::").is_some_and(|(space, last)| words.contains(last) && words.contains(space.rsplit("::").next().unwrap())))
            .map(|(i, _)| i)
    }

    /// The same for a text that an editor has, which may have errors.
    pub(super) fn within_text<'n, T>(&self, name: &str, source: &str, ast: &s::Ast<'_>, rows: impl Iterator<Item = &'n str>,
        mut fork: Option<Fork>, run: impl Fn(usize, &mut Module, &mut dyn Load) -> Result<T>) -> Result<Found<T>>
    {
        let view = self.view;
        let needs = Needs::of(source, ast, &implied(ast, self.deps), view);
        let mut wanted: BTreeSet<_> = self.likely(ast).collect();
        let mut seed = |name: &str| wanted.extend(self.named(name));
        let facts = ["omega", "ground", "linarith", "positivity"].iter().any(|name| ast.symbols.contains(name));
        if facts { Module::library_names().for_each(|name| seed(&name)); }
        if ast.symbols.contains(&"bv_decide") { Module::bv_names().for_each(&mut seed); }
        for name in &ast.symbols { seed(name); }
        for name in rows { seed(name); }
        for expr in &ast.exprs {
            if let s::Expr::Path(path) = &expr.kind && path.len() > 1 {
                seed(&path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
            }
        }
        for name in &needs.names { seed(name); }
        let links = needs.operators.iter().flat_map(|op| view.designations(op))
            .map(|row| Ok((row, self.class_of(row)?))).collect::<Result<Vec<_>>>()?;
        wanted.extend(links.iter().map(|l| l.1));
        for row in needs.declared.iter().flat_map(|op| view.designations(op)) { wanted.insert(self.class_of(row)?); }
        let mut registered = RegistryDelta::default();
        registered.entries.extend(needs.tactics.iter().filter_map(|name| self.tactics.get(name.as_str())).flatten().copied().cloned());
        let live = !registered.entries.is_empty();
        for table in &needs.tables { registered.entries.extend(view.table(table).iter().cloned()); }
        wanted.extend(registered.entries.iter().map(|r| r.decl_id as usize));
        if needs.helpers { wanted.extend(self.helpers.iter().copied()); }
        let mut wanted: Vec<_> = wanted.into_iter().collect();
        let mut restarts = 0;
        loop {
            let mut loaded = Loaded { index: self, sources: HashMap::default(), slots: vec![false; self.slots.len()], live, grind: needs.grind, facts, restart: None };
            let (begun, first, mut m) = if let Some(Fork { module, slots, next }) = fork.take() {
                loaded.slots = slots;
                (Ok(()), next, module)
            } else {
                let mut m = Module::with_interning(true);
                (loaded.begin(&mut m, name, &wanted, &links, registered.clone()), 0, m)
            };
            let result = begun.and_then(|()| run(first, &mut m, &mut loaded));
            let touched = (0..self.slots.len()).filter(|&i| loaded.slots[i]).collect();
            if let Some(more) = loaded.restart {
                wanted = [touched, more].concat();
                restarts += 1;
                continue
            }
            let value = result?;
            Contents::new(self.deps, self.slots).check(&m)?;
            return Ok(Found { value, module: m, touched, restarts })
        }
    }

    /// Read what these mention on all cores, if there is much that nobody has
    /// read. An error is left for whoever asks next.
    fn read_ahead(&self, slots: &[usize], live: bool) {
        let unread: Vec<_> = slots.iter().map(|&i| (self.deps[self.rows[i].part].segment, self.rows[i].local))
            .filter(|(seg, i)| seg.declarations()[*i].opens(live) && !seg.has_read(*i)).collect();
        if unread.len() < 64 { return }
        schedule::map(&unread, |(seg, i)| seg.constants(*i, true).is_ok());
    }

    /// Import the declaration that starts at a slot.
    fn import(&self, m: &mut Module, i: usize, live: bool, sources: &mut HashMap<usize, Source<'a>>) -> Result<()> {
        let r = self.rows[i];
        let dep = &self.deps[r.part];
        let seg = dep.segment;
        let slot = i as u32;
        let sig = &seg.declarations()[r.local];
        if sig.name.starts_with('#') {
            m.import_support(slot, &sig.name).map_err(invalid)?;
            return Ok(())
        }
        let mut global = |id| self.global(seg, id);
        match dep.unit.forms.get(&r.root) {
            Some(Shape::Block(form)) => {
                let block = seg.blocks.get(&r.local).ok_or_else(|| invalid("missing block"))?;
                m.import_block(slot, form, block, &mut global).map_err(invalid)
            }
            Some(Shape::Terms(form, measured)) => (r.local..r.local + r.width).enumerate().try_for_each(|(j, local)| {
                let sig = &seg.declarations()[local];
                let left = r.width - j;
                // After a function with a measure come `f#agrees` and `f_eq`.
                let main = if *measured { left == 3 } else { left == 1 };
                let slot = slot + j as u32;
                let form = Form {
                    params: if main || left == 1 { form.params.clone() } else { vec![] },
                    generic: if main || left == 1 { form.generic } else { 0 },
                    lends: form.lends.clone().filter(|_| main),
                    instance: form.instance,
                    private: form.private,
                    tactics: if main || left == 1 { form.tactics.clone() } else { vec![] },
                    notation: form.notation.clone().filter(|_| main),
                };
                let anonymous = sig.name.starts_with('$').then(|| format!("$instance{slot}"));
                let bytes = if sig.opens(live) { seg.body_bytes(local)? } else { seg.signature_bytes(local) };
                m.import_term(slot, anonymous.as_ref().unwrap_or(&sig.name), &form, |db| db.decode_local(bytes, &mut global)).map_err(invalid)
            }),
            None => {
                // Elaborate the source again, which has the default arguments.
                // Parse it once for each part.
                let source = sources.entry(r.part).or_insert_with(|| {
                    let mut ast = dep.unit.ast();
                    let roots = std::mem::take(&mut ast.roots);
                    Source { ast, roots, known: seg.dependencies.iter().chain([&seg.name]).map(String::as_str).collect() }
                });
                // It means what it meant in its own module.
                source.ast.roots.clone_from(&source.roots);
                let links = self.links(dep, &source.ast, r.root)?;
                let known = &source.known;
                m.scope_operators(|id| known.contains(&*self.slots[id as usize].module));
                let links = m.import_links(links.into_iter().map(|(row, class)| (row, class as u32))).map_err(invalid)?;
                source.ast.roots.clear();
                source.ast.roots.push(source.roots[r.root]);
                // Specializing a signature changes the syntax, so do that to
                // another copy.
                let mut own;
                let ast = if r.width == 1 && sig.proof.is_some() && !live {
                    own = dep.unit.ast();
                    own.roots.clone_from(&source.ast.roots);
                    import_signature(&mut own, 0, dep.phase, sig);
                    &mut own
                } else { &mut source.ast };
                let scope = |id: u32| {
                    if self.scope.is_none() { return Access::Open }
                    let s = &self.slots[id as usize];
                    let open = s.module == seg.name || seg.scope.as_ref().map_or_else(|| seg.dependencies.contains(&s.module), |scope| scope.contains(s));
                    let owner = &self.deps[self.rows[id as usize].part];
                    access(open, owner.segment.private.contains(&s.name))
                };
                m.import_source(slot, &seg.name, scope, ast, |_| {}).map_err(|e| inside(&seg.name, rejected(e)))?;
                m.scope_operators(|_| true);
                m.restore_links(links);
                Ok(())
            }
        }
    }
}

impl Loaded<'_, '_> {
    /// Mark these slots and what they mention, with the bodies that can unfold.
    /// An instance comes with its class and its types, since a search for it
    /// would have to begin the declaration again. Returns the new ones in order.
    fn close(&mut self, wanted: &[usize]) -> Result<Vec<usize>> {
        let index = self.index;
        let mut pending = wanted.to_vec();
        let mut new = vec![];
        let mut round = vec![];
        loop {
            let Some(i) = round.pop() else {
                if pending.is_empty() {
                    let facts = index.catalog.facts.iter().filter(|_| self.facts);
                    pending.extend(index.instances.iter().chain(facts).filter(|x| !self.slots[x.1 as usize] && applies(x, |i| self.slots[i as usize])).map(|x| x.1 as usize));
                    if pending.is_empty() { break }
                }
                round = std::mem::take(&mut pending);
                round.retain(|&i| !std::mem::replace(&mut self.slots[i], true));
                new.extend(&round);
                index.read_ahead(&round, self.live);
                continue
            };
            let r = index.rows[i];
            if index.slots[i].name.starts_with('#') { pending.extend(&index.helpers); continue }
            let dep = &index.deps[r.part];
            if i == r.first && !dep.unit.forms.contains_key(&r.root) {
                // This is elaborated again, so its operators need their meaning,
                // and its loops and measures the theorems about them.
                let source = dep.unit.ast();
                let span = source[leaf(&source, source.roots[r.root]).1].span;
                let (view, tokens) = (&dep.segment.registry_view, written(dep.unit.source, &source, span));
                for row in tokens.iter().copied().flat_map(Module::declared_rows).flat_map(|op| view.designations(op)) {
                    pending.push(index.class_of(row)?);
                }
                pending.extend(index.links(dep, &source, r.root)?.into_iter().map(|l| l.1));
                let forms = ["decreases", "while", "for", "mut"].iter().any(|t| tokens.contains(t));
                if forms { pending.extend(Module::condition_names(|t| tokens.contains(t)).flat_map(|name| index.named(name))); }
            }
            if i == r.first { pending.extend(r.first + 1..r.first + r.width); } else { pending.push(r.first); }
            let seg = index.deps[r.part].segment;
            // A block mentions everything that its generated rows do.
            if i != r.first && seg.blocks.contains_key(&(r.local - (i - r.first))) { continue }
            let mut visit = |body| -> Result<()> {
                for s in seg.constants(r.local, body)? {
                    pending.push(*index.catalog.ids.get(s).ok_or_else(|| invalid(("missing import", s)))? as usize);
                }
                Ok(())
            };
            visit(false)?;
            if seg.declarations()[r.local].opens(self.live) { visit(true)?; }
        }
        new.sort_unstable();
        Ok(new)
    }

    /// Import a declaration. One that is elaborated from its source again can
    /// need more than it mentions, and then everything begins again with that.
    fn bring(&mut self, m: &mut Module, i: usize) -> Result<()> {
        let result = self.index.import(m, i, self.live, &mut self.sources);
        if result.is_err() {
            let wanted: Vec<_> = m.take_wanted().into_iter().map(|i| i as usize).collect();
            self.restart = Some(self.close(&wanted)?).filter(|new| !new.is_empty());
        }
        result
    }

    fn rules(&self, slots: &[usize]) -> impl Iterator<Item = &RegistryRow> {
        slots.iter().filter(|_| self.grind).filter_map(|&i| self.index.rules.get(self.index.slots[i].name.as_str())).flatten().copied()
    }

    /// Load what the source is known to use.
    fn begin(&mut self, m: &mut Module, name: &str, wanted: &[usize], links: &[(&DesignationRow, usize)], mut registered: RegistryDelta) -> Result<()> {
        let _phase = trace::phase("load imports");
        let index = self.index;
        let mut new = self.close(wanted)?;
        let mut all = vec![];
        while !new.is_empty() {
            let rules: Vec<_> = self.rules(&new).cloned().collect();
            all.append(&mut new);
            new = self.close(&rules.iter().map(|r| r.decl_id as usize).collect::<Vec<_>>())?;
            registered.entries.extend(rules);
        }
        all.sort_unstable();
        let mut runs: Vec<(u32, String)> = vec![];
        let mut first = 0;
        for dep in index.deps {
            if !dep.rows.is_empty() && runs.last().is_none_or(|r| r.1 != dep.segment.name) { runs.push((first, dep.segment.name.clone())); }
            first += dep.rows.len() as u32;
        }
        m.expect(name, runs, index.slots.len(), index.catalog.clone());
        for i in all { if i == index.rows[i].first { self.bring(m, i)?; } }
        for &(row, class) in links { m.import_designation(row, class as u32).map_err(invalid)?; }
        m.begin();
        m.import_registrations(&RegistryView::merge(&[&registered])).map_err(invalid)
    }

}

impl Load for Loaded<'_, '_> {
    fn slots(&self) -> &[bool] { &self.slots }

    fn supply(&mut self, m: &mut Module, published: bool) -> Result<bool> {
        let _phase = trace::phase_of("load imports", "later");
        let wanted: Vec<_> = m.take_wanted().into_iter().map(|i| i as usize).collect();
        if wanted.is_empty() { return Ok(false) }
        let new = self.close(&wanted)?;
        let index = self.index;
        // Source sees the names that are loaded before it, helpers change what
        // `+` means, and the order of rules matters.
        let early = |i: usize| {
            let r = index.rows[i];
            index.slots[i].name.starts_with('#') || !index.deps[r.part].unit.forms.contains_key(&r.root)
        };
        if published || new.iter().any(|&i| early(i)) || self.rules(&new).next().is_some() {
            self.restart = Some(new);
            return Err(invalid("begin again"))
        }
        for i in new { if i == index.rows[i].first { self.bring(m, i)?; } }
        Ok(true)
    }
}

/// The imports of a module, to elaborate other sources against. Nothing is published.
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
        let project = units(seg.dependencies.iter().map(|module| (module, &self.modules[module])))?;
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
        Ok(Statements { build: self, project: units(&self.modules)? })
    }
}

/// The texts of modules that were built, parsed again.
fn units<'a>(modules: impl IntoIterator<Item = (&'a String, &'a Segment)>) -> Result<Project<'a>> {
    let modules: Vec<_> = modules.into_iter().collect();
    schedule::map(&modules, |(name, seg)| Ok(((*name).clone(), Unit::parse(&seg.source)?))).into_iter().collect()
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
        let run = |m: &mut Module, load: &mut dyn Load| {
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
                    attempt(m, load, |m| elaborate(m, &mut ast, false))?;
                    ast.roots.clear();
                    if !stated { continue }
                    let id = m.len() as u32 - 1;
                    let back = attempt(m, load, |m| m.read_back(id, &leaf(&ast, roots[i]).0).map_err(rejected))?;
                    found.push((sig.unwrap().name.clone(), back));
                }
            }
            Ok(found)
        };
        // As when compiling, load everything where the short way fails.
        let scope = seg.scope.as_ref();
        if !slots.is_empty() && let Ok(found) = Index::new(&deps, &slots, scope, &seg.registry_view)?.within(name, unit, None, |_, m, load| run(m, load)) { return Ok(found.value) }
        run(&mut with_imports(name, &deps, &slots, None, false, &seg.registry_view, scope)?, &mut Everything)
    }
}

impl Client<'_> {
    /// Elaborate an edit against the pinned imports. Returns the number of
    /// imported slots in the checking arena. No segment is published.
    pub fn check(&self, source: &str) -> Result<usize> {
        Ok(self.compile(source)?.0.touched.map_or(self.index.slots.len(), |t| t.len()))
    }

    /// The same, and keep what came out.
    pub fn elaborate(&self, source: &str) -> Result<Elaborated<'_>> {
        let (out, module) = self.compile(source)?;
        Ok(Elaborated { output: out.output, module, imports: self.index.slots })
    }

    fn compile(&self, source: &str) -> Result<(Compiled, Module)> {
        let unit = Unit::parse_in(source, self.index.slots)?;
        if unit.imports != self.original.imports || unit.filters != self.original.filters {
            return Err(invalid("imports changed"))
        }
        let crew = Crew::new(1);
        let _busy = crew.at_work();
        if unit.derives.is_empty() && let Ok(result) = self.index.compile(&crew, &self.name, &unit) { return Ok(result) }
        compile_full(&self.name, &unit, self.index.deps, self.index.slots, None, self.index.view, self.index.scope)
    }
}

/// The declarations of a source that no segment has, to look at and compute with.
pub struct Elaborated<'a> { output: Output, module: Module, imports: &'a [Symbol] }

impl Elaborated<'_> {
    /// How many declarations the source has.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize { self.output.len() }

    /// The body of declaration `i`, if it is a definition.
    pub fn body(&self, i: usize) -> Option<&Expr> {
        match self.output.get(i)? { (Decl::Def { body, .. }, _) => Some(body), _ => None }
    }

    /// The imported declaration that a constant is.
    pub fn import(&self, id: u32) -> Option<&Symbol> { self.imports.get(id as usize) }

    /// What declaration `i` computes to, as far as its outermost constructor.
    pub fn value(&mut self, i: usize, fuel: &mut k::Fuel) -> k::Result<Expr> {
        self.module.evaluate((self.imports.len() + i) as u32, fuel)
    }

    /// The same for an imported declaration that the source uses.
    pub fn imported_value(&mut self, id: u32, fuel: &mut k::Fuel) -> k::Result<Expr> { self.module.evaluate(id, fuel) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Walkers that wait for each other would wait forever.
    #[test]
    fn walkers_find_what_one_finds() {
        let (done, end) = std::sync::mpsc::channel::<()>();
        let work = std::thread::spawn(|| { let _done = done; compare_walkers() });
        let waited = end.recv_timeout(std::time::Duration::from_secs(60));
        assert_ne!(waited, Err(std::sync::mpsc::RecvTimeoutError::Timeout), "a walker waits for a statement that nobody publishes");
        work.join().unwrap();
    }

    fn compare_walkers() {
        let dir = std::env::temp_dir().join(format!("k1-walkers-{}", std::process::id()));
        let base = "inductive Color { Red, Blue }
            theorem kept({ α: Type }, x: α): x == x { Refl() }
            class Plain<A> { some: A }
            fn swap(x: Color) -> Color { match x { Red => Blue, Blue => Red } }";
        // The proof of `narrow` says that `α` is small. In `Shared`, both
        // theorems have the same `α` in the syntax, and only one is narrow.
        let some = |i: usize| format!("
            fn color{i} -> Color {{ swap(swap(Red)) }}
            theorem any{i}<α>(x: α): x == x {{ Refl() }}
            theorem narrow{i}<α>(x: α): x == x {{ kept(x) }}
            theorem law{i}: swap(color{i}) == Blue {{ Refl() }}
            theorem used{i}: (color{i} == color{i}) {{ narrow{i}(color{i}) }}
            namespace Shared{i}<α> {{
                theorem narrow(x: α): x == x {{ kept(x) }}
                theorem any(x: α): x == x {{ Refl() }}
            }}");
        let good = format!("import base;{}", (0..40).map(some).collect::<String>());
        let bad = format!("{good} theorem wrong: swap(Red) == Red {{ Refl() }}");
        // Here nobody waits for the proof, which says the same about `α`. So
        // the walkers can disagree, and then one checks everything again.
        let bounded = |i: usize| format!("{} theorem bounded{i}<α: Plain>(x: α): x == x {{ kept(x) }}", some(i));
        let again = format!("import base;{}", (0..40).map(bounded).collect::<String>());
        let build = build(&dir, &[("base", base), ("client", &good)]).unwrap();
        build.with_client("client", |client| {
            let find = |crew: &Crew, source| {
                let _busy = crew.at_work();
                client.index.compile(crew, "client", &Unit::parse_in(source, client.index.slots)?)
            };
            let (one, mut many) = (Crew::new(1), Crew::new(8));
            many.eager = true;
            for source in [&good, &again] {
                let alone = find(&one, source)?.0;
                for _ in 0..20 {
                    let found = find(&many, source)?.0;
                    assert_eq!((&found.output, &found.layout, &found.delta), (&alone.output, &alone.layout, &alone.delta));
                    assert_eq!((&found.reads, &found.touched), (&alone.reads, &alone.touched));
                    assert!(source != &good || found.restarts == 0, "the walkers found different statements");
                    assert!(find(&many, &bad).is_err());
                }
            }
            assert!(find(&one, &bad).is_err());
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// Whatever goes wrong between modules, a theorem says the same everywhere.
    /// Here the imports get the wrong numbers.
    #[test]
    fn imports_are_what_was_checked() {
        let dir = std::env::temp_dir().join(format!("k1-content-{}", std::process::id()));
        let base = "fn three → Nat { 3 }
            fn four → Nat { 4 }
            theorem small: three = 3 { Refl() }";
        let same = "import base; theorem same: three = 3 { small }";
        let build = build(&dir, &[("base", base), ("client", same)]).unwrap();
        build.with_client("client", |client| {
            let index = &client.index;
            let find = |index: &Index<'_>, source| {
                let crew = Crew::new(1);
                let _busy = crew.at_work();
                index.compile(&crew, "client", &Unit::parse_in(source, index.slots).unwrap()).err().map(|e| e.to_string())
            };
            assert_eq!(find(index, same), None);

            // `small` says `four = 3` where it is used, which isn't so.
            let mut mixed = Index::new(index.deps, index.slots, index.scope, index.view)?;
            let ids = &mut Arc::get_mut(&mut mixed.catalog).unwrap().ids;
            let [three, four] = ["three", "four"].map(|name| Symbol::new("base", name));
            let (a, b) = (ids[&three], ids[&four]);
            ids.insert(three, b);
            ids.insert(four, a);
            let error = find(&mixed, "import base; theorem wrong: four = 3 { small }").unwrap();
            assert!(error.contains("`small` is not what was checked in `base`"), "{error}");
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// A module from the cache names what it rests on, and that is compared
    /// too. So a key that misses something can't bring back an old result.
    #[test]
    fn a_kept_module_rests_on_the_same() {
        let dir = std::env::temp_dir().join(format!("k1-kept-{}", std::process::id()));
        let written = |base: &str, old: Option<&(Vec<u8>, Vec<Symbol>)>| {
            let build = build(&dir, &[("base", base), ("client", "import base;")]).unwrap();
            build.with_client("client", |client| {
                let Index { deps, slots, .. } = client.index;
                let contents = Contents::new(deps, slots);
                let top = slots.iter().position(|s| &*s.name == "top").unwrap() as u32;
                let mut bytes = vec![];
                storage::write_used(&mut bytes, &[top].into(), &contents);
                let (old, names) = old.map_or((&bytes, slots), |(old, names)| (old, names));
                let same = storage::read_used(&mut &old[..], names, slots, &contents).map_err(|e| e.to_string());
                Ok(((bytes.clone(), slots.to_vec()), same.map(|used| used == [top].into())))
            }).unwrap()
        };
        let first = "fn low → Nat { 0 } fn top → Nat { low }";
        let (old, same) = written(first, None);
        assert_eq!(same, Ok(true));
        // Another number is no change. What `top` rests on is one.
        assert_eq!(written("fn new → Nat { 5 } fn low → Nat { 0 } fn top → Nat { low }", Some(&old)).1, Ok(true));
        assert!(written("fn low → Nat { 1 } fn top → Nat { low }", Some(&old)).1.unwrap_err().contains("an import has changed"));
        assert!(written("fn high → Nat { 0 } fn top → Nat { high }", Some(&old)).1.unwrap_err().contains("an import has changed"));
        assert_eq!(written(first, Some(&old)).1, Ok(true));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn compact_output_matches_full_replay() {
        let dir = std::env::temp_dir().join(format!("k1-compact-{}", std::process::id()));
        let base = "fn unused -> Nat { 9 }
            inductive Color { Red, Blue }
            fn N::id(x: Color) -> Color { x }
            fn spare -> Nat { 0 }";
        let src = "import base; fn first -> Color { N::id(Red) }
            theorem law: first == Red = Refl();
            register native law;";
        let build = build(&dir, &[("base", base), ("client", src)]).unwrap();
        build.with_client("client", |client| {
            let index = &client.index;
            let unit = &client.original;
            let crew = Crew::new(1);
            let _busy = crew.at_work();
            let (small, m) = index.compile(&crew, "client", unit)?;
            let (all, full) = compile_full("client", unit, index.deps, index.slots, None, index.view, index.scope)?;
            assert_eq!(small.touched.as_ref().unwrap().len() + 2, index.slots.len());
            assert_eq!((small.restarts, m.len()), (0, full.len()));
            assert_eq!(small.output, all.output);
            assert_eq!(small.layout, all.layout);
            assert_eq!(small.delta, all.delta);
            assert_eq!(small.reads, all.reads);
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }
}
