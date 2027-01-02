//! Load just the imports that a module uses. Every import keeps the slot that it
//! has in the complete postorder, and the slots of the others stay vacant. So
//! what is elaborated doesn't depend on which imports were loaded, or when.
//!
//! The tokens of the source tell most of what it uses. For the rest, the
//! elaborator says what a declaration asked for, and just that one is redone.
use super::*;
use heather_elab_v2_arena::{Imports, registry::LAWS};
use answers::Answer;
use std::{cell::{OnceCell, RefCell}, sync::{Arc, Mutex, OnceLock, PoisonError}};

#[derive(Clone, Copy)]
struct Row {
    part: usize,
    root: usize,
    local: usize,
    first: usize,
    width: usize,
}

/// Flat CSR storage of `(required_name_slot_groups, decl_id)` without
/// per-entry `Vec<Vec<u32>>` heap allocations.
struct MentionTable {
    slots: Vec<u32>,
    groups: Vec<(u32, u32)>,
    entries: Vec<(u32, u32, u32)>,
}

impl MentionTable {
    fn new() -> Self {
        Self { slots: Vec::new(), groups: Vec::new(), entries: Vec::new() }
    }

    fn is_empty(&self) -> bool { self.entries.is_empty() }

    fn each_matching(&self, loaded: impl Fn(u32) -> bool, mut found: impl FnMut(u32)) {
        for &(gs, ge, id) in &self.entries {
            if self.groups[gs as usize..ge as usize].iter().all(|&(ss, se)| {
                self.slots[ss as usize..se as usize].iter().any(|&s| loaded(s))
            }) {
                found(id);
            }
        }
    }

    fn each_matching_unloaded(&self, loaded: &[bool], out: &mut Vec<usize>) {
        for &(gs, ge, id) in &self.entries {
            if loaded[id as usize] { continue }
            if self.groups[gs as usize..ge as usize].iter().all(|&(ss, se)| {
                self.slots[ss as usize..se as usize].iter().any(|&s| loaded[s as usize])
            }) {
                out.push(id as usize);
            }
        }
    }
}

/// What the elaborator can ask for while it runs.
struct Catalog {
    ids: Arc<Slots>,
    access: Vec<Access>,
    view: Arc<RegistryView>,
    /// Theorems for `omega`, with the slots that each name in its term can mean.
    facts: MentionTable,
}

impl Catalog {
    fn new(slots: &[Symbol], ids: Arc<Slots>, scope: Option<&Symbols>, private: &[bool], view: Arc<RegistryView>) -> Self {
        let access = slots.iter().zip(private).map(|(s, &private)| access(scope.is_none_or(|scope| scope.contains(s)), private)).collect();
        let mut catalog = Self { ids, access, view, facts: MentionTable::new() };
        let omega = catalog.view.table("omega");
        if !omega.is_empty() {
            let table_guard = Symbol::read_table();
            let mut table = MentionTable::new();
            let mut cache: HashMap<&str, (u32, u32)> = HashMap::default();
            for row in omega {
                let Some((fact_names, _)) = row.fact() else { continue };
                let gs = table.groups.len() as u32;
                for name in fact_names {
                    let range = catalog.intern_meanings_in(&table_guard, name, &mut cache, &mut table.slots);
                    table.groups.push(range);
                }
                let ge = table.groups.len() as u32;
                table.entries.push((gs, ge, row.decl_id));
            }
            catalog.facts = table;
        }
        catalog
    }

    fn intern_meanings_in<'n>(
        &self,
        table: &symbol::SymbolTable<'_>,
        name: &'n str,
        cache: &mut HashMap<&'n str, (u32, u32)>,
        out: &mut Vec<u32>,
    ) -> (u32, u32) {
        if let Some(&range) = cache.get(name) { return range }
        let start = out.len() as u32;
        self.each_in(table, name, &mut |id| out.push(id));
        let range = (start, out.len() as u32);
        cache.insert(name, range);
        range
    }

    // Slots for a source name, including a full module path to one of them,
    // yielded in deterministic ascending slot order.
    fn each(&self, name: &str, found: &mut dyn FnMut(u32)) {
        let table = Symbol::read_table();
        self.each_in(&table, name, found);
    }

    fn each_in(&self, table: &symbol::SymbolTable<'_>, name: &str, found: &mut dyn FnMut(u32)) {
        let syms = table.named(name);
        if !syms.is_empty() {
            let mut first = None;
            let mut extra: Option<Vec<u32>> = None;
            for &s in syms {
                if s.is_helper() || s.is_lifted() { continue }
                let Some(id) = self.ids.get(&s) else { continue };
                if let Some(list) = &mut extra {
                    list.push(id);
                } else if let Some(prev) = first {
                    extra = Some(vec![prev, id]);
                } else {
                    first = Some(id);
                }
            }
            if let Some(mut list) = extra {
                list.sort_unstable();
                for id in list { found(id) }
                return;
            }
            if let Some(id) = first {
                found(id);
                return;
            }
        }
        for (i, _) in name.match_indices("::") {
            if let Some(id) = table.find(&name[..i], &name[i + 2..]).and_then(|s| self.ids.get(&s)) { found(id) }
        }
    }
}

impl Imports for Catalog {
    fn named(&self, name: &str, found: &mut dyn FnMut(u32)) {
        self.each(name, &mut |id| if self.access[id as usize] != Access::Private { found(id) })
    }

    fn instances(&self, key: &[String], found: &mut dyn FnMut(u32)) {
        for row in self.view.instances(&key[0]) {
            if row.heads.len() == key.len() - 1
                && row.heads.iter().zip(&key[1..]).all(|(a, b)| a == "_" || b == "_" || a == b)
            {
                found(row.decl_id);
            }
        }
    }

    fn classes_with(&self, member: &str, found: &mut dyn FnMut(u32)) {
        let table = Symbol::read_table();
        let mut buf = String::new();
        for class in self.view.all_instances().keys() {
            buf.clear();
            buf.push_str(class);
            buf.push_str("::");
            buf.push_str(member);
            self.each_in(&table, &buf, &mut |id| if self.access[id as usize] != Access::Private { found(id) });
        }
    }

    fn facts(&self, loaded: &dyn Fn(u32) -> bool, found: &mut dyn FnMut(u32)) {
        self.facts.each_matching(loaded, found);
    }

    fn has_facts(&self) -> bool { !self.facts.is_empty() }

    fn access(&self, slot: u32) -> Access { self.access[slot as usize] }
}

pub(super) struct PreparedIndex {
    rows: Arc<[Row]>,
    helpers: Arc<[usize]>,
    behind: Arc<HashMap<String, Arc<[String]>>>,
    catalog: Arc<Catalog>,
    instances: Arc<MentionTable>,
    part_slots: Arc<[OnceLock<Vec<u32>>]>,
}

impl std::fmt::Debug for PreparedIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PreparedIndex")
            .field("rows", &self.rows.len())
            .field("helpers", &self.helpers.len())
            .finish()
    }
}

pub(super) struct Index<'a> {
    deps: &'a [Import<'a>],
    slots: &'a [Symbol],
    helpers: Arc<[usize]>,
    behind: Arc<HashMap<String, Arc<[String]>>>,
    view: &'a Arc<RegistryView>,
    // Importers may use different tactics with one name. Keep every candidate
    // so the elaborator can report the ambiguity where the name is used.
    tactics: HashMap<&'a str, Vec<&'a RegistryRow>>,
    rules: HashMap<&'a str, Vec<&'a RegistryRow>>,
    rows: Arc<[Row]>,
    catalog: Arc<Catalog>,
    /// Instances, with their class and the types that they are for.
    instances: Arc<MentionTable>,
    /// Cached mapping from each dependency segment's local slot IDs to global slot IDs.
    part_slots: Arc<[OnceLock<Vec<u32>>]>,
}

/// What has to be there before the first declaration of a text, besides the
/// names that it mentions. A declaration that needs one of those can still ask
/// for it. All of this can't come later, so an editor that goes on from an
/// earlier check compares it.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Needs {
    /// What its notation and its tactics use.
    names: BTreeSet<String>,
    /// The tokens that an import links to a class.
    operators: BTreeSet<String>,
    /// The rows of the operators that a class declares.
    declared: BTreeSet<&'static str>,
    /// What an import registers under the name of a tactic.
    tactics: BTreeSet<String>,
    /// Registrations to load as a whole.
    tables: BTreeSet<&'static str>,
    pub(super) grind: bool,
    helpers: bool,
}

impl Needs {
    pub(super) fn of<'a>(source: &'a str, ast: &s::Ast<'a>, implied: &HashSet<&str>, view: &RegistryView, skip_spans: &[s::Span]) -> Self {
        let mut names = BTreeSet::new();
        let mut tables = BTreeSet::new();
        let mut add = |name: &str| { names.insert(name.to_owned()); };
        let mentioned = mentioned(source, ast, skip_spans);
        let uses = |name| mentioned.contains(name) || implied.contains(name);
        let (rules, reads) = (uses("rule") || uses("rules"), uses("read") || uses("rule") || uses("rules"));
        if reads { Module::read_names().for_each(|name| add(&name)); }
        if rules { Module::rule_names().for_each(|name| add(&name)); }
        if uses("ground") { Module::ground_names().for_each(&mut add); }
        if ast.exprs.iter().any(|e| !in_spans(e.span, skip_spans) && matches!(e.kind, s::Expr::Nat(..))) { add("Operator::Literal"); }
        if ast.exprs.iter().any(|e| !in_spans(e.span, skip_spans) && matches!(&e.kind, s::Expr::Tuple(xs) if xs.len() == 2)) { add("Pair::mk"); }
        if ast.labels.iter().any(|(e, _)| !in_spans(ast[*e].span, skip_spans)) { ["Pair", "Pair::mk", "Pair::Named"].into_iter().for_each(&mut add); }
        if ast.exprs.iter().any(|e| !in_spans(e.span, skip_spans) && matches!(&e.kind, s::Expr::Format(..)))
            || ast.syntax.iter().any(|s| match *s {
                s::Surface::Generate(id) | s::Surface::GeneratorCall(id) => !in_spans(ast[id].span, skip_spans),
                _ => false,
            }) && mentioned.contains("show") { Module::format_names().for_each(&mut add); }
        // `positivity` asks `linarith`.
        let signs = uses("positivity");
        if uses("ring") || uses("linarith") || signs { Module::ring_names().for_each(|name| add(&name)); }
        if uses("abel") || uses("ring") { Module::sum_names().for_each(|name| add(&name)); }
        if uses("linarith") || signs { Module::order_names().for_each(|name| add(&name)); }
        let tokens = written(source, ast, s::Span { start: 0, end: u32::MAX }, skip_spans);
        for (op, class) in [("!", "Not"), ("&&", "And"), ("||", "Or"), ("<=", "Ord"), ("∧", "And"), ("∨", "Or"), ("↔", "Iff"), ("×", "Pair")] {
            if tokens.contains(op) { add(class); }
        }
        // `∃ i < n, P` is `∃ i: _, i < n ∧ P`.
        if ast.exprs.iter().any(|e| !in_spans(e.span, skip_spans) && matches!(e.kind, s::Expr::Within(_))) { add("And"); }
        let known = |op: &&str| !view.designations(op).is_empty();
        let operators = tokens.iter().copied().filter(known).map(str::to_owned).collect();
        let declared = tokens.iter().flat_map(|token| Module::declared_rows(token)).filter(known).collect();
        // `read` takes whatever is registered for native code, `extern C fn`s, and no `spec fn`.
        if reads { tables.extend(["native", "rule", "spec", "extern_c", "resource_primitive"]); }
        if !view.table("resource_primitive").is_empty() { tables.insert("resource_primitive"); }
        if signs { tables.insert("positivity"); }
        if ["rw", ":rw", ":rw_in"].iter().any(|name| uses(name)) {
            tables.insert("rw");
            for name in [
                "Setoid::same_of_eq", "Setoid::statements",
                "Decide::bit_of", "Decide::bit_of_not", "Bool::not",
                "Iff", "iff_refl", "iff_sym", "iff_trans", "iff_of",
                "iff_forall_congr", "iff_imp_congr", "iff_squash_congr",
            ] { add(name); }
        }
        if uses(":calc") && tokens.contains("≈") { add("Setoid::same_of_eq"); }
        let arithmetic = ast.exprs.iter().any(|e| !in_spans(e.span, skip_spans) && matches!(e.kind,
            s::Expr::Binary(s::Binary::Add | s::Binary::Mul | s::Binary::Lt | s::Binary::Le
                | s::Binary::Gt | s::Binary::Ge, ..)));
        // A measured function or loop finds proofs about what its conditions say.
        let measured = ["decreases", "while", "for"].iter().any(|t| tokens.contains(t));
        if measured { Module::condition_names(|t| tokens.contains(t)).for_each(&mut add); }
        // What a function that lends returns.
        if tokens.contains("mut") { Module::condition_names(|t| t == "mut").for_each(&mut add); }
        // `extern C fn` with `&mut List<uN>` synthesizes a length-preservation theorem over `List::len` and `Pair`.
        if tokens.contains("extern") && tokens.contains("mut") {
            for name in [
                "std::data::list::core::List",
                "std::data::list::core::List::len",
                "std::core::pair::Pair",
                "std::core::pair::Pair::fst",
                "std::core::pair::Pair::snd",
            ] { add(name); }
        }
        // `if x = y` on `Nat` uses `Nat::eq_decide`, which pulls in `#nat/0`.
        let if_eq = tokens.contains("if") && ["=", "==", "!="].iter().any(|t| tokens.contains(t));
        let uses_tactics = if skip_spans.is_empty() {
            Module::uses_tactics(ast, s::Span { start: 0, end: u32::MAX })
        } else {
            ast.roots.iter().any(|&r| !in_spans(ast[leaf(ast, r).1].span, skip_spans) && Module::uses_tactics(ast, ast[r].span))
        };
        let helpers = arithmetic || measured || if_eq || !implied.is_empty() || uses_tactics;
        let registered: HashSet<_> = view.table("tactic").iter().filter_map(|row| row.tactic()?.1.rsplit("::").next()).collect();
        let tactics = mentioned.iter().chain(implied).filter(|name| registered.contains(*name)).map(|&name| name.to_owned()).collect();
        Self { names, operators, declared, tactics, tables, grind: uses("grind"), helpers }
    }

    /// Whether a tactic written in Heather can run. It looks at the proofs of
    /// what it uses.
    pub(super) fn live(&self) -> bool { !self.tactics.is_empty() }

    /// What a text needs that has these two texts in it.
    fn join(&mut self, mut other: Self) {
        self.names.append(&mut other.names);
        self.operators.append(&mut other.operators);
        self.declared.append(&mut other.declared);
        self.tactics.append(&mut other.tactics);
        self.tables.append(&mut other.tables);
        self.grind |= other.grind;
        self.helpers |= other.helpers;
    }
}

/// The names that a text mentions. The words of an import don't count: `import native::object::tables;`
/// names a module, and no declaration called `tables`.
fn mentioned<'a>(source: &'a str, ast: &s::Ast<'a>, skip_spans: &[s::Span]) -> HashSet<&'a str> {
    symbols_outside(source, ast, skip_spans, true)
}

/// The tokens of a part of a source.
fn written<'a>(source: &'a str, ast: &s::Ast<'_>, span: s::Span, skip_spans: &[s::Span]) -> BTreeSet<&'a str> {
    let mut tokens: BTreeSet<_> = ast.tokens.iter()
        .filter(|t| span.start <= t.span.start && t.span.end <= span.end && !in_spans(t.span, skip_spans))
        .map(|t| &source[t.span]).collect();
    // The lexer leaves the two halves of a shift apart.
    for (half, shift) in [("<", "<<"), (">", ">>")] { if tokens.contains(half) { tokens.insert(shift); } }
    tokens
}

/// What to load before the first declaration of a text.
#[derive(Clone)]
struct Start {
    needs: Needs,
    /// The slots of what it mentions, and of what it probably needs.
    wanted: BTreeSet<usize>,
    /// Whether to bring the theorems of `omega` along with the names in them.
    facts: bool,
}

/// The imports of one module so far.
struct Loaded<'i, 'a> {
    index: &'i Index<'a>,
    slots: Vec<bool>,
    compared: Vec<bool>,
    /// Live producers audit the proofs that they use, too.
    live: bool,
    grind: bool,
    /// Whether to bring the theorems of `omega` along with the names in them.
    facts: bool,
    /// What to begin again with. Some imports can't come late.
    restart: Option<Vec<usize>>,
}

/// One thread's way through the declarations, from one on.
type Way<'w> = dyn Fn(usize, &mut Module, &mut dyn Load) -> Result<Pass> + 'w;

/// What lets one go, from a fork or from the start.
type Begin<'b> = dyn Fn(Option<Fork>, &Way<'_>) -> Result<Found<Pass>> + Sync + 'b;

/// What loading on demand came to.
pub(super) struct Found<T> {
    pub(super) value: T,
    pub(super) module: Module,
    pub(super) touched: Vec<usize>,
    pub(super) restarts: usize,
}

type RowMap<'a> = HashMap<&'a str, Vec<&'a RegistryRow>>;

impl<'a> Index<'a> {
    fn collect_tactics_and_rules(
        slots: &'a [Symbol],
        view: &'a RegistryView,
    ) -> Result<(RowMap<'a>, RowMap<'a>)> {
        let mut tactics = HashMap::<_, Vec<_>>::default();
        let mut rules = HashMap::<_, Vec<_>>::default();
        for row in view.table("tactic").iter().chain(view.table("GrindRule"))
            .chain(view.table("grind").iter().filter(|r| r.grind_rule().is_some())).chain(view.table("native")).chain(view.table("rule")).chain(view.table("spec")).chain(view.table("resource_primitive")).chain(view.table("extern_c")).chain(view.table("omega"))
            .chain(LAWS.iter().flat_map(|t| view.table(t))) {
            let target = if let Some((_, name)) = row.tactic() {
                tactics.entry(name.rsplit("::").next().unwrap()).or_default().push(row);
                name
            } else if let Some(rule) = row.grind_rule() {
                rules.entry(rule.trigger).or_default().push(row);
                rule.lemma
            } else if let Some((name, _)) = row.law() {
                name
            } else if let Some((name, _)) = row.extern_c() {
                name
            } else if matches!(&*row.table, "native" | "rule" | "spec" | "resource_primitive") {
                row.head.as_str()
            } else if let Some((_, name)) = row.fact() {
                name
            } else { return Err(invalid("invalid registration")) };
            if slots.get(row.decl_id as usize).is_none_or(|s| s.name != target) {
                return Err(invalid("invalid registered target"))
            }
        }
        Ok((tactics, rules))
    }

    pub(super) fn new(deps: &'a [Import<'a>], slots: &'a [Symbol], slot_ids: Arc<Slots>,
        scope: Option<&'a Symbols>, view: &'a Arc<RegistryView>) -> Result<Self>
    {
        let mut rows = Vec::with_capacity(slots.len());
        for (part, dep) in deps.iter().enumerate() {
            if !dep.segment.meta.has_helpers
                && dep.segment.meta.row_groups.len() == dep.segment.declarations().len()
                && let ImportRows::Range(ref range) = dep.rows
            {
                let base = rows.len();
                let start = range.start;
                for local in range.clone() {
                    let (root, group_start, width) = dep.segment.meta.row_groups[local];
                    rows.push(Row {
                        part,
                        root: root as usize,
                        local,
                        first: base + (group_start as usize - start),
                        width: width as usize,
                    });
                }
                continue
            }
            let mut locals = dep.rows.iter().peekable();
            for root in dep.roots.clone() {
                let width = usize::from(dep.segment.meta.widths[root]);
                if width == 0 { continue }
                while let Some(&local) = locals.peek().filter(|&&i| dep.segment.local_symbol(i).is_helper()) {
                    let first = rows.len();
                    let prefix = dep.segment.declarations()[local].name.split_once('/').unwrap().0;
                    while let Some(local) = locals.next_if(|&i| dep.segment.declarations()[i].name.starts_with(prefix)) {
                        rows.push(Row { part, root, local, first, width: 0 });
                    }
                    let count = rows.len() - first;
                    for row in &mut rows[first..] { row.width = count; }
                }
                let first = rows.len();
                let mut seen = 0;
                while seen < width {
                    let Some(local) = locals.next() else { return Err(invalid("import boundary")) };
                    if !dep.segment.local_symbol(local).is_lifted() { seen += 1; }
                    rows.push(Row { part, root, local, first, width: 0 });
                }
                let count = rows.len() - first;
                for row in &mut rows[first..] { row.width = count; }
            }
        }
        // Validate the entire namespace, including unused registrations,
        // before loading a part of it.
        let (tactics, rules) = Self::collect_tactics_and_rules(slots, view)?;
        let helpers: Arc<[usize]> = slots.iter().enumerate().filter_map(|(i, s)| s.is_helper().then_some(i)).collect::<Vec<_>>().into();
        let catalog = Arc::new(Catalog::new(slots, slot_ids, scope, &private_slots(deps), Arc::clone(view)));
        let mut instances = MentionTable::new();
        {
            let table_guard = Symbol::read_table();
            let mut cache: HashMap<&str, (u32, u32)> = HashMap::default();
            for (class, class_rows) in view.all_instances() {
                let class_range = catalog.intern_meanings_in(&table_guard, class, &mut cache, &mut instances.slots);
                for row in class_rows {
                    let gs = instances.groups.len() as u32;
                    instances.groups.push(class_range);
                    // A type that no import declares is always there.
                    for head in &row.heads {
                        if head == "_" { continue }
                        let range = catalog.intern_meanings_in(&table_guard, head, &mut cache, &mut instances.slots);
                        if range.0 != range.1 {
                            instances.groups.push(range);
                        }
                    }
                    let ge = instances.groups.len() as u32;
                    instances.entries.push((gs, ge, row.decl_id));
                }
            }
        }
        let rows: Arc<[Row]> = rows.into();
        let instances = Arc::new(instances);
        let part_slots: Arc<[OnceLock<Vec<u32>>]> = (0..deps.len()).map(|_| OnceLock::new()).collect::<Vec<_>>().into();
        Ok(Self { deps, slots, rows, instances, catalog, helpers, behind: behind(deps), tactics, rules, view, part_slots })
    }

    pub(super) fn prepare(
        deps: &'a [Import<'a>],
        slots: &'a [Symbol],
        slot_ids: Arc<Slots>,
        scope: Option<&'a Symbols>,
        view: &'a Arc<RegistryView>,
    ) -> Result<(Arc<PreparedIndex>, Self)> {
        let index = Self::new(deps, slots, slot_ids, scope, view)?;
        let prepared = Arc::new(PreparedIndex {
            rows: Arc::clone(&index.rows),
            helpers: Arc::clone(&index.helpers),
            behind: Arc::clone(&index.behind),
            catalog: Arc::clone(&index.catalog),
            instances: Arc::clone(&index.instances),
            part_slots: Arc::clone(&index.part_slots),
        });
        Ok((prepared, index))
    }

    pub(super) fn from_prepared(
        prepared: &PreparedIndex,
        deps: &'a [Import<'a>],
        slots: &'a [Symbol],
        view: &'a Arc<RegistryView>,
    ) -> Result<Self> {
        if prepared.rows.len() != slots.len() || prepared.part_slots.len() != deps.len() {
            return Err(invalid("stale prepared index"));
        }
        let (tactics, rules) = Self::collect_tactics_and_rules(slots, view)?;
        Ok(Self {
            deps,
            slots,
            helpers: Arc::clone(&prepared.helpers),
            behind: Arc::clone(&prepared.behind),
            view,
            tactics,
            rules,
            rows: Arc::clone(&prepared.rows),
            catalog: Arc::clone(&prepared.catalog),
            instances: Arc::clone(&prepared.instances),
            part_slots: Arc::clone(&prepared.part_slots),
        })
    }

    fn part_slots(&self, part: usize) -> &[u32] {
        self.part_slots[part].get_or_init(|| {
            self.deps[part].segment.loaded_symbols().iter()
                .map(|s| self.catalog.ids.get(s).unwrap_or(u32::MAX))
                .collect()
        })
    }

    fn named(&self, name: &str) -> Vec<usize> {
        let mut out = vec![];
        self.catalog.each(name, &mut |id| out.push(id as usize));
        out
    }

    fn class_of(&self, row: &DesignationRow) -> Result<usize> { class_of(self.deps, self.slots, row, &self.named(&row.class_sym)) }

    pub(super) fn compile(&self, crew: &Crew, name: &str, unit: &Unit<'_>, check_tests: bool) -> Result<(Compiled, Module)> {
        let found = self.on_all(crew, name, unit, 0, check_tests, check_tests, &|fork, run| self.within(name, unit, check_tests, fork, run))?;
        Ok((assemble(unit, found.value, &found.module, found.touched, found.restarts)?, found.module))
    }

    /// Go over a module on as many threads as there is work for. `begin` lets one go, from a
    /// fork or from declaration `start`.
    #[allow(clippy::too_many_arguments)]
    fn on_all(&self, crew: &Crew, name: &str, unit: &Unit<'_>, start: usize, check_tests: bool, warn_unary: bool, begin: &Begin<'_>) -> Result<Found<Pass>> {
        let ast = unit.ast();
        let skip_spans = if check_tests { &[][..] } else { &unit.test_spans[..] };
        // A tactic written in Heather looks at the proofs of what it uses, and
        // `grind` uses all theorems of its module, but no axioms. The first
        // use of `omega` in a project adds declarations.
        let implied = implied(unit.source, &ast, self.deps, skip_spans);
        let uses_tactics = if skip_spans.is_empty() {
            Module::uses_tactics(&ast, s::Span { start: 0, end: u32::MAX })
        } else {
            ast.roots.iter().any(|&r| {
                let id = leaf(&ast, r).1;
                !ast.is_test(id) && Module::uses_tactics(&ast, ast[r].span)
            })
        };
        let together = !mentioned(unit.source, &ast, skip_spans).iter().chain(&implied).any(|name| *name == "grind" || self.tactics.contains_key(name))
            && !ast.decls.iter().any(|d| matches!(d.kind.item, Item::Register(table, _) if ast[table.kind] == "tactic"))
            && (self.slots.iter().any(|s| s.phase() == 1) || !uses_tactics);
        let theorems: Vec<_> = ast.roots.iter().enumerate()
            .map(|(i, &root)| {
                let id = leaf(&ast, root).1;
                together && i >= start && matches!(ast[id].kind.item, Item::Theorem(..))
                    && (check_tests || !ast.is_test(id))
            }).collect();
        let (mut passes, owners) = together::run(crew, name, &theorems, |walker, fork|
            begin(fork, &|first, m, load| pass(unit, first, m, load, Some(walker), check_tests, warn_unary)))?;
        let others = passes.split_off(1);
        let mut first = passes.pop().unwrap();
        let agreed = others.iter().all(|o| o.value.prints.iter().zip(&first.value.prints[o.value.first - first.value.first..]).all(|(a, b)| a == b));
        if !agreed {
            let _again = trace::phase_of("check again on one core", name);
            first = begin(None, &|first, m, load| pass::<()>(unit, first, m, load, None, check_tests, warn_unary))?;
            first.restarts += 1;
        }
        let mut touched: BTreeSet<_> = std::mem::take(&mut first.touched).into_iter().collect();
        for (other, mine) in others.into_iter().zip(1..).filter(|_| agreed) {
            let mut enc = k1_arena::WireV2Encoder::new();
            for ((rows, owner), all) in other.value.roots.into_iter().zip(&owners).zip(&mut first.value.roots) {
                if *owner == mine { *all = encode_remote_root(&other.module, &mut enc, rows)?; }
            }
            for ((said, owner), all) in other.value.warnings.into_iter().zip(&owners).zip(&mut first.value.warnings) {
                if *owner == mine { *all = said }
            }
            first.value.reads.classes.extend(other.value.reads.classes);
            first.value.reads.tables.extend(other.value.reads.tables);
            first.value.test_reads.classes.extend(other.value.test_reads.classes);
            first.value.test_reads.tables.extend(other.value.test_reads.tables);
            first.value.asked.extend(other.value.asked);
            touched.extend(other.touched);
            first.restarts = first.restarts.max(other.restarts);
        }
        first.touched = touched.into_iter().collect();
        Ok(first)
    }

    /// Run something in a module that has just the imports it asks for. It
    /// begins at the fork, or at the first declaration.
    fn within<T>(&self, name: &str, unit: &Unit<'_>, check_tests: bool, fork: Option<Fork>, run: impl Fn(usize, &mut Module, &mut dyn Load) -> Result<T>) -> Result<Found<T>> {
        let rows = unit.rows.iter().map(|(name, ..)| name.as_str());
        let skip_spans = if check_tests { &[][..] } else { &unit.test_spans[..] };
        self.within_text(name, unit.source, &unit.ast(), rows, skip_spans, fork, run)
    }

    /// What a text probably needs besides the names that it has in full. In
    /// `K.mul_le(h)` that is `OrderedRing::mul_le`, if `OrderedRing` is there too.
    /// A declaration that asks for an import later starts again, so it's worth
    /// loading a few that nothing needs.
    fn likely(&self, names: &HashSet<&str>) -> impl Iterator<Item = usize> {
        let words: HashSet<&str> = names.iter().flat_map(|name| name.split("::")).collect();
        self.slots.iter().enumerate().filter(move |&(i, slot)| self.catalog.access[i] != Access::Private
            && slot.member_parts().is_some_and(|(space_last, last)| words.contains(last) && words.contains(space_last)))
            .map(|(i, _)| i)
    }

    /// The same for a text that an editor has, which may have errors.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn within_text<'n, 's, T>(&self, name: &str, source: &'s str, ast: &s::Ast<'s>, rows: impl Iterator<Item = &'n str>,
        skip_spans: &[s::Span], fork: Option<Fork>, run: impl Fn(usize, &mut Module, &mut dyn Load) -> Result<T>) -> Result<Found<T>>
    {
        self.within_start(name, self.start(source, ast, rows, skip_spans)?, fork, run)
    }

    fn start<'n, 's>(&self, source: &'s str, ast: &s::Ast<'s>, rows: impl Iterator<Item = &'n str>, skip_spans: &[s::Span]) -> Result<Start> {
        let needs = Needs::of(source, ast, &implied(source, ast, self.deps, skip_spans), self.view, skip_spans);
        let mentioned = mentioned(source, ast, skip_spans);
        let mut wanted: BTreeSet<_> = self.likely(&mentioned).collect();
        let mut seed = |name: &str| wanted.extend(self.named(name));
        let facts = ["omega", "ground", "linarith", "positivity"].iter().any(|name| mentioned.contains(name));
        if facts { Module::library_names().for_each(|name| seed(&name)); }
        if mentioned.contains("omega") { Module::omega_bool_names().for_each(&mut seed); }
        if mentioned.contains("bv_decide") { Module::bv_names().for_each(&mut seed); }
        for name in &mentioned { seed(name); }
        for name in rows { seed(name); }
        for expr in &ast.exprs {
            if in_spans(expr.span, skip_spans) { continue }
            if let s::Expr::Path(path) = &expr.kind && path.len() > 1 {
                seed(&path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
            }
        }
        for name in &needs.names { seed(name); }
        for (_, class) in self.links(&needs)? { wanted.insert(class); }
        for row in needs.declared.iter().flat_map(|op| self.view.designations(op)) { wanted.insert(self.class_of(row)?); }
        wanted.extend(self.registered(&needs).entries.iter().map(|r| r.decl_id as usize));
        if needs.helpers { wanted.extend(self.helpers.iter().copied()); }
        Ok(Start { needs, wanted, facts })
    }

    /// The operators that an import links to a class.
    fn links(&self, needs: &Needs) -> Result<Vec<(&DesignationRow, usize)>> {
        needs.operators.iter().flat_map(|op| self.view.designations(op)).map(|row| Ok((row, self.class_of(row)?))).collect()
    }

    fn registered(&self, needs: &Needs) -> RegistryDelta {
        let mut registered = RegistryDelta::default();
        registered.entries.extend(needs.tactics.iter().filter_map(|name| self.tactics.get(name.as_str())).flatten().copied().cloned());
        for table in &needs.tables { registered.entries.extend(self.view.table(table).iter().cloned()); }
        registered
    }

    fn within_start<T>(&self, name: &str, mut start: Start, mut fork: Option<Fork>, run: impl Fn(usize, &mut Module, &mut dyn Load) -> Result<T>) -> Result<Found<T>> {
        let mut restarts = 0;
        loop {
            // The profile should tell when a module takes twice the time.
            // `scripts/test` looks for this name there.
            let _again = (restarts != 0).then(|| trace::phase_of("start over", name));
            let mut loaded = Loaded::new(self, &start);
            let (first, mut m) = if let Some(Fork { module, slots, compared, next }) = fork.take() {
                (loaded.slots, loaded.compared) = (slots, compared);
                (next, module)
            } else { (0, loaded.begin(name, &start)?) };
            // Imports can ask for others while they are loaded, and perhaps no declaration follows.
            let settled = loop {
                match loaded.supply(&mut m, false) { Ok(true) => {} Ok(false) => break Ok(()), Err(e) => break Err(e) }
            };
            let result = settled.and_then(|()| run(first, &mut m, &mut loaded));
            let touched = (0..self.slots.len()).filter(|&i| loaded.slots[i]).collect::<Vec<_>>();
            if let Some(more) = loaded.restart {
                start.wanted.extend(touched.into_iter().chain(more));
                restarts += 1;
                continue
            }
            let value = result?;
            Contents::new(self.deps, self.slots).check(&m, &loaded.compared)?;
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

    fn content_hash(&self, slot_idx: usize) -> Hash {
        let r = self.rows[slot_idx];
        self.deps[r.part].segment.declarations()[r.local].content
    }

    #[allow(clippy::too_many_arguments)]
    fn import_one_term(
        &self,
        m: &mut Module,
        seg: &Segment,
        local: usize,
        slot_idx: usize,
        name: &str,
        form: &Form,
        learned: Option<&Learned>,
        live: bool,
        map: &[u32],
        global: &mut impl FnMut(u32) -> k::Result<u32>,
        compared: &mut [bool],
        dep_buf: &mut Vec<u32>,
    ) -> Result<()> {
        let sig = &seg.declarations()[local];
        let slot = slot_idx as u32;
        if !(live && sig.proof.is_some()) && let Some(ver) = seg.verified(local).get() {
            dep_buf.clear();
            let mut mapped_ok = true;
            let mut hashes_ok = true;
            for &(seg_slot, expected_hash) in &ver.deps {
                let Some(&dst) = map.get(seg_slot as usize).filter(|&&g| g != u32::MAX) else {
                    mapped_ok = false;
                    break;
                };
                if self.content_hash(dst as usize) != expected_hash {
                    hashes_ok = false;
                }
                dep_buf.push(dst);
            }
            if mapped_ok {
                let heads = ver.head_keys.as_ref().and_then(|h| {
                    h.remap(&mut |s| map.get(s as usize).copied().filter(|&g| g != u32::MAX))
                });
                if m.import_verified_term(slot, name, form, learned, &ver.entry, dep_buf, heads.as_ref(), Some(&ver.calling), global)
                    .map_err(invalid)?
                {
                    if hashes_ok
                        && self.slots[slot_idx] == *seg.local_symbol(local)
                        && self.content_hash(slot_idx) == sig.content
                        && let Some(c) = compared.get_mut(slot_idx)
                    {
                        *c = true;
                    }
                    return Ok(());
                }
            }
        }
        let bytes = if sig.opens(live) { seg.body_bytes(local)? } else { seg.signature_bytes(local) };
        m.import_term(slot, name, form, learned, bytes, global).map_err(invalid)
    }

    /// Import the declaration that starts at a slot.
    fn import(&self, m: &mut Module, i: usize, live: bool, compared: &mut [bool], dep_buf: &mut Vec<u32>) -> Result<()> {
        let r = self.rows[i];
        let dep = &self.deps[r.part];
        let seg = dep.segment;
        let slot = i as u32;
        let sig = &seg.declarations()[r.local];
        if self.slots[i].is_helper() {
            let (_, used_verified) = m.import_support_verified(slot, &sig.name, live).map_err(invalid)?;
            if used_verified && let Some(expected_nat) = seg.support_verified(r.local).get() {
                let (count, nat_ok) = if sig.name == "#nat/0" {
                    (60usize, expected_nat.is_empty())
                } else if sig.name == "#acc/0" {
                    let ok = expected_nat.len() == 60
                        && m.operations().is_some_and(|ops| {
                            let nb = ops[0] as usize;
                            nb + 60 <= self.rows.len()
                                && (0..60).all(|k| self.content_hash(nb + k) == expected_nat[k])
                        });
                    (7usize, ok)
                } else {
                    (0usize, false)
                };
                if nat_ok
                    && count > 0
                    && compared.len() >= i + count
                    && seg.declarations().len() >= r.local + count
                    && (0..count).all(|k| {
                        self.slots[i + k] == *seg.local_symbol(r.local + k)
                            && self.content_hash(i + k) == seg.declarations()[r.local + k].content
                    })
                {
                    compared[i..i + count].fill(true);
                }
            }
            return Ok(())
        }
        let map = self.part_slots(r.part);
        let mut global = |id: u32| map.get(id as usize).copied().filter(|&g| g != u32::MAX).ok_or(k::Error::Unknown(id));
        match &dep.forms()?[&r.root] {
            Shape::Block(form) => {
                if let Some(ver) = seg.verified(r.local).get() {
                    dep_buf.clear();
                    let mut mapped_ok = true;
                    let mut hashes_ok = true;
                    for &(seg_slot, expected_hash) in &ver.deps {
                        let Some(&dst) = map.get(seg_slot as usize).filter(|&&g| g != u32::MAX) else {
                            mapped_ok = false;
                            break;
                        };
                        if self.content_hash(dst as usize) != expected_hash {
                            hashes_ok = false;
                        }
                        dep_buf.push(dst);
                    }
                    if mapped_ok {
                        let parents = ver.parent_keys.as_ref().and_then(|p| {
                            p.remap(&mut |s| map.get(s as usize).copied().filter(|&g| g != u32::MAX))
                        });
                        if m.import_verified_block(slot, form, &ver.entry, dep_buf, parents.as_ref(), |k| seg.learned.get(&(r.local + k)), &mut global)
                            .map_err(invalid)?
                        {
                            let width = seg.width(r.local);
                            if hashes_ok
                                && compared.len() >= i + width
                                && (0..width).all(|k| {
                                    self.slots[i + k] == *seg.local_symbol(r.local + k)
                                        && self.content_hash(i + k) == seg.declarations()[r.local + k].content
                                })
                            {
                                compared[i..i + width].fill(true);
                            }
                            return Ok(());
                        }
                    }
                }
                let block = seg.blocks.get(&r.local).ok_or_else(|| invalid("missing block"))?;
                m.import_block(slot, form, block, |i| seg.learned.get(&(r.local + i)), &mut global).map_err(invalid)
            }
            Shape::Terms(form, kind) => (r.local..r.local + r.width).enumerate().try_for_each(|(j, local)| {
                let sig = &seg.declarations()[local];
                let slot_idx = i + j;
                if seg.local_symbol(local).is_lifted() {
                    let form = Form { private: true, ..Form::default() };
                    return self.import_one_term(m, seg, local, slot_idx, &sig.name, &form, None, live, map, &mut global, compared, dep_buf);
                }
                let learned = seg.learned.get(&local);
                let left = r.width - j;
                // After a measured function come `f#agrees` and `f_eq`; after an opaque function comes `f_eq`;
                // after a length-preserving `extern C fn` with `&mut List<uN>` comes `f_len` (no `_eq`).
                let (main, eq_offset) = match kind {
                    TermsKind::Plain => (left == 1, None),
                    TermsKind::Opaque => (left == 2, Some(1)),
                    TermsKind::ExternLen => (left == 2, None),
                    TermsKind::Measured => (left == 3, Some(2)),
                };
                let equation = eq_offset.filter(|_| main && sig.reducible());
                let form: std::borrow::Cow<'_, Form> = if main {
                    if equation == form.equation {
                        std::borrow::Cow::Borrowed(form)
                    } else {
                        std::borrow::Cow::Owned(Form { equation, ..form.clone() })
                    }
                } else if left == 1 {
                    std::borrow::Cow::Owned(Form { lends: None, notation: None, called: None, opaque: false, ..form.clone() })
                } else if matches!(kind, TermsKind::Opaque | TermsKind::ExternLen) && left == 3 {
                    std::borrow::Cow::Owned(Form { private: true, ..Form::default() })
                } else {
                    // Only a loop has parameters there.
                    std::borrow::Cow::Owned(Form { private: form.private, params: learned.map_or_else(Vec::new, |l| l.params.clone()), ..Form::default() })
                };
                let anonymous = sig.name.starts_with('$').then(|| format!("$instance{}", slot_idx as u32));
                self.import_one_term(m, seg, local, slot_idx, anonymous.as_ref().unwrap_or(&sig.name), &form, learned, live, map, &mut global, compared, dep_buf)
            }),
            Shape::Together(forms) => forms.iter().enumerate().try_for_each(|(j, form)| {
                let local = r.local + j;
                let sig = &seg.declarations()[local];
                let form: std::borrow::Cow<'_, Form> = if sig.reducible() || form.equation.is_none() {
                    std::borrow::Cow::Borrowed(form)
                } else {
                    std::borrow::Cow::Owned(Form { equation: None, ..form.clone() })
                };
                self.import_one_term(m, seg, local, i + j, &sig.name, &form, None, live, map, &mut global, compared, dep_buf)
            }),
        }
    }
}

impl<'i, 'a> Loaded<'i, 'a> {
    fn new(index: &'i Index<'a>, start: &Start) -> Self {
        Self { index, slots: vec![false; index.slots.len()], compared: vec![false; index.slots.len()], live: start.needs.live(), grind: start.needs.grind, facts: start.facts, restart: None }
    }

    /// Mark these slots and what they mention, with the bodies that can unfold.
    /// An instance comes with its class and its types, since a search for it
    /// would have to begin the declaration again. Returns the new ones in order.
    fn close(&mut self, wanted: impl IntoIterator<Item = usize>) -> Result<Vec<usize>> {
        let index = self.index;
        let mut pending: Vec<_> = wanted.into_iter().collect();
        let mut new = vec![];
        let mut round = vec![];
        loop {
            let Some(i) = round.pop() else {
                if pending.is_empty() {
                    index.instances.each_matching_unloaded(&self.slots, &mut pending);
                    if self.facts {
                        index.catalog.facts.each_matching_unloaded(&self.slots, &mut pending);
                    }
                    if pending.is_empty() { break }
                }
                round = std::mem::take(&mut pending);
                round.retain(|&i| !std::mem::replace(&mut self.slots[i], true));
                new.extend(&round);
                index.read_ahead(&round, self.live);
                continue
            };
            let r = index.rows[i];
            if index.slots[i].is_helper() { pending.extend(index.helpers.iter().copied()); continue }
            if i == r.first { pending.extend(r.first + 1..r.first + r.width); } else { pending.push(r.first); }
            let seg = index.deps[r.part].segment;
            // A block mentions everything that its generated rows do.
            if i != r.first && seg.blocks.contains_key(&(r.local - (i - r.first))) { continue }
            let mut visit = |body| -> Result<()> {
                for s in seg.constants(r.local, body)? {
                    pending.push(index.catalog.ids.get(s).ok_or_else(|| invalid(("missing import", s)))? as usize);
                }
                Ok(())
            };
            visit(false)?;
            if seg.declarations()[r.local].opens(self.live) { visit(true)?; }
        }
        new.sort_unstable();
        Ok(new)
    }

    fn rules(&self, slots: &[usize]) -> impl Iterator<Item = &RegistryRow> {
        slots.iter().filter(|_| self.grind).filter_map(|&i| self.index.rules.get(self.index.slots[i].name.as_str())).flatten().copied()
    }

    /// A module with what the source is known to use.
    fn begin(&mut self, name: &str, start: &Start) -> Result<Module> {
        let _phase = trace::phase("load imports");
        let index = self.index;
        let mut m = Module::with_interning(true);
        let mut runs: Vec<(u32, String)> = vec![];
        let mut first = 0;
        for dep in index.deps {
            if !dep.rows.is_empty() && runs.last().is_none_or(|r| r.1 != dep.segment.name) { runs.push((first, dep.segment.name.clone())); }
            first += dep.rows.len() as u32;
        }
        m.expect(name, runs, index.slots.len(), index.catalog.clone());
        m.rest_on(index.behind.clone());
        let mut registered = index.registered(&start.needs);
        let mut new = self.close(start.wanted.iter().copied())?;
        let mut all = vec![];
        while !new.is_empty() {
            let rules: Vec<_> = self.rules(&new).cloned().collect();
            all.append(&mut new);
            new = self.close(rules.iter().map(|r| r.decl_id as usize))?;
            registered.entries.extend(rules);
        }
        all.sort_unstable();
        self.import(&mut m, &all)?;
        self.link(&mut m, &start.needs)?;
        m.begin();
        m.import_registrations(&RegistryView::merge(&[&registered])).map_err(invalid)?;
        Ok(m)
    }

    fn import(&mut self, m: &mut Module, slots: &[usize]) -> Result<()> {
        let mut dep_buf = Vec::new();
        for &i in slots {
            if i == self.index.rows[i].first {
                self.index.import(m, i, self.live, &mut self.compared, &mut dep_buf)?;
            }
        }
        Ok(())
    }

    fn link(&self, m: &mut Module, needs: &Needs) -> Result<()> {
        self.index.links(needs)?.into_iter().try_for_each(|(row, class)| m.import_designation(row, class as u32).map_err(invalid))
    }

    /// Whether these can come after others. Helpers change what `+` means, and
    /// the order of rules matters.
    fn can_wait(&self, slots: &[usize]) -> bool {
        !slots.iter().any(|&i| self.index.slots[i].is_helper()) && self.rules(slots).next().is_none()
    }
}

impl Load for Loaded<'_, '_> {
    fn slots(&self) -> &[bool] { &self.slots }
    fn compared(&self) -> &[bool] { &self.compared }

    fn supply(&mut self, m: &mut Module, published: bool) -> Result<bool> {
        let _phase = trace::phase_of("load imports", "later");
        let wanted = m.take_wanted();
        if wanted.is_empty() { return Ok(false) }
        let new = self.close(wanted.into_iter().map(|i| i as usize))?;
        if published || !self.can_wait(&new) {
            self.restart = Some(new);
            return Err(invalid("begin again"))
        }
        self.import(m, &new)?;
        Ok(true)
    }
}

/// The imports of a module, to elaborate other sources against. Nothing is published.
/// Changing the import list or an export facade requires a new snapshot.
pub struct Client<'a> {
    name: String,
    warn_unary: bool,
    index: Index<'a>,
    original: &'a Unit<'a>,
    /// What the sources so far have loaded.
    kept: RefCell<Option<Kept>>,
    /// Where the answers are that the kernel has worked out before.
    answers: Option<&'a Path>,
}

/// A module with imports, and with what every source begins with. The next source goes on from a
/// copy, as if it came after the others in one file, whose declarations it can't see.
///
/// Invariant: every non-vacant import slot in `module` has passed `Contents::check`, and
/// `compared[i]` is true iff import slot `i` is non-vacant in `module`.
struct Kept {
    start: Start,
    module: Module,
    slots: Vec<bool>,
    /// Those that this module has already passed `Contents::check` for.
    compared: Vec<bool>,
    /// The declarations that are there: their names and text, and what came out.
    begun: Vec<(Text, RootRows)>,
}

impl Kept {
    /// Verify any import slots in `module` not already in `before`, and record
    /// every slot now present in `module` as compared.
    fn checked(index: &Index<'_>, start: Start, module: Module, slots: Vec<bool>, before: &[bool], begun: Vec<(Text, RootRows)>) -> Result<Self> {
        Contents::new(index.deps, index.slots).check(&module, before)?;
        let compared = {
            let arena = module.arena();
            (0..index.slots.len()).map(|i| !arena.is_vacant(i as u32)).collect()
        };
        Ok(Self { start, module, slots, compared, begun })
    }
}

/// What a declaration is by the source alone.
type Text = (Vec<String>, String);

/// The declarations of a source in order.
fn declared<'u>(unit: &'u Unit<'_>) -> impl Iterator<Item = Text> + use<'u> {
    let ast = unit.ast();
    let mut names = unit.rows.iter().map(|row| &row.0);
    let texts: Vec<_> = ast.roots.iter().map(|&root| { let span = ast[leaf(&ast, root).1].span; unit.source[span.start as usize..span.end as usize].to_owned() }).collect();
    texts.into_iter().zip(&unit.widths).map(move |(text, &width)| (names.by_ref().take(width).cloned().collect(), text))
}

#[allow(clippy::too_many_arguments)]
fn with_client_on<'c, T>(
    name: &str,
    seg: &'c Segment,
    original: &'c Unit<'c>,
    warn_unary: bool,
    project: &'c impl Sources,
    modules: &'c impl Finished,
    answers: Option<&'c Path>,
    run: impl FnOnce(&Client<'_>) -> Result<T>,
) -> Result<T> {
    if original.filters.iter().any(|f| f.export) {
        return Err(invalid("expected non-exporting client"));
    }
    let (slots, deps, view) = if seg.has_visible() {
        let slots = seg.imported();
        let deps = import_deps_matching(seg.dependencies(), project, modules, slots)?;
        let view = if seg.registry_view.is_ready() {
            seg.registry_view.try_arc()?
        } else {
            let ids = seg.slot_ids_or_init(slots);
            seg.registry_view.try_arc_with(&ids)?
        };
        (slots, deps, view)
    } else {
        let order = seg.dependencies();
        let (planned_slots, deps) = import_plan(order, project, modules)?;
        let trans = seg.settled_node.transitive_nodes();
        let nodes_match = trans.len() == order.len()
            && trans.iter().zip(order).all(|(node, m)| Arc::ptr_eq(node, &modules[m.as_str()].settled_node));
        if !nodes_match && planned_slots != seg.imported() {
            return Err(invalid("stale import plan"));
        }
        let slots = seg.init_visible_from_imported(planned_slots);
        let ids = seg.slot_ids_or_init(slots);
        let view = seg.registry_view.try_arc_with(&ids)?;
        (slots, deps, view)
    };
    let index = if let Some(prepared) = seg.prepared_index.get() {
        Index::from_prepared(prepared, &deps, slots, view)?
    } else {
        let slot_ids = seg.slot_ids_or_init(slots);
        let (prepared, index) = Index::prepare(&deps, slots, slot_ids, seg.scope.as_ref(), view)?;
        let _ = seg.prepared_index.set(prepared);
        index
    };
    run(&Client {
        name: name.to_owned(),
        warn_unary,
        index,
        original,
        kept: Default::default(),
        answers,
    })
}

impl Opened<'_> {
    /// Prepare lookup tables once for a sequence of edits. All source and
    /// segment references come from the same build, even after file replacement.
    pub fn with_client<T>(&self, name: &str, run: impl FnOnce(&Client<'_>) -> Result<T>) -> Result<T> {
        let seg = self.modules.get(name).ok_or_else(|| invalid("missing client"))?;
        let original = &self.project[name];
        let answers = self.build._folders.as_ref().map(folder::Folders::answers);
        with_client_on(name, seg, original, self.project.entry(name), &self.project, &self.modules, answers, run)
    }
}

impl Extended<'_, '_, '_> {
    /// Ask questions in a module from the extended layer, reusing all base segments.
    pub fn with_client<T>(&self, name: &str, run: impl FnOnce(&Client<'_>) -> Result<T>) -> Result<T> {
        let seg = self.build.modules.get(name).ok_or_else(|| invalid("missing client"))?;
        let original = &self.project[name];
        let projects = LayeredProject { base: Some(&self.base.project), extra: &self.project };
        let modules = LayeredModules { base: Some(&self.base.build.modules), extra: &self.build.modules };
        let answers = self.build._folders.as_ref().map(folder::Folders::answers);
        with_client_on(name, seg, original, projects.entry(name), &projects, &modules, answers, run)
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
        let (slots, deps) = import_plan(seg.dependencies(), &self.project, modules)?;
        let resolved;
        let unit = if self.project[name].derives.is_empty() { &self.project[name] } else {
            resolved = Unit::parse_in(&seg.source, &slots)?;
            &resolved
        };
        let states = |ast: &s::Ast<'_>, root| {
            let id = leaf(ast, root).1;
            matches!(ast[id].kind.item, Item::Theorem(..) | Item::Axiom(..)) && !ast.is_test(id)
        };
        let ast = unit.ast();
        if !ast.roots.iter().any(|&root| states(&ast, root)) { return Ok(vec![]) }
        let mut parts = vec![];
        imports(&self.project, seg, &mut parts);
        let run = |_, m: &mut Module, load: &mut dyn Load| {
            let mut ast = unit.ast();
            let roots = std::mem::take(&mut ast.roots);
            let mut rows = seg.declarations().iter().enumerate().peekable();
            let mut found = vec![];
            for part in &parts {
                for i in part.roots.clone() {
                    if ast.is_test(leaf(&ast, roots[i]).1) { continue }
                    ast.roots.push(roots[i]);
                    let width = unit.widths[i];
                    let mut installs = false;
                    if width != 0 { while rows.next_if(|(_, sig)| sig.name.starts_with('#')).is_some() { installs = true; } }
                    // Proofs take most of the time and don't matter here,
                    // unless the arithmetic of later statements comes from them.
                    let mut sig = None;
                    let mut seen = 0;
                    while seen < width {
                        let next_sig = rows.next();
                        if next_sig.is_some_and(|(_, s)| !is_lifted(&s.name)) {
                            seen += 1;
                            sig = next_sig;
                        }
                    }
                    if width == 1 && !installs && let Some((row_idx, sig)) = sig {
                        state_checked(&mut ast, 0, sig, seg.row_ty(row_idx)?);
                    }
                    let stated = width == 1 && states(&ast, roots[i]);
                    attempt(m, load, |m| elaborate(m, &mut ast))?;
                    ast.roots.clear();
                    if !stated { continue }
                    let id = m.len() as u32 - 1;
                    let back = attempt(m, load, |m| m.read_back(id, &leaf(&ast, roots[i]).0).map_err(rejected))?;
                    found.push((sig.unwrap().1.name.clone(), back));
                }
            }
            Ok(found)
        };
        let slot_ids = Arc::new(Slots::of(&slots));
        let view = seg.registry_view.try_arc_with(&slot_ids)?;
        Ok(Index::new(&deps, &slots, slot_ids, seg.scope.as_ref(), view)?.within(name, unit, false, None, run)?.value)
    }
}

/// Elaborated linear-resource and Option B metadata across all modules visible to a [`Client`].
/// Read directly from checked `Unit.forms` and `RegistryView` without re-parsing source ASTs.
#[derive(Clone, Debug, Default)]
pub struct ResourceSummary {
    /// Canonical paths (`module::path::Name`) of every `linear` nominal family.
    pub linear_types: BTreeSet<String>,
    /// Canonical paths of every function explicitly registered via `register resource_primitive`.
    pub primitives: BTreeSet<String>,
    /// Canonical path -> elaborated function metadata (`module`, `params`, `generic`, `lends`, `resources`).
    pub fns: BTreeMap<String, ResourceFnSummary>,
}

/// Elaborated parameter/lending/resource metadata for one function in [`ResourceSummary`].
#[derive(Clone, Debug)]
pub struct ResourceFnSummary {
    pub slot_id: u32,
    pub module: String,
    pub params: Vec<(s::Mode, String)>,
    pub generic: usize,
    pub lends: Option<Lends>,
    pub resources: Option<ResourceSig>,
}

impl ResourceSummary {
    pub fn is_empty(&self) -> bool {
        self.linear_types.is_empty()
            && self.primitives.is_empty()
            && !self.fns.values().any(|f| f.resources.is_some())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ResTok {
    Linear,
    StructOrInd,
    Amp,
    Mut,
    Steady,
    Colon,
    Unpin,
    Forward,
    Merge,
    Arrow,
    Split,
    Pin,
    LParen,
    Other,
}

fn skip_char_lit(chars: &mut std::str::Chars<'_>) -> bool {
    let mut rest = chars.clone();
    match rest.next() {
        Some('\\') => match rest.next() {
            Some('n' | 'r' | 't' | '0' | '\\' | '\'' | '"') => {}
            Some('x') if (0..2).all(|_| rest.next().is_some_and(|c| c.is_ascii_hexdigit())) => {}
            Some('u') if rest.as_str().starts_with('{') && rest.next().is_some() => {
                let mut code = 0u32;
                for k in 0..=6 {
                    match rest.next() {
                        Some('}') if k > 0 => break,
                        Some(c) if k < 6 && c.is_ascii_hexdigit() => {
                            code = code * 16 + c.to_digit(16).unwrap();
                        }
                        _ => return false,
                    }
                }
                if char::from_u32(code).is_none() {
                    return false;
                }
            }
            _ => return false,
        },
        None | Some('\n' | '\r' | '\'' | '\0') => return false,
        Some(_) => {}
    }
    if rest.as_str().starts_with('\'') && rest.next().is_some() {
        *chars = rest;
        true
    } else {
        false
    }
}

fn ident_tail_len(rest: &str) -> usize {
    let bytes = rest.as_bytes();
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'') {
            i += 1;
        } else if b.is_ascii() {
            break;
        } else {
            let ch = rest[i..].chars().next().unwrap();
            if !s::in_name(ch) {
                break;
            }
            i += ch.len_utf8();
        }
    }
    i
}

fn skip_plain_string(chars: &mut std::str::Chars<'_>) {
    let mut escaped = false;
    while !chars.as_str().starts_with(['\n', '\r']) {
        let Some(c) = chars.next() else { break };
        if c == '"' && !escaped {
            break;
        }
        escaped = !escaped && c == '\\';
    }
}

/// Returns `true` when stopped at an unescaped interpolation `{`.
fn skip_format_piece(chars: &mut std::str::Chars<'_>) -> bool {
    let mut escaped = false;
    while !chars.as_str().starts_with(['\n', '\r']) {
        let Some(c) = chars.next() else { return false };
        if c == '"' && !escaped {
            return false;
        }
        if c == '{' {
            if chars.as_str().starts_with('{') {
                chars.next();
                escaped = false;
                continue;
            }
            return true;
        }
        escaped = !escaped && c == '\\';
    }
    false
}

/// Zero-allocation syntax-aware pre-scan matching `crates/syntax-v2` lexing and Option B grammar.
/// Returns `(may_have_linear_nominal, may_have_option_b_resource_sig)`.
fn scan_source_resources(source: &str, check_linear: bool, check_res: bool) -> (bool, bool) {
    if !check_linear && !check_res {
        return (false, false);
    }
    let mut found_linear = false;
    let mut found_res = false;
    let mut prev2 = ResTok::Other;
    let mut prev1 = ResTok::Other;
    let mut values: Vec<u32> = Vec::new();
    let mut chars = source.chars();

    while let Some(c) = chars.next() {
        let rest_after_c = chars.as_str();
        let start = source.len() - rest_after_c.len() - c.len_utf8();
        if let Some(open) = values.last_mut() {
            match c {
                '{' => *open += 1,
                '}' if *open > 0 => *open -= 1,
                '}' => {
                    if !skip_format_piece(&mut chars) {
                        values.pop();
                    }
                    prev2 = prev1;
                    prev1 = ResTok::Other;
                    continue;
                }
                '\n' | '\r' => values.clear(),
                _ => {}
            }
        }
        let tok = match c {
            ' ' | '\n' | '\t' | '\r' => continue,
            c if !c.is_ascii() && c.is_whitespace() => continue,
            '/' if chars.as_str().starts_with('/') => {
                while !chars.as_str().starts_with(['\n', '\r']) && chars.next().is_some() {}
                continue;
            }
            'b' if chars.as_str().starts_with('\'') && {
                let mut lit = chars.clone();
                lit.next();
                let valid = skip_char_lit(&mut lit)
                    && ident_tail_len(chars.as_str()) <= chars.as_str().len() - lit.as_str().len();
                if valid {
                    chars = lit;
                }
                valid
            } => ResTok::Other,
            'b' if chars.as_str().starts_with('"') => {
                chars.next();
                skip_plain_string(&mut chars);
                ResTok::Other
            }
            'f' if chars.as_str().starts_with('"') => {
                chars.next();
                if skip_format_piece(&mut chars) {
                    values.push(0);
                }
                ResTok::Other
            }
            '\'' if skip_char_lit(&mut chars) => ResTok::Other,
            '"' => {
                skip_plain_string(&mut chars);
                ResTok::Other
            }
            c if c == '_' || (c != 'ᵀ' && (c.is_ascii_alphabetic() || (!c.is_ascii() && s::in_name(c)))) => {
                let tail = ident_tail_len(chars.as_str());
                let end = start + c.len_utf8() + tail;
                chars = source[end..].chars();
                match &source[start..end] {
                    "linear" => ResTok::Linear,
                    "struct" | "inductive" => ResTok::StructOrInd,
                    "mut" => ResTok::Mut,
                    "steady" => ResTok::Steady,
                    "unpin" => ResTok::Unpin,
                    "forward" => ResTok::Forward,
                    "merge" => ResTok::Merge,
                    "split" => ResTok::Split,
                    "pin" => ResTok::Pin,
                    _ => ResTok::Other,
                }
            }
            '0'..='9' => {
                let tail = chars
                    .as_str()
                    .as_bytes()
                    .iter()
                    .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
                    .count();
                chars = source[start + 1 + tail..].chars();
                ResTok::Other
            }
            ':' => {
                if chars.as_str().starts_with([':', '=']) {
                    chars.next();
                    ResTok::Other
                } else {
                    ResTok::Colon
                }
            }
            '-' if chars.as_str().starts_with('>') => {
                chars.next();
                ResTok::Arrow
            }
            '→' => ResTok::Arrow,
            '&' => {
                if chars.as_str().starts_with('&') {
                    chars.next();
                    ResTok::Other
                } else {
                    ResTok::Amp
                }
            }
            '(' => ResTok::LParen,
            _ => ResTok::Other,
        };

        if check_linear && !found_linear && prev1 == ResTok::Linear && tok == ResTok::StructOrInd {
            found_linear = true;
        }
        if check_res && !found_res {
            let hit = (prev2 == ResTok::Amp && prev1 == ResTok::Mut && tok == ResTok::Steady)
                || (prev1 == ResTok::Colon && matches!(tok, ResTok::Unpin | ResTok::Forward))
                || (prev2 == ResTok::Colon && prev1 == ResTok::Merge && tok == ResTok::LParen)
                || (prev2 == ResTok::Arrow
                    && matches!(prev1, ResTok::Split | ResTok::Pin | ResTok::Forward)
                    && tok == ResTok::LParen);
            if hit {
                found_res = true;
            }
        }
        if (!check_linear || found_linear) && (!check_res || found_res) {
            return (found_linear, found_res);
        }
        prev2 = prev1;
        prev1 = tok;
    }
    (found_linear, found_res)
}

impl Client<'_> {
    /// Collect all `linear` nominal types, `register resource_primitive` entries, and elaborated
    /// function `Form` metadata (`params`, `generic`, `lends`, `resources`) across all dependencies.
    pub fn resource_summary(&self) -> ResourceSummary {
        self.resource_summary_for(None)
    }

    /// Like [`Self::resource_summary`], optionally restricting function `Form` collection (`fns`)
    /// to modules in `fn_modules` (in addition to any module containing Option B resource keywords)
    /// so settled dependencies that define neither `linear` types nor called functions need not be parsed.
    pub fn resource_summary_for(&self, fn_modules: Option<&HashSet<&str>>) -> ResourceSummary {
        let mut out = ResourceSummary::default();
        for row in self.index.view.table("resource_primitive") {
            if let Some(sym) = self.index.slots.get(row.decl_id as usize) {
                out.primitives.insert(format!("{}::{}", sym.module, sym.name));
            }
        }
        let deps = self.index.deps;
        let mut seg_flags: HashMap<*const Segment, (bool, bool)> = HashMap::default();
        type PartResourceInfo<'a> = (bool, bool, Option<&'a HashMap<usize, Shape>>);
        let mut part_info: Vec<PartResourceInfo<'_>> = Vec::with_capacity(deps.len());
        let mut any_part_active = false;
        for dep in deps {
            let seg = dep.segment;
            let key = std::ptr::from_ref(seg);
            let (may_have_linear, want_fns) = *seg_flags.entry(key).or_insert_with(|| {
                let src = seg.source.as_str();
                let pre_linear = !seg.blocks.is_empty() && src.contains("linear");
                let in_fn_modules = fn_modules.is_none_or(|m| m.contains(seg.name.as_str()));
                let pre_res = !in_fn_modules
                    && ["steady", "split", "merge", "pin", "forward"]
                        .iter()
                        .any(|kw| src.contains(kw));
                let (has_linear, has_res) = scan_source_resources(src, pre_linear, pre_res);
                (has_linear, in_fn_modules || has_res)
            });
            if !may_have_linear && !want_fns {
                part_info.push((false, false, None));
                continue;
            }
            match dep.forms() {
                Ok(forms) => {
                    any_part_active = true;
                    part_info.push((may_have_linear, want_fns, Some(forms)));
                }
                Err(_) => {
                    part_info.push((false, false, None));
                }
            }
        }
        if !any_part_active {
            return out;
        }
        let mut i = 0usize;
        while i < self.index.rows.len() {
            let r = self.index.rows[i];
            let next_i = (r.first + r.width).max(i + 1);
            let (may_have_linear, want_fns, Some(forms)) = part_info[r.part] else {
                i = next_i;
                continue;
            };
            if self.index.slots[r.first].is_helper() {
                i = next_i;
                continue;
            }
            let mod_str = self.index.slots[r.first].module_str();
            match forms.get(&r.root) {
                Some(Shape::Block(bf)) if may_have_linear => {
                    for mname in bf.linear_members() {
                        out.linear_types.insert(format!("{mod_str}::{mname}"));
                    }
                }
                Some(Shape::Terms(form, kind)) if want_fns => {
                    let non_lifted: Vec<usize> = (r.first..r.first + r.width)
                        .filter(|&slot_idx| !self.index.slots[slot_idx].is_lifted())
                        .collect();
                    let main_idx = match kind {
                        TermsKind::Plain => non_lifted.last().copied(),
                        TermsKind::Opaque | TermsKind::ExternLen => {
                            non_lifted.len().checked_sub(2).map(|k| non_lifted[k])
                        }
                        TermsKind::Measured => {
                            non_lifted.len().checked_sub(3).map(|k| non_lifted[k])
                        }
                    };
                    if let Some(slot_idx) = main_idx {
                        let sym = &self.index.slots[slot_idx];
                        let full = format!("{}::{}", sym.module, sym.name);
                        out.fns.insert(
                            full,
                            ResourceFnSummary {
                                slot_id: slot_idx as u32,
                                module: mod_str.to_owned(),
                                params: form.params.clone(),
                                generic: form.generic,
                                lends: form.lends.clone(),
                                resources: form.resources.clone(),
                            },
                        );
                    }
                }
                Some(Shape::Together(forms)) if want_fns => {
                    let non_lifted: Vec<usize> = (r.first..r.first + r.width)
                        .filter(|&slot_idx| !self.index.slots[slot_idx].is_lifted())
                        .collect();
                    for (&slot_idx, form) in non_lifted.iter().zip(forms) {
                        let sym = &self.index.slots[slot_idx];
                        let full = format!("{}::{}", sym.module, sym.name);
                        out.fns.insert(
                            full,
                            ResourceFnSummary {
                                slot_id: slot_idx as u32,
                                module: sym.module.to_owned(),
                                params: form.params.clone(),
                                generic: form.generic,
                                lends: form.lends.clone(),
                                resources: form.resources.clone(),
                            },
                        );
                    }
                }
                _ => {}
            }
            i = next_i;
        }
        out
    }

    /// Elaborate an edit against the pinned imports. Returns the number of
    /// imported slots in the checking arena. No segment is published.
    pub fn check(&self, source: &str) -> Result<usize> {
        Ok(self.compile(&self.unit(source)?)?.0.touched.len())
    }

    /// The same, and keep what came out.
    pub fn elaborate(&self, source: &str) -> Result<Elaborated<'_>> {
        let unit = self.unit(source)?;
        let (out, module) = self.compile(&unit)?;
        self.elaborated(&unit, out, module)
    }

    /// Like [`Self::elaborate`], ensuring the `native`, `spec`, and `extern_c` registration tables
    /// are loaded so [`Elaborated::reachable_calls`] sees all `register native` entries, `spec fn`s,
    /// and `extern C fn` declarations even when `source` does not invoke `by read`.
    pub fn elaborate_native(&self, source: &str) -> Result<Elaborated<'_>> {
        let unit = self.unit(source)?;
        let (out, module) = self.compile_with(&unit, &["native", "spec", "extern_c", "resource_primitive"])?;
        self.elaborated(&unit, out, module)
    }

    /// The same, and all later sources begin with these declarations. They aren't
    /// elaborated again. A source that begins in another way has only the imports.
    pub fn begin(&self, source: &str) -> Result<Elaborated<'_>> {
        let unit = self.unit(source)?;
        let mut kept = self.kept.borrow_mut();
        let found = self.go(&unit, &mut kept)?;
        let start = kept.take().expect("what this went on from").start;
        // Another walker can have loaded more than this one.
        let slots: Vec<bool> = { let arena = found.module.arena(); (0..self.index.slots.len()).map(|i| !arena.is_vacant(i as u32)).collect() };
        let begun = declared(&unit).zip(found.value.roots.iter().cloned()).collect();
        *kept = Some(Kept { start, module: found.module.copy(), compared: slots.clone(), slots, begun });
        let out = assemble(&unit, found.value, &found.module, found.touched, found.restarts)?;
        self.elaborated(&unit, out, found.module)
    }

    fn elaborated(&self, unit: &Unit<'_>, out: Compiled, module: Module) -> Result<Elaborated<'_>> {
        let (rows, names) = storage::expand(unit, &out.layout, &self.name, self.index.slots)?;
        let output = export_roots(&module, &out.roots)?;
        Ok(Elaborated { output, module, client: self, rows, names, contents: OnceCell::new() })
    }

    fn unit<'s>(&self, source: &'s str) -> Result<Unit<'s>> {
        let unit = Unit::parse_in(source, self.index.slots)?;
        if unit.imports != self.original.imports || unit.filters != self.original.filters {
            return Err(invalid("imports changed"))
        }
        Ok(unit)
    }

    fn compile(&self, unit: &Unit<'_>) -> Result<(Compiled, Module)> {
        self.compile_with(unit, &[])
    }

    fn compile_with(&self, unit: &Unit<'_>, extra_tables: &[&'static str]) -> Result<(Compiled, Module)> {
        let found = self.go_with(unit, &mut self.kept.borrow_mut(), extra_tables)?;
        Ok((assemble(unit, found.value, &found.module, found.touched, found.restarts)?, found.module))
    }

    /// Go over a source from where all sources have the same.
    fn go(&self, unit: &Unit<'_>, kept: &mut Option<Kept>) -> Result<Found<Pass>> {
        self.go_with(unit, kept, &[])
    }

    fn go_with(&self, unit: &Unit<'_>, kept: &mut Option<Kept>, extra_tables: &[&'static str]) -> Result<Found<Pass>> {
        let mut start = self.index.start(unit.source, &unit.ast(), unit.rows.iter().map(|(name, ..)| name.as_str()), &[])?;
        if !extra_tables.is_empty() {
            start.needs.tables.extend(extra_tables.iter().copied());
            start.wanted.extend(self.index.registered(&start.needs).entries.iter().map(|r| r.decl_id as usize));
        }
        let fits = |kept: &Kept| kept.begun.is_empty() || kept.begun.len() <= unit.widths.len() && kept.begun.iter().zip(declared(unit)).all(|(begun, new)| begun.0 == new);
        let all = self.with(kept.take().filter(fits), start)?;
        let first = all.begun.len();
        let copy = Mutex::new(Some(Fork { module: all.module.copy(), slots: all.slots.clone(), compared: all.compared.clone(), next: first }));
        let all = kept.insert(all);
        let (index, name, start) = (&self.index, &*self.name, &all.start);
        let mut found = index.on_all(&Crew::new(schedule::width()), name, unit, first, true, self.warn_unary, &|fork, run| {
            let fork = fork.or_else(|| copy.lock().unwrap_or_else(PoisonError::into_inner).take());
            index.within_start(name, start.clone(), fork, run)
        })?;
        // The next one probably asks for the same.
        all.start.wanted.extend(&found.touched);
        for (rows, begun) in found.value.roots[..found.value.first].iter_mut().zip(&all.begun) { rows.clone_from(&begun.1); }
        Ok(found)
    }

    /// Load what a source needs besides what is there. `grind` tries every rule
    /// that is, so a source that uses it has only its own imports.
    fn with(&self, old: Option<Kept>, mut start: Start) -> Result<Kept> {
        if let Some(Kept { start: before, mut module, slots, compared, begun }) = old.filter(|old| !old.start.needs.grind && !start.needs.grind) {
            // A tactic that looks at proofs needs those of what is there, too.
            let enough = before.needs.live() || !start.needs.live();
            start.needs.join(before.needs);
            start.wanted.extend(before.wanted);
            start.facts |= before.facts;
            let mut loaded = Loaded { slots, ..Loaded::new(&self.index, &start) };
            let _phase = trace::phase("load imports");
            let new = loaded.close(start.wanted.iter().copied())?;
            if enough && loaded.can_wait(&new) {
                loaded.import(&mut module, &new)?;
                loaded.link(&mut module, &start.needs)?;
                module.import_registrations(&RegistryView::merge(&[&self.index.registered(&start.needs)])).map_err(invalid)?;
                let mut merged = compared;
                for (dst, &src) in merged.iter_mut().zip(&loaded.compared) { *dst |= src; }
                return Kept::checked(&self.index, start, module, loaded.slots, &merged, begun)
            }
        }
        let mut loaded = Loaded::new(&self.index, &start);
        let mut module = loaded.begin(&self.name, &start)?;
        module.warn_unary = self.warn_unary;
        Kept::checked(&self.index, start, module, loaded.slots, &loaded.compared, vec![])
    }
}

/// A number by its words, the lowest first, and the steps that it took.
pub type Number = (Vec<u64>, u64);

/// The declarations of a source that no segment has, to look at and compute with.
pub struct Elaborated<'a> {
    output: Output,
    module: Module,
    client: &'a Client<'a>,
    /// All that the source declares, and the names by their slots.
    rows: Vec<super::Row>,
    names: Vec<Symbol>,
    contents: OnceCell<Vec<Hash>>,
}

impl Elaborated<'_> {
    /// How many declarations the source has.
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize { self.output.len() }
    pub fn module(&self) -> &Module { &self.module }

    /// The declaration with this name, if any.
    pub fn find(&self, name: &str) -> Option<usize> {
        self.rows.iter().position(|(n, ..)| n == name)
    }

    /// The body of declaration `i`, if it is a definition.
    pub fn body(&self, i: usize) -> Option<&Expr> {
        match self.output.get(i)? { (Decl::Def { body, .. }, _) => Some(body), _ => None }
    }

    /// The elaborated type of declaration `i`, if it is a definition or axiom.
    pub fn decl_ty(&self, i: usize) -> Option<&Expr> {
        match self.output.get(i)? {
            (Decl::Def { ty, .. } | Decl::Axiom { ty, .. }, _) => Some(ty),
            _ => None,
        }
    }

    /// The generic functions that are called by the functions in the type of declaration `i`, such as `f` in
    /// `Native(f)`, each with its types (`Module::given_types`).
    pub fn given_types(&self, i: usize, program: &dyn Fn(&str) -> bool) -> std::collections::BTreeSet<String> {
        let Some((Decl::Def { ty, .. }, _)) = self.output.get(i) else { return Default::default() };
        self.module.given_types(ty, program)
    }

    /// Concrete runtime functions reachable from the type of declaration `i` (`Module::reachable_calls`).
    pub fn reachable_calls(&self, i: usize, program: &dyn Fn(&str) -> bool) -> Vec<heather_elab_v2_arena::ReachableCall> {
        let Some((Decl::Def { ty, .. }, _)) = self.output.get(i) else { return Default::default() };
        self.module.reachable_calls(ty, program)
    }

    /// A function with its types as one could write it (`Module::in_source`).
    pub fn in_source(&self, x: &Expr) -> Option<String> { self.module.in_source(x) }

    /// What `read` says about loops that it could have made better code for.
    pub fn remarks(&self) -> Vec<String> { self.module.remarks() }

    /// The imported declaration that a constant is.
    pub fn import(&self, id: u32) -> Option<&Symbol> { self.client.index.slots.get(id as usize) }

    /// Unqualified constructor names of the inductive type that `expr` reduces to in WHNF,
    /// unfolding transparent and parameterized type aliases.
    pub fn constructors_of(&self, expr: &Expr) -> Option<Vec<String>> {
        self.constructors_of_in(&[], expr)
    }

    /// Like [`Self::constructors_of`], reducing `expr` in a local context `ctx` (outermost first)
    /// so types mentioning enclosing binders unfold too.
    pub fn constructors_of_in(&self, ctx: &[Expr], expr: &Expr) -> Option<Vec<String>> {
        let head_id = |mut e: &Expr| {
            while let Node::App(f, _) = &**e { e = f; }
            match &**e { Node::Const(id, _) => Some(*id), _ => None }
        };
        if let Some(id) = head_id(expr) && let Some(ctors) = self.inductive_constructors(id) {
            return Some(ctors)
        }
        let ctx = if expr.loose_bvars() == 0 { &[] } else { ctx };
        let mut params = 0u16;
        let mut open: Vec<Expr> = ctx.iter().chain([expr]).cloned().collect();
        let mut seen: HashSet<Expr> = HashSet::default();
        while let Some(e) = open.pop() {
            if !seen.insert(e.clone()) { continue }
            let _ = e.map(&mut open, |open, child, _| { open.push(child.clone()); Ok(child.clone()) }, |_, l| {
                for &(p, _) in l.offsets() { params = params.max(p.saturating_add(1)); }
                Ok(l.clone())
            });
        }
        let mut arena = self.module.arena().copy();
        let reduced = arena.evaluate(params, ctx, expr, &mut k::Fuel::new(1_000_000)).ok()?;
        self.inductive_constructors(head_id(&reduced)?)
    }

    /// For a closed inductive type `expr` (unfolding aliases), return per-constructor field types
    /// printed as qualified Heather source (`None` for a field that depends on an earlier field).
    pub fn constructor_field_types(&self, expr: &Expr) -> Option<Vec<Vec<Option<String>>>> {
        let reduced = {
            let (head, _) = expr.spine();
            if let Node::Const(id, _) = &**head && self.inductive_info(*id).is_some() {
                expr.clone()
            } else {
                let mut arena = self.module.arena().copy();
                arena.evaluate(0, &[], expr, &mut k::Fuel::new(1_000_000)).ok()?
            }
        };
        let (head, args) = reduced.spine();
        let Node::Const(ind_id, levels) = &**head else { return None };
        let (first_ctor, ctor_count, num_params) = self.inductive_info(*ind_id)?;
        if args.len() < num_params { return None }
        let arena = self.module.arena();
        let mut fuel = k::Fuel::new(1_000_000);
        let mut out = Vec::with_capacity(ctor_count);
        for ctor_slot in first_ctor..first_ctor + ctor_count {
            let ctor_ty = arena.export(arena.decl_type(ctor_slot as u32).ok()?).ok()?;
            let mut ty = fuel.levels(&ctor_ty, levels).ok()?;
            for arg in &args[..num_params] {
                let Node::Pi(_, body) = &*ty else { return None };
                ty = fuel.sub(body, arg).ok()?;
            }
            let mut fields = Vec::new();
            while let Node::Pi(dom, body) = &*ty {
                if dom.loose_bvars() == 0 {
                    fields.push(self.module.in_source(dom));
                } else {
                    fields.push(None);
                }
                ty = body.clone();
            }
            out.push(fields);
        }
        Some(out)
    }

    /// `(first_ctor_slot, ctor_count, num_params)` if `id` is an inductive family (imported or local).
    fn inductive_info(&self, id: u32) -> Option<(usize, usize, usize)> {
        let idx = id as usize;
        let imports = self.client.index.slots.len();
        let (block_start, member, block) = if idx < imports {
            let r = self.client.index.rows.get(idx)?;
            let first = self.client.index.rows.get(r.first)?;
            let block = self.client.index.deps[r.part].segment.blocks.get(&first.local)?;
            (r.first, idx.checked_sub(r.first)?, block)
        } else {
            let local = idx - imports;
            if local >= self.output.len() { return None }
            let mut first = local;
            while first > 0 && self.rows.get(first).is_some_and(|r| r.1 == nominal::GENERATED) {
                first -= 1;
            }
            let block = self.output.get(first)?.1.as_ref()?;
            (imports + first, local - first, block)
        };
        let Decl::IndBlock(b) = block else { return None };
        let decl = b.members.get(member)?;
        let before: usize = b.members[..member].iter().map(|m| m.ctors.len()).sum();
        let first_ctor = block_start + b.members.len() + before;
        Some((first_ctor, decl.ctors.len(), b.params.len()))
    }

    /// Unqualified constructor names if `id` is an inductive family (imported or local).
    fn inductive_constructors(&self, id: u32) -> Option<Vec<String>> {
        let (first_ctor, ctor_count, _) = self.inductive_info(id)?;
        (first_ctor..first_ctor + ctor_count)
            .map(|slot| Some(self.names.get(slot)?.name.rsplit("::").next()?.to_owned()))
            .collect()
    }

    /// What declaration `i` computes to, as far as its outermost constructor.
    pub fn value(&mut self, i: usize, fuel: &mut k::Fuel) -> k::Result<Expr> {
        self.module.evaluate((self.client.index.slots.len() + i) as u32, fuel)
    }

    /// The number that declaration `i` computes to, and in how many steps. None if it is no
    /// number. If the kernel worked out the same before, it doesn't do so again.
    pub fn number(&mut self, i: usize, most: u64) -> k::Result<Option<Number>> { self.numbers(&[(i, most)]).pop().unwrap() }

    /// The same for several, each within its own number of steps, side by side.
    pub fn numbers(&mut self, these: &[(usize, u64)]) -> Vec<k::Result<Option<Number>>> {
        let dir = self.client.answers;
        let content = |i: usize| Some((dir?, *self.contents().get(i)?));
        let known: Vec<_> = these.iter().map(|&(i, most)| content(i).and_then(|(dir, content)| Answer::read(dir, &content)).filter(|a| a.settles(most))).collect();
        let new: Vec<_> = these.iter().zip(&known).filter(|(_, known)| known.is_none()).map(|(&these, _)| these).collect();
        let first = self.client.index.slots.len();
        let copies: Vec<_> = new.iter().map(|&(i, most)| ((first + i) as u32, most, &self.rows[i].0, content(i), Mutex::new(Some(self.module.copy())))).collect();
        let mut found = schedule::map(&copies, |(id, most, name, content, module)| {
            // How often this is needed says whether the answers are kept well.
            let _job = trace::job("work out", || (*name).clone());
            let mut module = module.lock().unwrap_or_else(PoisonError::into_inner).take().expect("each once");
            let answer = Answer::compute(&mut module, *id, *most)?;
            if let (Some(answer), Some((dir, content))) = (&answer, content) { answer.keep(dir, content) }
            Ok(answer)
        }).into_iter();
        known.into_iter().map(|known| match known { Some(known) => Ok(Some(known)), None => found.next().unwrap() })
            .map(|answer| answer?.map_or(Ok(None), |a| a.words.map(|words| Some((words, a.steps))).ok_or(k::Error::Fuel))).collect()
    }

    /// All that the kernel goes by in each declaration.
    fn contents(&self) -> &[Hash] {
        let index = &self.client.index;
        let own = || Contents::new(index.deps, index.slots).own(&self.module, &self.names, &self.rows).unwrap_or_default();
        self.contents.get_or_init(own)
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
            fn small_id({ α: Type }, x: α) -> α { x }
            theorem kept({ α: Type }, x: α): x == x { Refl() }
            class Plain<A> { some: A }
            fn swap(x: Color) -> Color { match x { Red => Blue, Blue => Red } }
            struct Near(a, b: Color) { same: swap(a) == swap(b) }
            theorem near({ a, b: Color }, h: a == b): Near(a, b) { J(λ (z: Color, q: a == z) => Near(a, z), Near::mk(Refl()), h) }";
        // The statement of `narrow` says that `α` is small. In `Shared`, both
        // theorems have the same `α` in the syntax, and only one is narrow.
        // `named` and `turned` need the parameters of `leads`, whoever proves it.
        let some = |i: usize| format!("
            fn color{i} -> Color {{ swap(swap(Red)) }}
            theorem any{i}<α>(x: α): x == x {{ Refl() }}
            theorem narrow{i}<α: Type>(x: α): x == x {{ kept(x) }}
            theorem law{i}: swap(color{i}) == Blue {{ Refl() }}
            theorem used{i}: (color{i} == color{i}) {{ narrow{i}(color{i}) }}
            theorem leads{i}(a, b: Color, h: a == b): (b == Red) → (a == Red) {{ λ r => h.trans(r) }}
            theorem named{i}(x, y: Color, h: x == y): (y == Red) → (x == Red) {{ leads{i}(a = x, b = y, h = h) }}
            theorem turned{i}(x, y: Color, h: y == x): (y == Red) → (x == Red) {{ leads{i}(_, _, h) }}
            namespace Shared{i}<α> {{
                theorem narrow(x: α): small_id(x) == x {{ kept(x) }}
                theorem any(x: α): x == x {{ Refl() }}
            }}");
        let good = format!("import base;{}", (0..40).map(some).collect::<String>());
        // Everyone meets the wrong function, and only one each wrong theorem.
        let wrong = |i: usize| format!("{} theorem wrong{i}: swap(color{i}) == color{i} {{ Refl() }} {}", some(i),
            if i > 20 { format!("fn wrong_too{i} -> Color {{ 1 }}") } else { String::new() });
        let bad = format!("import base;{}", (0..40).map(|i| if i % 9 == 5 { wrong(i) } else { some(i) }).collect::<String>());
        // Bounded type parameters (both polymorphic and `Type + Plain`) settle before proofs,
        // so walkers agree without waiting or restarting.
        let bounded = |i: usize| format!("{} theorem bounded{i}<α: Type + Plain>(x: α): x == x {{ kept(x) }} theorem poly_bounded{i}<α: Plain>(x: α): x == x {{ Refl() }}", some(i));
        let again = format!("import base;{}", (0..40).map(bounded).collect::<String>());
        // A theorem is used in the same way whether this walker proved it or not.
        // In `nearer`, the parameters of `close` get their values from the goal, and
        // then `h` can be turned round. In `near_by`, they give the goals their names.
        let uses = |i: usize| format!("{}
            theorem close{i}(a, b: Color, h: a == b): Near(a, b) {{ near(h) }}
            theorem nearer{i}(x, y: Color, h: x == y): Near(y, x) {{ close{i}(_, _, h) }}
            theorem near_by{i}(x, y: Color, f: Color -> x == y): Near(x, y) {{ apply close{i}; ?h := f(x); }}", some(i));
        let uses = format!("import base;{}", (0..40).map(uses).collect::<String>());
        let build = open(&dir, &[("base", base), ("client", &good)]).unwrap();
        build.with_client("client", |client| {
            let find = |crew: &Crew, source| {
                let _busy = crew.at_work();
                client.index.compile(crew, "client", &Unit::parse_in(source, client.index.slots)?, true)
            };
            let (one, mut many) = (Crew::new(1), Crew::new(8));
            many.eager = true;
            let refused = |crew| find(crew, &bad).err().expect("a wrong theorem").to_string();
            let first = refused(&one);
            assert!(first.contains("swap(color5)"), "{first}");
            for source in [&good, &again, &uses] {
                let (alone, alone_m) = find(&one, source)?;
                let alone_out = export_roots(&alone_m, &alone.roots)?;
                for _ in 0..20 {
                    let (found, found_m) = find(&many, source)?;
                    let found_out = export_roots(&found_m, &found.roots)?;
                    assert_eq!((&found_out, &found.layout, &found.delta), (&alone_out, &alone.layout, &alone.delta));
                    assert_eq!((&found.reads, &found.touched), (&alone.reads, &alone.touched));
                    assert_eq!(found.restarts, 0, "the walkers found different statements");
                    let found = refused(&many);
                    assert_eq!(found, first);
                }
            }
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// Each question to a client starts with what the ones before it have loaded. It gets
    /// the same answer as if it were the first, whichever these were.
    #[test]
    fn a_question_finds_what_it_finds_alone() {
        let dir = std::env::temp_dir().join(format!("k1-questions-{}", std::process::id()));
        let base = "fn three → Nat { 3 }
            fn six → Nat { three + three }
            inductive Color { Red, Blue }
            fn swap(x: Color) → Color { match x { Red => Blue, Blue => Red } }
            class Named<A> { name: A → Nat }
            instance Named<Color> { name := λ _ => six }
            theorem twice(x: Color): swap(swap(x)) == x { match x { Red => Refl(), Blue => Refl() } }";
        let questions = [
            "fn a → Nat { three }",
            "fn a → Nat { six }",
            "fn a → Nat { three + six } fn b → Color { swap(Red) }",
            "theorem a: three == six { Refl() }",
            "fn a → Nat { Red.name() }",
            "theorem a(x: Color): swap(swap(x)) == x { twice(x) }",
            "fn a → Nat { nothing }",
            "fn a → Nat { three }",
        ].map(|q| format!("import base; {q}"));
        let build = open(&dir, &[("base", base), ("client", "import base;")]).unwrap();
        let ask = |client: &Client<'_>, q: &str| client.compile(&client.unit(q).unwrap()).and_then(|(found, m)| Ok((export_roots(&m, &found.roots)?, found.layout))).map_err(|e| e.to_string());
        let alone = questions.each_ref().map(|q| build.with_client("client", |client| Ok(ask(client, q))).unwrap());
        assert_eq!(alone.each_ref().map(|found| found.is_ok()), [true, true, true, false, true, true, false, true]);
        for order in [[0, 1, 2, 3, 4, 5, 6, 7], [7, 6, 5, 4, 3, 2, 1, 0], [3, 6, 1, 5, 0, 4, 2, 7]] {
            build.with_client("client", |client| {
                let loaded = || client.kept.borrow().as_ref().map_or(0, |kept| kept.slots.iter().filter(|&&there| there).count());
                let mut before = 0;
                for i in order {
                    assert_eq!(ask(client, &questions[i]), alone[i], "{}", questions[i]);
                    assert!(loaded() >= before, "a question took away what was loaded");
                    before = loaded();
                }
                let all = before;
                for q in &questions { let _ = ask(client, q); }
                assert_eq!(loaded(), all, "a question that was asked before loads nothing");
                Ok(())
            }).unwrap();
        }
        fs::remove_dir_all(dir).unwrap();
    }

    /// Two imports have different instances for one type, so using the class is an
    /// error. A question before may have loaded just one of them, and that decides nothing.
    #[test]
    fn what_a_question_loaded_chooses_no_instance() {
        let dir = std::env::temp_dir().join(format!("k1-question-instances-{}", std::process::id()));
        let base = "inductive Color { Red, Blue } class Named<A> { name: A → Nat }";
        let one = "import base; inst fn named_one() → Named<Color> { Named { name: λ _ => 1 } }";
        let two = "import base; inst fn named_two() → Named<Color> { Named { name: λ _ => 2 } }";
        let imports = "import base; import one; import two;";
        let build = open(&dir, &[("base", base), ("one", one), ("two", two), ("client", imports)]).unwrap();
        let ask = |client: &Client<'_>, q: &str| client.compile(&client.unit(&format!("{imports} {q}")).unwrap()).and_then(|(found, m)| export_roots(&m, &found.roots)).map_err(|e| e.to_string());
        let used = "fn a → Nat { Red.name() }";
        let alone = build.with_client("client", |client| Ok(ask(client, used))).unwrap().unwrap_err();
        assert!(alone.contains("named_one") && alone.contains("named_two"), "{alone}");
        for first in ["named_one", "named_two"] {
            build.with_client("client", |client| {
                ask(client, &format!("fn a → Named<Color> {{ {first}() }}")).unwrap();
                assert_eq!(ask(client, used), Err(alone.clone()), "after {first}");
                Ok(())
            }).unwrap();
        }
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
        let build = open(&dir, &[("base", base), ("client", same)]).unwrap();
        build.with_client("client", |client| {
            let index = &client.index;
            let find = |index: &Index<'_>, source| {
                let crew = Crew::new(1);
                let _busy = crew.at_work();
                index.compile(&crew, "client", &Unit::parse_in(source, index.slots).unwrap(), true).err().map(|e| e.to_string())
            };
            assert_eq!(find(index, same), None);

            // `small` says `four = 3` where it is used, which isn't so.
            let mut mixed = Index::new(index.deps, index.slots, Arc::new(Slots::of(index.slots)), None, index.view)?;
            let ids = Arc::get_mut(&mut Arc::get_mut(&mut mixed.catalog).unwrap().ids).unwrap();
            let [three, four] = ["three", "four"].map(|name| Symbol::new("base", name));
            let (a, b) = (ids.get(&three).unwrap(), ids.get(&four).unwrap());
            ids.set(&three, b);
            ids.set(&four, a);
            let error = find(&mixed, "import base; theorem wrong: four = 3 { small }").unwrap();
            assert!(error.contains("`small` is not what was checked in `base`"), "{error}");
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// Even when two dependencies share the exact same kernel `FactRef` (two
    /// `axiom : Nat` declarations) and `VerifiedImport` is cached, swapping
    /// them MUST still fail `Contents::check`.
    #[test]
    fn verified_import_rejects_swapped_identical_axioms() {
        let dir = std::env::temp_dir().join(format!("k1-verified-axiom-swap-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let base = "axiom a: Nat;
            axiom b: Nat;
            theorem id_a: a = a { Refl() }";
        let ok_src = "import base; theorem ok: a = a { id_a }";
        let build = open(&dir, &[("base", base), ("client", ok_src)]).unwrap();
        build.with_client("client", |client| {
            let index = &client.index;
            let find = |index: &Index<'_>, source| {
                let crew = Crew::new(1);
                let _busy = crew.at_work();
                index.compile(&crew, "client", &Unit::parse_in(source, index.slots).unwrap(), true).err().map(|e| e.to_string())
            };
            // First check captures `VerifiedImport` for `base::id_a`.
            assert_eq!(find(index, ok_src), None);
            let base_seg = &build.modules["base"];
            let id_a_local = base_seg.declarations().iter().position(|s| s.name == "id_a").unwrap();
            assert!(base_seg.verified(id_a_local).get().is_some());

            // Swapping `a` and `b` keeps identical kernel FactRefs (`Axiom(Nat)`),
            // but content hashes differ, so `Contents::check` must still catch it.
            let mut mixed = Index::new(index.deps, index.slots, Arc::new(Slots::of(index.slots)), None, index.view)?;
            let ids = Arc::get_mut(&mut Arc::get_mut(&mut mixed.catalog).unwrap().ids).unwrap();
            let [a_sym, b_sym] = ["a", "b"].map(|name| Symbol::new("base", name));
            let (sa, sb) = (ids.get(&a_sym).unwrap(), ids.get(&b_sym).unwrap());
            ids.set(&a_sym, sb);
            ids.set(&b_sym, sa);
            let error = find(&mixed, "import base; theorem wrong: b = b { id_a }").unwrap();
            assert!(error.contains("`id_a` is not what was checked in `base`"), "{error}");
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// A demand restart builds a fresh module inside `within_start` and never
    /// checks the old `kept.module`. It must never poison `kept.compared` and
    /// let a later query skip `Contents::check`.
    #[test]
    fn client_restart_does_not_bypass_content_check() {
        let dir = std::env::temp_dir().join(format!("k1-client-restart-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let base = "fn three → Nat { 3 }
            fn four → Nat { 4 }
            theorem small: three = 3 { Refl() }
            inductive Hidden { mk }
            fn make → Hidden { Hidden::mk }
            theorem install_omega: 1 + 1 = 2 { by omega }
            fn Hidden::bump(h: Hidden) → Nat { match h { mk => 1 + 1 } }";
        let triggers_restart = "import base; fn f → Nat { make.bump() }";
        let build = open(&dir, &[("base", base), ("client", "import base;")]).unwrap();
        build.with_client("client", |client| {
            // Confirm `triggers_restart` really causes a demand restart on a clean client
            // (because `make.bump()` discovers `Hidden::bump`, which pulls in `#nat/0`).
            let unit = client.unit(triggers_restart)?;
            let found = client.go(&unit, &mut client.kept.borrow_mut())?;
            assert!(found.restarts >= 1, "expected a demand restart, got {}", found.restarts);

            // Build an uncompared module where `small` says `four = 3`, just as in
            // `imports_are_what_was_checked`, and place it in `kept` with `compared` unset.
            let mut mixed = Index::new(client.index.deps, client.index.slots, Arc::new(Slots::of(client.index.slots)), None, client.index.view)?;
            let ids = Arc::get_mut(&mut Arc::get_mut(&mut mixed.catalog).unwrap().ids).unwrap();
            let [three, four] = ["three", "four"].map(|name| Symbol::new("base", name));
            let (a, b) = (ids.get(&three).unwrap(), ids.get(&four).unwrap());
            ids.set(&three, b);
            ids.set(&four, a);
            let seed = client.unit("import base; theorem ok: three = 3 { small }")?;
            let start = mixed.start(seed.source, &seed.ast(), seed.rows.iter().map(|(n, ..)| n.as_str()), &[])?;
            let mut loaded = Loaded::new(&mixed, &start);
            let bad_module = loaded.begin("client", &start)?;
            let compared = vec![false; loaded.slots.len()];
            *client.kept.borrow_mut() = Some(Kept { start, module: bad_module, slots: loaded.slots, compared, begun: vec![] });

            // Previously, `Client::go` skipped `Contents::check` on `kept.module`, restarted
            // cleanly on `triggers_restart`, and poisoned `kept.compared = kept.slots`, letting
            // the follow-up `theorem wrong: four = 3 { small }` pass unchecked.
            let err = client.check(triggers_restart).unwrap_err().to_string();
            assert!(err.contains("`small` is not what was checked in `base`"), "{err}");
            assert!(client.check("import base; theorem wrong: four = 3 { small }").is_err());
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    /// `constructors_of` unfolds transparent, parameterized and dependent type aliases,
    /// handles qualified, mutual and local inductives, and rejects non-inductives.
    #[test]
    fn constructors_of_unfolds_aliases_and_resolves_families() {
        let dir = std::env::temp_dir().join(format!("k1-ctors-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let base = "inductive Color { Red, Blue }
            fn Shade → Sort { Color }
            fn decoy_a → Nat { 0 }
            fn decoy_b → Nat { 1 }
            inductive Boxed<A> { Absent, Present(x: A) }
            fn Wrap(A: Sort) → Sort { Boxed<A> }
            fn wrong_a → Nat { 2 }
            fn wrong_b → Nat { 3 }
            namespace Ns { inductive Kind { Alpha, Beta, Gamma } }
            fn NsAlias → Sort { Ns::Kind }
            fn stray → Nat { 4 }
            mutual {
                inductive Even { ez, es(n: Odd) }
                inductive Odd { os(n: Even) }
            }
            fn Dep(n: Nat) → Sort { Color }
            coinductive Stream { head: Nat, tail: Stream }";
        let build = open(&dir, &[("base", base), ("client", "import base;")]).unwrap();
        build.with_client("client", |client| {
            let source = "import base;
                fn direct → Color { Red }
                fn alias → Shade { Red }
                fn param → Wrap(Nat) { Present(0) }
                fn qualified → NsAlias { Ns::Kind::Alpha }
                fn mutual_a → Even { ez }
                fn mutual_b → Odd { os(ez) }
                fn dependent(n: Nat) → Dep(n) { Blue }
                fn not_ind → Nat { 0 }
                fn coind → Stream { corec Stream 0 { head => λ (s: Nat) => s, tail => λ (s: Nat) => s } }
                inductive Local { One, Two }
                fn LocalAlias → Sort { Local }
                fn local_decoy → Nat { 5 }
                fn local_use → LocalAlias { One }";
            let elab = client.elaborate(source)?;
            let ty_of = |name: &str| {
                let i = elab.rows.iter().position(|r| r.0 == name).unwrap();
                let (Decl::Def { ty, .. }, _) = &elab.output[i] else { panic!("expected def {name}") };
                ty.clone()
            };
            let strs = |xs: &[&str]| Some(xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>());
            assert_ne!(ty_of("alias"), ty_of("direct"));
            assert_eq!(elab.constructors_of(&ty_of("direct")), strs(&["Red", "Blue"]));
            assert_eq!(elab.constructors_of(&ty_of("alias")), strs(&["Red", "Blue"]));
            assert_eq!(elab.constructors_of(&ty_of("param")), strs(&["Absent", "Present"]));
            assert_eq!(elab.constructors_of(&ty_of("qualified")), strs(&["Alpha", "Beta", "Gamma"]));
            assert_eq!(elab.constructors_of(&ty_of("mutual_a")), strs(&["ez", "es"]));
            assert_eq!(elab.constructors_of(&ty_of("mutual_b")), strs(&["os"]));
            let dep_ty = ty_of("dependent");
            let Node::Pi(dom, body) = &*dep_ty else { panic!("expected Pi") };
            assert_eq!(elab.constructors_of_in(std::slice::from_ref(dom), body), strs(&["Red", "Blue"]));
            assert_eq!(elab.constructors_of(&ty_of("local_use")), strs(&["One", "Two"]));
            assert_eq!(elab.constructors_of(&ty_of("not_ind")), None);
            assert_eq!(elab.constructors_of(&ty_of("coind")), None);
            // A constructor itself is not a type family.
            let red = elab.body(elab.rows.iter().position(|r| r.0 == "direct").unwrap()).unwrap();
            assert_eq!(elab.constructors_of(red), None);
            Ok(())
        }).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn opened_extend_reuses_base_and_matches_open_files() {
        let dir = std::env::temp_dir().join(format!("k1-extend-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let src = |name: &str, text: &str, imports: &[&str]| files::Source {
            path: PathBuf::from(name),
            text: text.into(),
            name: name.into(),
            imports: imports.iter().map(|s| (*s).into()).collect(),
            library: false,
            entry: false,
            refused: vec![],
            ..Default::default()
        };
        let base_files = [
            src("a", "fn two → Nat { 2 }", &[]),
            src("b", "import a; fn four → Nat { two + two }", &["a"]),
        ];
        let extra1 = [
            src("u1", "import b; fn eight → Nat { four + four }", &["b"]),
            src("q", "import b; import u1;", &["b", "u1"]),
        ];
        let extra2 = [
            src("u2", "import a; fn six → Nat { two + two + two }", &["a"]),
            src("q", "import b; import u2;", &["b", "u2"]),
        ];
        let base = open_files(&dir, &base_files).unwrap();
        let ext1 = base.extend(&dir, &extra1).unwrap();
        assert!(ext1.build.modules["q"].prepared_index.get().is_some());
        ext1.with_client("q", |client| {
            let elab = client.elaborate("import b; import u1; theorem ok: eight + four == 12 { Refl() }")?;
            assert!(elab.find("ok").is_some());
            Ok(())
        }).unwrap();
        // Warm settled reopen keeps `visible_cell` unmaterialized until `with_client` needs it,
        // and caches `prepared_index` across repeated `with_client` calls.
        let warm_base = open_files(&dir, &base_files).unwrap();
        assert!(!warm_base.build.modules["b"].has_visible());
        warm_base.with_client("b", |client| {
            assert_eq!(client.check("import a; theorem t: two == 2 { Refl() }")?, 1);
            Ok(())
        }).unwrap();
        assert!(warm_base.build.modules["b"].prepared_index.get().is_some());
        // Extending again with different virtual modules reuses `base` without re-opening `a`/`b`.
        let ext2 = base.extend(&dir, &extra2).unwrap();
        ext2.with_client("q", |client| {
            let elab = client.elaborate("import b; import u2; theorem ok: six + four == 10 { Refl() }")?;
            assert!(elab.find("ok").is_some());
            Ok(())
        }).unwrap();
        // Failing extra module reports its failure cleanly without corrupting `base`.
        let bad = [src("u_bad", "import a; fn oops → Nat { missing_name }", &["a"])];
        let err = base.extend(&dir, &bad).err().expect("expected error");
        let found = failures(err).unwrap();
        assert_eq!(found.failed_files(), ["u_bad"]);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn scan_source_resources_matches_option_b_and_ignores_false_positives() {
        for pos_linear in [
            "linear struct Handle { fd: Nat }",
            "priv linear inductive Slot { Full, Empty }",
            "mutual {\n  // line comment\n  linear inductive Left { l }\n}",
        ] {
            assert_eq!(scan_source_resources(pos_linear, true, true), (true, false), "{pos_linear}");
        }
        for neg_linear in [
            "// linear struct Handle { fd: Nat }\nstruct Plain { x: Nat }",
            "fn f() -> Str { \"linear struct Handle\" }",
            "fn linear(x: Nat) -> Nat { x }",
        ] {
            assert_eq!(scan_source_resources(neg_linear, true, true), (false, false), "{neg_linear}");
        }
        for pos_res in [
            "fn touch(x: &mut steady Buf) -> Unit { () }",
            "fn release(g: unpin Guard) -> Unit { () }",
            "fn passthrough(h: forward Handle) -> forward(h) Handle { h }",
            "fn join(p: &mut Pool, c: merge(p) Child) -> Unit { () }",
            "fn carve(p: &mut Pool) -> split(p) Child { todo }",
            "fn lock(p: &mut Pool) → pin(p) Guard { todo }",
        ] {
            assert_eq!(scan_source_resources(pos_res, true, true), (false, true), "{pos_res}");
        }
        for neg_res in [
            "fn spine(mapping: Nat, opinion: Nat) -> Nat { spine(mapping, opinion) }",
            "import std::list::split;\nfn merge(pin: Nat, forward: Nat, steady: Nat, unpin: Nat) -> Nat { split(pin) }",
            "// fn lock(p: &mut steady Pool) -> pin(p) Guard\nfn quote(c: Char) -> Str { if c == '\"' { f\"-> split(p) {opinion}\" } else { \"x: merge(p) T\" } }",
        ] {
            assert_eq!(scan_source_resources(neg_res, true, true), (false, false), "{neg_res}");
        }
    }
}

