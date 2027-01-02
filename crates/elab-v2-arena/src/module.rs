use super::*;

pub struct Module {
    pub(crate) grind: tactics::grind::Index,
    pub(crate) registrations: registrations::Entries,
    pub(crate) producers: hooks::Producers,
    // Imported slots that were filled after later ones, in that order.
    pub(crate) late: Vec<u32>,
    pub(crate) derivations: derive_wire::Prefix,
    /// The type that `generate show` writes an instance for right now.
    pub(crate) generating: Option<u32>,
    pub(crate) tactics: Option<Box<omega::State>>,
    pub(crate) guesses: std::cell::RefCell<guess::Guesses>,
    /// The classes that say how a term is read, taken apart.
    pub(crate) ways: std::cell::RefCell<HashMap<u32, std::sync::Arc<tactics::reading::Ways>>>,
    pub(crate) intern: bool,
    pub(crate) auto_intern: bool,
    pub(crate) scratch: Option<Box<Scratch>>,
    // The solver evaluates in this while the module is borrowed. That leaves
    // it exactly as it was.
    pub(crate) db: std::cell::RefCell<k1_arena::Arena>,
    pub(crate) nat: k1_arena::ExprId,
    pub(crate) vars: [k1_arena::ExprId; 8],
    pub(crate) arities: HashMap<u32, u16>,
    pub(crate) bars: bars::Known,
    pub(crate) names: Names,
    /// The loops in functions, and their equations.
    pub(crate) loops: heather_k1::hash::HashSet<u32>,
    pub(crate) scope: String,
    pub(crate) defaults: HashMap<u32, Vec<defaults::DefaultArg>>,
    /// The functions and fields that take something as `&mut`.
    pub(crate) lends: HashMap<u32, Lends>,
    /// Option B resource signature modes declared on functions and extern fns.
    pub(crate) resource_sigs: HashMap<u32, ResourceSig>,
    /// How to call each function that has a declaration in a source.
    pub(crate) called: HashMap<u32, Called>,
    pub(crate) warnings: std::cell::RefCell<Vec<Warning>>,
    /// The equation of each function that a measure defines.
    pub(crate) equations: HashMap<u32, u32>,
    // Sorted (first constructor, family) ranges for named calls.
    pub(crate) constructors: Vec<(u32, u32)>,
    pub(crate) modes: HashMap<u32, std::sync::Arc<[Parameter]>>,
    pub(crate) count: usize,
    pub(crate) definitions: Vec<Option<k1_arena::ExprId>>,
    pub(crate) families: HashMap<u32, Family>,
    pub(crate) has_parents: bool,
    pub(crate) recursors: HashMap<u32, u32>,
    /// The recursor of `Acc`, on which `decreases` rests. It is no family here,
    /// so only the kernel computes it.
    pub(crate) along_measures: Option<u32>,
    pub(crate) observations: HashMap<u32, (u32, bool)>,
    /// Record projections marked `prop` (relation fields whose applied values are propositions).
    pub(crate) prop_projections: heather_k1::hash::HashSet<u32>,
    pub(crate) instances: Trie,
    pub(crate) imported_head_keys: HashMap<u32, CachedHeadKeys>,
    pub(crate) imported_parent_keys: HashMap<u32, CachedParentKeys>,
    pub(crate) delta: RegistryDelta,
    pub(crate) reads: std::cell::RefCell<RegistryReads>,
    pub(crate) head_names: std::cell::RefCell<HashMap<u32, String>>,
    pub(crate) links: HashMap<String, (u32, String)>,
    // Operators that the module being replayed knows nothing of.
    pub(crate) unlinked: Vec<String>,
    // Classes that declare operators, and functions with a symbol.
    pub(crate) operator_classes: Vec<u32>,
    pub(crate) notations: Vec<(&'static str, u32)>,
    /// Those of both that a replayed module doesn't know, and instances.
    pub(crate) unknown: heather_k1::hash::HashSet<u32>,
    /// What is declared as `priv`. See [Module::knows].
    pub(crate) private: heather_k1::hash::HashSet<u32>,
    /// Mirror of `db` where local `interface fn`s are sealed as `Axiom`s, so
    /// exported signatures and transparent definitions cannot depend on their bodies.
    pub(crate) sealed_db: Option<std::cell::RefCell<k1_arena::Arena>>,
    pub(crate) sealed_late: std::cell::Cell<usize>,
    pub(crate) interface_defs: Vec<(u32, k1_arena::ExprId)>,
    pub(crate) sealed_mode: std::cell::Cell<bool>,
    // Compare types the kernel would otherwise compare, to locate a rejection.
    pub(crate) explaining: bool,
    /// Emit stderr warnings when declarations exceed the unary-Nat reduction budget.
    pub warn_unary: bool,
    // Format type mismatches and kernel rejections even with imports on demand.
    pub(crate) format_on_demand: bool,
    /// Whether an error left that out. See [Self::told_less].
    pub(crate) told_less: std::cell::Cell<bool>,
    /// What isn't there because its declaration failed. See [Self::leave_out].
    pub(crate) missing: missing::Missing,
    /// The holes found so far, if someone wants all of them. See [Self::list_holes].
    pub(crate) holes: Option<std::cell::RefCell<Vec<Error>>>,
    // Record on-demand editor info (goals, types, block scopes, symbols). Off by default.
    pub(crate) record_info: bool,
    // Also record formatted types/goals/scopes (needed by LSP hover/goals and `--to-method`;
    // skipped in symbols-only mode for fast `find-usages`/`rename`).
    pub(crate) record_types: bool,
    pub(crate) info: std::cell::RefCell<Vec<InfoItem>>,
    pub(crate) stop: Option<Stop>,
    pub(crate) steps: u64,
    /// Whether the type expected of a call fills holes before its arguments
    /// are checked. See [Self::retry_forward].
    pub(crate) forward: std::cell::Cell<bool>,
    /// Whether a hole was filled by taking the arguments of two calls as equal,
    /// and whether that is allowed. See [Self::retry_certain].
    pub(crate) presumed: std::cell::Cell<bool>,
    /// Whether a default ran a tactic, which the source here doesn't mention.
    pub(crate) asked: std::cell::Cell<bool>,
    pub(crate) certain: std::cell::Cell<bool>,
    /// Whether another try is for the statement too. See [Self::stating].
    pub(crate) restate: bool,
    /// How the declaration that is being made calls itself, if not in the arms
    /// of a `match` that is its whole body.
    pub(crate) plan: Option<recursion::Plan>,
    /// Look whether a measure works, and declare nothing.
    pub(crate) dry: bool,
    /// What is guessed about the loops of this declaration. See [Self::retry_kept].
    pub(crate) kept: std::cell::RefCell<kept::Found>,
    /// A refusal that belongs where the source of a function is, and the
    /// expressions of the function that is looked at for that.
    pub(crate) blamed: std::cell::RefCell<Option<blame::Blamed>>,
    /// What `read` says about code that could have been better.
    pub(crate) remarks: std::cell::RefCell<Vec<String>>,
    pub(crate) written: std::cell::RefCell<Option<blame::Written>>,
}
impl Default for Module {
    fn default() -> Self {
        // Generated signatures are mostly unique. Avoid indexing and logging
        // their nodes twice (kernel scratch, then signature promotion).
        Self { auto_intern: true, ..Self::with_interning(false) }
    }
}
impl Module {
    /// Select sharing before any caller can retain arena IDs. For long
    /// computations, sharing also bounds conversion work in the kernel.
    pub fn with_interning(intern: bool) -> Self {
        let mut db = k1_arena::Arena::new(intern);
        for i in 0..2 {
            db.intern_level(&k::LevelExpr::constant(i)).unwrap();
        }
        Self {
            grind: Default::default(),
            late: vec![],
            scratch: None,
            registrations: Default::default(),
            producers: Default::default(),
            tactics: None,
            guesses: Default::default(),
            ways: Default::default(),
            intern,
            auto_intern: false,
            // A de Bruijn index is syntax. Its type is still checked in
            // the current context, even when the node itself is shared.
            vars: std::array::from_fn(|i| db.var(i as u32).unwrap()),
            nat: db.make(k1_arena::Tag::Nat, &[]).unwrap(),
            arities: HashMap::default(),
            bars: Default::default(),
            db: db.into(),
            names: Names::default(),
            loops: Default::default(),
            scope: String::new(),
            defaults: HashMap::default(),
            lends: HashMap::default(),
            resource_sigs: HashMap::default(),
            called: HashMap::default(),
            warnings: Default::default(),
            equations: HashMap::default(),
            constructors: vec![],
            modes: HashMap::default(),
            count: 0,
            definitions: vec![],
            families: HashMap::default(),
            has_parents: false,
            recursors: HashMap::default(),
            along_measures: None,
            observations: HashMap::default(),
            prop_projections: Default::default(),
            instances: Trie::default(),
            imported_head_keys: Default::default(),
            imported_parent_keys: Default::default(),
            derivations: Default::default(),
            generating: None,
            delta: RegistryDelta::default(),
            reads: Default::default(),
            head_names: Default::default(),
            links: HashMap::default(),
            unlinked: vec![],
            operator_classes: vec![],
            notations: vec![],
            unknown: Default::default(),
            private: Default::default(),
            sealed_db: None,
            sealed_late: std::cell::Cell::new(0),
            interface_defs: vec![],
            sealed_mode: std::cell::Cell::new(false),
            explaining: false,
            warn_unary: true,
            format_on_demand: false,
            told_less: Default::default(),
            missing: Default::default(),
            holes: None,
            record_info: false,
            record_types: false,
            info: Default::default(),
            stop: None,
            steps: 0,
            forward: Default::default(),
            presumed: std::cell::Cell::new(false),
            asked: std::cell::Cell::new(false),
            certain: Default::default(),
            restate: false,
            plan: None,
            dry: false,
            kept: Default::default(),
            blamed: Default::default(),
            remarks: Default::default(),
            written: Default::default(),
        }
    }
}
impl Module {
    pub fn modifier<'a>(ast: &'a s::Ast<'_>, id: s::DeclId) -> Option<&'a str> {
        ast.modifier(id)
    }

    pub fn is_test(ast: &s::Ast<'_>, id: s::DeclId) -> bool {
        ast.is_test(id)
    }

    /// Run an elaboration step on a disposable copy of this module, merging
    /// back diagnostics, info, holes, warnings, demand, and step counters
    /// without publishing any declarations or tactic preludes.
    pub(crate) fn run_isolated(&mut self, run: impl FnOnce(&mut Self) -> Result<()>) -> Result<()> {
        let mut sandbox = self.copy();
        sandbox.holes = self.holes.is_some().then(Default::default);
        sandbox.record_info = self.record_info;
        sandbox.record_types = self.record_types;
        sandbox.stop = self.stop.clone();
        let result = run(&mut sandbox);
        self.told_less.set(self.told_less.get() || sandbox.told_less.get());
        self.asked.set(self.asked.get() || sandbox.asked.get());
        if let (Some(dst), Some(src)) = (&mut self.holes, sandbox.holes) {
            dst.get_mut().extend(src.into_inner());
        }
        self.info.get_mut().extend(sandbox.info.into_inner());
        self.warnings.get_mut().extend(sandbox.warnings.into_inner());
        self.remarks.get_mut().extend(sandbox.remarks.into_inner());
        let reads = sandbox.reads.into_inner();
        self.reads.get_mut().classes.extend(reads.classes);
        self.reads.get_mut().tables.extend(reads.tables);
        self.missing.merge_met(sandbox.missing);
        if let (Some(dst), Some(src)) = (&mut self.names.demand, sandbox.names.demand) {
            dst.merge(src);
        }
        self.steps = sandbox.steps;
        self.db.get_mut().steps = sandbox.db.get_mut().steps;
        result
    }

    /// The same as [Self::extend_with] for syntax that can change on the way. It
    /// is as before afterwards. Use this to elaborate a file one declaration at
    /// a time: the others copy the file if a declaration in it has class bounds.
    pub fn extend_in_place(&mut self, ast: &mut s::Ast<'_>, accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        let mut tree = Cow::Owned(std::mem::take(ast));
        let result = self.extend_tree(&mut tree, accept);
        *ast = tree.into_owned();
        result
    }

    /// Make what comes next run out of steps as soon as this asks for it.
    pub fn stop_when(&mut self, stop: Option<Stop>) { self.stop = stop; }

    pub fn set_format_on_demand(&mut self, on: bool) { self.format_on_demand = on; }

    /// Whether an error since the last call said less than it can with
    /// [Self::set_format_on_demand]. Most errors with imports on demand only
    /// mean that one is missing, and formatting them takes long.
    pub fn told_less(&self) -> bool { self.told_less.take() }

    pub(crate) fn tells_all(&self) -> bool {
        let all = !self.on_demand() || self.format_on_demand;
        if !all { self.told_less.set(true) }
        all
    }

    /// Go on after a hole, as if a value was there, and keep what it says. A
    /// declaration with a hole still fails.
    pub fn list_holes(&mut self, on: bool) { self.holes = on.then(Default::default); }

    /// The holes since the last call, each once.
    pub fn take_holes(&mut self) -> Vec<Error> {
        let mut found: Vec<Error> = vec![];
        // A declaration can be tried in several ways. The last one knows most.
        for e in self.holes.as_mut().map(|h| std::mem::take(h.get_mut())).unwrap_or_default().into_iter().rev() {
            if !found.iter().any(|old| old.span == e.span) { found.push(e) }
        }
        found
    }

    pub fn set_recording_info(&mut self, on: bool) {
        self.record_info = on;
        self.record_types = on;
        self.info.get_mut().clear();
    }

    /// Record only symbol resolution facts (`Global`, `Member`, `LocalDef`, `LocalRef`),
    /// skipping type/goal/scope pretty-printing for fast workspace `find-usages`/`rename`.
    pub fn set_recording_symbols(&mut self, on: bool) {
        self.record_info = on;
        self.record_types = false;
        self.info.get_mut().clear();
    }

    pub fn take_info(&mut self) -> Vec<InfoItem> {
        std::mem::take(self.info.get_mut())
    }

    pub(crate) fn push_info_item(&self, item: InfoItem) {
        self.info.borrow_mut().push(item);
    }

    pub(crate) fn extend_info(&self, items: Vec<InfoItem>) {
        self.info.borrow_mut().extend(items);
    }

    pub fn arena(&self) -> std::cell::Ref<'_, k1_arena::Arena> {
        self.db.borrow()
    }
    /// What a declaration computes to, as far as its outermost constructor.
    pub fn evaluate(&mut self, id: u32, fuel: &mut k::Fuel) -> k::Result<k::Expr> {
        let universes = self.arity(id);
        self.db.get_mut().evaluate(universes, &[], &k::Node::Const(id, vec![]).expr(), fuel)
    }
    pub fn len(&self) -> usize {
        self.count
    }
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }
    /// Steps that elaboration and the kernel took so far. They are the same on
    /// every machine. Tactics that work outside the solver aren't counted.
    pub fn steps(&self) -> (u64, u64) { (self.steps, self.db.borrow().steps) }
    /// Optional reference representation for differential tests.
    pub fn reference(&self, term: CheckedTerm) -> k::Decl {
        self.reference_input(&Checked::Term(term), term.univ_params).expect("checked root")
    }
    pub(crate) fn arity(&self, id: u32) -> u16 {
        self.arities.get(&id).copied().unwrap_or(0)
    }
    pub(crate) fn record_params(&mut self, ids: std::ops::Range<u32>, n: u16) {
        if n != 0 { self.arities.extend(ids.map(|i| (i, n))); }
    }
    pub(crate) fn register(&mut self, name: &str, id: u32, modes: impl Into<std::sync::Arc<[Parameter]>>) {
        let modes = modes.into();
        self.names.insert(name, id);
        if !modes.is_empty() {
            self.modes.insert(id, modes);
        }
    }
    #[inline]
    pub(crate) fn modes_of(&self, id: u32) -> &[Parameter] {
        self.modes.get(&id).map_or(&[], std::sync::Arc::as_ref)
    }
    pub fn extend(&mut self, ast: &s::Ast<'_>) -> std::result::Result<(), Error> {
        self.extend_with(ast, drop)
    }
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        let mut ast = Cow::Borrowed(ast);
        if ast.has_sections() { ast.to_mut().splice_sections(); }
        if let Some((span, message)) = ast.unread().into_iter().next() { return Err(Error { span, message, .."unread form".into() }) }
        self.extend_tree(&mut ast, accept)
    }

    pub(crate) fn extend_tree(&mut self, ast: &mut Cow<'_, s::Ast<'_>>, mut accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        if let Some(e) = ast.errors.first() {
            return Err(Error { span: e.span, .."parse error".into() });
        }
        if ast.has_sections() { ast.to_mut().splice_sections(); }
        if ast.has_rules() { ast.to_mut().add_rules(); }
        // Reuse small working sets across incremental edits and namespace
        // boundaries. No scratch ID is visible after the next reset.
        self.grind.begin(ast, self.count);
        let roots = ast.roots.clone();
        let mut scratch = self.scratch.take().unwrap_or_default();
        scratch.arena.levels.stop = self.stop.clone();
        // A file can introduce prerequisites before its first omega proof.
        // Stage their IDs too: switching arenas after publication is unsafe.
        if self.auto_intern && self.is_empty()
            && ((ast.symbols.contains(&"omega")
                && omega::requested(ast, Span { start: 0, end: u32::MAX }).omega)
                || decreases::has_decreases(ast))
        {
            let mut candidate = Self::with_interning(true);
            candidate.grind.begin(ast, 0);
            candidate.producers.clone_from(&self.producers);
            candidate.names.clone_from(&self.names);
            candidate.scope.clone_from(&self.scope);
            candidate.record_info = self.record_info;
            candidate.record_types = self.record_types;
            candidate.holes = self.holes.is_some().then(Default::default);
            candidate.stop = self.stop.clone();
            candidate.format_on_demand = self.format_on_demand;
            candidate.dry = self.dry;
            candidate.explaining = self.explaining;
            candidate.missing = self.missing.clone();
            let mut staged = vec![];
            let result = candidate.items(ast, &roots, &mut |d| staged.push(d), &mut scratch);
            self.steps += scratch.arena.levels.take_steps();
            candidate.steps = self.steps;
            if candidate.tactics.as_ref().is_some_and(|state| state.omega.is_some() || state.decreases.is_some()) {
                let prev_told = self.told_less.get();
                let prev_holes = self.holes.take().map(std::cell::RefCell::into_inner);
                let prev_info = std::mem::take(self.info.get_mut());
                let prev_warnings = std::mem::take(self.warnings.get_mut());
                let prev_remarks = std::mem::take(self.remarks.get_mut());
                *self = candidate;
                self.told_less.set(self.told_less.get() || prev_told);
                if let (Some(dst), Some(mut src)) = (&mut self.holes, prev_holes) {
                    src.extend(std::mem::take(dst.get_mut()));
                    *dst.get_mut() = src;
                }
                if !prev_info.is_empty() {
                    let mut all = prev_info;
                    all.extend(std::mem::take(self.info.get_mut()));
                    *self.info.get_mut() = all;
                }
                if !prev_warnings.is_empty() {
                    let mut all = prev_warnings;
                    all.extend(std::mem::take(self.warnings.get_mut()));
                    *self.warnings.get_mut() = all;
                }
                if result.is_err() || self.lacks_import() {
                    *self.remarks.get_mut() = prev_remarks;
                } else if !prev_remarks.is_empty() {
                    let mut all = prev_remarks;
                    all.extend(std::mem::take(self.remarks.get_mut()));
                    *self.remarks.get_mut() = all;
                }
                if scratch.arena.small() && scratch.memo.capacity() <= 1024 && scratch.children.capacity() <= 1024 {
                    self.scratch = Some(scratch);
                }
                staged.into_iter().for_each(accept);
                return result.map_err(|e| *e);
            }
            if staged.is_empty() {
                let lacks = candidate.lacks_import();
                self.told_less.set(self.told_less.get() || candidate.told_less.get());
                self.asked.set(self.asked.get() || candidate.asked.get());
                if let (Some(dst), Some(src)) = (&mut self.holes, candidate.holes) { dst.get_mut().extend(src.into_inner()); }
                self.info.get_mut().extend(candidate.info.into_inner());
                self.warnings.get_mut().extend(candidate.warnings.into_inner());
                if result.is_ok() && !lacks {
                    self.remarks.get_mut().extend(candidate.remarks.into_inner());
                }
                let reads = candidate.reads.into_inner();
                self.reads.get_mut().classes.extend(reads.classes);
                self.reads.get_mut().tables.extend(reads.tables);
                self.missing = candidate.missing;
                self.names = candidate.names;
                if scratch.arena.small() && scratch.memo.capacity() <= 1024 && scratch.children.capacity() <= 1024 {
                    self.scratch = Some(scratch);
                }
                return result.map_err(|e| *e);
            }
            // Rebuild any accepted prefix in the original arena on failure.
        }
        let _phase = trace::phase("elaborate");
        let result = self.items(ast, &roots, &mut accept, &mut scratch);
        self.steps += scratch.arena.levels.take_steps();
        if scratch.arena.small() && scratch.memo.capacity() <= 1024 && scratch.children.capacity() <= 1024 {
            self.scratch = Some(scratch);
        }
        result.map_err(|e| *e)
    }

    /// Header prefixes are keyed by occurrence, including the source span.
    pub fn qualifier<'a>(ast: &'a s::Ast<'_>, id: s::DeclId) -> &'a [s::Name] {
        let h = match &ast[id].kind.item {
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
            | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => h,
            _ => return &[],
        };
        ast.syntax.iter().find_map(|s| match s {
            s::Surface::Qualifier(n, path) if *n == h.name => Some(path.as_slice()),
            _ => None,
        }).unwrap_or_default()
    }

    /// Report the definitions that the kernel opened since the last call.
    pub(crate) fn count_opened(&self, doing: &'static str) {
        if !trace::watched() { return }
        let Some(found) = k1_arena::tally::take() else { return };
        // The arithmetic that tactics install has no names.
        let made = |id| match self.entry(id) {
            Ok(k::Decl::Def { ty, univ_params, .. }) => format!("#{id} made by a tactic: {}", self.kernel_term(&ty, univ_params, None, vec![], None)),
            _ => format!("#{id}"),
        };
        let name = |id| self.display_name(id).unwrap_or_else(|| match self.arith_op(id) {
            Some(op) => format!("#{id} made by a tactic: {op}"),
            None => made(id),
        });
        trace::opened(doing, found.steps, found.opened.iter().map(|(&id, &k1_arena::tally::Cost { times, steps, time })| (name(id), trace::Opened { times, steps, time })));
    }

    /// What to call a declaration in a list of costs.
    pub(crate) fn title(&self, ast: &s::Ast<'_>, root: s::DeclId) -> String {
        let named = |h: &s::Header| format!("{}{}", self.scope, ast[h.name.kind]);
        match &ast[root].kind.item {
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
            | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => named(h),
            Item::Mutual(ids) => ids.first().map_or_else(String::new, |&id| self.title(ast, id)),
            _ => "(other)".into(),
        }
    }

    pub(crate) fn items(
        &mut self, ast: &mut Cow<'_, s::Ast<'_>>, roots: &[s::DeclId],
        accept: &mut dyn FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        if roots.len() > 1 {
            self.names.reserve(roots.len());
        }
        let mut published = Vec::new();
        for &root in roots {
            let start = self.scope.len();
            if let Item::Namespace(n, children) = &ast[root].kind.item {
                self.scope.push_str(ast[n.kind]);
                self.scope.push_str("::");
                let children = children.clone();
                let result = self.items(ast, &children, accept, scratch);
                self.scope.truncate(start);
                result.map_err(|e| e.at(ast[root].span))?;
                continue
            }
            let mut emit = |d: Checked| {
                published.push(d.clone());
                accept(d)
            };
            for n in Self::qualifier(ast, root) {
                self.scope.push_str(ast[n.kind]);
                self.scope.push_str("::");
            }
            self.guesses.get_mut().clear();
            self.presumed.set(false);
            self.asked.set(false);
            self.plan = None;
            let expansion = match self.expand_bounds(ast, root) {
                Ok(expansion) => expansion,
                Err(e) => { self.scope.truncate(start); return Err(e) }
            };
            let first = self.count as u32;
            let has_interface = Self::has_interface_fn(ast, root);
            if has_interface && self.sealed_db.is_none() {
                self.sealed_db = Some(self.db.borrow().copy().into());
                self.sealed_late.set(self.late.len());
            }
            let seal_body = !self.interface_defs.is_empty()
                && !matches!(ast[root].kind.item, Item::Theorem(..))
                && !has_interface;
            if seal_body {
                for &(id, _) in &self.interface_defs {
                    if let Some(slot) = self.definitions.get_mut(id as usize) { *slot = None; }
                }
                self.sealed_mode.set(true);
            }
            let outer = trace::watched();
            let mut timed = trace::declaration(|| self.title(ast, root));
            let steps = (scratch.arena.levels.steps(), self.db.get_mut().steps);
            let before_unary = self.db.get_mut().unary_nat_steps;
            self.db.get_mut().unary_nat_max_lit = 0;
            let _ = tactics::facts::take_tactic_unary_trips();
            let watched = !outer && trace::watched();
            if watched { k1_arena::tally::start() }
            let result = if Self::is_test(ast, root)
                && (decreases::measure_for(ast, root).is_some() || ast.needs_measure(root).is_some())
            {
                self.run_isolated(|m| m.elaborate(ast, root, &mut |_| {}, scratch))
            } else {
                self.elaborate(ast, root, &mut emit, scratch)
            };
            if watched { self.count_opened("other"); k1_arena::tally::stop() }
            if seal_body {
                for &(id, body) in &self.interface_defs {
                    if let Some(slot) = self.definitions.get_mut(id as usize) { *slot = Some(body); }
                }
                self.sealed_mode.set(false);
            }
            let db_mut = self.db.get_mut();
            let unary_steps = db_mut.unary_nat_steps.saturating_sub(before_unary);
            let unary_max = db_mut.unary_nat_max_lit;
            let tactic_trips = tactics::facts::take_tactic_unary_trips();
            timed.steps(scratch.arena.levels.steps() - steps.0, db_mut.steps.saturating_sub(steps.1));
            if Self::modifier(ast, root) == Some("priv") { self.private.extend(first..self.count as u32); }
            let result = result
                .and_then(|()| {
                    let title = self.title(ast, root);
                    tactics::facts::check_unary_nat_budget(&title, unary_steps, unary_max, tactic_trips, self.warn_unary)
                })
                .and_then(|()| self.mark_spec(ast, root))
                .and_then(|()| self.check_sealed(ast, root, first))
                .and_then(|()| self.check_private_in_public(ast, root, first));
            self.scope.truncate(start);
            expansion.undo(ast);
            result.map_err(|e| self.blame(ast, e).at(ast[root].span))?;
            self.derivations.append(first, &mut published);
        }
        Ok(())
    }

    /// Elaborate a declaration, in the usual way and then in others.
    pub(crate) fn elaborated(&mut self, ast: &s::Ast<'_>, root: s::DeclId, accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        let started = if let Err(e) = self.fresh_parts(ast, root) { Err(e) } else if self.begins_with_tactics(ast, root) { Err(hooks::SYNC.into()) } else { self.item(ast, root, accept, scratch) };
        let result = started
            .or_else(|e| if self.lacks_import() { Err(e) } else { self.retry_tactics(ast, root, accept, scratch, e) })
            .or_else(|e| {
                if self.cant_read(&e) || self.lacks_import() { return Err(e) }
                let hit_fuel = e.message == "fuel";
                let res = self.retry_forward(ast, root, accept, scratch, e);
                if hit_fuel && res.is_ok() { self.note_fuel_retry(ast, root, "forward"); }
                res
            })
            .or_else(|e| {
                if self.cant_read(&e) || self.lacks_import() { return Err(e) }
                let hit_fuel = e.message == "fuel";
                let res = self.retry_certain(ast, root, accept, scratch, e);
                if hit_fuel && res.is_ok() { self.note_fuel_retry(ast, root, "certain"); }
                res
            })
            .or_else(|e| if self.cant_read(&e) || self.lacks_import() { Err(e) } else { self.retry_kept(ast, root, accept, scratch, e) })
            .or_else(|e| if self.lacks_import() { Err(e) } else { self.explain(ast, root, accept, scratch, e) });
        self.forget_kept();
        result
    }

    #[cold]
    fn note_fuel_retry(&self, ast: &s::Ast<'_>, root: s::DeclId, via: &str) {
        static WARN_BURN: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let title = self.title(ast, root);
        let _phase = trace::phase_of("elab fuel retry", &title);
        if *WARN_BURN.get_or_init(|| {
            std::env::var("HEATHER_WARN_BURN").ok().is_some_and(|s| matches!(s.as_str(), "1" | "true" | "yes"))
        }) {
            eprintln!("warning: silent elaborator fuel burn in `{title}` (first pass hit `fuel`, succeeded via retry_{via})");
        }
    }

    /// What `read` says about the loops that it could have made better code for, and why it didn't.
    pub fn remarks(&self) -> Vec<String> { self.remarks.borrow().clone() }

    /// Whether `read` refused the function that it is about. The other ways only differ in how the
    /// declaration here is elaborated, so they must not lead to other code.
    pub(crate) fn cant_read(&self, e: &Error) -> bool { self.blamed.borrow().as_ref().is_some_and(|b| b.message == e.message) }

    /// Arguments are checked from left to right, and what is expected of a
    /// call comes last. If that leaves a hole or meets a type that isn't known
    /// yet, start with what is expected instead.
    ///
    /// Several threads can check a module, and all but one take a theorem as it is
    /// stated. So whatever can be stated gets this second try, with a proof or without.
    #[cold]
    pub(crate) fn retry_forward(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        if self.forward.get() || original.is_lost() || !original.stating && !matches!(ast[root].kind.item, Item::Theorem(..) | Item::Fn(..)) { return Err(original) }
        let _phase = trace::phase_of("elab", "retry_forward");
        (*self.forward.get_mut(), self.restate) = (true, original.stating);
        let result = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        (*self.forward.get_mut(), self.restate) = (false, false);
        result.map_err(|_| original)
    }

    /// `f(?a)` can equal `f(b)` for other values of `?a` than `b`. If a proof
    /// fails after `b` was chosen, try again without such choices.
    #[cold]
    pub(crate) fn retry_certain(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        if !self.presumed.get() || matches!(ast[root].kind.item, Item::Namespace(..))
            || original.resource && original.message == LONG_CERTIFICATE { return Err(original) }
        let _phase = trace::phase_of("elab", "retry_certain");
        (*self.certain.get_mut(), self.restate) = (true, original.stating);
        let result = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        (*self.certain.get_mut(), self.restate) = (false, false);
        // If a hole has no other answer than the guess that the kernel refused,
        // the hole is what to look at.
        result.map_err(|again| if original.message == REJECTED && again.is_hole() { again } else { original })
    }

    /// The kernel rejects a whole declaration. Elaborate it again, comparing
    /// every type here, to report the expression at fault.
    #[cold]
    pub(crate) fn explain(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, rejected: Box<Error>,
    ) -> Result<()> {
        // Nothing asks the kernel about a declaration with a hole, so something
        // else in it can be wrong too.
        let hole = self.holes.is_some() && rejected.is_from_hole();
        if !hole && (rejected.message != REJECTED || rejected.resource) || !self.tells_all() {
            return Err(rejected);
        }
        self.explaining = true;
        let again = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        self.explaining = false;
        if hole { return again.map_err(|found| if found.is_from_hole() || found.message == kept::AGAIN { rejected } else { found }) }
        again.map_err(|found| match found.shown {
            Some(_) => Box::new(Error { message: rejected.message, ..*found }),
            None => rejected,
        })
    }

    /// Elaborate what a declaration states. Another try is for its proof, so the
    /// statement is read as it was the first time, unless that is what failed.
    /// It could be written differently otherwise, depending on the proof, and
    /// whoever takes the theorem as stated knows nothing of that.
    pub(crate) fn stating<T>(&self, read: impl FnOnce() -> Result<T>) -> Result<T> {
        let ways = [&self.forward, &self.certain];
        let set = ways.map(|way| way.replace(self.restate && way.get()));
        let result = read();
        for (way, set) in ways.into_iter().zip(set) { way.set(set); }
        result.map_err(|e| Box::new(Error { stating: true, ..*e }))
    }

    /// Whether a `?` was found in this declaration.
    pub(crate) fn has_holes(&self) -> bool { self.holes.as_ref().is_some_and(|found| !found.borrow().is_empty()) }

    pub(crate) fn item_once(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        let warnings = self.warnings.get_mut().len();
        let result = if !trace::watched() {
            self.item_now(ast, root, accept, scratch)
        } else {
            let _whole = trace::span("the whole declaration", None, String::new);
            let result = self.item_now(ast, root, accept, scratch);
            if let Err(e) = &result { trace::annotate(e.message.to_string(), 0, trace::Outcome::Failed, 0) }
            result
        };
        if result.is_err() { self.warnings.get_mut().truncate(warnings); }
        result
    }
    pub(crate) fn item_now(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        let item = &ast[root].kind.item;
        match item {
            Item::Axiom(..) if let Some(request) = derive_wire::request(ast, root)? => {
                return self.generate(ast, request, accept, scratch).map_err(|e| e.at(ast[root].span))
            }
            Item::Register(table, path) => return self.register_entry(ast, root, *table, path),
            Item::LinkedDesignation(op, path) => return self.link(ast, root, *op, path),
            _ => {}
        }
        let Scratch { arena, ctx, memo, children } = scratch;
        arena.reset();
        ctx.clear();
        memo.clear();
        children.clear();
        if matches!(
            item,
            Item::Mutual(_) | Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..)
        ) {
            if let Item::Mutual(ids) = item && ast.is_recursion(root) { return self.together(ast, ids, accept, scratch) }
            ensure(!ast[root].kind.instance, "instance block")?;
            let cp = self.db.get_mut().checkpoint();
            if let Some(members) = ast.arguments_of(root) {
                return self.arguments(ast, root, members, accept, scratch).inspect_err(|_| {
                    self.db.get_mut().rewind(cp).expect("unpublished block");
                })
            }
            let block = self.block(ast, item, arena, ctx, accept).inspect_err(|_| {
                self.db.get_mut().rewind(cp).expect("unpublished block");
            })?;
            accept(block);
            return Ok(());
        }
        let opaque = matches!(item, Item::Fn(..)) && ast.is_opaque(root);
        // An axiom with a measure is a theorem whose proof was left out.
        if !matches!(item, Item::Axiom(..)) && let Some(measure) = decreases::measure_for(ast, root) {
            if opaque {
                return Err(Box::<Error>::from("`opaque fn` cannot have `decreases`").at(ast[measure].span));
            }
            return match item {
                Item::Fn(h, t, b) | Item::Theorem(h, t, b) => {
                    self.decreases_fn(ast, root, h, *t, *b, measure, accept, scratch)
                }
                _ => Err(Box::<Error>::from("only a function or a theorem can have `decreases`").at(ast[measure].span)),
            };
        }
        let (h, t, b) = match item {
            Item::Fn(h, t, b) | Item::Theorem(h, t, b) => (h, *t, Some(*b)),
            Item::Axiom(h, t) => (h, *t, None),
            _ => return Err("unsupported declaration".into()),
        };
        let extern_fn = ast.extern_fn(root);
        if matches!(item, Item::Fn(..)) || extern_fn.is_some() {
            ResourceSig::validate(ast, root, h)?;
        }
        let resource_sig = if matches!(item, Item::Fn(..)) || extern_fn.is_some() {
            ResourceSig::of(ast, root, &h.params)
        } else {
            None
        };
        if let Some((abi, symbol)) = extern_fn {
            if ast[abi.kind] != "C" {
                return Err(Box::new(Error {
                    shown: Some(format!(
                        "unsupported extern ABI `{}`: only `extern C fn` is supported",
                        ast[abi.kind]
                    ).into()),
                    .."unsupported extern ABI".into()
                }).at(abi.span));
            }
            if let Some(sym) = symbol && let Err(why) = s::extern_symbol_str(ast[sym.kind]) {
                return Err(Box::<Error>::from(why).at(sym.span));
            }
        }
        let anonymous = ast[root].kind.instance && ast[h.name.kind] == "instance"
            && ast.syntax.iter().any(|s| matches!(s, s::Surface::Instance(id) if *id == root));
        let name = if anonymous && let Some(target) = self.generating { format!("{}::show", self.global_name(target)).into() }
            else if anonymous { format!("$instance{}", self.len()).into() }
            else { self.qualified(ast[h.name.kind]) };
        let extern_len = extern_fn.is_some()
            && matches!(item, Item::Axiom(..))
            && Lends::of(ast, &h.params, t).is_some();
        if self.written.get_mut().is_none() {
            self.fresh(&name).map_err(|e| e.at(h.name.span))?;
            if opaque {
                self.fresh(&format!("{name}#def")).map_err(|e| e.at(h.name.span))?;
                self.fresh(&format!("{name}_eq")).map_err(|e| e.at(h.name.span))?;
            } else if extern_len {
                self.fresh(&format!("{name}#raw")).map_err(|e| e.at(h.name.span))?;
                self.fresh(&format!("{name}_len")).map_err(|e| e.at(h.name.span))?;
            }
        }
        arena.levels.bind(ast, &[h])?;
        let mut el = Elab::new(ast, self, arena, ctx, children);
        el.naming = (!anonymous).then_some((h.name.kind, "declaration"));
        let instance = ast[root].kind.instance;
        let function = matches!(item, Item::Fn(..)) || extern_fn.is_some();
        let module = el.module;
        let defaults = module.stating(|| el.header(h, function && !instance))?;
        let (ty, body, lends, key, mut found) = el.run_and_harvest(|el| {
            let lends = if function { Lends::of(ast, &h.params, t) } else { None };
            let ty = module.stating(|| {
                let mut ty = if function { el.ty(t, 0)?.0 } else { el.claimed(t, &h.params)? };
                if let Some(lends) = &lends {
                    ty = el.returned(ty, lends.answers(), &el.lent_params(&h.params))?;
                    el.own = Some((h.name.kind, lends.clone()));
                }
                if !function { el.settle_statement()?; }
                if !el.unfilled.is_empty() { el.fill_statement()?; }
                el.a.finish_statement(module)?;
                if matches!(item, Item::Theorem(..)) {
                    el.settle_inferred()?;
                    el.link_universes()?;
                    el.a.levels.generalize()?;
                }
                Ok(ty)
            })?;
            if let Some((_, what)) = &mut el.naming { *what = if function { "function" } else { "theorem" }; }
            if el.module.record_info { el.note_header(h, ty); }
            el.proving = matches!(item, Item::Theorem(..));
            if !el.proving
                && !anonymous
                && matches!(item, Item::Fn(..))
                && b.is_some()
                && (el.module.has_any_resources() || resource_sig.is_some())
            {
                el.resource_facts = Some(resource_check::ResourceFacts::default());
            }
            // Only a direct match body can use its minors as the
            // function's recursive results. Nested computations cannot.
            let plan = el.module.plan;
            if let Some(body) = b {
                let tail = strip_wrappers(ast, body);
                el.recursive_defaults = &defaults;
                el.function = match ast[tail].kind {
                    _ if plan.is_some() => Some((h, body)),
                    X::Match(scrutinee, ..) => Some((h, scrutinee)),
                    _ => None,
                };
            }
            let whole = |el: &mut Elab<'_, '_>, i| match plan {
                Some(recursion::Plan::Cases(p)) => el.by_cases(p, i, ty),
                None => el.check_body(i, ty, &h.params, lends.as_ref()),
            };
            // An import can come without its body.
            let mut body = if anonymous && let Some(i) = b {
                let X::Call(_, fields) = &ast[i].kind else { return Err("instance fields".into()) };
                Some(el.dictionary(ty, fields)?)
            } else if let Some(i) = b && !function && let Some(x) = el.changing_proof(i, ty, &h.params)? {
                Some(x)
            } else if let Some(i) = b {
                Some(match el.undoing(|r| r.as_ref().is_err_and(|e| e.message == NOT_A_PART), |el| whole(el, i))? {
                    Ok(x) => x,
                    Err(e) if e.message == NOT_A_PART => {
                        el.deep = true;
                        el.recursive_parent = None;
                        whole(el, i)?
                    }
                    Err(e) => return Err(e),
                })
            } else { None };
            let resolved = el.resolve();
            let holes = !el.passed.is_empty();
            el.describe_passed();
            resolved?;
            el.settle_kept(holes)?;
            el.all_filled()?;
            el.link_universes()?;
            if let (Some(body_expr), Some(facts)) = (b, el.resource_facts.take()) {
                let param_tys: Vec<E> = el.ctx.iter().take(h.params.len()).map(|c| c.1).collect();
                resource_check::check_fn(
                    ast,
                    el.module,
                    el.a,
                    root,
                    h,
                    body_expr,
                    &param_tys,
                    ty,
                    lends.as_ref(),
                    resource_sig.as_ref(),
                    &facts,
                )?;
            }
            if let (Some(parent), Some(term)) = (el.recursive_parent, body) {
                let term = el.a.zonk(term)?;
                body = Some(el.a.close_recursive_fold(el.module, term, parent)?);
            }
            let key = if instance {
                ensure(
                    h.params.iter().all(|p| p.kind.mode != Mode::Explicit),
                    "explicit instance argument",
                )?;
                let t = el.a.zonk(ty)?;
                Some(el.a.registration_keys(el.module, t)?)
            } else {
                None
            };
            el.a.settle_links(el.module)?;
            let found = std::mem::take(&mut el.loops);
            Ok((ty, body, lends, key, found))
        })?;
        let finishing = trace::phase_of("elab", "finish");
        let univ_params = arena.levels.generalize()?;
        if matches!(item, Item::Theorem(..)) { arena.settle_proof(ty)?; }
        arena.finish()?;
        let mut named = match (item, b) {
            (Item::Fn(..), Some(b)) if !instance => self.named_loops(ast, h, &name, b, &mut found, arena)?,
            _ => vec![],
        };
        if let Some(mut written) = self.written.take() {
            let loops: Vec<_> = named.iter().filter_map(|l| Some((l.found.term, self.names.get(&l.name)?, ast[l.found.stmt].span))).collect();
            let end = written.finish(self, ast, arena, &loops);
            *self.written.get_mut() = Some(written);
            return Err(end)
        }
        let ty = arena.zonk(ty)?;
        let mut body = body.map(|x| arena.zonk(x)).transpose()?;
        if !named.is_empty() {
            let same = &mut loops::Settled::default();
            for loops::Named { found, aliases, .. } in &mut named {
                for x in [&mut found.term, &mut found.ty, &mut found.equation.0, &mut found.equation.1] { *x = arena.settled(*x, same, 0)? }
                for x in aliases.iter_mut() { *x = arena.settled(*x, same, 0)?; }
            }
            body = body.map(|x| arena.settled(x, same, 0)).transpose()?;
        }
        self.settled()?;
        drop(finishing);
        let cp = self.db.get_mut().checkpoint();
        let exporting = trace::phase("export");
        let lift_enabled = matches!(item, Item::Fn(..))
            && !opaque
            && !(!self.interface_defs.is_empty() && Self::has_interface_fn(ast, root));
        let inputs = (|| {
            let mut before: Vec<Decl> = Vec::new();
            let mut lifted_meta: Vec<(u32, String)> = Vec::new();
            let mut loop_meta: Vec<(u32, usize)> = Vec::new();
            let first = self.staged_len() as u32;
            let mut lifter = if lift_enabled {
                Some(lift::Lifter::new(self.db.get_mut(), first, univ_params)?)
            } else {
                None
            };
            if let Some(lifter) = &mut lifter {
                let levels = (0..univ_params)
                    .map(|i| self.db.get_mut().intern_level(&k::LevelExpr::param(i)))
                    .collect::<k::Result<Vec<_>>>()
                    .map_err(|_| "level")?;
                for (idx, loops::Named { name: loop_name, found, aliases, .. }) in named.iter().enumerate() {
                    let (l_ty, l_term) = (arena.export(self, found.ty, memo, 0)?, arena.export(self, found.term, memo, 0)?);
                    lifter.set_next_id(first + before.len() as u32);
                    let outer_uses = found.uses.len() + found.calls.len();
                    let (l_term, loop_lifted) = lifter.lift_loop_def(self, loop_name, l_term, outer_uses, found.packed)?;
                    for (lname, ldecl) in loop_lifted {
                        let lid = first + before.len() as u32;
                        lifted_meta.push((lid, lname));
                        before.push(ldecl);
                    }
                    let loop_id = first + before.len() as u32;
                    lifter.note_type(loop_id, l_ty);
                    loop_meta.push((loop_id, idx));
                    let constant = self.db.get_mut().constant(loop_id, &levels).map_err(|_| "arena overflow")?;
                    memo[found.term.index()] = Some(constant);
                    for &alias in aliases {
                        if alias.index() < memo.len() {
                            memo[alias.index()] = Some(constant);
                        }
                    }
                    let (eq_proof, eq_ty) = (arena.export(self, found.equation.0, memo, 0)?, arena.export(self, found.equation.1, memo, 0)?);
                    let (eq_ty, eq_proof) = lifter.reuse_loop_eq(self, eq_ty, eq_proof)?;
                    lifter.note_type(loop_id + 1, eq_ty);
                    before.extend([Decl::Def(l_ty, l_term), Decl::Theorem(eq_ty, eq_proof)]);
                }
            } else {
                let loops = self.export_loops(&named, arena, memo, univ_params)?;
                for idx in 0..named.len() {
                    loop_meta.push((first + 2 * idx as u32, idx));
                }
                before = loops;
            }
            let defaults = self.export_defaults(ast, h, arena, defaults.clone(), memo, univ_params)?;
            let mut export = |x| arena.export(self, x, memo, 0);
            let raw_ty = export(ty)?;
            let raw_body = body.map(export).transpose()?;
            let mut ty = raw_ty;
            let mut body = raw_body;
            let mut doms = Vec::with_capacity(ctx.len());
            // Export each domain independently of the depth of the telescope.
            for &(_, dom) in ctx.iter().rev() {
                let dom = arena.zonk(dom)?;
                let dom = arena.export(self, dom, memo, 0)?;
                doms.push(dom);
                ty = self.db.get_mut().make(k1_arena::Tag::Pi, &[dom, ty])?;
                if let Some(x) = body {
                    body = Some(self.db.get_mut().make(k1_arena::Tag::Lam, &[dom, x])?);
                }
            }
            doms.reverse();
            if resource_sig.is_some() {
                self.validate_resource_types(ast, root, h, &doms, raw_ty, lends.as_ref())?;
            }
            if let (Some(lifter), Some(b)) = (&mut lifter, body) {
                lifter.set_next_id(first + before.len() as u32);
                let (b_lifted, body_lifted) = lifter.lift_fn_body(self, &name, b, doms.len())?;
                for (lname, ldecl) in body_lifted {
                    let lid = first + before.len() as u32;
                    lifted_meta.push((lid, lname));
                    before.push(ldecl);
                }
                body = Some(b_lifted);
            }
            let extern_len_def = if extern_len {
                let lends_ref = lends.as_ref().expect("extern_len implies lends");
                if univ_params != 0
                    || h.params.iter().any(|p| p.kind.generic || !matches!(p.kind.mode, Mode::Explicit | Mode::Mut))
                    || ctx.len() != h.params.len()
                {
                    return Err(Box::<Error>::from(
                        "an `extern C fn` with `&mut` cannot be generic or have implicit parameters",
                    ).at(h.name.span));
                }
                let list_id = self.library("std::data::list::core", "List");
                let list_len_id = self.library("std::data::list::core", "List::len");
                let bv_id = self.library("std::data::bitvec::core", "BitVec");
                let mut lent_elems: Vec<(usize, k1_arena::ExprId)> = Vec::new();
                for (j, param) in h.params.iter().enumerate() {
                    if lend::marked(ast, param.kind.ty).is_none() { continue }
                    let pty = arena.zonk(ctx[j].1)?;
                    let pty_w = arena.whnf(self, pty, 0)?;
                    let (head, args) = arena.head_args(pty_w);
                    let elem_raw = match (head, args.as_slice()) {
                        (solve::Node::Global(g, _), [elem]) if Some(g) == list_id => *elem,
                        _ => {
                            return Err(Box::<Error>::from(
                                "an `extern C fn` `&mut` parameter must be `&mut List<u8>`, `&mut List<u16>`, `&mut List<u32>`, or `&mut List<u64>`",
                            ).at(param.span));
                        }
                    };
                    let elem_w = arena.whnf(self, elem_raw, 0)?;
                    let (ehead, eargs) = arena.head_args(elem_w);
                    let width_ok = match (ehead, eargs.as_slice()) {
                        (solve::Node::Global(g, _), [w]) if Some(g) == bv_id => {
                            let (mut n, mut acc) = (*w, 0u64);
                            loop {
                                n = arena.whnf(self, n, 0)?;
                                match arena.get(n) {
                                    solve::Node::Zero => break Some(acc),
                                    solve::Node::Lit(k) => break acc.checked_add(k),
                                    solve::Node::Succ(m) if acc < 128 => { acc += 1; n = m; }
                                    _ => break None,
                                }
                            }
                            .is_some_and(|bits| matches!(bits, 8 | 16 | 32 | 64))
                        }
                        _ => false,
                    };
                    if !width_ok {
                        return Err(Box::<Error>::from(
                            "an `extern C fn` `&mut` parameter must be `&mut List<u8>`, `&mut List<u16>`, `&mut List<u32>`, or `&mut List<u64>`",
                        ).at(param.span));
                    }
                    let elem_src = if arena.is_closed(elem_raw) { elem_raw } else { elem_w };
                    let elem_db = arena.export(self, elem_src, memo, 0)?;
                    lent_elems.push((j, elem_db));
                }
                let list_len = list_len_id.ok_or_else(|| {
                    Box::<Error>::from("`List::len` is required for `extern C fn` with `&mut List<uN>`").at(h.name.span)
                })?;
                let needs_pair = lends_ref.answers() || lent_elems.len() >= 2;
                let pair_ids = if needs_pair {
                    let pair = self.library("std::core::pair", "Pair").ok_or_else(|| {
                        Box::<Error>::from("`Pair` is required for `extern C fn` with `&mut List<uN>`").at(h.name.span)
                    })?;
                    let proj = |field: &str| -> Option<u32> {
                        self.families
                            .get(&pair)?
                            .projections
                            .iter()
                            .position(|p| p.rsplit("::").next() == Some(field))
                            .map(|i| pair + 2 + i as u32)
                    };
                    let fst = proj("fst").ok_or_else(|| {
                        Box::<Error>::from("`Pair::fst` is required for `extern C fn` with `&mut List<uN>`").at(h.name.span)
                    })?;
                    let snd = proj("snd").ok_or_else(|| {
                        Box::<Error>::from("`Pair::snd` is required for `extern C fn` with `&mut List<uN>`").at(h.name.span)
                    })?;
                    Some(PairConstIds {
                        pair: (pair, self.arity(pair)),
                        fst: (fst, self.arity(fst)),
                        snd: (snd, self.arity(snd)),
                    })
                } else {
                    None
                };
                let ids = ExternLenIds {
                    list_len: (list_len, self.arity(list_len)),
                    pair: pair_ids,
                };
                let answers = lends_ref.answers();
                let db = self.db.get_mut();
                let f_var = db.var(doms.len() as u32)?;
                let len_pres_open = build_extern_len_ty(db, &doms, raw_ty, answers, &lent_elems, &ids, f_var)?;
                let sigma_ty = db.make(k1_arena::Tag::Sigma, &[ty, len_pres_open])?;
                Some((Decl::Axiom(sigma_ty), raw_ty, doms.clone(), answers, lent_elems, ids))
            } else {
                None
            };
            let opaque_def = if opaque {
                let rb = raw_body.expect("opaque fn body");
                let b = body.expect("opaque fn body");
                let k = doms.len();
                let db = self.db.get_mut();
                let mut lhs_open = db.var(k as u32)?;
                for j in 0..k {
                    let v = db.var((k - 1 - j) as u32)?;
                    lhs_open = db.make(k1_arena::Tag::App, &[lhs_open, v])?;
                }
                let mut eq_ty_open = db.make(k1_arena::Tag::Id, &[raw_ty, lhs_open, rb])?;
                let mut refl_proof = db.make(k1_arena::Tag::Refl, &[raw_ty, rb])?;
                for &dom in doms.iter().rev() {
                    eq_ty_open = db.make(k1_arena::Tag::Pi, &[dom, eq_ty_open])?;
                    refl_proof = db.make(k1_arena::Tag::Lam, &[dom, refl_proof])?;
                }
                let sigma_ty = db.make(k1_arena::Tag::Sigma, &[ty, eq_ty_open])?;
                let pair_body = db.make(k1_arena::Tag::Pair, &[sigma_ty, b, refl_proof])?;
                Some((Decl::Theorem(sigma_ty, pair_body), raw_ty, rb, doms))
            } else {
                None
            };
            Ok((ty, body, defaults, before, lifted_meta, loop_meta, opaque_def, extern_len_def))
        })();
        let (ty, body, defaults, before, lifted_meta, loop_meta, opaque_def, extern_len_def) = match if self.has_holes() { Err(HAS_HOLE.into()) } else { inputs } {
            Ok(tuple) => tuple,
            Err(e) => {
                self.db.get_mut().rewind(cp).expect("unpublished inputs");
                return Err(e);
            }
        };
        let (decl, opaque_parts, extern_len_parts) = match (opaque_def, extern_len_def) {
            (Some((def_decl, raw_ty, raw_body, doms)), _) => (def_decl, Some((raw_ty, raw_body, doms)), None),
            (None, Some((raw_decl, raw_ty, doms, answers, lent_elems, ids))) => (raw_decl, None, Some((raw_ty, doms, answers, lent_elems, ids))),
            (None, None) => (
                match body {
                    Some(b) if matches!(item, Item::Fn(..)) => Decl::Def(ty, b),
                    Some(b) => Decl::Theorem(ty, b),
                    None => Decl::Axiom(ty),
                },
                None,
                None,
            ),
        };
        let checked = Checked::Term(CheckedTerm { decl, univ_params });
        drop(exporting);
        let kernel_err = |e: k::Error| {
            let msg = if e == k::Error::Depth {
                "K1 depth limit exceeded checking declaration"
            } else if e == k::Error::Fuel && arena.fuel == CERTIFICATE_GAS {
                LONG_CERTIFICATE
            } else { REJECTED };
            Error::kernel(e, msg).at(b.map_or(ast[t].span, |i| ast[i].span))
        };
        if Self::is_test(ast, root) {
            let checking = trace::phase_of(trace::KERNEL, "declarations");
            let result = if !before.is_empty() || self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
                self.check_with_pending(cp, univ_params, &before, &checked, arena.fuel)
            } else {
                self.db.get_mut().check_only(cp, univ_params, decl, arena.fuel)
            };
            drop(checking);
            self.count_opened("declarations");
            result.map_err(kernel_err)?;
            return Ok(());
        }
        let checking = trace::phase_of(trace::KERNEL, "declarations");
        let id = if !before.is_empty() || self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
            self.publish(Some(cp), univ_params, &before, &checked, arena.fuel, accept)
                .map(|range| range.start)
        } else {
            self.db.get_mut().add_checked(cp, univ_params, decl, arena.fuel)
        };
        drop(checking);
        self.count_opened("declarations");
        let id = id.map_err(kernel_err)?;
        if let Some((raw_ty, doms, answers, lent_elems, ids)) = extern_len_parts {
            let (f_decl, len_decl) = (|| -> k::Result<(Decl, Decl)> {
                let db = self.db.get_mut();
                let raw_ref = db.constant(id, &[])?;
                let fst = db.make(k1_arena::Tag::Fst, &[raw_ref])?;
                let f_decl = Decl::Def(ty, fst);
                let f_id = db.add(0, f_decl, GAS)?;
                let f_ref = db.constant(f_id, &[])?;
                let len_ty = build_extern_len_ty(db, &doms, raw_ty, answers, &lent_elems, &ids, f_ref)?;
                let snd = db.make(k1_arena::Tag::Snd, &[raw_ref])?;
                let len_decl = Decl::Theorem(len_ty, snd);
                let len_id = db.add(0, len_decl, GAS)?;
                debug_assert_eq!(f_id, id + 1);
                debug_assert_eq!(len_id, id + 2);
                Ok((f_decl, len_decl))
            })().map_err(|e| Error::kernel(e, REJECTED).at(ast[t].span))?;
            let (raw_id, f_id, len_id) = (id, id + 1, id + 2);
            self.count = len_id as usize + 1;
            let modes = decreases::modes(ast, h);
            self.register(&format!("{name}#raw"), raw_id, vec![]);
            self.private.insert(raw_id);
            self.register(&name, f_id, modes.clone());
            if let Some((_, symbol)) = extern_fn {
                let sym = match symbol {
                    Some(sym) => s::extern_symbol_str(ast[sym.kind]).expect("validated extern symbol"),
                    None => ast[h.name.kind],
                };
                self.mark_extern_c(&name, sym, f_id);
            }
            self.declare_notation(ast, h, f_id)?;
            if !defaults.is_empty() { self.defaults.insert(f_id, defaults); }
            if let Some(lends) = lends { self.lends.insert(f_id, lends); }
            if let Some(res) = resource_sig { self.resource_sigs.insert(f_id, res); }
            self.called.insert(f_id, Called::of(ast, h));
            self.register(&format!("{name}_len"), len_id, modes);
            accept(checked);
            accept(Checked::Term(CheckedTerm { decl: f_decl, univ_params: 0 }));
            accept(Checked::Term(CheckedTerm { decl: len_decl, univ_params: 0 }));
            return Ok(());
        }
        if let Some((raw_ty, raw_body, doms)) = opaque_parts {
            let (f_decl, eq_decl) = (|| -> k::Result<(Decl, Decl)> {
                let db = self.db.get_mut();
                let levels: Vec<_> = (0..univ_params).map(|i| db.intern_level(&k::LevelExpr::param(i))).collect::<k::Result<_>>()?;
                let def_ref = db.constant(id, &levels)?;
                let fst = db.make(k1_arena::Tag::Fst, &[def_ref])?;
                let f_decl = Decl::Def(ty, fst);
                let f_id = db.add(univ_params, f_decl, GAS)?;
                let f_ref = db.constant(f_id, &levels)?;
                let k = doms.len();
                let mut lhs = f_ref;
                for j in 0..k {
                    let v = db.var((k - 1 - j) as u32)?;
                    lhs = db.make(k1_arena::Tag::App, &[lhs, v])?;
                }
                let mut eq_ty = db.make(k1_arena::Tag::Id, &[raw_ty, lhs, raw_body])?;
                for &dom in doms.iter().rev() {
                    eq_ty = db.make(k1_arena::Tag::Pi, &[dom, eq_ty])?;
                }
                let snd = db.make(k1_arena::Tag::Snd, &[def_ref])?;
                let eq_decl = Decl::Theorem(eq_ty, snd);
                let eq_id = db.add(univ_params, eq_decl, GAS)?;
                debug_assert_eq!(f_id, id + 1);
                debug_assert_eq!(eq_id, id + 2);
                Ok((f_decl, eq_decl))
            })().map_err(|e| Error::kernel(e, REJECTED).at(ast[t].span))?;
            let (def_id, f_id, eq_id) = (id, id + 1, id + 2);
            if univ_params != 0 { self.record_params(def_id..eq_id + 1, univ_params); }
            self.count = eq_id as usize + 1;
            self.register_loops(def_id, univ_params, named);
            let modes = decreases::modes(ast, h);
            self.register(&format!("{name}#def"), def_id, vec![]);
            self.private.insert(def_id);
            self.register(&name, f_id, modes.clone());
            self.declare_notation(ast, h, f_id)?;
            if !defaults.is_empty() { self.defaults.insert(f_id, defaults); }
            if let Some(lends) = lends { self.lends.insert(f_id, lends); }
            if let Some(res) = resource_sig { self.resource_sigs.insert(f_id, res); }
            self.called.insert(f_id, Called::of(ast, h));
            self.register(&format!("{name}_eq"), eq_id, modes);
            self.equations.insert(f_id, eq_id);
            accept(checked);
            accept(Checked::Term(CheckedTerm { decl: f_decl, univ_params }));
            accept(Checked::Term(CheckedTerm { decl: eq_decl, univ_params }));
            return Ok(());
        }
        if univ_params != 0 {
            self.arities.insert(id, univ_params);
        }
        self.count = id as usize + 1;
        for (lid, lname) in lifted_meta {
            if univ_params != 0 { self.arities.insert(lid, univ_params); }
            self.register(&lname, lid, vec![]);
            self.private.insert(lid);
        }
        for ((loop_id, _), loops::Named { name, modes: [modes, eq], .. }) in loop_meta.into_iter().zip(named) {
            self.record_params(loop_id..loop_id + 2, univ_params);
            self.register(&format!("{name}_eq"), loop_id + 1, eq);
            self.register(&name, loop_id, modes);
            self.loops.extend([loop_id, loop_id + 1]);
        }
        if matches!(item, Item::Theorem(..)) {
            self.grind.publish(self.db.get_mut(), id, ty);
        }
        if let Decl::Def(_, body) = decl { self.unfolds(id, body); }
        // An axiom can be a theorem that another thread proves, so it has what a theorem has.
        let modes = decreases::modes(ast, h);
        if let Some((whnf_key, surface_key)) = key {
            self.add_instance_with_surface(whnf_key, surface_key, id, modes.iter().map(|p| p.mode).collect());
        }
        self.register(&name, id, modes);
        if let Some((_, symbol)) = extern_fn {
            let sym = match symbol {
                Some(sym) => s::extern_symbol_str(ast[sym.kind]).expect("validated extern symbol"),
                None => ast[h.name.kind],
            };
            self.mark_extern_c(&name, sym, id);
        }
        self.declare_notation(ast, h, id)?;
        if !defaults.is_empty() { self.defaults.insert(id, defaults); }
        if let Some(lends) = lends { self.lends.insert(id, lends); }
        if let Some(res) = resource_sig { self.resource_sigs.insert(id, res); }
        if function { self.called.insert(id, Called::of(ast, h)); }
        accept(checked);
        Ok(())
    }

    /// The body that a definition unfolds to.
    pub(crate) fn unfolds(&mut self, id: u32, body: k1_arena::ExprId) {
        let i = id as usize;
        if self.definitions.len() <= i { self.definitions.resize(i + 1, None); }
        self.definitions[i] = Some(body);
    }

    pub(crate) fn add_instance(&mut self, key: Vec<instance::Head>, id: u32, modes: Vec<Mode>) {
        self.add_instance_with_surface(key, None, id, modes);
    }

    pub(crate) fn add_instance_with_surface(&mut self, whnf_key: Vec<instance::Head>, surface_key: Option<Vec<instance::Head>>, id: u32, modes: Vec<Mode>) {
        let heads = whnf_key.iter().map(|&h| self.head_name(h)).collect::<Vec<_>>();
        self.imported_head_keys.insert(id, CachedHeadKeys::from_keys(&whnf_key, surface_key.as_deref()));
        let (priority, specificity) = self.instances.insert_with_surface(whnf_key, surface_key, id, modes);
        self.delta.instances.push(registry::InstanceRow {
            class_sym: heads[0].clone(), heads: heads[1..].to_vec(), decl_id: id, priority, specificity,
        });
    }

    fn has_interface_fn(ast: &s::Ast<'_>, root: s::DeclId) -> bool {
        match &ast[root].kind.item {
            Item::Fn(..) => Self::modifier(ast, root) == Some("interface"),
            Item::Mutual(ids) if ast.is_recursion(root) => {
                ids.iter().any(|&id| matches!(ast[id].kind.item, Item::Fn(..)) && Self::modifier(ast, id) == Some("interface"))
            }
            _ => false,
        }
    }

    /// Mirror late-hydrated imported slots into `sealed_db`.
    pub(crate) fn sync_sealed(&self) -> k::Result<()> {
        let Some(sealed) = &self.sealed_db else { return Ok(()) };
        let mut db = sealed.borrow_mut();
        let done = self.sealed_late.get();
        for &id in &self.late[done..] {
            if db.is_vacant(id) {
                db.open(id)?;
                let res = self.mirror(&mut db, id);
                let close = db.close();
                res?;
                close?;
            }
        }
        self.sealed_late.set(self.late.len());
        Ok(())
    }

    /// Verify that exported signatures, nominal blocks, and non-`interface`
    /// definitions in `first..self.count` still typecheck with all local
    /// `interface fn`s sealed as opaque `Axiom`s.
    fn check_sealed(&mut self, ast: &s::Ast<'_>, root: s::DeclId, first: u32) -> Result<()> {
        if self.sealed_db.is_none() || first >= self.count as u32 { return Ok(()) }
        self.sync_sealed().map_err(|e| Error::kernel(e, "sealed sync"))?;
        let mut interface_slots = heather_k1::hash::HashSet::default();
        match &ast[root].kind.item {
            Item::Fn(h, ..) if Self::modifier(ast, root) == Some("interface") => {
                let main = self.names.peek(&self.qualified(ast[h.name.kind]));
                for slot in first..self.count as u32 {
                    if self.loops.contains(&slot)
                        || self.lifted_name(slot).is_some()
                        || Some(slot) == main
                        || (ast.has_equation(root) && Some(slot + 1) == main)
                    {
                        interface_slots.insert(slot);
                    }
                }
            }
            Item::Mutual(ids) if ast.is_recursion(root) => {
                let mut all_interface = true;
                let mut earliest = None;
                for &id in ids {
                    let Item::Fn(h, ..) = &ast[id].kind.item else { all_interface = false; continue };
                    let mut qual = self.scope.clone();
                    for n in Self::qualifier(ast, id) { qual.push_str(ast[n.kind]); qual.push_str("::"); }
                    qual.push_str(ast[h.name.kind]);
                    if let Some(slot) = self.names.peek(&qual) {
                        earliest = Some(earliest.map_or(slot, |e: u32| e.min(slot)));
                        if Self::modifier(ast, id) == Some("interface") { interface_slots.insert(slot); }
                        else { all_interface = false; }
                    }
                }
                if all_interface && let Some(start) = earliest {
                    for slot in first..start {
                        if self.definitions.get(slot as usize).is_some_and(Option::is_some)
                            && self.declared_name(slot).is_some_and(|n| n.contains("#all"))
                        {
                            interface_slots.insert(slot);
                        }
                    }
                }
            }
            _ => {}
        }
        let mut sealed = self.sealed_db.take().unwrap().into_inner();
        let snapshot = sealed.copy();
        let mut new_iface = Vec::new();
        let mut slot = first;
        let run = (|| -> Result<()> {
            while slot < self.count as u32 {
                if self.is_vacant(slot) {
                    sealed.leave(slot + 1);
                    slot += 1;
                    continue
                }
                let decl = if interface_slots.contains(&slot) {
                    if let Some(&Some(body)) = self.definitions.get(slot as usize) {
                        new_iface.push((slot, body));
                    }
                    let ty = self.db.borrow().export(self.db.borrow().decl_type(slot).map_err(|e| Error::kernel(e, "sealed export"))?)
                        .map_err(|e| Error::kernel(e, "sealed export"))?;
                    k::Decl::Axiom { univ_params: self.arity(slot), ty }
                } else {
                    self.entry(slot).map_err(|e| Error::kernel(e, "sealed export"))?
                };
                slot = omega::replay(&mut sealed, &decl, CERTIFICATE_GAS).map_err(|_| {
                    Box::new(Error {
                        message: format!(
                            "`{}` relies on unfolding an `interface fn`, which is opaque outside this module",
                            self.title(ast, root),
                        ),
                        ..Error::from("")
                    })
                })?;
            }
            Ok(())
        })();
        match run {
            Ok(()) => {
                self.sealed_db = Some(sealed.into());
                self.interface_defs.extend(new_iface);
                Ok(())
            }
            Err(e) => {
                self.sealed_db = Some(snapshot.into());
                Err(e)
            }
        }
    }

    fn nominal_owner(&self, id: u32) -> Option<u32> {
        if self.families.contains_key(&id) { return Some(id) }
        if let Some(&(owner, _)) = self.observations.get(&id) { return Some(owner) }
        if let Some(&owner) = self.recursors.get(&id) { return Some(owner) }
        self.built_by(id)
    }

    fn private_nominal_in(&self, root: k1_arena::ExprId, allow_classes: bool) -> Option<u32> {
        let db = self.db.borrow();
        let (mut seen, mut todo) = (heather_k1::hash::HashSet::default(), vec![root]);
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            let Some(node) = db.view(x) else { continue };
            if node.tag == k1_arena::Tag::Const {
                let cid = node.operands[0];
                if self.private.contains(&cid)
                    && let Some(owner) = self.nominal_owner(cid)
                    && self.private.contains(&owner)
                    && !(allow_classes && self.families.get(&owner).is_some_and(|f| f.class))
                {
                    return Some(owner);
                }
            }
            todo.extend(node.children());
        }
        None
    }

    /// Reject public declarations whose exported signature (or public-class
    /// `inst fn` body) leaks a `priv` nominal type that importers cannot name.
    fn check_private_in_public(&self, ast: &s::Ast<'_>, root: s::DeclId, first: u32) -> Result<()> {
        if Self::modifier(ast, root) == Some("priv") || ast.arguments_of(root).is_some() { return Ok(()) }
        if matches!(ast[root].kind.item, Item::Register(..) | Item::LinkedDesignation(..)) { return Ok(()) }
        let end = self.count as u32;
        if first >= end { return Ok(()) }
        let report = |id: u32, priv_ty: u32| -> Result<()> {
            Err(Box::new(Error {
                message: format!(
                    "public declaration `{}` exposes private type `{}`",
                    self.global_name(id),
                    self.global_name(priv_ty),
                ),
                ..Error::from("")
            }))
        };
        if ast[root].kind.instance {
            let id = end - 1;
            if self.private.contains(&id) { return Ok(()) }
            let ty = self.db.borrow().decl_type(id).map_err(|e| Error::kernel(e, "private check"))?;
            // Skip if the instance is for a private class (importers cannot reach the class anyway).
            let mut target = ty;
            while let Some(node) = self.db.borrow().view(target) {
                if node.tag != k1_arena::Tag::Pi { break }
                target = node.children().nth(1).unwrap();
            }
            while let Some(node) = self.db.borrow().view(target) {
                if node.tag != k1_arena::Tag::App { break }
                target = node.children().next().unwrap();
            }
            let class_id = match self.db.borrow().view(target) {
                Some(node) if node.tag == k1_arena::Tag::Const => Some(node.operands[0]),
                _ => None,
            };
            if class_id.is_some_and(|c| self.private.contains(&c)) {
                return Ok(());
            }
            if let Some(p) = self.private_nominal_in(ty, false) { return report(id, p) }
            // Check associated-type (Sort-valued) fields of the instance constructor:
            // value- and proof-level method bodies may use internal `priv struct` helpers
            // (just like public `fn` bodies), whereas associated types become part of the
            // public type-level interface.
            if let Some(cid) = class_id
                && let Some(fam) = self.families.get(&cid)
                && let Some(&Some(mut body)) = self.definitions.get(id as usize)
            {
                let (head, args) = {
                    let db = self.db.borrow();
                    while let Some(node) = db.view(body) {
                        if node.tag != k1_arena::Tag::Lam { break }
                        body = node.children().nth(1).unwrap();
                    }
                    let mut args = Vec::new();
                    let mut cur = body;
                    while let Some(node) = db.view(cur) {
                        if node.tag != k1_arena::Tag::App { break }
                        let mut kids = node.children();
                        let f = kids.next().unwrap();
                        let x = kids.next().unwrap();
                        args.push(x);
                        cur = f;
                    }
                    args.reverse();
                    let head = db.view(cur).and_then(|n| (n.tag == k1_arena::Tag::Const).then_some(n.operands[0]));
                    (head, args)
                };
                if let Some(ctor) = head
                    && self.built_by(ctor) == Some(cid)
                    && let Ok(mut ctor_ty) = self.db.borrow().decl_type(ctor)
                {
                    let mut idx = 0usize;
                    while let Some(node) = self.db.borrow().view(ctor_ty) {
                        if node.tag != k1_arena::Tag::Pi { break }
                        let mut kids = node.children();
                        let dom = kids.next().unwrap();
                        let cod = kids.next().unwrap();
                        if idx >= fam.params.len() && let Some(&arg) = args.get(idx) {
                            let is_type_field = {
                                let db = self.db.borrow();
                                let mut d = dom;
                                while let Some(dn) = db.view(d) {
                                    if dn.tag != k1_arena::Tag::Pi { break }
                                    d = dn.children().nth(1).unwrap();
                                }
                                db.view(d).is_some_and(|dn| dn.tag == k1_arena::Tag::Sort)
                            };
                            if is_type_field && let Some(p) = self.private_nominal_in(arg, false) {
                                return report(id, p);
                            }
                        }
                        idx += 1;
                        ctor_ty = cod;
                    }
                }
            }
            return Ok(());
        }
        match &ast[root].kind.item {
            Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..) => {
                for id in first..end {
                    let ty = self.db.borrow().decl_type(id).map_err(|e| Error::kernel(e, "private check"))?;
                    if let Some(p) = self.private_nominal_in(ty, false) { return report(id, p) }
                }
            }
            Item::Mutual(_) if !ast.is_recursion(root) => {
                for id in first..end {
                    let ty = self.db.borrow().decl_type(id).map_err(|e| Error::kernel(e, "private check"))?;
                    if let Some(p) = self.private_nominal_in(ty, false) { return report(id, p) }
                }
            }
            Item::Mutual(ids) => {
                for &mid in ids {
                    if Self::modifier(ast, mid) == Some("priv") { continue }
                    let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &ast[mid].kind.item else { continue };
                    let mut qual = self.scope.clone();
                    for n in Self::qualifier(ast, mid) { qual.push_str(ast[n.kind]); qual.push_str("::"); }
                    qual.push_str(ast[h.name.kind]);
                    if let Some(id) = self.names.peek(&qual) {
                        let ty = self.db.borrow().decl_type(id).map_err(|e| Error::kernel(e, "private check"))?;
                        let allow_classes = matches!(ast[mid].kind.item, Item::Theorem(..));
                        if let Some(p) = self.private_nominal_in(ty, allow_classes) { return report(id, p) }
                    }
                }
            }
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => {
                let name = self.qualified(ast[h.name.kind]);
                if let Some(id) = self.names.peek(&name) {
                    let ty = self.db.borrow().decl_type(id).map_err(|e| Error::kernel(e, "private check"))?;
                    let allow_classes = matches!(ast[root].kind.item, Item::Theorem(..));
                    if let Some(p) = self.private_nominal_in(ty, allow_classes) { return report(id, p) }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

struct PairConstIds {
    pair: (u32, u16),
    fst: (u32, u16),
    snd: (u32, u16),
}

struct ExternLenIds {
    list_len: (u32, u16),
    pair: Option<PairConstIds>,
}

fn build_extern_len_ty(
    db: &mut k1_arena::Arena,
    doms: &[k1_arena::ExprId],
    raw_ty: k1_arena::ExprId,
    answers: bool,
    lent_elems: &[(usize, k1_arena::ExprId)],
    ids: &ExternLenIds,
    f_head: k1_arena::ExprId,
) -> k::Result<k1_arena::ExprId> {
    let const_z = |db: &mut k1_arena::Arena, (cid, arity): (u32, u16)| -> k::Result<k1_arena::ExprId> {
        let mut lvls = Vec::with_capacity(arity as usize);
        if arity != 0 {
            let z = db.intern_level(&k::LevelExpr::zero())?;
            lvls.resize(arity as usize, z);
        }
        db.constant(cid, &lvls)
    };
    let app2 = |db: &mut k1_arena::Arena, f: k1_arena::ExprId, a: k1_arena::ExprId, b: k1_arena::ExprId| -> k::Result<k1_arena::ExprId> {
        let fa = db.make(k1_arena::Tag::App, &[f, a])?;
        db.make(k1_arena::Tag::App, &[fa, b])
    };
    let app3 = |db: &mut k1_arena::Arena, f: k1_arena::ExprId, a: k1_arena::ExprId, b: k1_arena::ExprId, c: k1_arena::ExprId| -> k::Result<k1_arena::ExprId> {
        let fab = app2(db, f, a, b)?;
        db.make(k1_arena::Tag::App, &[fab, c])
    };
    let peel_pair = |db: &k1_arena::Arena, expr: k1_arena::ExprId| -> k::Result<(k1_arena::ExprId, k1_arena::ExprId)> {
        let outer = db.view(expr).filter(|n| n.tag == k1_arena::Tag::App).ok_or(k::Error::Expected("Pair"))?;
        let mut oit = outer.children();
        let (left, b_ty) = (oit.next().unwrap(), oit.next().unwrap());
        let inner = db.view(left).filter(|n| n.tag == k1_arena::Tag::App).ok_or(k::Error::Expected("Pair"))?;
        let mut iit = inner.children();
        let (_, a_ty) = (iit.next().unwrap(), iit.next().unwrap());
        Ok((a_ty, b_ty))
    };

    let k = doms.len();
    let mut call_val = f_head;
    for j in 0..k {
        let v = db.var((k - 1 - j) as u32)?;
        call_val = db.make(k1_arena::Tag::App, &[call_val, v])?;
    }
    let list_len_c = const_z(db, ids.list_len)?;
    let pair_cs = match &ids.pair {
        Some(p) => Some((const_z(db, p.pair)?, const_z(db, p.fst)?, const_z(db, p.snd)?)),
        None => None,
    };

    let (mut cur_val, mut cur_ty) = (call_val, raw_ty);
    if answers {
        let (_, _, snd_c) = pair_cs.expect("Pair ids when answers");
        let (a_ty, b_ty) = peel_pair(db, cur_ty)?;
        cur_val = app3(db, snd_c, a_ty, b_ty, cur_val)?;
        cur_ty = b_ty;
    }

    let nat_ty = db.make(k1_arena::Tag::Nat, &[])?;
    let mut eqs = Vec::with_capacity(lent_elems.len());
    for (r, &(param_j, elem_db)) in lent_elems.iter().enumerate() {
        let out_buf = if r + 1 < lent_elems.len() {
            let (_, fst_c, snd_c) = pair_cs.expect("Pair ids for multiple lent params");
            let (a_ty, b_ty) = peel_pair(db, cur_ty)?;
            let fst = app3(db, fst_c, a_ty, b_ty, cur_val)?;
            cur_val = app3(db, snd_c, a_ty, b_ty, cur_val)?;
            cur_ty = b_ty;
            fst
        } else {
            cur_val
        };
        let in_buf = db.var((k - 1 - param_j) as u32)?;
        let out_len = app2(db, list_len_c, elem_db, out_buf)?;
        let in_len = app2(db, list_len_c, elem_db, in_buf)?;
        eqs.push(db.make(k1_arena::Tag::Id, &[nat_ty, out_len, in_len])?);
    }

    let mut prop = eqs.pop().expect("at least one lent param");
    if !eqs.is_empty() {
        let (pair_c, _, _) = pair_cs.expect("Pair ids for conjunction");
        for eq in eqs.into_iter().rev() {
            prop = app2(db, pair_c, eq, prop)?;
        }
    }
    for &dom in doms.iter().rev() {
        prop = db.make(k1_arena::Tag::Pi, &[dom, prop])?;
    }
    Ok(prop)
}


