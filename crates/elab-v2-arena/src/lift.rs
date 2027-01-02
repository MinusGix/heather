//! Lift non-trivial proof subterms out of transparent definitions and loops into
//! standalone opaque theorems (`f#proof/<label>`).
//!
//! Callers that unfold a record-returning function (e.g. `prod_functor`, `adj_to_hom`)
//! or a loop no longer copy or re-check embedded law or termination proofs when
//! comparing computational fields.
use super::*;
use heather_k1::hash::HashSet;
use k1_arena::{Arena as KDb, ExprId as K, LevelId, Tag};

/// Minimum number of unique DAG nodes in a proof body (after peeling lambdas)
/// before lifting it is worth the extra declaration.
const MIN_LIFT_NODES: usize = 9;

/// Maximum number of unique DAG nodes allowed in each argument of a bare
/// opaque-theorem call before we consider it non-trivial.
const TRIVIAL_ARG_NODES: usize = 5;

/// Maximum `walk` visits inside a single non-loop `fn` body so huge tactic-
/// generated proof terms cannot cause quadratic blowup during export.
const MAX_FN_WALK_STEPS: usize = 200_000;

/// Maximum number of captured local binders for a newly lifted subproof inside
/// a non-loop `fn`: closing over dozens of binders makes the lifted signature
/// more expensive for the kernel to re-check than keeping the subproof inline.
const MAX_FN_LIFT_CTX: usize = 24;

/// A proof theorem lifted during this declaration, kept for both exact cache
/// reuse and first-order pattern matching in `loop_eq` statements.
struct LiftedEntry {
    id: u32,
    param_count: usize,
    inner_ty: K,
    inner_body: K,
}

/// Exact dedup map keyed by structural hash `(hash(norm_ty), hash(norm_body))`
/// -> candidate `(norm_ty, norm_body, lifted_thm_id)` buckets.
type LiftCache = HashMap<(u64, u64), Vec<(K, K, u32)>>;

/// Stateful proof lifter scoped to one elaborated `fn` root (and its loops).
pub(crate) struct Lifter {
    next_id: u32,
    univ_params: u16,
    levels: Vec<LevelId>,
    /// Exact dedup cache avoiding expensive `db.export` tree allocations.
    cache: LiftCache,
    /// A lone lift needs no equality key. Normalize it on the first lookup.
    first_lift: Option<(K, K, u32)>,
    /// The family table is fixed throughout one declaration.
    has_linear: Option<bool>,
    /// Types of extra declarations not yet committed to `module.db` (loops and
    /// earlier lifted theorems of this root).
    extra_types: HashMap<u32, K>,
    /// Declaration IDs of theorems created by this lifter.
    lifted_ids: HashSet<u32>,
    /// Declaration IDs of theorems actually lifted or reused at a non-irrelevant
    /// site during creation (`self.create == true`), so `MkSquash`-only lifts
    /// never leak into non-irrelevant reuse sites.
    non_irr_ids: HashSet<u32>,
    /// Subterms reachable from an `only_irrelevant = true` position in the
    /// current loop definition; kept under `only_irrelevant = true` everywhere
    /// during creation so shared `let`-bound calls never split across lifted
    /// and unlifted copies (e.g. `by read` CSE on mutable buffers).
    irr_locked: HashSet<K>,
    /// Entries lifted from the current loop, for pattern-matching into `loop_eq`
    /// where `under_bit` has substituted `Condition::yes(...)` for `h`.
    loop_entries: Vec<LiftedEntry>,
    /// Distinct names already issued under the current owner prefix.
    used_names: HashSet<String>,
    counter: usize,
    /// Newly created theorems waiting to be emitted before the current def.
    emitted: Vec<(String, Decl)>,
    /// Current owner name prefix (e.g. `prod_functor` or `Lanes::write::loop`).
    owner: String,
    /// When `false`, only reuse already-lifted theorems (used for `loop_eq`).
    create: bool,
    /// When `true`, we are lifting a loop definition (allow lifting proof args
    /// in loop calls, not only class/prop record fields).
    in_loop: bool,
    /// When `true`, we are inside a dependent or type position (e.g. `Pi`/`Lam`
    /// domains, `Id`/`Refl`, `Decide` index, `ElimNat` scrutinee, or `Loop::repeat`
    /// predicate/step/measure) where only definitionally proof-irrelevant terms
    /// (`MkSquash`, `SEq`, `Empty`, `SEmpty`, `Unit`) may be newly lifted without
    /// changing the enclosing expression's definitional equality.
    only_irrelevant: bool,
    /// Only at irrelevant sites may a new lift capture a binder at or past this index.
    max_ctx: Option<usize>,
    /// Active `Lam` / `Pi` / `Sigma` domains, outermost first.
    ctx: Vec<K>,
    /// Trie-interned scope identifier for `ctx` so identical binder prefixes
    /// (e.g. `ElimNat` motive and step, `P` and `test`, `Refl` sides) share one
    /// `scope_id` instead of re-walking shared sub-DAGs exponentially.
    scope_id: usize,
    next_scope: usize,
    scope_trie: HashMap<(usize, K), usize>,
    walk_memo: HashMap<(K, usize, bool, bool, Option<usize>), K>,
    walk_steps: usize,
    /// DAG memoization for `has_irr_target`: `(expr, in_loop, has_cache) -> bool`.
    irr_target_memo: HashMap<(K, bool, bool), bool>,
    /// Per-constant cache: `(cid, in_loop) -> takes an irrelevant proof param`.
    const_irr_memo: HashMap<(u32, bool), bool>,
    /// Memoized `beta_drop_dead` results across lifts in one declaration.
    clean_memo: HashMap<K, K>,
    /// Cached universe-instantiated constant types `(head, raw_ty) -> Option<K>`.
    const_ty_cache: HashMap<(K, K), Option<K>>,
    /// Memoized `is_proof_type` results `(ty, only_prop_rel) -> bool`.
    proof_ty_memo: HashMap<(K, bool), bool>,
    /// Memoized `norm_for_key` results across lifts in one declaration.
    norm_memo: HashMap<K, K>,
    /// Whether any loop in this declaration lifted a non-irrelevant proof term.
    had_non_irr_loop_lift: bool,
}

impl Lifter {
    pub(crate) fn new(db: &mut KDb, first_id: u32, univ_params: u16) -> Result<Self> {
        let levels = (0..univ_params)
            .map(|i| db.intern_level(&k::LevelExpr::param(i)))
            .collect::<k::Result<Vec<_>>>()
            .map_err(|_| "level")?;
        Ok(Self {
            next_id: first_id,
            univ_params,
            levels,
            cache: HashMap::default(),
            first_lift: None,
            has_linear: None,
            extra_types: HashMap::default(),
            lifted_ids: HashSet::default(),
            non_irr_ids: HashSet::default(),
            irr_locked: HashSet::default(),
            loop_entries: Vec::new(),
            used_names: HashSet::default(),
            counter: 0,
            emitted: Vec::new(),
            owner: String::new(),
            create: true,
            in_loop: false,
            only_irrelevant: false,
            max_ctx: None,
            ctx: Vec::new(),
            scope_id: 0,
            next_scope: 1,
            scope_trie: HashMap::default(),
            walk_memo: HashMap::default(),
            walk_steps: 0,
            irr_target_memo: HashMap::default(),
            const_irr_memo: HashMap::default(),
            clean_memo: HashMap::default(),
            const_ty_cache: HashMap::default(),
            proof_ty_memo: HashMap::default(),
            norm_memo: HashMap::default(),
            had_non_irr_loop_lift: false,
        })
    }

    pub(crate) fn set_next_id(&mut self, id: u32) { self.next_id = id; }

    pub(crate) fn note_type(&mut self, id: u32, ty: K) { self.extra_types.insert(id, ty); }

    /// Lift proof subterms from a loop definition `loop_term`.
    /// Outer parameter lambdas (`outer_uses`) keep their domains untouched so they
    /// remain pointer-equal to `l_ty`. When `packed` is true (`state.width() > 1`
    /// or early-return loop), direct proof arguments of the top-level `Loop::*`
    /// call (such as `less`) are lifted normally, while inner subterms inside
    /// `P`/`test`/`step`/`cond` may depend on the packed state binders
    /// (`>= outer_uses`) only at irrelevant sites.
    pub(crate) fn lift_loop_def(
        &mut self,
        module: &Module,
        loop_name: &str,
        loop_term: K,
        outer_uses: usize,
        packed: bool,
    ) -> Result<(K, Vec<(String, Decl)>)> {
        let _phase = trace::phase_of("elab", "lift");
        self.begin(loop_name, true, true);
        self.loop_entries.clear();
        let mut db = module.db.borrow_mut();
        self.mark_irr_locked(&db, loop_term);
        let out = self.walk_loop_top(module, &mut db, loop_term, outer_uses, packed)?;
        Ok((out, std::mem::take(&mut self.emitted)))
    }

    /// Rewrite a loop's equation type and proof in reuse-only mode so calls to
    /// theorems lifted from `loop_def` match bit-for-bit (including through
    /// `under_bit`'s `Condition::yes` substitution in `eq_ty`).
    pub(crate) fn reuse_loop_eq(
        &mut self,
        module: &Module,
        eq_ty: K,
        eq_proof: K,
    ) -> Result<(K, K)> {
        if self.lifted_ids.is_empty() { return Ok((eq_ty, eq_proof)) }
        let _phase = trace::phase_of("elab", "lift");
        let mut db = module.db.borrow_mut();
        self.begin("", false, true);
        // Both walks are reuse-only under the same binders. The equation
        // and its proof share the loop body and its parameter types.
        let eq_ty = self.walk(module, &mut db, eq_ty)?;
        debug_assert!(self.ctx.is_empty() && self.scope_id == 0);
        let eq_proof = self.walk(module, &mut db, eq_proof)?;
        Ok((eq_ty, eq_proof))
    }

    /// Lift proof subterms from the main body of a `fn` or `inst fn`, leaving
    /// its `param_count` outer parameter lambda domains untouched so they stay
    /// pointer-equal to the function's signature.
    pub(crate) fn lift_fn_body(
        &mut self,
        module: &Module,
        fn_name: &str,
        mut body: K,
        param_count: usize,
    ) -> Result<(K, Vec<(String, Decl)>)> {
        let _phase = trace::phase_of("elab", "lift");
        let mut db = module.db.borrow_mut();
        self.loop_entries.clear();
        if self.had_non_irr_loop_lift && !self.lifted_ids.is_empty() {
            // Tactics (such as `by omega`) that ran after a loop may have copied
            // the unlifted loop term into their certificates; rewrite those copies
            // via exact cache hits so they stay definitionally equal to the lifted loop.
            self.begin("", false, true);
            body = self.peel_outer_params(module, &mut db, body, param_count)?;
        }
        self.begin(fn_name, true, false);
        let out = self.peel_outer_params(module, &mut db, body, param_count)?;
        Ok((out, std::mem::take(&mut self.emitted)))
    }

    fn begin(&mut self, owner: &str, create: bool, in_loop: bool) {
        self.owner.clear();
        self.owner.push_str(owner);
        self.used_names.clear();
        self.counter = 0;
        self.emitted.clear();
        self.create = create;
        self.in_loop = in_loop;
        self.only_irrelevant = false;
        self.max_ctx = None;
        self.ctx.clear();
        self.scope_id = 0;
        self.next_scope = 1;
        self.scope_trie.clear();
        self.walk_memo.clear();
        self.walk_steps = 0;
        self.irr_locked.clear();
    }

    /// Mark all subterms reachable from any `only_irrelevant = true` context
    /// inside `root`, so DAG-shared subterms (such as `after_lets`-bound calls
    /// that also appear in `Bool::rec` scrutinees or dependent indices) are
    /// walked consistently with `only_irrelevant = true` everywhere.
    fn mark_irr_locked(&mut self, db: &KDb, root: K) {
        let mut seen_free: HashSet<K> = HashSet::default();
        let mut seen_irr: HashSet<K> = HashSet::default();
        let mut stack: Vec<(K, bool)> = vec![(root, false)];
        while let Some((e, locked)) = stack.pop() {
            let Some(node) = db.view(e) else { continue };
            match node.tag {
                Tag::Var | Tag::Const | Tag::Sort | Tag::Unit | Tag::Triv | Tag::Empty
                | Tag::SEmpty | Tag::Nat | Tag::Zero | Tag::NatLit | Tag::NatBig => continue,
                _ => {}
            }
            if locked {
                if !seen_irr.insert(e) { continue }
                self.irr_locked.insert(e);
                for child in node.children() {
                    stack.push((child, true));
                }
                continue;
            }
            if !seen_free.insert(e) { continue }
            match node.tag {
                Tag::Pi | Tag::Sigma | Tag::Id | Tag::SEq | Tag::Refl | Tag::SRefl | Tag::Squash => {
                    for child in node.children() { stack.push((child, true)); }
                }
                Tag::Lam | Tag::ElimEmpty | Tag::ElimSEmpty | Tag::MkSquash => {
                    let [a, b] = kids2(node);
                    stack.push((a, true));
                    stack.push((b, false));
                }
                Tag::ElimNat => {
                    let [motive, z, s, n] = kids4(node);
                    stack.push((motive, true));
                    stack.push((z, false));
                    stack.push((s, false));
                    stack.push((n, true));
                }
                Tag::ElimSquash | Tag::J => {
                    let [motive, b, c] = kids3(node);
                    stack.push((motive, true));
                    stack.push((b, false));
                    stack.push((c, true));
                }
                Tag::Pair => {
                    let [sigma_ty, a, b] = kids3(node);
                    stack.push((sigma_ty, true));
                    let a_locked = db.view(sigma_ty).filter(|n| n.tag == Tag::Sigma).is_some_and(|snode| {
                        let [dom_a, cod_b] = kids2(snode);
                        is_type_domain(db, dom_a) || (depends_on(db, cod_b, 0) && !is_irrelevant_type(db, dom_a))
                    });
                    stack.push((a, a_locked));
                    stack.push((b, false));
                }
                Tag::App => {
                    let (head, args) = unwind_app(db, e);
                    let Some(hnode) = db.view(head) else { continue };
                    match hnode.tag {
                        Tag::Lam => {
                            let [dom, body] = kids2(hnode);
                            stack.push((dom, true));
                            let arg0_locked = is_type_domain(db, dom)
                                || (depends_on(db, body, 0) && !is_irrelevant_type(db, dom) && !is_safe_have_body(db, body));
                            if let Some(&arg0) = args.first() { stack.push((arg0, arg0_locked)); }
                            stack.push((body, false));
                            for &a in args.iter().skip(1) { stack.push((a, false)); }
                        }
                        Tag::Const => {
                            let fn_id = hnode.operands[0];
                            let mut raw_ty = self.extra_types.get(&fn_id).copied().or_else(|| db.decl_type(fn_id).ok());
                            for &arg in &args {
                                let arg_locked = if let Some(ty) = raw_ty
                                    && let Some(pnode) = db.view(ty).filter(|n| n.tag == Tag::Pi)
                                {
                                    let [dom, cod] = kids2(pnode);
                                    raw_ty = Some(cod);
                                    is_type_domain(db, dom) || (depends_on(db, cod, 0) && !is_irrelevant_type(db, dom))
                                } else {
                                    raw_ty = None;
                                    false
                                };
                                stack.push((arg, arg_locked));
                            }
                        }
                        _ => {
                            stack.push((head, false));
                            for &a in &args { stack.push((a, false)); }
                        }
                    }
                }
                _ => {
                    for child in node.children() { stack.push((child, false)); }
                }
            }
        }
    }

    fn fresh_name(&mut self, hint: Option<&str>) -> String {
        let base = match hint {
            Some(label) if !label.is_empty() => format!("{}#proof/{label}", self.owner),
            _ => {
                let n = self.counter;
                self.counter += 1;
                format!("{}#proof/{n}", self.owner)
            }
        };
        if self.used_names.insert(base.clone()) {
            return base;
        }
        let mut k = 2usize;
        loop {
            let cand = format!("{base}_{k}");
            if self.used_names.insert(cand.clone()) {
                return cand;
            }
            k += 1;
        }
    }

    fn peel_outer_params(
        &mut self,
        module: &Module,
        db: &mut KDb,
        expr: K,
        param_count: usize,
    ) -> Result<K> {
        if self.ctx.len() < param_count
            && let Some(node) = db.view(expr)
            && node.tag == Tag::Lam
        {
            let [dom, body] = kids2(node);
            let prev_scope = self.push_binder(dom);
            let body2 = self.peel_outer_params(module, db, body, param_count)?;
            self.pop_binder(prev_scope);
            return if body2 == body {
                Ok(expr)
            } else {
                db.make(Tag::Lam, &[dom, body2]).map_err(|_| "arena overflow".into())
            };
        }
        self.walk(module, db, expr)
    }

    /// Peel the `outer_uses` outer lambdas of a loop definition untouched, then
    /// walk the body (constraining nested `P`/`test`/`step`/`cond` lifts when
    /// `packed` is true while still allowing direct proof args like `less`).
    fn walk_loop_top(
        &mut self,
        module: &Module,
        db: &mut KDb,
        expr: K,
        outer_uses: usize,
        packed: bool,
    ) -> Result<K> {
        if self.ctx.len() < outer_uses
            && let Some(node) = db.view(expr)
            && node.tag == Tag::Lam
        {
            let [dom, body] = kids2(node);
            let prev_scope = self.push_binder(dom);
            let body2 = self.walk_loop_top(module, db, body, outer_uses, packed)?;
            self.pop_binder(prev_scope);
            return if body2 == body {
                Ok(expr)
            } else {
                db.make(Tag::Lam, &[dom, body2]).map_err(|_| "arena overflow".into())
            };
        }
        // At the top-level `Loop::*` call: allow lifting direct proof arguments
        // (such as `Loop::repeat`'s `less`) freely (`self.max_ctx = None`). When
        // `packed` is true, mark the start of the state binders for walks into
        // non-proof arguments (`P`, `test`, `step`, `cond`, etc.).
        let nested_max_ctx = packed.then_some(outer_uses);
        let (head, args) = unwind_app(db, expr);
        if !args.is_empty()
            && let Some(hnode) = db.view(head)
            && hnode.tag == Tag::Const
            && let Some(ty) = self.const_type(module, db, head, hnode.operands[0])?
        {
            return self.walk_const_app(
                module,
                db,
                expr,
                head,
                hnode.operands[0],
                ty,
                &args,
                nested_max_ctx,
                false,
            );
        }
        if let Some(limit) = nested_max_ctx {
            let prev = self.max_ctx.replace(limit);
            let res = self.walk(module, db, expr);
            self.max_ctx = prev;
            res
        } else {
            self.walk(module, db, expr)
        }
    }

    fn push_binder(&mut self, dom: K) -> usize {
        self.ctx.push(dom);
        let prev = self.scope_id;
        let next = *self.scope_trie.entry((prev, dom)).or_insert_with(|| {
            let id = self.next_scope;
            self.next_scope += 1;
            id
        });
        self.scope_id = next;
        prev
    }

    fn pop_binder(&mut self, prev_scope: usize) {
        self.ctx.pop();
        self.scope_id = prev_scope;
    }

    /// Whether `cid` can have a proof-irrelevant parameter lifted directly in
    /// `walk_const_app` (i.e. `in_loop` or a record constructor, with at least
    /// one parameter whose domain is `is_irrelevant_type`).
    fn const_takes_irr_proof(&mut self, module: &Module, db: &KDb, cid: u32) -> bool {
        let key = (cid, self.in_loop);
        if let Some(&cached) = self.const_irr_memo.get(&key) {
            return cached;
        }
        let ctor_fam = module
            .built_by(cid)
            .and_then(|fam_id| module.families.get(&fam_id));
        let record_ctor = ctor_fam.is_some_and(|f| f.eta && !f.co);
        let res = if !self.in_loop && !record_ctor {
            false
        } else if ctor_fam.is_some_and(|f| !f.prop_fields.is_empty()) {
            true
        } else if let Some(mut ty) = self.extra_types.get(&cid).copied().or_else(|| db.decl_type(cid).ok()) {
            let mut found = false;
            for _ in 0..64 {
                let Some(pnode) = db.view(ty) else { break };
                if pnode.tag != Tag::Pi { break }
                let [dom, cod] = kids2(pnode);
                if is_irrelevant_type(db, dom) {
                    found = true;
                    break;
                }
                ty = cod;
            }
            found
        } else {
            false
        };
        self.const_irr_memo.insert(key, res);
        res
    }

    /// O(DAG size) pre-check (independent of `scope_id`): whether `expr`
    /// contains any subterm that `walk_type` could lift in `create == true`
    /// mode (or reuse when `!self.create`). Skips pure type DAGs like deeply
    /// nested `ElimNat` motives in O(1) without pushing binders.
    fn has_irr_target(&mut self, module: &Module, db: &KDb, expr: K) -> bool {
        let has_cache = !self.lifted_ids.is_empty();
        let key = (expr, self.in_loop, has_cache);
        if let Some(&cached) = self.irr_target_memo.get(&key) {
            return cached;
        }
        let Some(node) = db.view(expr) else { return false };
        let res = match node.tag {
            Tag::Var | Tag::Const | Tag::Sort | Tag::Unit | Tag::Triv | Tag::Empty
            | Tag::SEmpty | Tag::Nat | Tag::Zero | Tag::NatLit | Tag::NatBig => false,
            Tag::MkSquash => self.in_loop || has_cache,
            Tag::Pair => {
                let [sigma_ty, a, b] = kids3(node);
                let irr_sigma = db.view(sigma_ty).is_some_and(|s| {
                    if s.tag != Tag::Sigma { return false }
                    let [dom_a, cod_b] = kids2(s);
                    is_type_domain(db, dom_a) || is_irrelevant_type(db, dom_a) || is_irrelevant_type(db, cod_b)
                });
                irr_sigma
                    || self.has_irr_target(module, db, sigma_ty)
                    || self.has_irr_target(module, db, a)
                    || self.has_irr_target(module, db, b)
            }
            Tag::App => {
                let (head, args) = unwind_app(db, expr);
                let direct = match db.view(head) {
                    Some(hnode) if hnode.tag == Tag::Const => self.const_takes_irr_proof(module, db, hnode.operands[0]),
                    Some(hnode) if hnode.tag == Tag::Lam => is_irrelevant_type(db, kids2(hnode)[0]),
                    _ => false,
                };
                direct
                    || self.has_irr_target(module, db, head)
                    || args.into_iter().any(|a| self.has_irr_target(module, db, a))
            }
            _ => {
                let (kids, n) = kids_buf(node, expr);
                kids[..n].iter().any(|&c| self.has_irr_target(module, db, c))
            }
        };
        self.irr_target_memo.insert(key, res);
        res
    }

    /// Walk a type or proof-annotation subterm where only definitionally
    /// proof-irrelevant terms may be newly lifted (and any already-lifted term
    /// may be reused in reuse-only mode), keeping terms and their own types
    /// pointer-equal.
    fn walk_type(&mut self, module: &Module, db: &mut KDb, expr: K) -> Result<K> {
        if self.create && !self.has_irr_target(module, db, expr) {
            return Ok(expr);
        }
        if !self.create && self.lifted_ids.is_empty() {
            return Ok(expr);
        }
        let prev_irr = std::mem::replace(&mut self.only_irrelevant, true);
        let res = self.walk(module, db, expr);
        self.only_irrelevant = prev_irr;
        res
    }

    fn walk(&mut self, module: &Module, db: &mut KDb, expr: K) -> Result<K> {
        let Some(node) = db.view(expr) else { return Ok(expr) };
        // Fast path for leaves.
        match node.tag {
            Tag::Var | Tag::Const | Tag::Sort | Tag::Unit | Tag::Triv | Tag::Empty
            | Tag::SEmpty | Tag::Nat | Tag::Zero | Tag::NatLit | Tag::NatBig => return Ok(expr),
            _ => {}
        }
        let prev_irr = self.only_irrelevant;
        if self.create && self.in_loop && !self.only_irrelevant && self.irr_locked.contains(&expr) {
            self.only_irrelevant = true;
        }
        if self.create && self.only_irrelevant && !self.has_irr_target(module, db, expr) {
            self.only_irrelevant = prev_irr;
            return Ok(expr);
        }
        let scope = if node.loose_bvars == 0 { 0 } else { self.scope_id };
        let key = (expr, scope, self.create, self.only_irrelevant, self.max_ctx);
        if let Some(&cached) = self.walk_memo.get(&key) {
            self.only_irrelevant = prev_irr;
            return Ok(cached);
        }
        if self.create && !self.in_loop {
            if self.walk_steps >= MAX_FN_WALK_STEPS {
                self.only_irrelevant = prev_irr;
                return Ok(expr);
            }
            self.walk_steps += 1;
        }
        let res = self.walk_node(module, db, expr);
        self.only_irrelevant = prev_irr;
        let out = res?;
        self.walk_memo.insert(key, out);
        Ok(out)
    }

    fn walk_node(&mut self, module: &Module, db: &mut KDb, expr: K) -> Result<K> {
        let Some(node) = db.view(expr) else { return Ok(expr) };
        let out = match node.tag {
            Tag::Pi | Tag::Sigma => {
                let [dom, cod] = kids2(node);
                let dom2 = self.walk_type(module, db, dom)?;
                let prev = self.push_binder(dom2);
                let cod2 = self.walk_type(module, db, cod)?;
                self.pop_binder(prev);
                if dom2 == dom && cod2 == cod {
                    expr
                } else {
                    db.make(node.tag, &[dom2, cod2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::Id | Tag::SEq => {
                let [ty, lhs, rhs] = kids3(node);
                let ty2 = self.walk_type(module, db, ty)?;
                let lhs2 = self.walk_type(module, db, lhs)?;
                let rhs2 = self.walk_type(module, db, rhs)?;
                if ty2 == ty && lhs2 == lhs && rhs2 == rhs {
                    expr
                } else {
                    db.make(node.tag, &[ty2, lhs2, rhs2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::Refl | Tag::SRefl => {
                let [ty, x] = kids2(node);
                let ty2 = self.walk_type(module, db, ty)?;
                let x2 = self.walk_type(module, db, x)?;
                if ty2 == ty && x2 == x {
                    expr
                } else {
                    db.make(node.tag, &[ty2, x2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::Squash => {
                let ty = node.children().next().unwrap();
                let ty2 = self.walk_type(module, db, ty)?;
                if ty2 == ty { expr } else { db.make(Tag::Squash, &[ty2]).map_err(|_| "arena overflow")? }
            }
            Tag::Lam => {
                let [dom, body] = kids2(node);
                let dom2 = self.walk_type(module, db, dom)?;
                let prev = self.push_binder(dom2);
                let body2 = self.walk(module, db, body)?;
                self.pop_binder(prev);
                if dom2 == dom && body2 == body {
                    expr
                } else {
                    db.make(Tag::Lam, &[dom2, body2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::Fst | Tag::Snd | Tag::Succ | Tag::UnsquashEmpty => {
                let x = node.children().next().unwrap();
                let x2 = self.walk(module, db, x)?;
                if x2 == x { expr } else { db.make(node.tag, &[x2]).map_err(|_| "arena overflow")? }
            }
            Tag::ElimEmpty | Tag::ElimSEmpty => {
                let [ty, e] = kids2(node);
                let ty2 = self.walk_type(module, db, ty)?;
                let e2 = self.walk(module, db, e)?;
                if ty2 == ty && e2 == e { expr } else { db.make(node.tag, &[ty2, e2]).map_err(|_| "arena overflow")? }
            }
            Tag::MkSquash => {
                let [ty, body] = kids2(node);
                let ty2 = self.walk_type(module, db, ty)?;
                let expr2 = if ty2 == ty {
                    expr
                } else {
                    db.make(Tag::MkSquash, &[ty2, body]).map_err(|_| "arena overflow")?
                };
                if self.in_loop || !self.create {
                    let sq_ty = db.make(Tag::Squash, &[ty2]).map_err(|_| "arena overflow")?;
                    self.try_lift_or_walk(module, db, expr2, sq_ty, None, true, true)?
                } else if !self.lifted_ids.is_empty() {
                    let prev_create = std::mem::replace(&mut self.create, false);
                    let sq_ty = db.make(Tag::Squash, &[ty2]).map_err(|_| "arena overflow")?;
                    let res = self.try_lift_or_walk(module, db, expr2, sq_ty, None, true, true);
                    self.create = prev_create;
                    res?
                } else {
                    expr2
                }
            }
            Tag::Pair => {
                let [sigma_ty, a, b] = kids3(node);
                let sigma_ty2 = self.walk_type(module, db, sigma_ty)?;
                let (a2, b2) = if let Some(snode) = db.view(sigma_ty2) && snode.tag == Tag::Sigma {
                    let [dom_a, cod_b] = kids2(snode);
                    let dep_a = depends_on(db, cod_b, 0);
                    let irr_a = is_irrelevant_type(db, dom_a);
                    let a2 = if is_type_domain(db, dom_a) {
                        self.walk_type(module, db, a)?
                    } else if (!self.create || irr_a || (!dep_a && !self.only_irrelevant))
                        && self.is_proof_type(module, db, dom_a, !self.in_loop)
                    {
                        self.try_lift_or_walk(module, db, a, dom_a, None, true, irr_a)?
                    } else {
                        let prev_irr = self.only_irrelevant;
                        if dep_a && !irr_a { self.only_irrelevant = true; }
                        let res = self.walk(module, db, a)?;
                        self.only_irrelevant = prev_irr;
                        res
                    };
                    let mut fuel = k::Fuel::new(GAS);
                    let b2 = if let Ok(ty_b) = db.subst_metered(cod_b, a2, &mut fuel) {
                        let irr_b = is_irrelevant_type(db, ty_b);
                        if is_type_domain(db, ty_b) {
                            self.walk_type(module, db, b)?
                        } else if (!self.create || irr_b || !self.only_irrelevant)
                            && self.is_proof_type(module, db, ty_b, !self.in_loop)
                        {
                            self.try_lift_or_walk(module, db, b, ty_b, None, true, irr_b)?
                        } else {
                            self.walk(module, db, b)?
                        }
                    } else {
                        self.walk(module, db, b)?
                    };
                    (a2, b2)
                } else {
                    (self.walk(module, db, a)?, self.walk(module, db, b)?)
                };
                if sigma_ty2 == sigma_ty && a2 == a && b2 == b {
                    expr
                } else {
                    db.make(Tag::Pair, &[sigma_ty2, a2, b2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::ElimNat => {
                let [motive, z, s, n] = kids4(node);
                let motive2 = self.walk_type(module, db, motive)?;
                let z2 = self.walk(module, db, z)?;
                let s2 = self.walk(module, db, s)?;
                let prev_irr = std::mem::replace(&mut self.only_irrelevant, true);
                let n2 = self.walk(module, db, n)?;
                self.only_irrelevant = prev_irr;
                if motive2 == motive && z2 == z && s2 == s && n2 == n {
                    expr
                } else {
                    db.make(Tag::ElimNat, &[motive2, z2, s2, n2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::ElimSquash => {
                let [motive, body, sq] = kids3(node);
                let motive2 = self.walk_type(module, db, motive)?;
                let body2 = self.walk(module, db, body)?;
                let prev_irr = std::mem::replace(&mut self.only_irrelevant, true);
                let sq2 = self.walk(module, db, sq)?;
                self.only_irrelevant = prev_irr;
                if motive2 == motive && body2 == body && sq2 == sq {
                    expr
                } else {
                    db.make(Tag::ElimSquash, &[motive2, body2, sq2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::J => {
                let [motive, refl_case, eq] = kids3(node);
                let motive2 = self.walk_type(module, db, motive)?;
                let r2 = self.walk(module, db, refl_case)?;
                let prev_irr = std::mem::replace(&mut self.only_irrelevant, true);
                let eq2 = self.walk(module, db, eq)?;
                self.only_irrelevant = prev_irr;
                if motive2 == motive && r2 == refl_case && eq2 == eq {
                    expr
                } else {
                    db.make(Tag::J, &[motive2, r2, eq2]).map_err(|_| "arena overflow")?
                }
            }
            Tag::App => {
                let (head, args) = unwind_app(db, expr);
                let Some(hnode) = db.view(head) else { return Ok(expr) };
                match hnode.tag {
                    Tag::Const => {
                        let fn_id = hnode.operands[0];
                        if let Some(ty) = self.const_type(module, db, head, fn_id)? {
                            self.walk_const_app(module, db, expr, head, fn_id, ty, &args, None, false)?
                        } else {
                            self.walk_plain_app(module, db, expr, head, &args)?
                        }
                    }
                    Tag::Lam => {
                        // Beta redex: `have h: P := v; body` or `after_lets`.
                        let [dom, body] = kids2(hnode);
                        let dom_new = self.walk_type(module, db, dom)?;
                        let mut changed = dom_new != dom;
                        let arg0 = args[0];
                        let dep0 = depends_on(db, body, 0);
                        let irr0 = is_irrelevant_type(db, dom_new);
                        let arg0_new = if is_type_domain(db, dom_new) {
                            self.walk_type(module, db, arg0)?
                        } else if self.is_proof_type(module, db, dom_new, false)
                            && (!self.create || irr0 || (!dep0 && !self.only_irrelevant))
                        {
                            self.try_lift_or_walk(module, db, arg0, dom_new, None, true, irr0)?
                        } else {
                            let prev_irr = self.only_irrelevant;
                            if dep0 && !irr0 && !is_safe_have_body(db, body) {
                                self.only_irrelevant = true;
                            }
                            let res = self.walk(module, db, arg0)?;
                            self.only_irrelevant = prev_irr;
                            res
                        };
                        if arg0_new != arg0 { changed = true; }
                        let prev = self.push_binder(dom_new);
                        let body_new = self.walk(module, db, body)?;
                        self.pop_binder(prev);
                        if body_new != body { changed = true; }
                        let mut new_args = Vec::with_capacity(args.len());
                        new_args.push(arg0_new);
                        for &a in &args[1..] {
                            let a2 = self.walk(module, db, a)?;
                            if a2 != a { changed = true; }
                            new_args.push(a2);
                        }
                        if !changed {
                            expr
                        } else {
                            let head_new = if dom_new == dom && body_new == body {
                                head
                            } else {
                                db.make(Tag::Lam, &[dom_new, body_new]).map_err(|_| "arena overflow")?
                            };
                            rebuild_app(db, head_new, &new_args)?
                        }
                    }
                    _ => self.walk_plain_app(module, db, expr, head, &args)?,
                }
            }
            _ => expr,
        };
        Ok(out)
    }

    fn walk_plain_app(&mut self, module: &Module, db: &mut KDb, expr: K, head: K, args: &[K]) -> Result<K> {
        let head2 = self.walk(module, db, head)?;
        let mut changed = head2 != head;
        let mut new_args = Vec::with_capacity(args.len());
        for &a in args {
            let a2 = self.walk(module, db, a)?;
            if a2 != a { changed = true; }
            new_args.push(a2);
        }
        if !changed { Ok(expr) } else { rebuild_app(db, head2, &new_args) }
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_const_app(
        &mut self,
        module: &Module,
        db: &mut KDb,
        expr: K,
        head: K,
        fn_id: u32,
        mut cur_ty: K,
        args: &[K],
        nested_max_ctx: Option<usize>,
        inside_squash: bool,
    ) -> Result<K> {
        let ctor_family = module.built_by(fn_id).and_then(|fam_id| module.families.get(&fam_id));
        // Outside loops, records and squashes, only the shapes of the
        // domains and the binder dependencies affect the walk. Substituting
        // an earlier argument cannot make the codomain mention this binder.
        let plain = !self.in_loop && !inside_squash && ctor_family.is_none()
            && fixed_domains(db, cur_ty, args.len());
        let mut raw_ty = cur_ty;
        let mut changed = false;
        let mut new_args = Vec::with_capacity(args.len());
        for (idx, &arg) in args.iter().enumerate() {
            let pi = db.view(cur_ty).filter(|n| n.tag == Tag::Pi);
            let Some(pnode) = pi else {
                // Remaining arguments beyond visible `Pi`s: walk plainly.
                let prev_max = nested_max_ctx.map(|m| self.max_ctx.replace(m));
                let a2 = self.walk(module, db, arg)?;
                if let Some(old) = prev_max { self.max_ctx = old; }
                if a2 != arg { changed = true; }
                new_args.push(a2);
                continue;
            };
            let [dom, cod] = kids2(pnode);
            let raw_pos = if plain {
                PropPos::Concrete
            } else if let Some(rnode) = db.view(raw_ty).filter(|n| n.tag == Tag::Pi) {
                let [raw_dom, raw_cod] = kids2(rnode);
                raw_ty = raw_cod;
                raw_prop_pos(db, raw_dom, idx, ctor_family)
            } else {
                PropPos::Concrete
            };
            let new_arg = if is_type_domain(db, dom) {
                let prev_max = nested_max_ctx.map(|m| self.max_ctx.replace(m));
                let res = self.walk_type(module, db, arg)?;
                if let Some(old) = prev_max { self.max_ctx = old; }
                res
            } else {
                let record_ctor = ctor_family.is_some_and(|f| f.eta && !f.co);
                let class_ctor = ctor_family.is_some_and(|f| f.class);
                let dep = depends_on(db, cod, 0);
                let irrelevant = is_irrelevant_type(db, dom);
                let is_prop = match raw_pos {
                    PropPos::Guaranteed => true,
                    PropPos::Concrete => {
                        if irrelevant && (record_ctor || self.in_loop || inside_squash) {
                            true
                        } else if class_ctor || self.in_loop || inside_squash {
                            self.is_proof_type(module, db, dom, false)
                        } else if record_ctor {
                            self.is_proof_type(module, db, dom, true)
                        } else {
                            false
                        }
                    }
                    PropPos::TypeParam => false,
                };
                let can_lift = is_prop
                    && (!self.create || irrelevant || (!dep && (inside_squash || !self.only_irrelevant)));
                if can_lift {
                    let hint = ctor_family.and_then(|fam| {
                        let field = idx.checked_sub(fam.params.len())?;
                        fam.projections.get(field).map(String::as_str)
                    });
                    self.try_lift_or_walk(module, db, arg, dom, hint, false, irrelevant || inside_squash)?
                } else {
                    let prev_max = nested_max_ctx.map(|m| self.max_ctx.replace(m));
                    let prev_irr = self.only_irrelevant;
                    if dep && !irrelevant { self.only_irrelevant = true; }
                    let res = self.walk(module, db, arg)?;
                    self.only_irrelevant = prev_irr;
                    if let Some(old) = prev_max { self.max_ctx = old; }
                    res
                }
            };
            if new_arg != arg { changed = true; }
            new_args.push(new_arg);
            if idx + 1 < args.len() {
                if plain || db.view(cod).is_some_and(|n| n.loose_bvars == 0) {
                    cur_ty = cod;
                } else {
                    let mut fuel = k::Fuel::new(GAS);
                    cur_ty = match db.subst_metered(cod, new_arg, &mut fuel) {
                        Ok(next) => next,
                        Err(_) => break,
                    };
                }
            }
        }
        // Append any remaining args if `subst_metered` ran out of fuel.
        for &arg in &args[new_args.len()..] {
            new_args.push(arg);
        }
        if !changed { Ok(expr) } else { rebuild_app(db, head, &new_args) }
    }

    /// Attempt to lift `arg: dom` (or reuse an existing lifted theorem).
    /// If `arg` is not lifted (e.g. trivial, restricted by `max_ctx`, or not in
    /// cache during reuse-only mode), optionally walks inside `arg` when
    /// `walk_on_skip` is true (or during reuse-only mode).
    #[allow(clippy::too_many_arguments)]
    fn try_lift_or_walk(
        &mut self,
        module: &Module,
        db: &mut KDb,
        mut arg: K,
        dom: K,
        hint: Option<&str>,
        walk_on_skip: bool,
        irrelevant_site: bool,
    ) -> Result<K> {
        // Never lift a `Unit`-typed runtime statement (e.g. `unpin_buf(g);`, a linear consumer
        // returning `Unit`, or a `Unit`-returning `extern C fn`) into an opaque proof theorem.
        if db.view(dom).is_some_and(|n| n.tag == Tag::Unit)
            && mentions_unit_effect(module, db, arg, *self.has_linear.get_or_insert_with(|| module.families.values().any(|f| f.linear)))
        {
            return self.walk(module, db, arg);
        }
        // Keep `MkSquash` on the outside and lift its inner proof so `is_trivial`
        // inspects the proof rather than the type and unifiers can still match
        // `MkSquash(_, ?h)` against `MkSquash(_, f#proof/0(...))`.
        // When the inner proof is already a call `T(args...)` to an opaque theorem
        // (e.g. `Matrix::word_inside(and_proof)`), lift its proof arguments first
        // so callers matching `MkSquash(_, T(?h))` still solve `?h`.
        if let Some(anode) = db.view(arg) && anode.tag == Tag::MkSquash {
            let [sq_ty, sq_body] = kids2(anode);
            let sq_ty2 = self.walk_type(module, db, sq_ty)?;
            if (self.create || !self.lifted_ids.is_empty()) && !self.is_trivial(module, db, sq_body) {
                let (head, args) = unwind_app(db, sq_body);
                if !args.is_empty()
                    && let Some(hnode) = db.view(head)
                    && hnode.tag == Tag::Const
                    && is_opaque_head(module, hnode.operands[0])
                    && module.declared_name(hnode.operands[0]).is_some_and(|n| !n.starts_with('#'))
                    && let Some(hty) = self.const_type(module, db, head, hnode.operands[0])?
                {
                    let prev_irr = std::mem::replace(&mut self.only_irrelevant, true);
                    let stepped = self.walk_const_app(
                        module,
                        db,
                        sq_body,
                        head,
                        hnode.operands[0],
                        hty,
                        &args,
                        None,
                        true,
                    );
                    self.only_irrelevant = prev_irr;
                    let stepped = stepped?;
                    if stepped != sq_body {
                        return db.make(Tag::MkSquash, &[sq_ty2, stepped]).map_err(|_| "arena overflow".into());
                    }
                }
            }
            let prev_irr = std::mem::replace(&mut self.only_irrelevant, true);
            let body2 = self.try_lift_or_walk(module, db, sq_body, sq_ty2, hint, true, true)?;
            self.only_irrelevant = prev_irr;
            return if sq_ty2 == sq_ty && body2 == sq_body {
                Ok(arg)
            } else {
                db.make(Tag::MkSquash, &[sq_ty2, body2]).map_err(|_| "arena overflow".into())
            };
        }
        // First reuse any already-lifted theorems mentioned inside `arg` so that
        // e.g. `less` sees lifted theorems from `P`, `test`, and `after` consistently.
        if self.create && !self.lifted_ids.is_empty() {
            let prev_create = std::mem::replace(&mut self.create, false);
            arg = self.walk(module, db, arg)?;
            self.create = prev_create;
        }
        if (!self.create || irrelevant_site || !self.only_irrelevant)
            && let Some(call) = self.lift_proof(module, db, arg, dom, hint, irrelevant_site)?
        {
            if self.create && self.in_loop && !irrelevant_site {
                self.had_non_irr_loop_lift = true;
            }
            return Ok(call);
        }
        if !self.create {
            let arg2 = self.walk(module, db, arg)?;
            if arg2 != arg
                && let Some(call) = self.lift_proof(module, db, arg2, dom, hint, irrelevant_site)?
            {
                return Ok(call);
            }
            return Ok(arg2);
        }
        if walk_on_skip {
            self.walk(module, db, arg)
        } else if self.max_ctx.is_some() && !irrelevant_site {
            // A proof mentioning the packed state stays in place. Its
            // squashed arguments must still match copies of this term
            // visited under a dependent argument or inside a type.
            self.walk_type(module, db, arg)
        } else {
            Ok(arg)
        }
    }

    /// Build or look up a lifted theorem for `arg: dom` in the current `self.ctx`.
    fn lift_proof(
        &mut self,
        module: &Module,
        db: &mut KDb,
        arg: K,
        dom: K,
        hint: Option<&str>,
        irrelevant_site: bool,
    ) -> Result<Option<K>> {
        // Lifts created only for an irrelevant position cannot supply a
        // relevant argument, even by matching a loop pattern.
        let need_non_irr = !self.create && !irrelevant_site;
        if need_non_irr && self.non_irr_ids.is_empty() { return Ok(None) }
        if self.is_trivial(module, db, arg) {
            return Ok(None);
        }
        // Reduce dead beta redexes (such as `(λ A at => ...)(A, at)` from class
        // projections) ONLY when doing so actually drops an unused outer binder
        // from `kept`. Leaving `dom` untouched otherwise keeps lifted theorem
        // types syntactically identical to expected parameter types (e.g.
        // `Loop::repeat`'s `m(after i h) < m(i)`), avoiding expensive unfolding
        // in K1's `def_eq`.
        let ctx_len = self.ctx.len();
        let used_of = |db: &KDb, a: K, d: K, ctx: &[K]| {
            let mut used = vec![false; ctx_len];
            collect_free_vars(db, a, ctx_len, &mut used);
            collect_free_vars(db, d, ctx_len, &mut used);
            for pos in (0..ctx_len).rev() {
                if used[pos] {
                    collect_free_vars(db, ctx[pos], pos, &mut used[..pos]);
                }
            }
            used
        };
        let raw_used = used_of(db, arg, dom, &self.ctx);
        let has_used = raw_used.iter().any(|&b| b);
        let mut ctx_clean: Vec<K> = Vec::new();
        let (arg, dom, used, ctx_for_close): (K, K, Vec<bool>, &[K]) = if !has_used {
            (arg, dom, raw_used, &self.ctx)
        } else {
            let arg_clean = self.clean_dead(db, arg);
            let dom_clean = self.clean_dead(db, dom);
            let mut any_clean_change = arg_clean != arg || dom_clean != dom;
            for pos in 0..ctx_len {
                if raw_used[pos] {
                    let d = self.ctx[pos];
                    let dc = self.clean_dead(db, d);
                    if dc != d {
                        if ctx_clean.is_empty() {
                            ctx_clean = self.ctx.clone();
                        }
                        ctx_clean[pos] = dc;
                        any_clean_change = true;
                    }
                }
            }
            if any_clean_change {
                let ctx_slice: &[K] = if ctx_clean.is_empty() { &self.ctx } else { &ctx_clean };
                let clean_used = used_of(db, arg_clean, dom_clean, ctx_slice);
                let dropped_any = (0..ctx_len).any(|i| raw_used[i] && !clean_used[i]);
                if dropped_any {
                    // Only swap `dom` if `dom` itself still mentioned a dropped binder.
                    let mut dom_used = vec![false; ctx_len];
                    collect_free_vars(db, dom, ctx_len, &mut dom_used);
                    let dom_final = if (0..ctx_len).any(|i| dom_used[i] && !clean_used[i]) {
                        dom_clean
                    } else {
                        dom
                    };
                    (arg_clean, dom_final, clean_used, ctx_slice)
                } else {
                    (arg, dom, raw_used, &self.ctx)
                }
            } else {
                (arg, dom, raw_used, &self.ctx)
            }
        };
        let kept: Vec<usize> = (0..ctx_len).filter(|&i| used[i]).collect();

        if self.create && !self.in_loop && hint.is_none() && kept.len() > MAX_FN_LIFT_CTX {
            return Ok(None);
        }
        // The loop equation unpacks the state. Its copy of a relevant term
        // must still match the one in the loop definition. For a squashed
        // index bound the two proofs are interchangeable, so we can abstract
        // over the state once instead of copying the proof at every read.
        if self.create && !irrelevant_site
            && let Some(limit) = self.max_ctx
            && kept.iter().any(|&p| p >= limit)
        {
            return Ok(None);
        }

        // Check exact cache match first (works in both create and reuse-only mode).
        // Beta/projection-normalize the key so duplicate class dictionaries whose
        // binder domains differ only by reducing `same(x, y)` share one theorem.
        let (lifted_ty, lifted_body, inner_ty, inner_body) =
            close_over_kept(db, ctx_for_close, arg, dom, &kept)?;

        if self.create && !self.in_loop && hint.is_none() && kept.len() > 8 {
            let ty_nodes = node_count_capped(db, lifted_ty, 1024);
            if ty_nodes > 512 && node_count_at_most(db, arg, ty_nodes / 2) {
                return Ok(None);
            }
        }

        if let Some((ty, body, id)) = self.first_lift.take() {
            let (key, ty, body) = self.key(module, db, ty, body);
            self.cache.entry(key).or_default().push((ty, body, id));
        }
        let normalized = if self.cache.is_empty() {
            None
        } else {
            let (cache_key, norm_ty, norm_body) = self.key(module, db, lifted_ty, lifted_body);
            let hit = self.cache.get(&cache_key).and_then(|bucket| {
                bucket.iter().find_map(|&(prev_ty, prev_body, thm_id)| {
                    if need_non_irr && !self.non_irr_ids.contains(&thm_id) {
                        return None;
                    }
                    (db.equal(prev_ty, norm_ty) && db.equal(prev_body, norm_body)).then_some(thm_id)
                })
            });
            if let Some(thm_id) = hit {
                if self.create && !irrelevant_site {
                    self.non_irr_ids.insert(thm_id);
                }
                let call = self.apply_kept(db, thm_id, &kept)?;
                return Ok(Some(call));
            }
            Some((cache_key, norm_ty, norm_body))
        };

        // In reuse-only mode (`loop_eq`), also try first-order pattern matching
        // against theorems lifted from the loop body (handles `Condition::yes`
        // substitution introduced by `under_bit`).
        if !self.create {
            for entry in &self.loop_entries {
                if need_non_irr && !self.non_irr_ids.contains(&entry.id) {
                    continue;
                }
                if let Some(bindings) =
                    match_lifted(db, entry.param_count, entry.inner_body, arg, entry.inner_ty, dom)?
                {
                    let head = db.constant(entry.id, &self.levels).map_err(|_| "arena overflow")?;
                    return rebuild_app(db, head, &bindings).map(Some);
                }
            }
            return Ok(None);
        }

        // Allocate a new lifted theorem.
        let thm_id = self.next_id;
        self.next_id += 1;
        let name = self.fresh_name(hint);
        if let Some((key, ty, body)) = normalized {
            self.cache.entry(key).or_default().push((ty, body, thm_id));
        } else {
            self.first_lift = Some((lifted_ty, lifted_body, thm_id));
        }
        self.extra_types.insert(thm_id, lifted_ty);
        self.lifted_ids.insert(thm_id);
        if !irrelevant_site {
            self.non_irr_ids.insert(thm_id);
        }
        self.loop_entries.push(LiftedEntry {
            id: thm_id,
            param_count: kept.len(),
            inner_ty,
            inner_body,
        });
        self.emitted.push((name, Decl::Theorem(lifted_ty, lifted_body)));
        let call = self.apply_kept(db, thm_id, &kept)?;
        Ok(Some(call))
    }

    fn key(&mut self, module: &Module, db: &mut KDb, ty: K, body: K) -> ((u64, u64), K, K) {
        let norm_ty = self.norm_for_key(module, db, ty);
        let norm_body = self.norm_for_key(module, db, body);
        let cache_key = if db.is_interned() {
            (norm_ty.index() as u64, norm_body.index() as u64)
        } else {
            (db.structural_hash(norm_ty).unwrap_or(0), db.structural_hash(norm_body).unwrap_or(0))
        };
        (cache_key, norm_ty, norm_body)
    }

    fn clean_dead(&mut self, db: &mut KDb, expr: K) -> K {
        if let Some(&cached) = self.clean_memo.get(&expr) {
            return cached;
        }
        let cleaned = beta_drop_dead(db, expr, &mut self.clean_memo);
        self.clean_memo.insert(expr, cleaned);
        self.clean_memo.insert(cleaned, cleaned);
        cleaned
    }

    fn norm_for_key(&mut self, module: &Module, db: &mut KDb, expr: K) -> K {
        if let Some(&cached) = self.norm_memo.get(&expr) {
            return cached;
        }
        let norm = normalize(module, db, expr, &mut self.norm_memo);
        self.norm_memo.insert(expr, norm);
        self.norm_memo.insert(norm, norm);
        norm
    }

    fn apply_kept(&self, db: &mut KDb, thm_id: u32, kept: &[usize]) -> Result<K> {
        let ctx_len = self.ctx.len();
        let mut call = db.constant(thm_id, &self.levels).map_err(|_| "arena overflow")?;
        for &old_p in kept {
            let v = db.var((ctx_len - 1 - old_p) as u32).map_err(|_| "arena overflow")?;
            call = db.make(Tag::App, &[call, v]).map_err(|_| "arena overflow")?;
        }
        Ok(call)
    }

    fn const_type(&mut self, module: &Module, db: &mut KDb, head: K, fn_id: u32) -> Result<Option<K>> {
        let raw_ty = if let Some(&ty) = self.extra_types.get(&fn_id) {
            ty
        } else if let Ok(ty) = db.decl_type(fn_id) {
            ty
        } else {
            return Ok(None);
        };
        let arity = if self.extra_types.contains_key(&fn_id) {
            self.univ_params
        } else {
            module.arity(fn_id)
        };
        if arity == 0 {
            return Ok(Some(raw_ty));
        }
        if let Some(&cached) = self.const_ty_cache.get(&(head, raw_ty)) {
            return Ok(cached);
        }
        let res = match db.instantiate_const_levels(raw_ty, head, GAS) {
            Ok(inst) => Some(inst),
            Err(k::Error::Overflow) => return Err("arena overflow".into()),
            Err(_) => None,
        };
        self.const_ty_cache.insert((head, raw_ty), res);
        Ok(res)
    }
}

fn kids2(node: k1_arena::Node) -> [K; 2] {
    let mut it = node.children();
    [it.next().unwrap(), it.next().unwrap()]
}

fn kids3(node: k1_arena::Node) -> [K; 3] {
    let mut it = node.children();
    [it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
}

fn kids4(node: k1_arena::Node) -> [K; 4] {
    let mut it = node.children();
    [it.next().unwrap(), it.next().unwrap(), it.next().unwrap(), it.next().unwrap()]
}

fn kids_buf(node: k1_arena::Node, dummy: K) -> ([K; 4], usize) {
    let mut out = [dummy; 4];
    let mut n = 0;
    for c in node.children() {
        out[n] = c;
        n += 1;
    }
    (out, n)
}

fn unwind_app(db: &KDb, mut expr: K) -> (K, Vec<K>) {
    let mut args = Vec::new();
    while let Some(node) = db.view(expr) && node.tag == Tag::App {
        let [f, a] = kids2(node);
        args.push(a);
        expr = f;
    }
    args.reverse();
    (expr, args)
}

fn rebuild_app(db: &mut KDb, mut head: K, args: &[K]) -> Result<K> {
    for &a in args {
        head = db.make(Tag::App, &[head, a]).map_err(|_| "arena overflow")?;
    }
    Ok(head)
}

/// Whether `root` mentions free de Bruijn variable `target`.
fn depends_on(db: &KDb, root: K, target: u32) -> bool {
    const FAR: u64 = 1 << 63;
    let Some(node) = db.view(root) else { return false };
    if node.loose_bvars <= target { return false }
    if target < 63 {
        let mask = node.free_mask();
        if (mask & (1u64 << target)) == 0 { return false }
        if (mask & FAR) == 0 { return true }
    }
    let mut seen = HashSet::default();
    let mut stack = vec![(root, 0u32)];
    while let Some((id, depth)) = stack.pop() {
        let Some(node) = db.view(id) else { continue };
        let want = target + depth;
        if node.loose_bvars <= want { continue }
        if want < 63 {
            let mask = node.free_mask();
            if (mask & (1u64 << want)) == 0 { continue }
            if (mask & FAR) == 0 { return true }
        }
        if !seen.insert((id, depth)) { continue }
        if node.tag == Tag::Var {
            if node.operands[0] == want { return true }
            continue;
        }
        let binds_second = matches!(node.tag, Tag::Pi | Tag::Lam | Tag::Sigma);
        for (i, child) in node.children().enumerate() {
            let next_depth = if i == 1 && binds_second { depth + 1 } else { depth };
            stack.push((child, next_depth));
        }
    }
    false
}

/// Substitution must expose neither another parameter nor a different
/// result tag in a domain. For instance, instantiating A in (x : A) or
/// (f : Nat → A) might make the argument a proof or a type.
fn fixed_domains(db: &KDb, mut ty: K, count: usize) -> bool {
    for _ in 0..count {
        let Some(n) = db.view(ty).filter(|n| n.tag == Tag::Pi) else { return false };
        let [mut dom, rest] = kids2(n);
        ty = rest;
        for depth in 0..32 {
            let Some(d) = db.view(dom) else { return false };
            if d.tag == Tag::Var && d.operands[0] >= depth { return false }
            if d.tag != Tag::Pi { break }
            dom = kids2(d)[1];
        }
    }
    true
}

/// Whether `dom` is a type/predicate/motive (peeling `Pi`s reaches `Sort`).
fn is_type_domain(db: &KDb, mut dom: K) -> bool {
    for _ in 0..32 {
        let Some(node) = db.view(dom) else { return false };
        match node.tag {
            Tag::Sort => return true,
            Tag::Pi => dom = kids2(node)[1],
            _ => return false,
        }
    }
    false
}

/// Whether every two inhabitants of `ty` are definitionally equal in K1.
fn is_irrelevant_type(db: &KDb, mut ty: K) -> bool {
    for _ in 0..32 {
        let Some(node) = db.view(ty) else { return false };
        match node.tag {
            Tag::SEq | Tag::Squash | Tag::Unit | Tag::Empty | Tag::SEmpty => return true,
            Tag::Pi => ty = kids2(node)[1],
            _ => return false,
        }
    }
    false
}

/// Whether `root` (of type `Unit`) references an `extern C fn`, an Option B `resource_sig`
/// function, or a function taking a `linear` family (which must remain in runtime code rather
/// than being lifted into an opaque proof theorem).
fn mentions_unit_effect(module: &Module, db: &KDb, root: K, has_linear: bool) -> bool {
    if module.registrations.extern_c.is_empty() && module.resource_sigs.is_empty() && !has_linear {
        return false;
    }
    let mut stack = vec![root];
    let mut seen = HashSet::default();
    let mut checked_decls = HashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) { continue }
        let Some(node) = db.view(cur) else { continue };
        if node.tag == Tag::Const {
            let id = node.operands[0];
            if module.registrations.extern_c.contains_key(&id)
                || module.resource_sigs.contains_key(&id)
                || module.is_linear_family(id)
                || module.built_by(id).is_some_and(|fam| module.is_linear_family(fam))
            {
                return true;
            }
            if has_linear && checked_decls.insert(id) && let Ok(dty) = db.decl_type(id) {
                let mut tstack = vec![dty];
                let mut tseen = HashSet::default();
                while let Some(t) = tstack.pop() {
                    if !tseen.insert(t) { continue }
                    let Some(tn) = db.view(t) else { continue };
                    if tn.tag == Tag::Const && module.is_linear_family(tn.operands[0]) {
                        return true;
                    }
                    tstack.extend(tn.children());
                }
            }
        }
        stack.extend(node.children());
    }
    false
}

/// Conservative guard for `have h: P := v; body`: avoid lifting `v` if `body`
/// directly returns an equality/type expression mentioning `Var(0)` (so its
/// inferred type might depend on the specific proof term `v`).
fn is_safe_have_body(db: &KDb, body: K) -> bool {
    let Some(node) = db.view(body) else { return false };
    !matches!(node.tag, Tag::Refl | Tag::SRefl | Tag::Id | Tag::SEq | Tag::Pi | Tag::Sigma | Tag::Sort)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PropPos {
    /// Either the field itself is marked `prop` (e.g. `NativeCode::right`), or
    /// the head of its uninstantiated parameter type is a type-valued `prop`
    /// field of this struct (e.g. `Category::eqv`, `HSetoid::rel`, `Setoid::same`).
    Guaranteed,
    /// Head of uninstantiated parameter type is a generic type parameter
    /// (e.g. `P` in `Or::Inl<P, Q>(x: P)` or `A` in `Option::Some<A>(x: A)`).
    TypeParam,
    /// Concrete type former (check the instantiated domain with `is_proof_type`).
    Concrete,
}

fn raw_prop_pos(db: &KDb, mut raw_dom: K, idx: usize, ctor_family: Option<&nominal::Family>) -> PropPos {
    if let Some(fam) = ctor_family
        && let Some(field) = idx.checked_sub(fam.params.len())
        && fam.prop_fields.contains(&field)
    {
        return PropPos::Guaranteed;
    }
    let mut pi_depth = 0u32;
    for _ in 0..32 {
        let Some(node) = db.view(raw_dom) else { return PropPos::Concrete };
        if node.tag == Tag::Pi {
            raw_dom = kids2(node)[1];
            pi_depth += 1;
        } else {
            break;
        }
    }
    let mut head = raw_dom;
    while let Some(a) = db.view(head) && a.tag == Tag::App { head = kids2(a)[0]; }
    let Some(hnode) = db.view(head) else { return PropPos::Concrete };
    if hnode.tag != Tag::Var { return PropPos::Concrete }
    let v = hnode.operands[0];
    if v < pi_depth { return PropPos::Concrete }
    let outer = (v - pi_depth) as usize;
    let Some(param) = idx.checked_sub(outer + 1) else { return PropPos::TypeParam };
    if let Some(fam) = ctor_family
        && let Some(field) = param.checked_sub(fam.params.len())
        && fam.prop_fields.contains(&field)
    {
        return PropPos::Guaranteed;
    }
    PropPos::TypeParam
}

impl Lifter {
    /// Whether `ty` is a proposition whose inhabitants can be lifted into opaque
    /// theorems without changing computational behavior.
    ///
    /// When `only_prop_rel` is true (plain non-`class` data structs), only
    /// definitionally irrelevant types (`SEq`, `Squash`, `Unit`, `Empty`, `SEmpty`)
    /// and types headed by an explicit `prop` projection (such as `Category::eqv`
    /// or `HSetoid::rel`) qualify — preserving `Refl()` equality on plain data
    /// records carrying `Id` or `Nat::Le` invariants like `Growing`.
    fn is_proof_type(&mut self, module: &Module, db: &mut KDb, ty: K, only_prop_rel: bool) -> bool {
        self.is_proof_type_inner(module, db, ty, 0, only_prop_rel).unwrap_or(false)
    }

    fn is_proof_type_inner(
        &mut self,
        module: &Module,
        db: &mut KDb,
        ty: K,
        depth: usize,
        only_prop_rel: bool,
    ) -> Option<bool> {
        if let Some(&cached) = self.proof_ty_memo.get(&(ty, only_prop_rel)) {
            return Some(cached);
        }
        if depth >= 16 { return None }
        let Some(node) = db.view(ty) else { return Some(false) };
        let res = match node.tag {
            Tag::SEq | Tag::Empty | Tag::SEmpty | Tag::Unit | Tag::Squash => Some(true),
            Tag::Id => Some(!only_prop_rel),
            Tag::Pi => self.is_proof_type_inner(module, db, kids2(node)[1], depth + 1, only_prop_rel),
            _ => {
                let (head, args) = unwind_app(db, ty);
                let Some(hnode) = db.view(head) else { return Some(false) };
                if hnode.tag == Tag::Lam && !args.is_empty() {
                    let mut body = head;
                    let mut applied = 0usize;
                    while applied < args.len() {
                        let Some(bnode) = db.view(body) else { return Some(false) };
                        if bnode.tag != Tag::Lam { break }
                        let [_, inner] = kids2(bnode);
                        let mut fuel = k::Fuel::new(1024);
                        body = match db.subst_metered(inner, args[applied], &mut fuel) {
                            Ok(next) => next,
                            Err(_) => return Some(false),
                        };
                        applied += 1;
                    }
                    if applied < args.len() {
                        let Ok(rebuilt) = rebuild_app(db, body, &args[applied..]) else { return Some(false) };
                        body = rebuilt;
                    }
                    self.is_proof_type_inner(module, db, body, depth + 1, only_prop_rel)
                } else if hnode.tag != Tag::Const {
                    Some(false)
                } else {
                    let cid = hnode.operands[0];
                    if module.prop_projections.contains(&cid)
                        || (!only_prop_rel && module.operations().is_some_and(|ops| cid == ops[2] || cid == ops[3]))
                    {
                        Some(true)
                    } else if let Some(fam) = module.families.get(&cid) {
                        // Only single-constructor non-recursive `eta` `prop struct`s (e.g. `And`, `Iff`),
                        // never `prop inductive Or` (which carries computational branch info in `Decide`).
                        if fam.prop && fam.eta && !fam.co && !fam.recursive() {
                            if args.is_empty() {
                                Some(!only_prop_rel)
                            } else if let Ok(mut fam_ty) = db.decl_type(cid) {
                                let mut saw_type_arg = false;
                                let mut out = None;
                                for (idx, &arg) in args.iter().enumerate() {
                                    let Some(pnode) = db.view(fam_ty) else { break };
                                    if pnode.tag != Tag::Pi { break }
                                    let [dom, cod] = kids2(pnode);
                                    if is_type_domain(db, dom) {
                                        saw_type_arg = true;
                                        match self.is_proof_type_inner(module, db, arg, depth + 1, only_prop_rel) {
                                            Some(true) => {}
                                            Some(false) => { out = Some(Some(false)); break; }
                                            None => { out = Some(None); break; }
                                        }
                                    }
                                    if idx + 1 < args.len() {
                                        if db.view(cod).is_some_and(|n| n.loose_bvars == 0) {
                                            fam_ty = cod;
                                        } else {
                                            let mut fuel = k::Fuel::new(1024);
                                            fam_ty = match db.subst_metered(cod, arg, &mut fuel) {
                                                Ok(next) => next,
                                                Err(_) => { out = Some(Some(false)); break; }
                                            };
                                        }
                                    }
                                }
                                out.unwrap_or(Some(!only_prop_rel || saw_type_arg))
                            } else {
                                Some(false)
                            }
                        } else {
                            Some(false)
                        }
                    } else if let Some(&Some(mut body)) = module.definitions.get(cid as usize) {
                        // Unfold transparent type aliases (e.g. `Not`, `TransEq`, `AlgebraMap`, `There`).
                        let mut applied = 0usize;
                        while applied < args.len() {
                            let Some(bnode) = db.view(body) else { return Some(false) };
                            if bnode.tag != Tag::Lam { break }
                            let [_, inner] = kids2(bnode);
                            let mut fuel = k::Fuel::new(1024);
                            body = match db.subst_metered(inner, args[applied], &mut fuel) {
                                Ok(next) => next,
                                Err(_) => return Some(false),
                            };
                            applied += 1;
                        }
                        if applied < args.len() {
                            let Ok(rebuilt) = rebuild_app(db, body, &args[applied..]) else { return Some(false) };
                            body = rebuilt;
                        }
                        self.is_proof_type_inner(module, db, body, depth + 1, only_prop_rel)
                    } else {
                        Some(false)
                    }
                }
            }
        };
        if let Some(val) = res {
            self.proof_ty_memo.insert((ty, only_prop_rel), val);
        }
        res
    }

    /// Whether `e` is tiny enough (or already a simple call to an opaque theorem,
    /// projection, or atomic `prop struct` constructor) that lifting it would only
    /// add declaration overhead.
    fn is_trivial(&self, module: &Module, db: &KDb, mut e: K) -> bool {
        while let Some(node) = db.view(e) && node.tag == Tag::Lam {
            e = kids2(node)[1];
        }
        let Some(node) = db.view(e) else { return true };
        if is_atomic(node.tag) {
            return true;
        }
        if node_count_at_most(db, e, MIN_LIFT_NODES - 1) {
            return true;
        }
        let (head, args) = unwind_app(db, e);
        if let Some(hnode) = db.view(head) && hnode.tag == Tag::Const {
            let cid = hnode.operands[0];
            let mut cur_ty = self.extra_types.get(&cid).copied().or_else(|| db.decl_type(cid).ok());
            let mut next_is_type = || {
                cur_ty
                    .and_then(|t| db.view(t))
                    .filter(|n| n.tag == Tag::Pi)
                    .map(|n| {
                        let [dom, cod] = kids2(n);
                        cur_ty = Some(cod);
                        is_type_domain(db, dom)
                    })
                    .unwrap_or(false)
            };
            // A non-recursive `prop struct` constructor applied solely to atomic
            // value arguments (e.g. `And::mk(i < m, j < n, row, column)`).
            if let Some(fam_id) = module.built_by(cid)
                && let Some(fam) = module.families.get(&fam_id)
                && fam.prop && fam.eta && !fam.co && !fam.recursive()
            {
                return args.iter().all(|&a| {
                    next_is_type() || db.view(a).is_some_and(|n| is_atomic(n.tag))
                });
            }
            if is_opaque_head(module, cid) {
                let is_non_prop_proj = module
                    .observations
                    .get(&cid)
                    .and_then(|&(fam_id, _)| module.families.get(&fam_id))
                    .is_some_and(|fam| !fam.prop);
                let arg_limit = if is_non_prop_proj { 4 } else { TRIVIAL_ARG_NODES };
                let all_small = args.iter().all(|&a| {
                    let skip_ty = if is_non_prop_proj {
                        let _ = next_is_type();
                        false
                    } else {
                        next_is_type()
                    };
                    skip_ty
                        || node_count_at_most(db, a, arg_limit)
                        || self.is_bare_lifted_call(module, db, a)
                });
                if all_small {
                    return true;
                }
            }
        }
        false
    }

    /// Whether `e` is a direct call to an already-lifted opaque theorem applied
    /// solely to atomic arguments (e.g. `f#proof/0(n, m, k, h)`).
    fn is_bare_lifted_call(&self, module: &Module, db: &KDb, e: K) -> bool {
        let (head, args) = unwind_app(db, e);
        let Some(hnode) = db.view(head) else { return false };
        if hnode.tag != Tag::Const { return false }
        let cid = hnode.operands[0];
        let is_lifted = self.lifted_ids.contains(&cid) || module.lifted_name(cid).is_some();
        is_lifted && args.iter().all(|&a| db.view(a).is_some_and(|n| is_atomic(n.tag)))
    }
}

fn is_opaque_head(module: &Module, cid: u32) -> bool {
    module.definitions.get(cid as usize).is_none_or(Option::is_none)
        && module.built_by(cid).is_none()
        && !module.recursors.contains_key(&cid)
}

fn is_atomic(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::Var | Tag::Triv | Tag::Zero | Tag::NatLit | Tag::NatBig | Tag::Refl | Tag::SRefl | Tag::Const
    )
}

/// Returns the number of unique DAG nodes reachable from `root`, stopping once
/// `limit` is reached.
fn node_count_capped(db: &KDb, root: K, limit: usize) -> usize {
    if limit == 0 { return 0 }
    if limit <= 16 {
        let mut seen = [root; 16];
        let mut seen_len = 0usize;
        let mut stack = [root; 64];
        let mut sp = 1usize;
        while sp > 0 {
            sp -= 1;
            let id = stack[sp];
            if seen[..seen_len].contains(&id) { continue }
            seen[seen_len] = id;
            seen_len += 1;
            if seen_len >= limit { return limit }
            if let Some(node) = db.view(id) {
                for c in node.children() {
                    stack[sp] = c;
                    sp += 1;
                }
            }
        }
        return seen_len;
    }
    let mut seen = HashSet::default();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if !seen.insert(id) { continue }
        if seen.len() >= limit { return limit }
        if let Some(node) = db.view(id) {
            stack.extend(node.children());
        }
    }
    seen.len()
}

/// Returns true iff the DAG rooted at `root` has at most `limit` unique nodes.
fn node_count_at_most(db: &KDb, root: K, limit: usize) -> bool {
    node_count_capped(db, root, limit.saturating_add(1)) <= limit
}

fn collect_free_vars(db: &KDb, root: K, ctx_len: usize, used: &mut [bool]) {
    const FAR: u64 = 1 << 63;
    let Some(node) = db.view(root) else { return };
    if node.loose_bvars == 0 { return }
    let mask = node.free_mask();
    if (mask & FAR) == 0 {
        let mut bits = mask;
        while bits != 0 {
            let outer = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            if outer < ctx_len {
                used[ctx_len - 1 - outer] = true;
            }
        }
        return;
    }
    let mut seen = HashSet::default();
    let mut stack = vec![(root, 0u32)];
    while let Some((id, depth)) = stack.pop() {
        let Some(node) = db.view(id) else { continue };
        if node.loose_bvars <= depth { continue }
        let m = node.free_mask();
        if (m & FAR) == 0 {
            let mut bits = if depth < 63 { m >> depth } else { 0 };
            while bits != 0 {
                let outer = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if outer < ctx_len {
                    used[ctx_len - 1 - outer] = true;
                }
            }
            continue;
        }
        if !seen.insert((id, depth)) { continue }
        if node.tag == Tag::Var {
            let v = node.operands[0];
            if v >= depth {
                let outer = (v - depth) as usize;
                if outer < ctx_len {
                    used[ctx_len - 1 - outer] = true;
                }
            }
            continue;
        }
        let binds_second = matches!(node.tag, Tag::Pi | Tag::Lam | Tag::Sigma);
        for (i, child) in node.children().enumerate() {
            let next_depth = if i == 1 && binds_second { depth + 1 } else { depth };
            stack.push((child, next_depth));
        }
    }
}

fn remap_bvars(
    db: &mut KDb,
    root: K,
    old_len: usize,
    new_len: usize,
    new_pos: &[Option<usize>],
) -> Result<K> {
    fn go(
        db: &mut KDb,
        id: K,
        inner: u32,
        old_len: usize,
        new_len: usize,
        new_pos: &[Option<usize>],
        memo: &mut HashMap<(K, u32), K>,
    ) -> Result<K> {
        let Some(node) = db.view(id) else { return Ok(id) };
        if node.loose_bvars <= inner { return Ok(id) }
        if let Some(&cached) = memo.get(&(id, inner)) { return Ok(cached) }
        let out = if node.tag == Tag::Var {
            let v = node.operands[0];
            let outer = (v - inner) as usize;
            let old_p = old_len - 1 - outer;
            let new_p = new_pos[old_p].expect("dependency-closed free var");
            let new_outer = new_len - 1 - new_p;
            db.var(inner + new_outer as u32).map_err(|_| "arena overflow")?
        } else {
            let binds_second = matches!(node.tag, Tag::Pi | Tag::Lam | Tag::Sigma);
            let (old_kids, n) = kids_buf(node, id);
            let mut new_kids = [id; 4];
            let mut changed = false;
            for i in 0..n {
                let c = old_kids[i];
                let next_inner = if i == 1 && binds_second { inner + 1 } else { inner };
                let c2 = go(db, c, next_inner, old_len, new_len, new_pos, memo)?;
                if c2 != c { changed = true; }
                new_kids[i] = c2;
            }
            if !changed {
                id
            } else {
                db.make(node.tag, &new_kids[..n]).map_err(|_| "arena overflow")?
            }
        };
        memo.insert((id, inner), out);
        Ok(out)
    }
    go(db, root, 0, old_len, new_len, new_pos, &mut HashMap::default())
}

/// First-order pattern match `(inner_body, inner_ty)` (with free pattern vars
/// `0..param_count`, where `Var(param_count - 1 - k)` is parameter `k`) against
/// `(arg, dom)`. Returns the `param_count` substituted argument expressions if
/// both match structurally and consistently.
fn match_lifted(
    db: &mut KDb,
    param_count: usize,
    inner_body: K,
    arg: K,
    inner_ty: K,
    dom: K,
) -> Result<Option<Vec<K>>> {
    if let (Some(pb), Some(tb)) = (db.view(inner_body), db.view(arg))
        && pb.tag != Tag::Var
        && pb.tag != tb.tag
    {
        return Ok(None);
    }
    if let (Some(pt), Some(tt)) = (db.view(inner_ty), db.view(dom))
        && pt.tag != Tag::Var
        && pt.tag != tt.tag
    {
        return Ok(None);
    }
    let mut bindings = vec![None; param_count];
    let mut seen = HashSet::default();
    if !match_term(db, inner_body, arg, 0, param_count, &mut bindings, &mut seen)? {
        return Ok(None);
    }
    if !match_term(db, inner_ty, dom, 0, param_count, &mut bindings, &mut seen)? {
        return Ok(None);
    }
    if bindings.iter().any(Option::is_none) {
        return Ok(None);
    }
    Ok(Some(bindings.into_iter().map(Option::unwrap).collect()))
}

fn match_term(
    db: &mut KDb,
    pat: K,
    term: K,
    depth: u32,
    param_count: usize,
    bindings: &mut [Option<K>],
    seen: &mut HashSet<(K, K, u32)>,
) -> Result<bool> {
    if !seen.insert((pat, term, depth)) { return Ok(true) }
    let (Some(pn), Some(tn)) = (db.view(pat), db.view(term)) else { return Ok(false) };
    if pn.tag == Tag::Var {
        let v = pn.operands[0];
        if v < depth {
            return Ok(tn.tag == Tag::Var && tn.operands[0] == v);
        }
        let outer = (v - depth) as usize;
        if outer >= param_count { return Ok(false) }
        let Some(unshifted) = unshift_if_independent(db, term, depth)? else { return Ok(false) };
        let k = param_count - 1 - outer;
        match bindings[k] {
            Some(prev) => return Ok(db.equal(prev, unshifted)),
            None => {
                bindings[k] = Some(unshifted);
                return Ok(true);
            }
        }
    }
    if pn.tag != tn.tag { return Ok(false) }
    if pn.tag.arity() == 0 {
        if pat == term { return Ok(true) }
        return match pn.tag {
            Tag::Const | Tag::NatBig => Ok(db.equal(pat, term)),
            _ => Ok(pn.operands == tn.operands),
        };
    }
    let binds_second = matches!(pn.tag, Tag::Pi | Tag::Lam | Tag::Sigma);
    let (pkids, n) = kids_buf(pn, pat);
    let (tkids, _) = kids_buf(tn, term);
    for i in 0..n {
        let next_depth = if i == 1 && binds_second { depth + 1 } else { depth };
        if !match_term(db, pkids[i], tkids[i], next_depth, param_count, bindings, seen)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// If `term` mentions no bound variable `< depth`, shift all its free variables
/// down by `depth` and return `Some(shifted)`; otherwise return `None`.
fn unshift_if_independent(db: &mut KDb, term: K, depth: u32) -> Result<Option<K>> {
    const FAR: u64 = 1 << 63;
    if depth == 0 { return Ok(Some(term)) }
    if let Some(node) = db.view(term) {
        if node.loose_bvars == 0 { return Ok(Some(term)) }
        if depth < 63 {
            let mask = node.free_mask();
            if (mask & FAR) == 0 && (mask & ((1u64 << depth) - 1)) != 0 {
                return Ok(None);
            }
        }
    }
    fn go(db: &mut KDb, id: K, inner: u32, depth: u32, memo: &mut HashMap<(K, u32), K>) -> Result<Option<K>> {
        let Some(node) = db.view(id) else { return Ok(Some(id)) };
        if node.loose_bvars <= inner { return Ok(Some(id)) }
        if let Some(&cached) = memo.get(&(id, inner)) { return Ok(Some(cached)) }
        let out = if node.tag == Tag::Var {
            let v = node.operands[0];
            if v < inner + depth { return Ok(None) }
            db.var(v - depth).map_err(|_| "arena overflow")?
        } else {
            let binds_second = matches!(node.tag, Tag::Pi | Tag::Lam | Tag::Sigma);
            let (old_kids, n) = kids_buf(node, id);
            let mut new_kids = [id; 4];
            let mut changed = false;
            for i in 0..n {
                let c = old_kids[i];
                let next_inner = if i == 1 && binds_second { inner + 1 } else { inner };
                let Some(c2) = go(db, c, next_inner, depth, memo)? else { return Ok(None) };
                if c2 != c { changed = true; }
                new_kids[i] = c2;
            }
            if !changed {
                id
            } else {
                db.make(node.tag, &new_kids[..n]).map_err(|_| "arena overflow")?
            }
        };
        memo.insert((id, inner), out);
        Ok(Some(out))
    }
    go(db, term, 0, depth, &mut HashMap::default())
}

/// Reduce beta redexes and direct record-constructor projections for cache key
/// deduplication so equivalent class dictionaries reuse the same lifted theorem.
fn normalize(module: &Module, db: &mut KDb, root: K, memo: &mut HashMap<K, K>) -> K {
    fn go(module: &Module, db: &mut KDb, id: K, budget: &mut usize, memo: &mut HashMap<K, K>) -> K {
        let Some(node) = db.view(id) else { return id };
        if node.tag.arity() == 0 { return id }
        if *budget == 0 { return id }
        if let Some(&cached) = memo.get(&id) { return cached }
        *budget -= 1;
        let out = match node.tag {
            Tag::App => {
                let (orig_head, orig_args) = unwind_app(db, id);
                let head = go(module, db, orig_head, budget, memo);
                let mut changed = head != orig_head;
                let mut args = Vec::with_capacity(orig_args.len());
                for a in orig_args {
                    let a2 = go(module, db, a, budget, memo);
                    if a2 != a { changed = true; }
                    args.push(a2);
                }
                // Beta reduction: `(λ x => body)(a0, a1, ...)`
                if let Some(hnode) = db.view(head) && hnode.tag == Tag::Lam {
                    let mut cur = head;
                    let mut i = 0;
                    while i < args.len() {
                        let Some(lnode) = db.view(cur) else { break };
                        if lnode.tag != Tag::Lam { break }
                        let mut fuel = k::Fuel::new(1024);
                        match db.subst_metered(kids2(lnode)[1], args[i], &mut fuel) {
                            Ok(next) => { cur = next; i += 1; }
                            Err(_) => break,
                        }
                    }
                    if i > 0 {
                        let rebuilt = rebuild_app(db, cur, &args[i..]).unwrap_or(id);
                        return go(module, db, rebuilt, budget, memo);
                    }
                }
                // Direct record projection iota: `Proj(p..., Ctor(p..., fields...)) -> fields[f]`
                if let Some(hnode) = db.view(head) && hnode.tag == Tag::Const {
                    let proj = hnode.operands[0];
                    if let Some(&(fam_id, false)) = module.observations.get(&proj)
                        && let Some(fam) = module.families.get(&fam_id)
                        && fam.eta
                        && let Some(field) = proj.checked_sub(fam_id + 2).map(|f| f as usize)
                        && args.len() > fam.params.len()
                    {
                        let scrut = args[fam.params.len()];
                        let (shead, sargs) = unwind_app(db, scrut);
                        if let Some(shnode) = db.view(shead)
                            && shnode.tag == Tag::Const
                            && shnode.operands[0] == fam.first_ctor
                            && let Some(&val) = sargs.get(fam.params.len() + field)
                        {
                            let rest = &args[fam.params.len() + 1..];
                            let rebuilt = rebuild_app(db, val, rest).unwrap_or(id);
                            return go(module, db, rebuilt, budget, memo);
                        }
                    }
                }
                if !changed { id } else { rebuild_app(db, head, &args).unwrap_or(id) }
            }
            tag => {
                let (old_kids, n) = kids_buf(node, id);
                let mut new_kids = [id; 4];
                let mut changed = false;
                for i in 0..n {
                    let c = old_kids[i];
                    let c2 = go(module, db, c, budget, memo);
                    if c2 != c { changed = true; }
                    new_kids[i] = c2;
                }
                if changed { db.make(tag, &new_kids[..n]).unwrap_or(id) } else { id }
            }
        };
        if *budget != 0 { memo.insert(id, out); }
        out
    }
    let mut budget = 4096;
    go(module, db, root, &mut budget, memo)
}

fn close_over_kept(db: &mut KDb, ctx: &[K], arg: K, dom: K, kept: &[usize]) -> Result<(K, K, K, K)> {
    let ctx_len = ctx.len();
    if kept.len() == ctx_len {
        let mut lifted_ty = dom;
        let mut lifted_body = arg;
        for &d in ctx.iter().rev() {
            lifted_ty = db.make(Tag::Pi, &[d, lifted_ty]).map_err(|_| "arena overflow")?;
            lifted_body = db.make(Tag::Lam, &[d, lifted_body]).map_err(|_| "arena overflow")?;
        }
        return Ok((lifted_ty, lifted_body, dom, arg));
    }
    let mut new_pos = vec![None; ctx_len];
    for (k, &old_p) in kept.iter().enumerate() {
        new_pos[old_p] = Some(k);
    }
    let mut pruned_doms = Vec::with_capacity(kept.len());
    for (k, &old_p) in kept.iter().enumerate() {
        let d = remap_bvars(db, ctx[old_p], old_p, k, &new_pos)?;
        pruned_doms.push(d);
    }
    let inner_ty = remap_bvars(db, dom, ctx_len, kept.len(), &new_pos)?;
    let inner_body = remap_bvars(db, arg, ctx_len, kept.len(), &new_pos)?;
    let mut lifted_ty = inner_ty;
    let mut lifted_body = inner_body;
    for &d in pruned_doms.iter().rev() {
        lifted_ty = db.make(Tag::Pi, &[d, lifted_ty]).map_err(|_| "arena overflow")?;
        lifted_body = db.make(Tag::Lam, &[d, lifted_body]).map_err(|_| "arena overflow")?;
    }
    Ok((lifted_ty, lifted_body, inner_ty, inner_body))
}

/// Reduce dead-variable beta redexes `(λ x => body)(v)` where `x` is unused in
/// `body` and `v` is a `Var` (e.g. `(λ A at => ...)(A, at)` from class
/// projections), without disturbing live beta redexes or `after_lets` blocks.
fn beta_drop_dead(db: &mut KDb, root: K, memo: &mut HashMap<K, K>) -> K {
    fn go(db: &mut KDb, id: K, budget: &mut usize, memo: &mut HashMap<K, K>) -> K {
        let Some(node) = db.view(id) else { return id };
        if node.tag.arity() == 0 { return id }
        if *budget == 0 { return id }
        if let Some(&cached) = memo.get(&id) { return cached }
        *budget -= 1;
        let out = match node.tag {
            Tag::App => {
                let (orig_head, orig_args) = unwind_app(db, id);
                let head = go(db, orig_head, budget, memo);
                let mut changed = head != orig_head;
                let mut args = Vec::with_capacity(orig_args.len());
                for a in orig_args {
                    let a2 = go(db, a, budget, memo);
                    if a2 != a { changed = true; }
                    args.push(a2);
                }
                if let Some(hnode) = db.view(head) && hnode.tag == Tag::Lam {
                    let mut cur = head;
                    let mut i = 0;
                    while i < args.len() {
                        let Some(lnode) = db.view(cur) else { break };
                        if lnode.tag != Tag::Lam { break }
                        let body = kids2(lnode)[1];
                        let dead = !depends_on(db, body, 0);
                        let is_var = db.view(args[i]).is_some_and(|n| n.tag == Tag::Var);
                        if !dead || !is_var { break }
                        let mut fuel = k::Fuel::new(1024);
                        match db.subst_metered(body, args[i], &mut fuel) {
                            Ok(next) => { cur = next; i += 1; }
                            Err(_) => break,
                        }
                    }
                    if i > 0 {
                        let rebuilt = rebuild_app(db, cur, &args[i..]).unwrap_or(id);
                        return go(db, rebuilt, budget, memo);
                    }
                }
                if !changed { id } else { rebuild_app(db, head, &args).unwrap_or(id) }
            }
            tag => {
                let (old_kids, n) = kids_buf(node, id);
                let mut new_kids = [id; 4];
                let mut changed = false;
                for i in 0..n {
                    let c = old_kids[i];
                    let c2 = go(db, c, budget, memo);
                    if c2 != c { changed = true; }
                    new_kids[i] = c2;
                }
                if changed { db.make(tag, &new_kids[..n]).unwrap_or(id) } else { id }
            }
        };
        if *budget != 0 { memo.insert(id, out); }
        out
    }
    let mut budget = 4096;
    go(db, root, &mut budget, memo)
}
