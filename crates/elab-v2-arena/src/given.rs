//! With which types a program calls its generic functions, and the concrete call graph
//! discovered in elaborated terms for upfront per-function native splitting.
//!
//! `heather build` makes functions routines of their own. For a generic one that is one routine for
//! each list of types that it is called with, such as `twice<Output>`. The source of a call doesn't say
//! them, and the elaborated term does.
use super::*;
use heather_k1::{Expr, Fuel, LevelExpr, Node};
use std::collections::{BTreeMap, BTreeSet};

/// A concrete function call reachable from an elaborated term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachableCall {
    /// Full source-level path including concrete type args, e.g. `cat::twice<std::world::output::Output>`.
    pub path: String,
    /// Defining module of the function head.
    pub module: String,
    /// Defining modules of all constants appearing in the concrete type arguments.
    pub type_modules: Vec<String>,
    /// Concrete `path`s of direct calls inside this function's instantiated body.
    pub callees: Vec<String>,
    /// Whether this exact specialization already has a `register native` `Native(f)` in scope.
    pub registered: bool,
    /// Defining module of the `register native` declaration if `registered` is true.
    pub registered_in: Option<String>,
    /// Whether its signature is compatible with being a standalone `Native(f)` routine.
    pub callable: bool,
    /// Whether it has a `decreases` step (`#step`/`_eq`/`#agrees`) or participates in a call cycle.
    pub recursive: bool,
    /// Whether its instantiated body contains a loop (`Loop::run`) or calls a non-callable recursive combinator.
    pub has_loop: bool,
    /// Whether it is a 0-value-parameter function taking `()` (a single `Unit` parameter).
    pub unit_arg: bool,
    /// Whether this function head is the LHS of a `register native` rewrite equation (e.g. `Paged::write_append`).
    pub has_rewrite: bool,
    /// Whether this function directly or transitively calls an `extern C fn` declaration.
    pub uses_extern_c: bool,
}

struct NativeEq {
    binders: usize,
    lhs_args: Vec<Expr>,
    rhs: Expr,
}

struct NativeRegs {
    exact: HashMap<String, String>,
    exact_on: heather_k1::hash::HashSet<String>,
    equations: HashMap<u32, Vec<NativeEq>>,
}

/// Parts of one item that the native reader can put in a slot.
enum SlotPart { Word(u64), Channel }

impl Module {
    /// The generic functions that the functions in `f` call, with their types as one writes them.
    /// Only functions in modules of which `program` says so are looked into.
    pub fn given_types(&self, f: &Expr, program: &dyn Fn(&str) -> bool) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let (mut open, mut seen, mut opened) = (vec![f.clone()], heather_k1::hash::HashSet::default(), heather_k1::hash::HashSet::default());
        while let Some(x) = open.pop() {
            if !seen.insert(x.clone()) { continue }
            let (head, args) = x.spine();
            if let Node::Const(id, levels) = &**head && self.origin(*id).is_none_or(program) {
                // What it is given before its first value. Inside of a function that is taken apart
                // here all types are known.
                let kinds = self.leading(*id);
                let given = kinds.iter().zip(&args).take_while(|(_, x)| x.loose_bvars() == 0).count();
                if given == kinds.len() && let Some(&Some(body)) = self.definitions.get(*id as usize) {
                    let call = Node::Const(*id, levels.clone()).expr().apps(args[..given].iter().cloned());
                    if given > 0 && let Some(call) = self.in_source(&call) { out.insert(call); }
                    if opened.insert(call) && let Ok(body) = self.given_body(body, levels, &args[..given]) { open.push(body); }
                }
            }
            let _ = x.map(&mut open, |open, y, _| { open.push(y.clone()); Ok(y.clone()) }, |_, l| Ok(l.clone()));
        }
        out
    }

    /// Concrete runtime functions reachable from `f`, with call edges, loop/recursion flags,
    /// `register native` awareness, and standalone-callability checks.
    pub fn reachable_calls(&self, f: &Expr, program: &dyn Fn(&str) -> bool) -> Vec<ReachableCall> {
        let regs = self.native_regs();
        let loop_run = self.lookup_unscoped("std::core::loop::Loop::run").or_else(|| self.lookup_unscoped("Loop::run"));
        let loop_mk = self.lookup_unscoped("std::core::loop::Loop::mk").or_else(|| self.lookup_unscoped("Loop::mk"));
        let mut calls: BTreeMap<String, ReachableCall> = BTreeMap::new();
        // Unwrap top-level `f = f` probe equations or `Native(f)` / `NativeOn(f)` wrappers so `f` itself is walked.
        let root_expr = match &**f {
            Node::Id(_, lhs, _) | Node::SEq(_, lhs, _) => lhs.clone(),
            _ => {
                let (h, args) = f.spine();
                if let Node::Const(hid, _) = &**h
                    && matches!(
                        self.global_name(*hid).as_str(),
                        "Native::Native" | "Native::NativeCode" | "Native" | "NativeCode"
                            | "Native::NativeOn" | "Native::NativeCodeOn" | "NativeOn" | "NativeCodeOn"
                    )
                    && args.len() >= 2
                {
                    args[1].clone()
                } else {
                    f.clone()
                }
            }
        };
        // Worklist items: `(caller_path_opt, expr_to_walk)`.
        let mut work: Vec<(Option<String>, Expr)> = vec![(None, root_expr)];
        let mut opened: heather_k1::hash::HashSet<String> = heather_k1::hash::HashSet::default();
        let mut eq_expansions: usize = 0;

        while let Some((caller, root_expr)) = work.pop() {
            let mut open = vec![root_expr];
            let mut seen: heather_k1::hash::HashSet<Expr> = heather_k1::hash::HashSet::default();
            let mut local_callees: BTreeSet<String> = BTreeSet::new();
            let mut local_loop = false;
            let mut local_extern_c = false;

            while let Some(x) = open.pop() {
                if !seen.insert(x.clone()) { continue }
                let (head, args) = x.spine();

                // Beta-reduce explicit `(λ x => body)(arg)` applications (`let` bindings).
                if let Node::Lam(_, body) = &**head && !args.is_empty() {
                    let mut fuel = Fuel::new(200_000);
                    let mut cur = body.clone();
                    let mut rest = &args[..];
                    if let Ok(next) = fuel.sub(&cur, &rest[0]) {
                        cur = next;
                        rest = &rest[1..];
                        while let (Node::Lam(_, inner), [first, tail @ ..]) = (&*cur.clone(), rest) {
                            let Ok(next) = fuel.sub(inner, first) else { break };
                            cur = next;
                            rest = tail;
                        }
                        if !rest.is_empty() { cur = cur.apps(rest.iter().cloned()); }
                        open.push(cur);
                        // Also inspect the bound arguments for calls inside `let` RHSs.
                        for a in &args { open.push(a.clone()); }
                        continue;
                    }
                }

                if let Node::Const(id, levels) = &**head {
                    if self.registrations.extern_c.contains_key(id) {
                        local_extern_c = true;
                        for a in &args { open.push(a.clone()); }
                        continue;
                    }
                    if loop_run == Some(*id) {
                        local_loop = true;
                        // Walk the loop's body/start arguments directly without descending into `Loop::run`'s WF proof.
                        for a in args.iter().skip(2) { open.push(a.clone()); }
                        continue;
                    }
                    if loop_mk == Some(*id) {
                        // `Loop::mk(S, R, measure, step)`: skip the `measure` function, walk `step` only.
                        if let Some(step) = args.get(3) { open.push(step.clone()); }
                        continue;
                    }
                    let gname = self.global_name(*id);
                    if gname.starts_with("Loop::") || gname == "Source::until" || gname == "std::core::source::Source::until" {
                        local_loop = true;
                        // Unfold `Source::until` so the concrete `Source::next` (e.g. `Input::next`, `LineFile::next`) is discovered.
                        if (gname == "Source::until" || gname == "std::core::source::Source::until")
                            && let Some(&Some(def_body)) = self.definitions.get(*id as usize)
                        {
                            let kinds = self.leading(*id);
                            let given = kinds.iter().zip(&args).take_while(|(_, a)| a.loose_bvars() == 0).count();
                            if given == kinds.len() && let Ok(body) = self.given_body(def_body, levels, &args[..given]) {
                                open.push(body);
                            }
                        }
                    }

                    // Fire matching `register native` rewrite equations (e.g. `Paged::says_number`,
                    // `Paged::write_append`, `InLoops::*`) so calls introduced by rewrites are discovered.
                    if eq_expansions < 512 && let Some(eqs) = regs.equations.get(id) {
                        for eq in eqs {
                            if let Some(rewritten) = self.apply_native_eq(eq, &args) {
                                eq_expansions += 1;
                                open.push(rewritten);
                            }
                        }
                    }

                    // Reduce class / record projections (`Write::write`, `Read::next`, `LineSearch::next`, ...)
                    // directly to the concrete projected field so we follow exact methods without touching laws.
                    if let Some(reduced) = self.reduce_projection(*id, &args) {
                        open.push(reduced);
                        // Still visit value args (skipping instance/type args of the projection).
                        if let Some((fam, _)) = self.projection(*id) {
                            let skip = self.families[&fam].params.len() + 1;
                            for a in args.iter().skip(skip) { open.push(a.clone()); }
                        }
                        continue;
                    }

                    // Skip `spec fn`, proofs, types, constructors, recursors, and projections.
                    if self.is_runtime_fn(*id) {
                        let kinds = self.leading(*id);
                        let given = kinds.iter().zip(&args).take_while(|(_, a)| a.loose_bvars() == 0).count();
                        if given == kinds.len() {
                            let call_expr = Node::Const(*id, levels.clone()).expr().apps(args[..given].iter().cloned());
                            let in_scope = self.origin(*id).is_none_or(program);
                            let steps = self.steps_of(*id);
                            let has_def = self.definitions.get(*id as usize).is_some_and(Option::is_some);

                            if in_scope && (has_def || steps.is_some()) && let Some(path) = self.in_source(&call_expr) {
                                let module = self.origin(*id).unwrap_or_default().to_owned();
                                let registered_in = regs.exact.get(&path).cloned();
                                let registered = registered_in.is_some();
                                let reg_on = regs.exact_on.contains(&path);
                                let recursive = steps.is_some();
                                let (callable, unit_arg, has_runtime_param) = self.sig_info(*id, levels, &args[..given]);

                                // Higher-order specialization: when a function is non-callable solely
                                // because its first value argument carries closures (e.g. `LineSearch`),
                                // and the call passes a single-arg constructor `g(x)` with passable `x`
                                // (e.g. `copy_lines(LineSearch::word(word), ...)`), synthesize the
                                // callable specialization `λ (x: A) => f<...>(g(x))` supported by `by read`.
                                if !callable
                                    && has_runtime_param
                                    && args.len() > given
                                    && let Some((spec_path, spec_type_mods, spec_body, g_val_args)) =
                                        self.try_specialize_first_arg(*id, levels, &args[..given], &args[given], &path, &module)
                                {
                                    let spec_reg_in = regs.exact.get(&spec_path).cloned();
                                    let spec_reg = spec_reg_in.is_some();
                                    let spec_on = regs.exact_on.contains(&spec_path);
                                    if caller.as_deref() != Some(spec_path.as_str()) {
                                        local_callees.insert(spec_path.clone());
                                    }
                                    let mut tmods: BTreeSet<String> = self.type_modules(&args[..given], &kinds, &module).into_iter().collect();
                                    tmods.extend(spec_type_mods);
                                    let entry = calls.entry(spec_path.clone()).or_insert_with(|| ReachableCall {
                                        path: spec_path.clone(),
                                        module: module.clone(),
                                        type_modules: tmods.into_iter().collect(),
                                        callees: vec![],
                                        registered: spec_reg,
                                        registered_in: spec_reg_in.clone(),
                                        callable: true,
                                        recursive,
                                        has_loop: false,
                                        unit_arg: false,
                                        has_rewrite: false,
                                        uses_extern_c: spec_on,
                                    });
                                    entry.registered |= spec_reg;
                                    entry.uses_extern_c |= spec_on;
                                    if entry.registered_in.is_none() { entry.registered_in = spec_reg_in; }
                                    entry.recursive |= recursive;
                                    if !spec_reg && opened.insert(spec_path.clone()) {
                                        work.push((Some(spec_path), spec_body));
                                    }
                                    for a in g_val_args { open.push(a); }
                                    for a in args.iter().skip(given + 1) { open.push(a.clone()); }
                                    continue;
                                }

                                // A function with no runtime-passable parameters (e.g. `cat`, `Pattern::near`,
                                // `Pattern::plan`, `LetterTest::ranges`) is pure compile-time computation
                                // constant-folded by `by read` — never walk its compile-time builder graph.
                                // Keep walking functions that return closures (`Pi`) or runtime loops (`Loop`,
                                // e.g. compiler-generated `copy::loop` helpers with no captured free vars).
                                if caller.is_some()
                                    && !callable
                                    && !has_runtime_param
                                    && !self.is_function_or_loop_result(*id, levels, &args)
                                {
                                    continue;
                                }

                                // A non-callable recursive combinator (like `insist`) inlines into its caller as a loop.
                                if recursive && !callable { local_loop = true; }

                                if caller.as_deref() != Some(path.as_str()) {
                                    local_callees.insert(path.clone());
                                }

                                let entry = calls.entry(path.clone()).or_insert_with(|| ReachableCall {
                                    path: path.clone(),
                                    module: module.clone(),
                                    type_modules: self.type_modules(&args[..given], &kinds, &module),
                                    callees: vec![],
                                    registered,
                                    registered_in: registered_in.clone(),
                                    callable,
                                    recursive,
                                    has_loop: false,
                                    unit_arg,
                                    has_rewrite: regs.equations.contains_key(id),
                                    uses_extern_c: reg_on,
                                });
                                entry.registered |= registered;
                                entry.uses_extern_c |= reg_on;
                                if entry.registered_in.is_none() { entry.registered_in = registered_in; }
                                entry.recursive |= recursive;

                                if !registered && opened.insert(path.clone()) {
                                    if let Some([step, _, _]) = steps
                                        && let Some(&Some(step_body)) = self.definitions.get(step as usize)
                                        && let Ok(body) = self.given_body(step_body, levels, &args[..given])
                                    {
                                        work.push((Some(path.clone()), body));
                                    } else if let Some(&Some(def_body)) = self.definitions.get(*id as usize)
                                        && let Ok(body) = self.given_body(def_body, levels, &args[..given])
                                    {
                                        work.push((Some(path.clone()), body));
                                    }
                                }
                            } else if !in_scope && (has_def || steps.is_some()) && self.names.own(*id) {
                                // Local wrapper in `QUESTIONS` (e.g. `started`/`start`): record a non-callable
                                // synthetic root node so its callees (`main`, `Errors::closes`, ...) are marked called.
                                let local_path = format!("::{}", self.global_name(*id));
                                if caller.as_deref() != Some(local_path.as_str()) {
                                    local_callees.insert(local_path.clone());
                                }
                                calls.entry(local_path.clone()).or_insert_with(|| ReachableCall {
                                    path: local_path.clone(),
                                    module: String::new(),
                                    type_modules: vec![],
                                    callees: vec![],
                                    registered: false,
                                    registered_in: None,
                                    callable: false,
                                    recursive: false,
                                    has_loop: false,
                                    unit_arg: false,
                                    has_rewrite: false,
                                    uses_extern_c: false,
                                });
                                if opened.insert(local_path.clone())
                                    && let Some(&Some(def_body)) = self.definitions.get(*id as usize)
                                    && let Ok(body) = self.given_body(def_body, levels, &args[..given])
                                {
                                    work.push((Some(local_path), body));
                                }
                            }
                            // Only visit value arguments (skipping type and typeclass-instance args,
                            // which can hold proof laws and unused methods).
                            for a in args.iter().skip(given) { open.push(a.clone()); }
                            continue;
                        }
                    } else if self.is_proof_head(*id) {
                        continue;
                    }
                }

                // Walk subexpressions, skipping type annotations and proofs.
                match &*x {
                    Node::Lam(_, body) => open.push(body.clone()),
                    Node::App(a, b) => {
                        open.push(a.clone());
                        open.push(b.clone());
                    }
                    Node::Pair(_, a, b) => {
                        open.push(a.clone());
                        open.push(b.clone());
                    }
                    Node::Fst(a) | Node::Snd(a) | Node::Succ(a) => open.push(a.clone()),
                    Node::ElimNat(_, b, s, t) => {
                        open.push(b.clone());
                        open.push(s.clone());
                        open.push(t.clone());
                    }
                    Node::ElimEmpty(_, t) | Node::ElimSEmpty(_, t) => open.push(t.clone()),
                    Node::ElimSquash(_, b, t) => {
                        open.push(b.clone());
                        open.push(t.clone());
                    }
                    // Skip Sort, Pi, Sigma, Id, Refl, J, SEq, SRefl, Squash, MkSquash, literals, vars.
                    _ => {}
                }
            }

            if let Some(caller_path) = caller
                && let Some(entry) = calls.get_mut(&caller_path)
            {
                entry.has_loop |= local_loop;
                entry.uses_extern_c |= local_extern_c;
                for c in local_callees {
                    if !entry.callees.contains(&c) { entry.callees.push(c); }
                }
            }
        }

        // Propagate `has_loop` through non-callable helpers that will be inlined into their callers,
        // propagate `uses_extern_c` transitively across all call edges, and mark cycles as `recursive`.
        mark_cycles(&mut calls);
        propagate_inlined_loops(&mut calls);
        propagate_extern_c(&mut calls);
        calls.into_values().collect()
    }

    fn steps_of(&self, id: u32) -> Option<[u32; 3]> {
        let name = self.global_name(id);
        let find = |end: &str| match self.origin(id) {
            Some(home) => self.lookup_unscoped(&format!("{home}::{name}{end}")).or_else(|| self.lookup_unscoped(&format!("{name}{end}"))).filter(|&i| self.origin(i) == Some(home)),
            None => self.lookup_unscoped(&format!("{name}{end}")),
        };
        Some([find("#step")?, find("_eq")?, find("#agrees")?])
    }

    fn native_regs(&self) -> NativeRegs {
        let mut exact = HashMap::default();
        let mut exact_on = heather_k1::hash::HashSet::default();
        let mut equations: HashMap<u32, Vec<NativeEq>> = HashMap::default();
        let db = self.db.borrow();
        for &id in &self.registrations.native {
            let Ok(ty_id) = db.decl_type(id) else { continue };
            let Ok(mut ty) = db.export(ty_id) else { continue };
            let mut binders = 0usize;
            while let Node::Pi(_, b) = &*ty.clone() {
                binders += 1;
                ty = b.clone();
            }
            if binders == 0 {
                let (head, args) = ty.spine();
                if let Node::Const(hid, _) = &**head {
                    let hname = self.global_name(*hid);
                    let is_on = matches!(hname.as_str(), "Native::NativeOn" | "Native::NativeCodeOn" | "NativeOn" | "NativeCodeOn");
                    let is_pure = matches!(hname.as_str(), "Native::Native" | "Native::NativeCode" | "Native" | "NativeCode");
                    if (is_pure || is_on)
                        && args.len() >= 2
                        && !matches!(&*args[1], Node::Lam(..))
                        && let Some(path) = self.in_source(&args[1])
                    {
                        if is_on { exact_on.insert(path.clone()); }
                        exact.entry(path).or_insert_with(|| self.origin(id).unwrap_or_default().to_owned());
                        continue;
                    }
                }
            }
            if let Node::Id(_, lhs, rhs) | Node::SEq(_, lhs, rhs) = &*ty {
                let (lhs_head, lhs_args) = lhs.spine();
                if let Node::Const(hid, _) = &**lhs_head {
                    equations.entry(*hid).or_default().push(NativeEq { binders, lhs_args, rhs: rhs.clone() });
                }
            }
        }
        NativeRegs { exact, exact_on, equations }
    }

    fn apply_native_eq(&self, eq: &NativeEq, args: &[Expr]) -> Option<Expr> {
        if args.len() < eq.lhs_args.len() { return None }
        let mut env: Vec<Option<Expr>> = vec![None; eq.binders];
        for (pat, val) in eq.lhs_args.iter().zip(args) {
            if !match_eq_pat(pat, val, eq.binders, &mut env) { return None }
        }
        if env.iter().any(Option::is_none) { return None }
        let values: Vec<Expr> = env.into_iter().map(Option::unwrap).collect();
        let mut fuel = Fuel::new(200_000);
        let mut out = subst_binders(&eq.rhs, &values, 0, &mut fuel).ok()?;
        if args.len() > eq.lhs_args.len() {
            out = out.apps(args[eq.lhs_args.len()..].iter().cloned());
        }
        Some(out)
    }

    fn reduce_projection(&self, id: u32, args: &[Expr]) -> Option<Expr> {
        let (family, field) = self.projection(id)?;
        let fam = self.families.get(&family)?;
        if !fam.eta || fam.co { return None }
        let params_len = fam.params.len();
        if args.len() <= params_len { return None }
        let is_pair = self.global_name(family).rsplit("::").next() == Some("Pair");
        let ctor = fam.first_constructor();
        let mut recv = args[params_len].clone();
        let mut fuel = Fuel::new(200_000);
        for _ in 0..16 {
            let (rhead, rargs) = recv.spine();
            match &**rhead {
                Node::Const(cid, _) if *cid == ctor => {
                    if rargs.len() < params_len + fam.projections.len() { return None }
                    let mut out = rargs[params_len + field].clone();
                    let mut rest = &args[params_len + 1..];
                    while let (Node::Lam(_, inner), [first, tail @ ..]) = (&*out.clone(), rest) {
                        let Ok(next) = fuel.sub(inner, first) else { break };
                        out = next;
                        rest = tail;
                    }
                    if !rest.is_empty() { out = out.apps(rest.iter().cloned()); }
                    return Some(out);
                }
                Node::Const(cid, clevels) => {
                    // Never unfold `&mut` / Option B runtime functions or `Pair`-returning calls
                    // through a projection (doing so skips them in the call graph and inlines
                    // linear resource boundaries like `RoomVec::push` and `ReadFile::read_line`).
                    if is_pair
                        || self.lends.contains_key(cid)
                        || self.resource_sigs.contains_key(cid)
                        || self.is_linear_family(family)
                    {
                        return None;
                    }
                    if let Some(&Some(body)) = self.definitions.get(*cid as usize) {
                        let Ok(mut next) = fuel.levels(&self.db.borrow().export(body).ok()?, clevels) else { return None };
                        let mut applied = 0;
                        for a in &rargs {
                            let Node::Lam(_, inner) = &*next.clone() else { break };
                            next = fuel.sub(inner, a).ok()?;
                            applied += 1;
                        }
                        if applied < rargs.len() { next = next.apps(rargs[applied..].iter().cloned()); }
                        recv = next;
                    } else {
                        recv = self.reduce_projection(*cid, &rargs)?;
                    }
                }
                Node::Lam(_, body) if !rargs.is_empty() => {
                    let mut next = fuel.sub(body, &rargs[0]).ok()?;
                    if rargs.len() > 1 { next = next.apps(rargs[1..].iter().cloned()); }
                    recv = next;
                }
                _ => return None,
            }
        }
        None
    }

    fn is_proof_head(&self, id: u32) -> bool {
        if self.registrations.spec.contains(&id) { return true }
        let db = self.db.borrow();
        let Ok(ty_id) = db.decl_type(id) else { return false };
        let Ok(mut ty) = db.export(ty_id) else { return false };
        while let Node::Pi(_, b) = &*ty.clone() { ty = b.clone(); }
        self.is_prop_type(&ty)
    }

    fn is_runtime_fn(&self, id: u32) -> bool {
        if self.registrations.spec.contains(&id) || self.projection(id).is_some() || self.recursors.contains_key(&id) {
            return false;
        }
        if self.global_name(id).starts_with('$') { return false }
        if self.definitions.get(id as usize).is_none_or(Option::is_none) && self.steps_of(id).is_none() {
            return false;
        }
        let db = self.db.borrow();
        let Ok(ty_id) = db.decl_type(id) else { return false };
        let Ok(mut ty) = db.export(ty_id) else { return false };
        while let Node::Pi(_, b) = &*ty.clone() { ty = b.clone(); }
        !matches!(&*ty, Node::Sort(_)) && !self.is_prop_type(&ty)
    }

    fn is_prop_type(&self, ty: &Expr) -> bool {
        let mut cur = ty.clone();
        for _ in 0..8 {
            match &*cur {
                Node::Id(..) | Node::SEq(..) | Node::Squash(_) | Node::Empty(_) | Node::SEmpty(_) => return true,
                Node::Pi(_, b) => return self.is_prop_type(b),
                _ => {}
            }
            let (head, _) = cur.spine();
            let Node::Const(cid, _) = &**head else { return false };
            if let Some(omega) = self.tactics.as_ref().and_then(|s| s.omega.as_ref())
                && (*cid == omega.le || *cid == omega.lt)
            {
                return true;
            }
            if self.families.get(cid).is_some_and(|f| f.prop) { return true }
            let name = self.global_name(*cid);
            if matches!(name.as_str(), "Operator::Order::le" | "Operator::Order::lt") { return true }
            let short = name.rsplit("::").next().unwrap_or(&name);
            if matches!(short, "And" | "Or" | "Iff" | "Not" | "Exists" | "Eq" | "False" | "True" | "Le" | "Lt" | "IsTrue" | "Written") {
                return true;
            }
            let next = self.unfold_type_once(&cur);
            if next == cur { return false }
            cur = next;
        }
        false
    }

    /// Whether applying `args` to `id` still produces a function (`Node::Pi`) or a runtime `Loop`
    /// (such as a `for`/`while` `::loop` helper with no captured free variables).
    fn is_function_or_loop_result(&self, id: u32, levels: &[LevelExpr], args: &[Expr]) -> bool {
        let db = self.db.borrow();
        let Ok(ty_id) = db.decl_type(id) else { return false };
        let Ok(raw_ty) = db.export(ty_id) else { return false };
        drop(db);
        let mut fuel = Fuel::new(200_000);
        let Ok(mut ty) = fuel.levels(&raw_ty, levels) else { return false };
        for arg in args {
            let Node::Pi(_, b) = &*ty.clone() else { return false };
            let Ok(next) = fuel.sub(b, arg) else { return false };
            ty = next;
        }
        let unfolded = self.unfold_type(&ty, 4);
        if matches!(&*unfolded, Node::Pi(..)) { return true }
        let (head, _) = unfolded.spine();
        matches!(&**head, Node::Const(hid, _) if {
            let n = self.global_name(*hid);
            let short = n.rsplit("::").next().unwrap_or(&n);
            matches!(short, "Loop" | "RoomVec" | "Slots")
                || self.families.get(hid).is_some_and(|f| f.linear)
        })
    }

    /// Returns `(callable, unit_arg, has_runtime_param)` for a concrete specialization.
    /// - `callable`: every non-proof parameter can cross a `Native(f)` call boundary (including structs
    ///   with ghost `Nat` fields like `ByteTable` / `NearTables` that `by read` erases in params),
    ///   and the return type is strictly passable (no `Nat`, `Pi`, `Lanes`, or recursive inductives).
    /// - `unit_arg`: single `Unit` value parameter (`fn f() → T`).
    /// - `has_runtime_param`: at least one non-proof parameter is runtime-passable (false for pure
    ///   compile-time builders like `Pattern::near(p: Pattern)`).
    fn sig_info(&self, id: u32, levels: &[LevelExpr], given_args: &[Expr]) -> (bool, bool, bool) {
        let db = self.db.borrow();
        let Ok(ty_id) = db.decl_type(id) else { return (false, false, false) };
        let Ok(raw_ty) = db.export(ty_id) else { return (false, false, false) };
        drop(db);
        let mut fuel = Fuel::new(200_000);
        let Ok(mut ty) = fuel.levels(&raw_ty, levels) else { return (false, false, false) };
        for arg in given_args {
            let Node::Pi(_, b) = &*ty.clone() else { return (false, false, false) };
            let Ok(next) = fuel.sub(b, arg) else { return (false, false, false) };
            ty = next;
        }
        let mut value_params = 0usize;
        let mut only_unit = true;
        let mut all_params_ok = true;
        let mut has_runtime_param = false;
        while let Node::Pi(a, b) = &*ty.clone() {
            if !self.is_prop_type(a) {
                let a_unfolded = self.unfold_type(a, 8);
                value_params += 1;
                if !matches!(&*a_unfolded, Node::Unit(_)) { only_unit = false; }
                if self.is_passable_type(&a_unfolded, 32, true) {
                    has_runtime_param = true;
                } else {
                    all_params_ok = false;
                }
            }
            ty = b.clone();
        }
        if value_params == 0 { return (false, false, false) }
        if !all_params_ok || self.is_prop_type(&ty) { return (false, false, has_runtime_param) }
        let ret = self.unfold_type(&ty, 8);
        if !self.is_passable_type(&ret, 32, false) { return (false, false, has_runtime_param) }
        (true, value_params == 1 && only_unit, has_runtime_param)
    }

    /// If `id` applied to `given_args` is non-callable solely because its first non-proof value
    /// parameter is non-passable (e.g. a closure-bearing record like `LineSearch`), and the call site
    /// passes `first_arg = g<...>(arg)` where `g` is a closed 1-arg function from a passable type `A`,
    /// return `(spec_path, extra_type_modules, spec_body, g_value_args)` for `λ (x: A) => f<...>(g(x))`.
    fn try_specialize_first_arg(
        &self,
        id: u32,
        levels: &[LevelExpr],
        given_args: &[Expr],
        first_arg: &Expr,
        base_path: &str,
        own_module: &str,
    ) -> Option<(String, Vec<String>, Expr, Vec<Expr>)> {
        let &Some(def_body) = self.definitions.get(id as usize)? else { return None };
        let (gh, gargs) = first_arg.spine();
        let Node::Const(gid, glevels) = &**gh else { return None };
        if !self.is_runtime_fn(*gid) { return None }
        let gkinds = self.leading(*gid);
        if gargs.len() != gkinds.len() + 1 { return None }
        if gargs[..gkinds.len()].iter().any(|a| a.loose_bvars() > 0) { return None }
        let g_expr = Node::Const(*gid, glevels.clone()).expr().apps(gargs[..gkinds.len()].iter().cloned());
        let g_src = self.in_source(&g_expr)?;

        // Inspect `g`'s single value parameter type `A`: must be closed, passable, and printable.
        let mut fuel = Fuel::new(200_000);
        let g_ty_raw = {
            let db = self.db.borrow();
            db.export(db.decl_type(*gid).ok()?).ok()?
        };
        let mut g_ty = fuel.levels(&g_ty_raw, glevels).ok()?;
        for a in &gargs[..gkinds.len()] {
            let Node::Pi(_, b) = &*g_ty.clone() else { return None };
            g_ty = fuel.sub(b, a).ok()?;
        }
        let Node::Pi(arg_ty, _) = &*g_ty else { return None };
        if arg_ty.loose_bvars() > 0 || self.is_prop_type(arg_ty) { return None }
        let arg_ty_unfolded = self.unfold_type(arg_ty, 8);
        if !self.is_passable_type(&arg_ty_unfolded, 32, true) { return None }
        let arg_ty_src = self.in_source(arg_ty).or_else(|| self.in_source(&arg_ty_unfolded))?;

        // Inspect `f`'s signature after `given_args`: first value param must be non-passable,
        // and every remaining value param + return type must be passable (after substituting `g(x)`).
        let f_ty_raw = {
            let db = self.db.borrow();
            db.export(db.decl_type(id).ok()?).ok()?
        };
        let mut f_ty = fuel.levels(&f_ty_raw, levels).ok()?;
        for a in given_args {
            let Node::Pi(_, b) = &*f_ty.clone() else { return None };
            f_ty = fuel.sub(b, a).ok()?;
        }
        let Node::Pi(first_param_ty, after_first) = &*f_ty else { return None };
        if self.is_prop_type(first_param_ty) { return None }
        let first_unfolded = self.unfold_type(first_param_ty, 8);
        if self.is_passable_type(&first_unfolded, 32, true) { return None }
        let g_of_x = g_expr.app(Node::Var(0).expr());
        let mut rest_ty = fuel.sub(after_first, &g_of_x).ok()?;
        let mut remaining_params = 0usize;
        while let Node::Pi(a, b) = &*rest_ty.clone() {
            if !self.is_prop_type(a) {
                if a.loose_bvars() > 0 { return None }
                let au = self.unfold_type(a, 8);
                if !self.is_passable_type(&au, 32, true) { return None }
                remaining_params += 1;
            }
            rest_ty = b.clone();
        }
        if remaining_params == 0 || rest_ty.loose_bvars() > 0 || self.is_prop_type(&rest_ty) { return None }
        let ret = self.unfold_type(&rest_ty, 8);
        if !self.is_passable_type(&ret, 32, false) { return None }

        // Build `spec_body = λ (x: A) => def_body[given_args..., g(x)]`.
        let instantiated = self.given_body(def_body, levels, given_args).ok()?;
        let Node::Lam(_, inner) = &*instantiated else { return None };
        let body_subbed = fuel.sub(inner, &g_of_x).ok()?;
        let spec_body = Node::Lam(arg_ty.clone(), body_subbed).expr();

        let mut extra_mods: BTreeSet<String> = self.type_modules(&gargs[..gkinds.len()], &gkinds, own_module).into_iter().collect();
        if let Some(gm) = self.origin(*gid)
            && !gm.is_empty() && gm != own_module
        {
            extra_mods.insert(gm.to_owned());
        }
        extra_mods.extend(self.type_modules(std::slice::from_ref(arg_ty), &[true], own_module));

        let spec_path = format!("λ (x: {arg_ty_src}) => {base_path}({g_src}(x))");
        Some((spec_path, extra_mods.into_iter().collect(), spec_body, vec![gargs[gkinds.len()].clone()]))
    }

    fn unfold_type_once(&self, ty: &Expr) -> Expr {
        let (head, args) = ty.spine();
        let Node::Const(cid, levels) = &**head else { return ty.clone() };
        if let Some(omega) = self.tactics.as_ref().and_then(|s| s.omega.as_ref())
            && (*cid == omega.le || *cid == omega.lt)
        {
            return ty.clone();
        }
        if let Some(reduced) = self.reduce_projection(*cid, &args) {
            return reduced;
        }
        let Some(&Some(body)) = self.definitions.get(*cid as usize) else { return ty.clone() };
        let Ok(exported) = self.db.borrow().export(body) else { return ty.clone() };
        let mut fuel = Fuel::new(200_000);
        let Ok(mut next) = fuel.levels(&exported, levels) else { return ty.clone() };
        let mut applied = 0;
        for a in &args {
            let Node::Lam(_, inner) = &*next.clone() else { break };
            let Ok(subbed) = fuel.sub(inner, a) else { return ty.clone() };
            next = subbed;
            applied += 1;
        }
        if applied < args.len() { next = next.apps(args[applied..].iter().cloned()); }
        next
    }

    fn unfold_type(&self, ty: &Expr, limit: usize) -> Expr {
        let mut cur = ty.clone();
        for _ in 0..limit {
            let next = self.unfold_type_once(&cur);
            if next == cur { break }
            cur = next;
        }
        cur
    }

    /// Whether `ty` can cross a `Native(f)` call boundary.
    /// In parameter position (`allow_ghost_nat = true`), struct fields of type `Nat` are allowed
    /// (erased by `by read` when unused at runtime, as in `ByteTable.width: ℕ`), provided the struct
    /// itself is a plain non-recursive type with at least one runtime-passable field.
    fn is_passable_type(&self, ty: &Expr, depth: usize, allow_ghost_nat: bool) -> bool {
        if self.is_prop_type(ty) { return true }
        let ty = self.unfold_type(ty, 8);
        if self.is_prop_type(&ty) { return true }
        match &*ty {
            Node::Unit(_) => true,
            Node::Sigma(a, b) => depth > 0 && self.is_passable_type(a, depth - 1, allow_ghost_nat) && self.is_passable_type(b, depth - 1, allow_ghost_nat),
            Node::Pi(..) | Node::Sort(_) | Node::Nat | Node::Var(_) => false,
            _ => {
                let (head, args) = ty.spine();
                let Node::Const(cid, levels) = &**head else { return false };
                let name = self.global_name(*cid);
                let short = name.rsplit("::").next().unwrap_or(&name);
                if self.is_library(*cid, "std::world::channel", "FilePool")
                    || self.is_library(*cid, "std::world::channel", "FileChannel")
                {
                    return true;
                }
                match short {
                    "Bool" | "Unit" | "Thing" | "Linux" | "Space" => return true,
                    "Lanes" => return false,
                    "BitVec" => {
                        return args.first().is_some_and(|w| matches!(nat_value(&self.unfold_type(w, 4)), Some(8 | 16 | 32 | 64)));
                    }
                    "List" => {
                        return args.first().is_some_and(|elem| {
                            let elem = self.unfold_type(elem, 8);
                            if self.machine_width(&elem).is_some() {
                                return true;
                            }
                            let (eh, eargs) = elem.spine();
                            matches!(&**eh, Node::Const(eid, _) if self.global_name(*eid).rsplit("::").next() == Some("Option"))
                                && eargs.first().is_some_and(|inner| self.is_slot_item(inner, depth))
                        });
                    }
                    "Slots" => {
                        return args.first().is_some_and(|elem| self.is_slot_item(elem, depth));
                    }
                    _ => {}
                }
                let Some(fam) = self.families.get(cid) else { return false };
                if fam.class || depth == 0 { return false }
                let Some(ctors) = fam.plain_constructors() else { return false };
                let mut fuel = Fuel::new(200_000);
                for ctor in ctors {
                    let Ok(cty_id) = self.db.borrow().decl_type(ctor) else { return false };
                    let Ok(raw_cty) = self.db.borrow().export(cty_id) else { return false };
                    let Ok(mut cty) = fuel.levels(&raw_cty, levels) else { return false };
                    for arg in args.iter().take(fam.params.len()) {
                        let Node::Pi(_, b) = &*cty.clone() else { return false };
                        let Ok(next) = fuel.sub(b, arg) else { return false };
                        cty = next;
                    }
                    let mut saw_ghost_nat = false;
                    let mut saw_machine = false;
                    while let Node::Pi(field_ty, rest) = &*cty.clone() {
                        if !self.is_prop_type(field_ty) {
                            let unfolded = self.unfold_type(field_ty, 8);
                            if allow_ghost_nat && matches!(&*unfolded, Node::Nat) {
                                saw_ghost_nat = true;
                            } else if self.is_passable_type(&unfolded, depth - 1, allow_ghost_nat) {
                                saw_machine = true;
                            } else {
                                return false;
                            }
                        }
                        cty = rest.clone();
                    }
                    if saw_ghost_nat && !saw_machine { return false }
                }
                true
            }
        }
    }

    fn machine_width(&self, ty: &Expr) -> Option<u64> {
        let (head, args) = ty.spine();
        let Node::Const(id, _) = &**head else { return None };
        if self.global_name(*id).rsplit("::").next() != Some("BitVec") { return None }
        nat_value(&self.unfold_type(args.first()?, 4)).filter(|w| matches!(w, 8 | 16 | 32 | 64))
    }

    /// Match the layouts of `word_struct` and `ch_struct` in the reader. A
    /// channel moves with its descriptor but takes no space in the block.
    fn is_slot_item(&self, ty: &Expr, depth: usize) -> bool {
        let mut parts = vec![];
        self.slot_parts(ty, depth, &mut parts)
            && matches!(parts.as_slice(), [SlotPart::Word(_)] | [SlotPart::Word(64), SlotPart::Channel])
    }

    fn slot_parts(&self, ty: &Expr, depth: usize, parts: &mut Vec<SlotPart>) -> bool {
        let ty = self.unfold_type(ty, 8);
        if let Some(w) = self.machine_width(&ty) {
            parts.push(SlotPart::Word(w));
            return parts.len() <= 2;
        }
        if matches!(&*ty, Node::Const(id, _) if self.is_library(*id, "std::world::channel", "FileChannel")) {
            parts.push(SlotPart::Channel);
            return parts.len() <= 2;
        }
        if depth == 0 {
            return false;
        }
        let (head, args) = ty.spine();
        let Node::Const(cid, levels) = &**head else { return false };
        let Some(fam) = self.families.get(cid) else { return false };
        if !fam.eta || fam.class || fam.indices != 0 {
            return false;
        }
        let Some(ctors) = fam.plain_constructors() else { return false };
        let [ctor] = ctors.as_slice() else { return false };
        let Ok(cty_id) = self.db.borrow().decl_type(*ctor) else { return false };
        let Ok(raw_cty) = self.db.borrow().export(cty_id) else { return false };
        let mut fuel = Fuel::new(200_000);
        let Ok(mut cty) = fuel.levels(&raw_cty, levels) else { return false };
        for arg in args.iter().take(fam.params.len()) {
            let Node::Pi(_, b) = &*cty.clone() else { return false };
            let Ok(next) = fuel.sub(b, arg) else { return false };
            cty = next;
        }
        let before = parts.len();
        while let Node::Pi(field_ty, rest) = &*cty.clone() {
            if !self.is_prop_type(field_ty) {
                let unfolded = self.unfold_type(field_ty, 8);
                if !matches!(&*unfolded, Node::Unit(_)) && !self.slot_parts(&unfolded, depth - 1, parts) {
                    return false;
                }
            }
            cty = rest.clone();
        }
        parts.len() > before
    }

    fn type_modules(&self, args: &[Expr], kinds: &[bool], own_module: &str) -> Vec<String> {
        let mut mods = BTreeSet::new();
        let mut open: Vec<Expr> = args.iter().zip(kinds).filter(|(_, is_ty)| **is_ty).map(|(a, _)| a.clone()).collect();
        let mut seen: heather_k1::hash::HashSet<Expr> = heather_k1::hash::HashSet::default();
        while let Some(e) = open.pop() {
            if !seen.insert(e.clone()) { continue }
            if let Node::Const(id, _) = &*e
                && let Some(m) = self.origin(*id)
                && !m.is_empty() && m != own_module
            {
                mods.insert(m.to_owned());
            }
            let _ = e.map(&mut open, |open, y, _| { open.push(y.clone()); Ok(y.clone()) }, |_, l| Ok(l.clone()));
        }
        mods.into_iter().collect()
    }

    fn given_body(&self, body: k1_arena::ExprId, levels: &[heather_k1::LevelExpr], args: &[Expr]) -> heather_k1::Result<Expr> {
        let mut fuel = Fuel::new(10_000_000);
        let mut f = fuel.levels(&self.db.borrow().export(body)?, levels)?;
        for x in args {
            let Node::Lam(_, b) = &*f else { return Ok(f) };
            f = fuel.sub(b, x)?;
        }
        Ok(f)
    }

    /// For the parameters before the first value: whether each is a type. The others are instances.
    fn leading(&self, id: u32) -> Vec<bool> {
        let db = self.db.borrow();
        let Some(mut ty) = db.decl_type(id).ok().and_then(|ty| db.export(ty).ok()) else { return vec![] };
        let mut out = vec![];
        while let Node::Pi(a, b) = &*ty.clone() {
            match &**a.spine().0 {
                Node::Sort(_) => out.push(true),
                Node::Const(c, _) if self.families.get(c).is_some_and(|f| f.class) => out.push(false),
                _ => break,
            }
            ty = b.clone();
        }
        out
    }

    pub(super) fn in_full(&self, id: u32) -> String { format!("{}::{}", self.origin(id).unwrap_or_default(), self.global_name(id)) }

    /// A closed type, or a function with its types, as one could write it anywhere, if it is made of names and numbers.
    /// Instances are left out, since they are found.
    pub fn in_source(&self, x: &Expr) -> Option<String> {
        let (head, args) = x.spine();
        match &**head {
            Node::Const(id, _) => {
                let kinds = self.leading(*id);
                let (types, rest) = args.split_at(kinds.len().min(args.len()));
                let list = |xs: &mut dyn Iterator<Item = &Expr>, open, close| {
                    let xs = xs.map(|x| self.in_source(x)).collect::<Option<Vec<_>>>()?;
                    Some(if xs.is_empty() { String::new() } else { format!("{open}{}{close}", xs.join(", ")) })
                };
                let types = list(&mut types.iter().zip(kinds).filter(|x| x.1).map(|x| x.0), "<", ">")?;
                Some(format!("{}{types}{}", self.in_full(*id), list(&mut rest.iter(), "(", ")")?))
            }
            Node::NatLit(n) if args.is_empty() => Some(n.to_string()),
            _ => None,
        }
    }
}

fn nat_value(e: &Expr) -> Option<u64> {
    let mut cur = e;
    let mut add = 0u64;
    loop {
        match &**cur {
            Node::NatLit(n) => return n.checked_add(add),
            Node::Zero => return Some(add),
            Node::Succ(inner) => { add = add.checked_add(1)?; cur = inner; }
            _ => return None,
        }
    }
}

fn match_eq_pat(pat: &Expr, val: &Expr, binders: usize, env: &mut [Option<Expr>]) -> bool {
    if let Node::Var(idx) = &**pat {
        let idx = *idx as usize;
        if idx < binders {
            let slot = binders - 1 - idx;
            match &env[slot] {
                None => { env[slot] = Some(val.clone()); return true }
                Some(prev) => return prev == val || val.loose_bvars() > 0,
            }
        }
        return false;
    }
    let (ph, pa) = pat.spine();
    let (vh, va) = val.spine();
    if pa.len() != va.len() { return false }
    let heads_match = match (&**ph, &**vh) {
        (Node::Const(a, _), Node::Const(b, _)) => a == b,
        (Node::NatLit(a), Node::NatLit(b)) => a == b,
        (Node::Zero, Node::Zero) => true,
        _ => false,
    };
    heads_match && pa.iter().zip(&va).all(|(p, v)| match_eq_pat(p, v, binders, env))
}

fn subst_binders(e: &Expr, values: &[Expr], depth: usize, fuel: &mut Fuel) -> heather_k1::Result<Expr> {
    if let Node::Var(idx) = &**e {
        let idx = *idx as usize;
        if idx >= depth && idx - depth < values.len() {
            let slot = values.len() - 1 - (idx - depth);
            return fuel.shift(&values[slot], depth, 0);
        }
        return Ok(e.clone());
    }
    let node = e.map(fuel, |fuel, child, add| subst_binders(child, values, depth + add as usize, fuel), |_, l| Ok(l.clone()))?;
    Ok(node.expr())
}

fn mark_cycles(calls: &mut BTreeMap<String, ReachableCall>) {
    let paths: Vec<String> = calls.keys().cloned().collect();
    for start in &paths {
        if calls[start].recursive { continue }
        let mut stack: Vec<&str> = calls[start].callees.iter().map(String::as_str).collect();
        let mut visited: heather_k1::hash::HashSet<&str> = heather_k1::hash::HashSet::default();
        while let Some(cur) = stack.pop() {
            if cur == start.as_str() {
                calls.get_mut(start).unwrap().recursive = true;
                break;
            }
            if !visited.insert(cur) { continue }
            if let Some(node) = calls.get(cur) {
                for next in &node.callees { stack.push(next.as_str()); }
            }
        }
    }
}

fn propagate_inlined_loops(calls: &mut BTreeMap<String, ReachableCall>) {
    loop {
        let mut changed = false;
        let snapshot: Vec<(String, Vec<String>)> = calls.iter()
            .filter(|(_, c)| !c.has_loop)
            .map(|(k, c)| (k.clone(), c.callees.clone()))
            .collect();
        for (path, callees) in snapshot {
            if callees.iter().any(|c| calls.get(c).is_some_and(|cc| !cc.callable && !cc.registered && cc.has_loop)) {
                calls.get_mut(&path).unwrap().has_loop = true;
                changed = true;
            }
        }
        if !changed { break }
    }
}

fn propagate_extern_c(calls: &mut BTreeMap<String, ReachableCall>) {
    loop {
        let mut changed = false;
        let snapshot: Vec<(String, Vec<String>)> = calls.iter()
            .filter(|(_, c)| !c.uses_extern_c)
            .map(|(k, c)| (k.clone(), c.callees.clone()))
            .collect();
        for (path, callees) in snapshot {
            if callees.iter().any(|c| calls.get(c).is_some_and(|cc| cc.uses_extern_c)) {
                calls.get_mut(&path).unwrap().uses_extern_c = true;
                changed = true;
            }
        }
        if !changed { break }
    }
}
