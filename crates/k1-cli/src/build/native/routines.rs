//! Which functions become routines of their own, and how each is compiled and cached as its own
//! per-function virtual module.
//!
//! Separate compilation at `by read` time is decoupled from runtime inlining:
//! - Upfront splitting turns every non-trivial reachable callee (recursive, looping, or above
//!   [`UPFRONT_SIZE`] AST expressions — uniformly across stdlib and user code) into its own
//!   content-addressed virtual module `chosen_routines::u_<sha256_16(path)>`.
//! - Each unit imports only its defining module, concrete type-argument modules, relevant native
//!   bridge modules, and its direct chosen callee units, so `k1-modules` caches each `Native(f)`
//!   independently (and shares stdlib units across projects via `workspace.library`).
//! - Runtime inlining is then decided by the proved cost-model optimizer (`lib/native/optimize/placing.hthr`),
//!   which re-inlines tiny and hot-loop leaf callees into their callers with zero runtime overhead.
//! - The step-budget trial fallback (`Stuck::TooLarge` / `Stuck::Much` / `Stuck::CallsItself`) stays
//!   as a safety net for pathological edge cases.
use super::*;
use heather_k1::hash::HashMap;
use heather_k1_modules::ReachableCall;
use heather_syntax_v2::{Expr, Span, Stmt};
use std::{cmp::Reverse, collections::{BTreeMap, BTreeSet}, hash::{DefaultHasher, Hash, Hasher}};

/// Namespace for standalone `--proof` output and prefix for per-function cached unit modules.
pub(super) const MODULE: &str = "chosen_routines";
pub(super) const UNIT_PREFIX: &str = "chosen_routines::u_";

/// Non-looping callable callees with at least this many AST expressions are split upfront.
const UPFRONT_SIZE: usize = 45;
/// Thin single-call export wrapper exemption (e.g. `fn f(xs, k) { lower_bound(xs, k) }`):
/// avoid splitting a modest single callee when the export itself is just a thin forwarding wrapper.
const THIN_WRAPPER_SIZE: usize = 16;
const THIN_CALLEE_SIZE: usize = 120;

/// From here on a proof is so much that a smaller one is looked for (safety-net fallback).
const MUCH: u64 = STEPS / 10 * 9;
/// How many functions are tried for that. Each one costs as much as a build.
const TRIED: usize = 2;

/// Why another choice could be better.
#[derive(Clone)]
pub(super) enum Stuck {
    /// The proof about the code of this one takes too many steps, or reading it does.
    TooLarge(String),
    /// It takes this many, which is much.
    Much(String, u64),
    /// What is being tried doesn't make the proof much smaller.
    NoHelp,
    /// This function calls itself, and one in this file calls it.
    CallsItself(String, String),
}

/// A function with a routine of its own, why it was split, and the minimal module info needed
/// to build its per-function cached virtual unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Chosen {
    pub path: String,
    pub why: String,
    pub called: bool,
    pub module: String,
    pub type_modules: Vec<String>,
    pub deps: Vec<String>,
    pub uses_extern_c: bool,
}

/// The function, without the types that it is given: `twice` of `twice<Output>`
/// or `copy_lines` of `λ (x: Text) => copy_lines<LineFile, ...>(LineSearch::word(x))`.
fn function(path: &str) -> &str {
    let p = path.split_once(" => ").map_or(path, |(_, rhs)| rhs);
    p.split_once(['<', '(']).map_or(p, |(f, _)| f)
}

/// The same without the modules: `twice<Output>` of `cat::twice<std::world::output::Output>`.
pub(super) fn shown(path: &str) -> String {
    path.split_inclusive(|c: char| !c.is_alphanumeric() && !"_:".contains(c)).map(short).collect()
}

/// The same with the module of the function, as a debugger shows it.
pub(super) fn symbol(path: &str) -> String {
    let p = path.split_once(" => ").map_or(path, |(_, rhs)| rhs);
    let f = function(path);
    format!("{f}{}", shown(&p[f.len()..]))
}

/// Deterministic virtual module name for a single split routine, keyed by content hash of its
/// concrete path so cache keys are stable across builds and projects.
pub(super) fn unit_module(path: &str) -> String {
    let h = digest(path.as_bytes());
    format!("{UNIT_PREFIX}{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}", h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7])
}

/// Deterministic declaration name inside a per-function unit (and inside `namespace chosen_routines`
/// for standalone proofs). Non-generic functions keep their full path; generic instantiations get
/// an order-independent hash suffix.
pub(super) fn decl_name(path: &str) -> String {
    let f = function(path);
    let candidate = if f == path {
        f.to_owned()
    } else {
        let h = digest(path.as_bytes());
        format!("{f}::for_{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}", h[0], h[1], h[2], h[3], h[4], h[5])
    };
    if parse_file(&format!("fn {candidate}::native → Unit {{ () }}")).errors.is_empty() {
        candidate
    } else {
        let h = digest(path.as_bytes());
        format!("u_{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}", h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7])
    }
}

/// What a build knows of its routines.
#[derive(Clone, Default)]
pub(super) struct Choice {
    pub chosen: Vec<Chosen>,
    /// What can't be a routine, or doesn't help.
    useless: Vec<String>,
    /// The newest one, and if it's only there for a smaller proof, the function that this is about with its steps.
    newest: Option<String>,
    trial: Option<(String, u64)>,
    /// The last build has found that nothing is better.
    settled: bool,
}

/// One routine's `by read` declaration and `register native`.
fn declaration(c: &Chosen, split: bool) -> String {
    let name = decl_name(&c.path);
    let kind = if split || c.uses_extern_c { "NativeOn" } else { "Native" };
    format!("fn {name}::native → {kind}({}{}) {{ by read }}\n\nregister native {name}::native;\n\n", c.path, if c.called { "()" } else { "" })
}

/// All declarations in topological order, for standalone `--proof` files (`namespace chosen_routines`).
pub(super) fn declarations(chosen: &[Chosen], split: bool) -> String {
    chosen.iter().map(|c| declaration(c, split)).collect()
}

/// User-compilable libraries that live under `lib/native/` rather than compiler internals.
fn is_native_user_lib(name: &str) -> bool {
    name.starts_with("native::examples::") || name.starts_with("native::elf::")
}

/// Build one minimal-import, content-addressed virtual module per chosen routine.
/// Library routines (whose defining module, type modules, bridge imports, and chosen callees are
/// all library modules) get `library: true` so `k1-modules` caches and shares them in `workspace.library`.
pub(super) fn units(files: &[files::Source], chosen: &[Chosen], split: bool) -> Vec<files::Source> {
    let file_map: HashMap<&str, &files::Source> = files.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut unit_library: HashMap<String, bool> = HashMap::default();
    let mut out = Vec::with_capacity(chosen.len());

    // Canonical order of native bridge modules present in `files`.
    let bridge_modules: Vec<&files::Source> = files.iter()
        .filter(|f| f.name.starts_with("native::") && !is_native_user_lib(&f.name) && f.text.contains("register native") && importable(&f.name))
        .collect();

    for c in chosen {
        let name = unit_module(&c.path);
        // Compute transitive module closure of `c.module` and `c.type_modules` to select only
        // relevant bridge modules (making unit imports deterministic & independent of unrelated callers).
        let mut trans: HashSet<&str> = HashSet::default();
        let mut open: Vec<&str> = Vec::new();
        if !c.module.is_empty() { open.push(&c.module); }
        for m in &c.type_modules { open.push(m.as_str()); }
        while let Some(m) = open.pop() {
            if !trans.insert(m) { continue }
            if let Some(src) = file_map.get(m) {
                for imp in &src.imports { open.push(imp.as_str()); }
            }
        }

        let mut extra: BTreeSet<String> = BTreeSet::new();
        if !c.module.is_empty() && file_map.contains_key(c.module.as_str()) && importable(&c.module) {
            extra.insert(c.module.clone());
        }
        for m in &c.type_modules {
            if file_map.contains_key(m.as_str()) && importable(m) { extra.insert(m.clone()); }
        }

        let has_world = trans.iter().any(|m| m.starts_with("std::world::") || (m.starts_with("native::") && !is_native_user_lib(m)));
        let has_text = trans.iter().any(|m| m.starts_with("std::text::"));
        let has_memory = trans.iter().any(|m| m.starts_with("std::memory::") || m.starts_with("native::owning::") || *m == "native::growing" || *m == "native::room_vec");
        let has_paged = trans.iter().any(|m| matches!(*m, "std::world::paged" | "std::world::tell" | "std::world::copy" | "std::world::each_file"));
        let has_in_bytes = trans.iter().any(|m| matches!(*m, "std::world::in_bytes" | "std::world::each_file" | "std::world::tell"));
        let has_lines = trans.iter().any(|m| matches!(*m, "std::world::line_disk" | "std::world::copy_lines" | "std::text::word_lines" | "std::world::noted"));
        let has_args = trans.iter().any(|m| matches!(*m, "std::world::arguments" | "native::arguments"));

        for bridge in &bridge_modules {
            let bn = bridge.name.as_str();
            let relevant = match bn {
                "native::forms" | "native::copies" => false, // Always included at the top.
                "native::lent" | "native::files" | "native::sending" => has_world,
                "native::paged" => has_paged,
                "native::in_bytes" => has_in_bytes,
                "native::text" => has_text,
                "native::lines" => has_lines,
                "native::arguments" => has_args,
                "native::channels" => split,
                "native::slots" | "native::growing" | "native::room_vec" => has_memory,
                s if s.starts_with("native::owning::") => has_memory,
                _ => false,
            };
            if relevant { extra.insert(bn.to_owned()); }
        }
        // Any non-compiler module transitively imported by `c` that registers native code (e.g. user `helper.hthr`).
        for &m in &trans {
            if (!m.starts_with("native::") || is_native_user_lib(m)) && importable(m)
                && let Some(src) = file_map.get(m)
                && src.text.contains("register native")
            {
                extra.insert(m.to_owned());
            }
        }

        let mut dep_units: BTreeSet<String> = BTreeSet::new();
        for dep in &c.deps {
            let du = unit_module(dep);
            if du != name { dep_units.insert(du); }
        }

        let mut imps: Vec<String> = vec!["native::native".into(), "native::forms".into(), "native::copies".into()];
        for m in extra {
            if !imps.contains(&m) { imps.push(m); }
        }
        for du in &dep_units {
            if !imps.contains(du) { imps.push(du.clone()); }
        }

        let is_library = !c.uses_extern_c && imps.iter().all(|m| {
            if let Some(&lib) = unit_library.get(m) {
                lib
            } else {
                file_map.get(m.as_str()).is_some_and(|s| s.library)
            }
        });
        unit_library.insert(name.clone(), is_library);

        let mut text = if split || c.uses_extern_c {
            String::from("import native::native::{ Native, NativeOn };\n")
        } else {
            String::from("import native::native::{ Native };\n")
        };
        for m in &imps[1..] {
            text += &format!("import {m};\n");
        }
        text += "\n";
        text += &declaration(c, split);

        out.push(files::Source { path: name.clone().into(), text, name, imports: imps, library: is_library, entry: false, refused: vec![], ..Default::default() });
    }
    out
}

/// Whether a module's functions may become split routines (uniform across stdlib and user code;
/// excludes compiler internals, x86 spec, tactics, virtual units, and primitive bitvec/core/num specs).
pub(super) fn splittable_module(name: &str) -> bool {
    name != QUESTIONS
        && name != MODULE
        && !name.starts_with(UNIT_PREFIX)
        && !name.starts_with("x86::")
        && !name.starts_with("std::tactic::")
        && !name.starts_with("std::core::")
        && !name.starts_with("std::num::")
        && !name.starts_with("std::data::bitvec::")
        && (!name.starts_with("native::") || is_native_user_lib(name))
}

/// The non-compiler modules of a program (used by `given_types` and fallback splitting).
pub(super) fn modules(q: &Questions) -> HashSet<&str> {
    q.files.iter().map(|f| f.name.as_str()).filter(|name| splittable_module(name)).collect()
}

/// Try, choosing non-trivial routines upfront via a fast elaborator probe (with per-function
/// content-addressed caching), and keeping the step-budget trial loop as a safety net.
pub(super) fn choosing<T>(
    workspace: &Workspace,
    questions: impl Fn(&Choice) -> Result<Questions, String>,
    probe: impl Fn(&Questions) -> Option<String>,
    attempt: impl Fn(&Questions, &Client<'_>) -> io::Result<T>,
) -> Result<T, String> {
    let base_q = questions(&Choice::default())?;
    let memory = Memory::of(&workspace.own, &base_q);
    let mut choice = memory.read().unwrap_or_default();
    let mut probed = choice.settled;
    let mut rewrote = false;
    let mut q = base_q.with_choice(&choice);
    let base = base_q.open_base(workspace)?;
    let mut last: Option<(String, Stuck)> = None;
    // An attempt that ends early doesn't find out all types.
    let mut given = BTreeSet::new();
    let mut discovered: Vec<ReachableCall> = Vec::new();
    let mut discovered_mods: BTreeSet<String> = BTreeSet::new();

    loop {
        if !probed {
            probed = true;
            if let Some(probe_decls) = probe(&q) {
                enum Probed<T> { Done(T), Split(Choice, Vec<ReachableCall>), Err(String) }
                let outcome = q.ask_on(workspace, &base, |client| {
                    if let Ok(trial) = ask_native(client, "find routines", &q.question(&probe_decls)) {
                        let mut found: Vec<ReachableCall> = Vec::new();
                        let mut seen_paths: HashSet<String> = HashSet::default();
                        for i in 0..trial.len() {
                            for c in trial.reachable_calls(i, &splittable_module) {
                                if c.uses_extern_c {
                                    q.extern_c_callers.borrow_mut().insert(c.path.clone());
                                }
                                if seen_paths.insert(c.path.clone()) {
                                    found.push(c);
                                }
                            }
                            q.given.borrow_mut().extend(trial.given_types(i, &splittable_module));
                        }
                        if q.has_resources {
                            *q.resource_boundaries.borrow_mut() = resources::discover_boundaries(client, &trial, &found);
                        }
                        let upfront = upfront_choice(&q, &found, &choice.useless);
                        if !upfront.chosen.is_empty() {
                            return Ok(Probed::Split(upfront, found));
                        }
                    }
                    // No upfront splits needed (or probe had a user error): reuse this already-open client!
                    match attempt(&q, client) {
                        Ok(made) => Ok(Probed::Done(made)),
                        Err(e) => Ok(Probed::Err(e.to_string())),
                    }
                });
                match outcome {
                    Ok(Ok(Probed::Done(made))) => {
                        if rewrote || last.is_some() { memory.write(&choice) }
                        return Ok(made);
                    }
                    Ok(Ok(Probed::Split(upfront, found))) => {
                        given.append(&mut q.given.borrow_mut());
                        base_q.resource_boundaries.borrow_mut().extend(q.resource_boundaries.borrow().iter().cloned());
                        for c in &found {
                            if c.uses_extern_c {
                                base_q.extern_c_callers.borrow_mut().insert(c.path.clone());
                            }
                            if !c.module.is_empty() { discovered_mods.insert(c.module.clone()); }
                        }
                        discovered = found;
                        choice = upfront;
                        rewrote = true;
                        q = base_q.with_choice(&choice);
                        continue;
                    }
                    Ok(Ok(Probed::Err(why))) => {
                        if !handle_failure(&mut q, &mut choice, &mut probed, &mut rewrote, &mut last, &mut given, &discovered_mods, why)? {
                            continue;
                        }
                        q = base_q.with_choice(&choice);
                        continue;
                    }
                    Ok(Err(_)) => unreachable!("probe runs with no chosen units"),
                    Err(why) => return Err(why),
                }
            }
        }

        let why = match q.ask_on(workspace, &base, |client| attempt(&q, client)) {
            Ok(Ok(made)) => {
                if rewrote || last.is_some() { memory.write(&choice) }
                return Ok(made);
            }
            Ok(Err(failed_units)) => {
                // Only generated `chosen_routines::u_*` units failed `by read` during `workspace.open`.
                if choice.settled {
                    choice = Choice::default();
                    probed = false;
                    rewrote = true;
                } else {
                    let was_upfront = choice.newest.is_none();
                    choice.newest = None;
                    choice.refuse_units(&failed_units);
                    // During upfront splitting, re-run upfront selection with the updated `useless` set
                    // so loops / large bodies inside refused callees propagate cleanly to their callers.
                    if was_upfront && !discovered.is_empty() {
                        choice = upfront_choice(&q, &discovered, &choice.useless);
                    }
                    rewrote = true;
                }
                q = base_q.with_choice(&choice);
                continue;
            }
            Err(why) => why,
        };

        handle_failure(&mut q, &mut choice, &mut probed, &mut rewrote, &mut last, &mut given, &discovered_mods, why)?;
        q = base_q.with_choice(&choice);
    }
}

#[allow(clippy::too_many_arguments)]
fn handle_failure(
    q: &mut Questions,
    choice: &mut Choice,
    probed: &mut bool,
    rewrote: &mut bool,
    last: &mut Option<(String, Stuck)>,
    given: &mut BTreeSet<String>,
    discovered_mods: &BTreeSet<String>,
    why: String,
) -> Result<bool, String> {
    given.append(&mut q.given.borrow_mut());
    let (stuck, newest, trial) = (q.stuck.take(), choice.newest.take(), choice.trial.take());
    match (stuck, newest) {
        // The cached choice is stale or corrupted: reset and re-probe cleanly.
        _ if choice.settled => {
            *choice = Choice::default();
            *probed = false;
            *rewrote = true;
            return Ok(false);
        }
        // The reader can't make code for the newest one by itself, for example since it takes a `Nat`.
        (None, Some(bad)) if !q.opened.get() => { choice.refuse(bad); *rewrote = true; }
        (Some(Stuck::NoHelp), Some(bad)) => { choice.refuse(bad); *rewrote = true; }
        (Some(Stuck::TooLarge(_)), Some(bad)) if trial.is_some() => { choice.refuse(bad); *rewrote = true; }
        (Some(stuck), _) => *last = Some((why, stuck)),
        _ => return Err(why),
    }
    if let Some((why, stuck)) = last {
        *q.given.borrow_mut() = given.clone();
        let extra: HashSet<&str> = choice.chosen.iter().map(|c| c.module.as_str()).filter(|m| !m.is_empty())
            .chain(discovered_mods.iter().map(String::as_str)).collect();
        match Functions::of_with(q, &extra).next(stuck, choice, &q.extern_c_callers.borrow()) {
            Some(next) => { *choice = next; *rewrote = true; }
            // Then it stays as much as it is.
            None if matches!(stuck, Stuck::Much(..)) => {}
            None => return Err(why.clone()),
        }
    }
    Ok(true)
}

impl Choice {
    fn refuse(&mut self, bad: String) {
        self.chosen.retain(|f| f.path != bad);
        for f in &mut self.chosen { f.deps.retain(|d| d != &bad); }
        if !self.useless.contains(&bad) { self.useless.push(bad); }
    }

    fn refuse_units(&mut self, failed_units: &[String]) {
        let bad: Vec<String> = self.chosen.iter()
            .filter(|c| failed_units.iter().any(|u| *u == unit_module(&c.path)))
            .map(|c| c.path.clone())
            .collect();
        for path in bad { self.refuse(path); }
    }
}

/// Select non-trivial callees upfront from the elaborated concrete call graph.
fn upfront_choice(q: &Questions, discovered: &[ReachableCall], useless: &[String]) -> Choice {
    let by_path: BTreeMap<&str, &ReachableCall> = discovered.iter().map(|c| (c.path.as_str(), c)).collect();
    let extra_mods: HashSet<&str> = discovered.iter().map(|c| c.module.as_str()).filter(|m| !m.is_empty()).collect();
    let fns = Functions::of_with(q, &extra_mods);

    // Every function that is called by some reachable function (including `started`/`start`).
    let mut callers_of: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for c in discovered {
        for callee in &c.callees {
            callers_of.entry(callee.as_str()).or_default().push(c.path.as_str());
        }
    }

    let roots: HashSet<&str> = q.exports.iter().map(String::as_str).collect();

    // Thin single-call wrapper exemption (e.g. `fn f(xs, key) { lower_bound(xs, key) }`):
    // if an exported function is a small non-looping wrapper around a single modest non-recursive
    // callee that nobody else calls, keep the callee inlined so the wrapper isn't turned into a trampoline.
    let mut skip_thin: HashSet<&str> = HashSet::default();
    if !q.main_fits.get() {
        for exp in &q.exports {
            let Some(exp_call) = by_path.get(exp.as_str()) else { continue };
            if exp_call.has_loop || exp_call.recursive { continue }
            let Some(exp_idx) = fns.at(exp) else { continue };
            if fns.0[exp_idx].size > THIN_WRAPPER_SIZE { continue }
            let direct: Vec<&str> = exp_call.callees.iter().map(String::as_str)
                .filter(|&p| p != exp.as_str() && by_path.get(p).is_some_and(|c| c.callable && !c.registered && !c.recursive))
                .collect();
            if let [only] = &direct[..] {
                let single_caller = callers_of.get(only).is_some_and(|cs| cs.iter().all(|&caller| caller == exp.as_str()));
                let modest = fns.at(only).is_some_and(|i| fns.whole_size(i, &[]) <= THIN_CALLEE_SIZE);
                if single_caller && modest && !q.is_extern_path(only) && !q.is_resource_boundary(only) { skip_thin.insert(*only); }
            }
        }
    }

    let eligible = |c: &ReachableCall| -> bool {
        if c.module.is_empty() || !c.callable || c.registered || useless.contains(&c.path) || skip_thin.contains(c.path.as_str()) {
            return false;
        }
        // The open file holds the current disk and page. Restore them
        // in the caller before the checked release boundary. Passing the
        // stale disk itself would require two versions of one Linux stream.
        if c.path == "std::world::disk::StandardDisk::close" { return false }
        // Compiler-generated `for`/`while` loop body helpers are compiled as part of their enclosing function.
        if function(&c.path).ends_with("::loop") { return false }
        if !callers_of.contains_key(c.path.as_str()) { return false }
        if roots.contains(c.path.as_str()) {
            let allow_main = q.main_fits.get() && c.path == q.exports[0];
            if !allow_main && !c.recursive { return false }
        }
        true
    };

    // Propagate `has_loop` through any non-eligible, non-registered callee (including `!callable`
    // combinators and callees previously refused by `by read` in `useless`).
    let mut eff_loop: BTreeMap<&str, bool> = discovered.iter().map(|c| {
        let ast_loop = fns.at(&c.path).is_some_and(|i| fns.0[i].has_loop);
        (c.path.as_str(), c.has_loop || ast_loop)
    }).collect();
    loop {
        let mut changed = false;
        for c in discovered {
            if eff_loop[c.path.as_str()] { continue }
            let inherits = c.callees.iter().any(|dep| {
                by_path.get(dep.as_str()).is_some_and(|d| {
                    !d.registered && !eligible(d) && (eff_loop[dep.as_str()] || d.recursive)
                })
            });
            if inherits {
                eff_loop.insert(c.path.as_str(), true);
                changed = true;
            }
        }
        if !changed { break }
    }

    // First select every eligible recursive or looping routine.
    let mut selected: BTreeMap<String, (&ReachableCall, String)> = BTreeMap::new();
    for c in discovered {
        if !eligible(c) { continue }
        let why = if c.recursive {
            "it calls itself"
        } else if eff_loop[c.path.as_str()] {
            "it has a loop"
        } else {
            continue;
        };
        selected.insert(c.path.clone(), (c, why.to_owned()));
    }

    // Always select every non-registered `--extern` function so `by read` emits `Code::call`
    // instead of inlining its body into callers.
    let mut unprobed_externs: Vec<&ResolvedExtern> = Vec::new();
    for ext in &q.externs {
        if let Some(&c) = by_path.get(ext.path.as_str()) {
            if !c.registered {
                selected.entry(c.path.clone()).or_insert((c, "it is imported with --extern".to_owned()));
            }
        } else if fns.at(&ext.path).is_none_or(|i| !fns.1.contains(&i)) {
            unprobed_externs.push(ext);
        }
    }

    // Always select every eligible linear-resource / Option B boundary function so `by read`
    // emits `Native::Code::call` boundaries for `Native::Resource::Bridge` verification.
    if !q.resource_boundaries.borrow().is_empty() {
        for c in discovered {
            if eligible(c) && q.is_resource_boundary(&c.path) {
                selected
                    .entry(c.path.clone())
                    .or_insert((c, "it is a linear resource boundary".to_owned()));
            }
        }
    }

    // Next, select any eligible `register native` rewrite-equation target (e.g. `Paged::write` for
    // `Paged::write_append`) that delegates to a split routine. Keeping the rewrite target itself
    // split avoids duplicating its scaffolding at every rewritten chunk AND keeps thin wrappers
    // around it (e.g. `Noted::write`) small so `by read` unfolds them and fires the rewrite rules.
    for c in discovered {
        if !eligible(c) || !c.has_rewrite || selected.contains_key(&c.path) { continue }
        if c.callees.iter().any(|dep| selected.contains_key(dep)) {
            selected.insert(c.path.clone(), (c, "it is a rewrite target around a routine".to_owned()));
        }
    }

    // Next, walk remaining eligible callees bottom-up (callees before callers) and select any whose
    // effective inlined AST size (including non-split, non-registered, non-primitive callees) meets
    // `UPFRONT_SIZE`. Exclude low-level `std::data::list::*` primitives that `by read` compiles
    // directly to single IR ops (length, indexing, slicing, updates) rather than unfolding.
    let shallow_size = |c: &ReachableCall| -> usize {
        if matches!(
            c.module.as_str(),
            "std::data::list::core" | "std::data::list::list" | "std::data::list::words" | "std::data::list::pointwise" | "std::data::list::window" | "std::data::list::copied"
        ) {
            0
        } else {
            fns.at(&c.path).map_or(0, |i| fns.0[i].size)
        }
    };
    let mut postorder: Vec<&str> = Vec::with_capacity(discovered.len());
    let mut visited_po: HashSet<&str> = HashSet::default();
    fn dfs_po<'a>(
        path: &'a str,
        by_path: &BTreeMap<&'a str, &'a ReachableCall>,
        visited: &mut HashSet<&'a str>,
        out: &mut Vec<&'a str>,
    ) {
        if !visited.insert(path) { return }
        if let Some(c) = by_path.get(path) {
            for dep in &c.callees {
                if let Some((&k, _)) = by_path.get_key_value(dep.as_str()) {
                    dfs_po(k, by_path, visited, out);
                }
            }
        }
        out.push(path);
    }
    for &path in by_path.keys() { dfs_po(path, &by_path, &mut visited_po, &mut postorder); }

    for path in postorder {
        let Some(&c) = by_path.get(path) else { continue };
        if !eligible(c) || selected.contains_key(path) { continue }
        let mut eff_size = shallow_size(c);
        let mut stack: Vec<&str> = c.callees.iter().map(String::as_str).collect();
        let mut seen_sz: HashSet<&str> = HashSet::default();
        seen_sz.insert(path);
        while let Some(cur) = stack.pop() {
            if !seen_sz.insert(cur) || selected.contains_key(cur) { continue }
            if let Some(&node) = by_path.get(cur) {
                if node.registered { continue }
                eff_size += shallow_size(node);
                for next in &node.callees { stack.push(next.as_str()); }
            }
        }
        if eff_size >= UPFRONT_SIZE {
            selected.insert(c.path.clone(), (c, "it is large enough for a routine of its own".to_owned()));
        }
    }

    if selected.is_empty() && unprobed_externs.is_empty() {
        return Choice { useless: useless.to_vec(), ..Choice::default() };
    }

    // For each selected routine `s`, find all other selected routines reachable from `s` without
    // passing through another selected routine (since non-selected intermediaries are inlined by `by read`),
    // plus any external modules that register already-native callees reached along those paths.
    let mut deps_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut reg_mods_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (path, (call, _)) in &selected {
        let mut deps = BTreeSet::new();
        let mut reg_mods = BTreeSet::new();
        let mut stack: Vec<&str> = call.callees.iter().map(String::as_str).collect();
        let mut visited: HashSet<&str> = HashSet::default();
        while let Some(cur) = stack.pop() {
            if cur == path.as_str() || !visited.insert(cur) { continue }
            if selected.contains_key(cur) {
                deps.insert(cur.to_owned());
            } else if let Some(node) = by_path.get(cur) {
                if let Some(m) = &node.registered_in
                    && !m.is_empty() && *m != call.module
                {
                    reg_mods.insert(m.clone());
                }
                for next in &node.callees { stack.push(next.as_str()); }
            }
        }
        deps_map.insert(path.clone(), deps.into_iter().collect());
        reg_mods_map.insert(path.clone(), reg_mods);
    }

    // Topological sort: callees before callers (deterministic tie-break by path).
    let mut order: Vec<String> = Vec::with_capacity(selected.len());
    let mut visiting: HashSet<String> = HashSet::default();
    let mut placed: HashSet<String> = HashSet::default();
    fn visit(
        path: &str,
        deps_map: &BTreeMap<String, Vec<String>>,
        visiting: &mut HashSet<String>,
        placed: &mut HashSet<String>,
        order: &mut Vec<String>,
    ) {
        if placed.contains(path) || !visiting.insert(path.to_owned()) { return }
        if let Some(deps) = deps_map.get(path) {
            for dep in deps { visit(dep, deps_map, visiting, placed, order); }
        }
        visiting.remove(path);
        if placed.insert(path.to_owned()) { order.push(path.to_owned()); }
    }
    for path in selected.keys() { visit(path, &deps_map, &mut visiting, &mut placed, &mut order); }

    let mut chosen: Vec<Chosen> = order.into_iter().map(|path| {
        let (call, why) = &selected[&path];
        let called = call.unit_arg || fns.at(&path).is_some_and(|at| super::takes_brackets(&fns.0[at].source));
        let mut type_modules: BTreeSet<String> = call.type_modules.iter().cloned().collect();
        if let Some(rm) = reg_mods_map.remove(&path) { type_modules.extend(rm); }
        Chosen {
            module: call.module.clone(),
            type_modules: type_modules.into_iter().collect(),
            deps: deps_map.remove(&path).unwrap_or_default(),
            path,
            why: why.clone(),
            called,
            uses_extern_c: call.uses_extern_c,
        }
    }).collect();
    for ext in unprobed_externs {
        chosen.push(Chosen {
            path: ext.path.clone(),
            why: "it is imported with --extern".to_owned(),
            called: ext.called,
            module: ext.module.clone(),
            type_modules: vec![],
            deps: vec![],
            uses_extern_c: false,
        });
    }

    Choice { chosen, useless: useless.to_vec(), newest: None, trial: None, settled: false }
}

impl Questions {
    /// How many steps the kernel may take for this one. A trial that needs more doesn't help.
    pub fn most(&self, path: &str) -> u64 {
        match &self.choice.trial {
            Some((whole, before)) if path == whole || self.choice.newest.as_deref() == Some(path) => before * 2 / 3,
            _ => STEPS,
        }
    }

    /// Whether another choice could be better, now that the kernel has compiled this one. In a program with a
    /// memory a try takes much longer than a smaller proof could save.
    pub fn better(&self, path: &str, steps: u64) -> Option<Stuck> {
        if self.choice.settled || steps <= MUCH || self.has_memory.get() { return None }
        let much = Stuck::Much(path.to_owned(), steps);
        let extra: HashSet<&str> = self.choice.chosen.iter().map(|c| c.module.as_str()).filter(|m| !m.is_empty()).collect();
        Functions::of_with(self, &extra).next(&much, &self.choice, &self.extern_c_callers.borrow()).is_some().then_some(much)
    }
}

/// What the last build of the same functions has found out, in one file for each program.
struct Memory { file: PathBuf, key: String }

impl Memory {
    fn of(dir: &Path, q: &Questions) -> Self {
        let hash = |of: &dyn Fn(&mut DefaultHasher)| { let mut h = DefaultHasher::new(); of(&mut h); format!("{:016x}", h.finish()) };
        let externs_key: Vec<(&str, &str)> = q.externs.iter().map(|e| (e.path.as_str(), e.symbol.as_str())).collect();
        let extern_cs_key: Vec<(&str, &str)> = q.extern_c_decls.iter().map(|e| (e.path.as_str(), e.symbol.as_str())).collect();
        let file = hash(&|h| (&q.exports, &externs_key, &extern_cs_key, q.files.iter().find(|f| f.name == q.modules[0]).map(|f| &f.path)).hash(h));
        let all = Functions::of_with(q, &HashSet::default());
        let key = hash(&|h| {
            q.rules.hash(h);
            externs_key.hash(h);
            extern_cs_key.hash(h);
            for file in Functions::compiler(q) { file.text_hash().hash(h) }
            for from in q.exports.iter().filter_map(|path| all.at(path)) {
                for at in std::iter::once(from).chain(all.reached(from, &[]).into_iter().map(|f| f.0)) { (&all.0[at].path, &all.0[at].source).hash(h) }
            }
        });
        Self { file: dir.join("routines").join(file), key }
    }

    fn read(&self) -> Option<Choice> {
        let text = fs::read_to_string(&self.file).ok()?;
        let mut lines = text.lines();
        if lines.next() != Some(&self.key) { return None }
        let split_csv = |s: &str| if s.is_empty() { vec![] } else { s.split(',').map(str::to_owned).collect() };
        let chosen = lines.map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            let [raw_path, why, module, type_mods, deps, on] = parts.as_slice() else { return None };
            Some(Chosen {
                path: raw_path.trim_end_matches("()").into(),
                why: (*why).into(),
                called: raw_path.ends_with("()"),
                module: (*module).into(),
                type_modules: split_csv(type_mods),
                deps: split_csv(deps),
                uses_extern_c: *on == "1",
            })
        }).collect::<Option<_>>()?;
        Some(Choice { chosen, settled: true, ..Choice::default() })
    }

    /// Failing to write it is no reason to fail a build.
    fn write(&self, choice: &Choice) {
        let text: String = std::iter::once(self.key.clone())
            .chain(choice.chosen.iter().map(|c| format!(
                "{}{}\t{}\t{}\t{}\t{}\t{}",
                c.path,
                if c.called { "()" } else { "" },
                c.why,
                c.module,
                c.type_modules.join(","),
                c.deps.join(","),
                if c.uses_extern_c { "1" } else { "0" },
            )))
            .map(|line| line + "\n")
            .collect();
        let new = self.file.with_extension(std::process::id().to_string());
        let _ = fs::create_dir_all(self.file.parent().unwrap()).and_then(|()| fs::write(&new, text)).and_then(|()| fs::rename(&new, &self.file));
    }
}

/// A function of the program, with its source but for comments and spaces, the size of that, and whether it has a loop.
struct Function { path: String, file: String, source: String, size: usize, has_loop: bool, written: Vec<Call>, calls: Vec<(usize, usize)>, generic: bool }

/// A call as it is written, such as `Pages::take`, and in how many loops it is.
struct Call { name: String, loops: usize }

/// The functions of the program, each with those that it calls and in how many loops, and which ones
/// have native code of their own already. Then the types that generic ones are called with, and `main`, if the
/// start of the program is another function that calls it.
pub(super) struct Functions(Vec<Function>, HashSet<usize>, Vec<String>, Option<usize>);

/// To find functions by the end of their names. A file only knows those that it imports.
struct Names<'a> { by_name: BTreeMap<String, Vec<usize>>, imports: BTreeMap<&'a str, &'a [String]>, seen: BTreeMap<String, HashSet<String>> }

impl<'a> Names<'a> {
    fn of(q: &'a Questions, all: &[Function]) -> Self {
        let mut by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (i, f) in all.iter().enumerate() { by_name.entry(short(&f.path).to_owned()).or_default().push(i) }
        Self { by_name, imports: q.files.iter().map(|f| (f.name.as_str(), &f.imports[..])).collect(), seen: BTreeMap::new() }
    }

    /// The one function that a name can mean in a file. Those of the same file come first.
    fn find(&mut self, all: &[Function], name: &str, file: &str) -> Option<usize> {
        let named = self.by_name.get(short(name))?;
        let seen = self.seen.entry(file.to_owned()).or_insert_with(|| {
            let (mut seen, mut open) = (HashSet::default(), vec![file]);
            while let Some(name) = open.pop() { if seen.insert(name.to_owned()) { open.extend(self.imports.get(name).into_iter().flat_map(|i| i.iter().map(String::as_str))) } }
            seen
        });
        let fits = |i: &usize| all[*i].path.strip_suffix(name).is_some_and(|rest| rest.ends_with("::")) && seen.contains(&all[*i].file);
        let named: Vec<usize> = named.iter().copied().filter(fits).collect();
        let here: Vec<usize> = named.iter().copied().filter(|&i| all[i].file == file).collect();
        match (&here[..], &named[..]) { ([one], _) | ([], [one]) => Some(*one), _ => None }
    }
}

impl Functions {
    /// The files that the compiler is made of.
    fn compiler(q: &Questions) -> Vec<&files::Source> {
        let mut by_name: HashMap<&str, &files::Source> = HashMap::default();
        for f in &q.files {
            by_name.entry(f.name.as_str()).or_insert(f);
        }
        let mut seen: HashSet<&str> = HashSet::default();
        let mut open: Vec<&str> = q.compiler.iter().map(String::as_str).collect();
        while let Some(name) = open.pop() {
            if !seen.insert(name) { continue }
            if let Some(&file) = by_name.get(name) { open.extend(file.imports.iter().map(String::as_str)) }
        }
        q.files.iter().filter(|f| seen.contains(f.name.as_str())).collect()
    }

    /// Parse user files plus any specifically reached library modules (`extra`) so we never waste
    /// time parsing hundreds of untouched stdlib files.
    fn of_with(q: &Questions, extra: &HashSet<&str>) -> Self {
        let (mut all, mut registered) = (Vec::new(), Vec::new());
        for file in q.files.iter().filter(|f| {
            splittable_module(&f.name) && (!f.library || is_native_user_lib(&f.name) || extra.contains(f.name.as_str()))
        }) {
            let ast = add_functions(file, &mut all);
            registered.extend(ast.decls.iter().filter_map(|d| match &d.kind.item {
                Item::Register(_, path) => path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::").strip_suffix("::native").map(|name| (file.name.clone(), name.to_owned())),
                _ => None,
            }));
        }
        let mut names = Names::of(q, &all);
        for i in 0..all.len() {
            let mut calls: Vec<(usize, usize)> = Vec::new();
            for call in &all[i].written {
                let Some(to) = names.find(&all, &call.name, &all[i].file) else { continue };
                match calls.iter_mut().find(|c| c.0 == to) { Some(c) => c.1 = c.1.max(call.loops), None => calls.push((to, call.loops)) }
            }
            all[i].calls = calls;
        }
        let registered = registered.iter().filter_map(|(file, name)| names.find(&all, name, file)).collect();
        let main = all.iter().position(|f| q.main_fits.get() && f.path == q.exports[0]);
        Self(all, registered, q.given.borrow().iter().cloned().collect(), main)
    }

    fn at(&self, path: &str) -> Option<usize> { self.0.iter().position(|f| f.path == function(path)) }

    /// What can become routines for one function: itself, or if it is generic, itself for each list of types.
    fn closed(&self, at: usize) -> Vec<String> {
        let f = &self.0[at];
        if !f.generic { return vec![f.path.clone()] }
        self.2.iter().filter(|path| function(path) == f.path).cloned().collect()
    }

    /// Whether a function is a routine already, and if it is generic, for all its types.
    fn is_own(&self, at: usize, own: &[String]) -> bool {
        let all = self.closed(at);
        !all.is_empty() && all.iter().all(|path| own.contains(path))
    }

    /// What `from` calls and what that calls, but for what the routines `own` call. With the number of
    /// loops around the call, where it has the most.
    fn reached(&self, from: usize, own: &[String]) -> Vec<(usize, usize)> {
        let mut found: Vec<(usize, usize)> = Vec::new();
        let mut open = vec![(from, 0)];
        while let Some((at, around)) = open.pop() {
            for &(to, loops) in &self.0[at].calls {
                let loops = around + loops;
                if to == from || self.1.contains(&to) || self.is_own(to, own) { continue }
                match found.iter_mut().find(|f| f.0 == to) {
                    Some(f) if f.1 >= loops => continue,
                    // A function that calls itself in a loop would go on for ever.
                    Some(_) if loops > 8 => continue,
                    Some(f) => f.1 = loops,
                    None => found.push((to, loops)),
                }
                open.push((to, loops));
            }
        }
        found
    }

    /// With all that it calls.
    fn whole_size(&self, at: usize, own: &[String]) -> usize { self.0[at].size + self.reached(at, own).iter().map(|f| self.0[f.0].size).sum::<usize>() }

    /// With one more routine, if there is one to try (safety-net fallback).
    fn next(&self, stuck: &Stuck, choice: &Choice, extern_c_callers: &HashSet<String>) -> Option<Choice> {
        let own: Vec<_> = choice.chosen.iter().map(|c| c.path.clone()).collect();
        let free = |f: usize| {
            // Parameterless `fn` declarations without `()` (type aliases like `fn Text → Type`,
            // constants like `fn Buffered::page → ℕ`) can never become standalone routines.
            if !self.0[f].source.split(['→', '{']).next().unwrap_or("").contains('(') { return None }
            self.closed(f).into_iter().find(|path| !own.contains(path) && !choice.useless.contains(path))
        };
        let (found, why, trial) = match stuck {
            Stuck::NoHelp => return None,
            Stuck::CallsItself(name, file) => (self.named(name, file).and_then(free), "it calls itself".into(), None),
            Stuck::TooLarge(whole) => (self.3.filter(|&m| self.0[m].path == *whole).and_then(free).or_else(|| self.parts(whole, &own).into_iter().find_map(|f| free(f.0))), format!("`{}` with it would be too much for one proof", shown(whole)), None),
            Stuck::Much(whole, steps) => (
                self.parts(whole, &own).into_iter().filter(|&(at, loops)| loops == 0 || self.loops(at)).take(TRIED).find_map(|f| free(f.0)),
                format!("the proof about `{}` with it takes {} million steps, and one may take {}", shown(whole), steps / 1_000_000, STEPS / 1_000_000),
                Some((whole.clone(), *steps)),
            ),
        };
        let path = found?;
        let mut next = Choice { newest: Some(path.clone()), trial, ..choice.clone() };
        let at = self.at(&path);
        let called = at.is_some_and(|at| super::takes_brackets(&self.0[at].source));
        let module = at.map(|at| self.0[at].file.clone()).unwrap_or_default();
        let deps = at.map(|at| {
            self.reached(at, &[]).into_iter()
                .flat_map(|(callee, _)| next.chosen.iter().filter(move |c| function(&c.path) == self.0[callee].path).map(|c| c.path.clone()))
                .collect::<BTreeSet<_>>().into_iter().collect()
        }).unwrap_or_default();
        let uses_extern_c = extern_c_callers.contains(&path);
        next.chosen.push(Chosen { path, why, called, module, type_modules: vec![], deps, uses_extern_c });
        let order = self.in_order(&next.chosen.iter().map(|c| c.path.clone()).collect::<Vec<_>>());
        next.chosen.sort_by_key(|c| order.iter().position(|path| *path == c.path));
        Some(next)
    }

    /// The one function of this name that a file has or gets to.
    fn named(&self, name: &str, file: &str) -> Option<usize> {
        let here = |i: &usize| self.0[*i].file == file;
        let all: BTreeSet<usize> = (0..self.0.len()).filter(here).flat_map(|i| self.reached(i, &[]).into_iter().map(|f| f.0).chain([i])).collect();
        let mut found = all.into_iter().filter(|&i| self.0[i].path.strip_suffix(name).is_some_and(|rest| rest.ends_with("::")));
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    /// Whether it has a loop, or something that it calls.
    fn loops(&self, at: usize) -> bool { self.0[at].has_loop || self.reached(at, &[]).iter().any(|f| self.0[f.0].has_loop) }

    /// What a function calls and in how many loops, the best first: what is in the fewest, since a call costs
    /// something, and then the largest.
    fn parts(&self, from: &str, own: &[String]) -> Vec<(usize, usize)> {
        let Some(from) = self.at(from) else { return vec![] };
        let mut all = self.reached(from, own);
        all.sort_by_cached_key(|&(at, loops)| (loops, Reverse(self.whole_size(at, own))));
        all
    }

    /// What another one calls comes first, as its code has to be there by then.
    fn in_order(&self, own: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        fn add(all: &Functions, own: &[String], path: &String, out: &mut Vec<String>, depth: usize) {
            if out.contains(path) || depth > own.len() { return }
            if let Some(at) = all.at(path) {
                for f in all.reached(at, &[]) { for next in own.iter().filter(|next| function(next) == all.0[f.0].path && *next != path) { add(all, own, next, out, depth + 1) } }
            }
            if !out.contains(path) { out.push(path.clone()) }
        }
        for path in own { add(self, own, path, &mut out, 0) }
        out
    }
}

impl Function {
    fn of(ast: &Ast<'_>, id: DeclId, file: &files::Source, name: &str) -> Self {
        let whole = ast[id].span;
        let inside = |s: Span, of: Span| of.start <= s.start && s.end <= of.end;
        let rounds: Vec<Span> = ast.stmts.iter().filter(|s| inside(s.span, whole)).filter_map(|s| match s.kind { Stmt::While(..) | Stmt::For { .. } => Some(s.span), _ => None }).collect();
        let mut written = Vec::new();
        let mut size = 0;
        for e in ast.exprs.iter().filter(|e| inside(e.span, whole)) {
            size += 1;
            let name = match &e.kind {
                Expr::Path(p) => p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"),
                Expr::Project(_, n) => ast[n.kind].to_owned(),
                _ => continue,
            };
            written.push(Call { name, loops: rounds.iter().filter(|r| inside(e.span, **r)).count() });
        }
        let generic = matches!(&ast[id].kind.item, Item::Fn(h, ..) if h.params.iter().any(|p| p.kind.generic));
        let source = file.text[whole.start as usize..whole.end as usize].lines().flat_map(|line| line.split("//").next().unwrap().split_whitespace()).collect::<Vec<_>>().join(" ");
        Self { path: format!("{}::{name}", file.name), file: file.name.clone(), source, size, has_loop: !rounds.is_empty(), written, calls: vec![], generic }
    }
}

/// A namespace can supply type parameters, as in `namespace RoomVec<A>`.
/// Read those parameters just as the elaborator does, or a second attempt
/// at splitting the program can try to compile `pop` without a type.
fn add_functions<'a>(file: &'a files::Source, all: &mut Vec<Function>) -> Ast<'a> {
    let mut ast = parse_file(&file.text);
    ast.splice_sections();
    functions(&ast, &ast.roots, "", &mut |id, name| all.push(Function::of(&ast, id, file, &name)));
    ast
}

/// Every `fn` of a file with its name there.
fn functions(ast: &Ast<'_>, ids: &[DeclId], scope: &str, found: &mut dyn FnMut(DeclId, String)) {
    for &id in ids {
        match &ast[id].kind.item {
            Item::Namespace(n, inner) => functions(ast, inner, &format!("{scope}{}::", ast[n.kind]), found),
            Item::Mutual(inner) => functions(ast, inner, scope, found),
            Item::Fn(h, ..) => {
                let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                found(id, format!("{scope}{qualifier}{}", ast[h.name.kind]))
            }
            _ => {}
        }
    }
}

#[test]
fn splitting_preserves_types_supplied_by_a_namespace() {
    let file = files::Source {
        name: "stack".into(), path: "stack.hthr".into(), imports: vec![],
        text: "namespace Stack<A> { fn top(x: A) → A { x } fn count(n: u64) → u64 { n } }".into(),
        library: false, entry: true, refused: vec![], ..Default::default()
    };
    let mut all = Vec::new();
    let ast = add_functions(&file, &mut all);
    assert!(ast.errors.is_empty());
    let call = "stack::Stack::top<ReadFile>".to_owned();
    let fs = Functions(all, HashSet::default(), vec![call.clone()], None);
    assert_eq!(fs.closed(0), [call]);
    assert_eq!(fs.closed(1), ["stack::Stack::count"]);
}
