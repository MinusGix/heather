//! `heather export-k0` — untrusted bridge from Heather's elaborated `Ψ` to
//! `K0` (`heather-core-kernel`), emitting the `.k0` DAG wire format and
//! optionally verifying the decoded output directly with `K0`.
//!
//! Everything here is untrusted: `translate_psi` translates elaborated Heather
//! declarations (with checked introductions spelled out) into `K0` Russell
//! expressions, `prune` extracts the dependency cone of requested `--root`
//! declarations, and `encode` serializes the result to `.k0`. Soundness rests
//! solely on `K0` (`crates/core-kernel/` or an independent checker reading the
//! emitted `.k0` file).

use std::collections::HashMap;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use heather_cache::Cache;
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::expr::{
    Decl, Expr, Level as KLevel, Node, app, fst, konst, lam, mk_fin, mk_vec, pair, pi, rc, sigma,
    snd, sort, var,
};
use heather_core_kernel::wire::{decode, encode, encode_bin, prune};
use heather_elab::{Elaborator, function_ir_source};
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc as KRc;
use heather_kernel::subst::{global_positions_tm, global_positions_ty};
use heather_kernel::term::{
    CtxBase, GlobalBinding, GlobalCtx, GlobalVar, LocalSubst, SubstTail, Term, Type,
    vec_items_chain, vec_items_live, vec_lit_chain, vec_lit_in_range,
};
use heather_kernel::typing::{
    DEFAULT_FUEL as KERNEL_EXPORT_FUEL, spell_checked_for_export, spell_checked_for_export_ty,
};

use crate::loader;
use crate::semantic::SemanticSession;

pub const DEFAULT_K0_FUEL: u64 = 10_000_000;

const USAGE: &str = "usage: heather export-k0 [-L <dir>]... [--cache] [--cache-dir <dir>] [--limits <spec>] [-o <file.k0|.k0b>] [--bin] [--emit-k0-5 <elf>] [--root <decl>]... [--check] [--strict] [--fuel <n>] [--max-level <n>] [--allow-refused] <path>...";

const DEFAULT_LIB: &str = loader::STDLIB_DIR;
const DEFAULT_LIB_ROOT: &str = "lib";

/// A declaration in Heather's `Ψ` that the untrusted `Ψ→K0` bridge could not
/// translate into `K0`'s layer-free fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefusedDecl {
    pub abs: usize,
    pub name: String,
    pub reason: String,
}

/// Output of translating Heather's elaborated `Ψ` into `K0` declarations.
pub struct BridgeResult {
    pub decls: Vec<Decl>,
    pub refused: Vec<RefusedDecl>,
}

/// Parsed options for `heather export-k0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportOpts {
    pub search: Vec<PathBuf>,
    pub cache: bool,
    pub cache_dir: PathBuf,
    pub output: Option<PathBuf>,
    pub binary: bool,
    pub emit_k0_5: Option<PathBuf>,
    pub roots: Vec<String>,
    pub check: bool,
    pub strict: bool,
    pub fuel: u64,
    pub max_level: Option<u64>,
    pub allow_refused: bool,
    pub paths: Vec<String>,
}

/// Result of parsing `heather export-k0` arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExportAction {
    Help,
    Run(ExportOpts),
}

/// Parse CLI arguments for `heather export-k0`.
pub fn parse_args(args: &[String]) -> Result<ExportAction, String> {
    let mut opts = ExportOpts {
        search: Vec::new(),
        cache: false,
        cache_dir: heather_cache::default_dir(),
        output: None,
        binary: false,
        emit_k0_5: None,
        roots: Vec::new(),
        check: false,
        strict: false,
        fuel: DEFAULT_K0_FUEL,
        max_level: None,
        allow_refused: false,
        paths: Vec::new(),
    };

    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == "-h" || a == "--help" {
            return Ok(ExportAction::Help);
        }
        if let Some(dir) = a.strip_prefix("-L") {
            let dir = if dir.is_empty() {
                it.next().ok_or("`-L` needs a directory")?.clone()
            } else {
                dir.to_string()
            };
            opts.search.push(PathBuf::from(dir));
            continue;
        }
        if a == "--cache" {
            opts.cache = true;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--cache-dir") {
            let dir = match rest.strip_prefix('=') {
                Some(d) if !d.is_empty() => d.to_string(),
                _ if rest.is_empty() => {
                    it.next().ok_or("`--cache-dir` needs a directory")?.clone()
                }
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.cache_dir = PathBuf::from(dir);
            opts.cache = true;
            continue;
        }
        if a == "-o" {
            let path = it.next().ok_or("`-o` needs a file path")?.clone();
            opts.output = Some(PathBuf::from(path));
            continue;
        }
        if let Some(rest) = a.strip_prefix("--output") {
            let path = match rest.strip_prefix('=') {
                Some(p) if !p.is_empty() => p.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--output` needs a file path")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.output = Some(PathBuf::from(path));
            continue;
        }
        if let Some(rest) = a.strip_prefix("--root") {
            let decl = match rest.strip_prefix('=') {
                Some(d) if !d.is_empty() => d.to_string(),
                _ if rest.is_empty() => {
                    it.next().ok_or("`--root` needs a declaration name")?.clone()
                }
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.roots.push(decl);
            continue;
        }
        if a == "--check" {
            opts.check = true;
            continue;
        }
        if a == "--strict" {
            opts.strict = true;
            opts.check = true;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--fuel") {
            let spec = match rest.strip_prefix('=') {
                Some(n) if !n.is_empty() => n.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--fuel` needs an integer")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.fuel = spec
                .parse::<u64>()
                .map_err(|_| format!("`--fuel` needs a non-negative integer, got `{spec}`"))?;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--max-level") {
            let spec = match rest.strip_prefix('=') {
                Some(n) if !n.is_empty() => n.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--max-level` needs an integer")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.max_level = Some(
                spec.parse::<u64>()
                    .map_err(|_| format!("`--max-level` needs a non-negative integer, got `{spec}`"))?,
            );
            continue;
        }
        if a == "--bin" {
            opts.binary = true;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--emit-k0-5") {
            let path = match rest.strip_prefix('=') {
                Some(p) if !p.is_empty() => p.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--emit-k0-5` needs an output path")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.emit_k0_5 = Some(PathBuf::from(path));
            continue;
        }
        if a == "--allow-refused" {
            opts.allow_refused = true;
            continue;
        }
        if a.starts_with('-') {
            return Err(format!("unknown option `{a}`"));
        }
        opts.paths.push(a.clone());
    }

    if opts.paths.is_empty() {
        return Err("missing <path> argument".into());
    }

    if opts.search.is_empty() {
        match crate::config::workspace_search(Path::new(".")) {
            Some(dirs) => opts.search.extend(dirs.into_iter().filter(|p| p.is_dir())),
            None => {
                for dir in [DEFAULT_LIB, DEFAULT_LIB_ROOT] {
                    let p = PathBuf::from(dir);
                    if p.is_dir() {
                        opts.search.push(p);
                    }
                }
            }
        }
    }

    Ok(ExportAction::Run(opts))
}

/// Entry point for `heather export-k0`.
pub fn run(args: &[String]) -> ExitCode {
    let opts = match parse_args(args) {
        Ok(ExportAction::Help) => {
            eprintln!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Ok(ExportAction::Run(opts)) => opts,
        Err(msg) => {
            eprintln!("error: {msg}");
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };

    // Expand file and directory arguments into a single deduplicated import closure.
    let mut search = opts.search.clone();
    let mut roots = Vec::new();
    for raw in &opts.paths {
        let p = Path::new(raw);
        if p.is_dir() && !same_search_dir(&search, p) {
            search.push(p.to_path_buf());
        }
        match expand_path(p, &search) {
            Ok(mut found) => roots.append(&mut found),
            Err(msg) => {
                eprintln!("error: {msg}");
                return ExitCode::from(2);
            }
        }
    }
    let root_refs: Vec<&Path> = roots.iter().map(PathBuf::as_path).collect();
    enum Loaded {
        Acyclic(loader::Graph),
        Cyclic(loader::CyclicGraph),
    }
    let loaded = match loader::load_graph(&root_refs, &search) {
        Ok(g) => Loaded::Acyclic(g),
        Err(e) if e.code() == "load/import-cycle" => match loader::load_cyclic_graph(&root_refs, &search) {
            Ok(cg) => Loaded::Cyclic(cg),
            Err(e2) => {
                eprintln!("error: {}", e2.msg);
                return ExitCode::from(2);
            }
        },
        Err(e) => {
            eprintln!("error: {}", e.msg);
            return ExitCode::from(2);
        }
    };

    // Elaborate the closure (retaining theorem proofs only when exporting `.k0`).
    let only_emit_elf =
        opts.emit_k0_5.is_some() && opts.output.is_none() && !opts.check && !opts.strict;
    let mut elab = match if only_emit_elf {
        Elaborator::with_prelude()
    } else {
        Elaborator::with_prelude_for_export()
    } {
        Ok(e) => e,
        Err(e) => {
            eprintln!("internal error: the prelude failed to check: {e}");
            return ExitCode::from(2);
        }
    };
    elab.set_kernel_workers(
        heather_elab::kernel_workers_from_env().unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
    );

    let cache = opts.cache.then(|| {
        let (c, rejected) = Cache::open(opts.cache_dir.clone());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            eprintln!("{msg}");
        }
        c.begin_run();
        let c = Arc::new(c);
        elab.set_gate(Arc::clone(&c) as Arc<dyn heather_elab::gate::KernelGate>);
        c
    });

    let image_dir = if only_emit_elf {
        opts.cache_dir.clone()
    } else {
        opts.cache_dir.join("k0-export-images")
    };
    let stdlib_dir = Path::new(loader::STDLIB_DIR).canonicalize().ok();

    match loaded {
        Loaded::Acyclic(graph) => {
            let modules = graph.modules;
            let raw_imports = graph.raw_imports;
            if opts.cache {
                let mut session = SemanticSession::new(Some(image_dir));
                let common_at = modules.iter().position(|m| m.name == heather_elab::COMMON_MODULE);
                let imports: Vec<Vec<String>> = modules
                    .iter()
                    .enumerate()
                    .map(|(i, m)| {
                        let mut imps: Vec<String> = raw_imports[i]
                            .iter()
                            .filter(|d| modules[i..].iter().all(|later| later.name != **d))
                            .cloned()
                            .collect();
                        let common = heather_elab::COMMON_MODULE;
                        if common_at.is_some_and(|c| c < i)
                            && m.name != common
                            && !imps.iter().any(|d| d == common)
                        {
                            imps.push(common.to_string());
                        }
                        imps
                    })
                    .collect();
                session.expect_load(
                    modules
                        .iter()
                        .zip(&imports)
                        .map(|(m, i)| (m.name.as_str(), i.as_slice())),
                );
                for (i, m) in modules.iter().enumerate() {
                    let profile = m.lint_profile_with(stdlib_dir.as_deref());
                    let outcome = session.check_with_imports(&mut elab, m, profile, Some(&imports[i]));
                    if !outcome.errors.is_empty() {
                        let shown = m.path.display().to_string();
                        for err in &outcome.errors {
                            eprint!("{}", err.render_snippet(&m.src, &shown));
                            eprintln!();
                        }
                        return ExitCode::from(1);
                    }
                }
            } else {
                for m in &modules {
                    if let Err(err) = elab.elab_module_source(&m.name, &m.src) {
                        let shown = m.path.display().to_string();
                        eprint!("{}", err.render_snippet(&m.src, &shown));
                        eprintln!();
                        return ExitCode::from(1);
                    }
                    let _ = elab.take_warnings();
                }
            }
        }
        Loaded::Cyclic(cyclic) => {
            let n_mods = cyclic.graph.modules.len();
            let lint_profiles: Vec<heather_elab::LintProfile> = cyclic
                .graph
                .modules
                .iter()
                .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
                .collect();
            let mut is_acyclic = vec![false; n_mods];
            let mut acyclic_order: Vec<usize> = Vec::new();
            for scc in &cyclic.sccs {
                if scc.len() == 1 {
                    let i = scc[0];
                    if cyclic.graph.imports[i]
                        .iter()
                        .all(|&d| d == i || is_acyclic[d])
                    {
                        is_acyclic[i] = true;
                        acyclic_order.push(i);
                    }
                }
            }

            let mut handled_acyclic = vec![false; n_mods];
            if opts.cache && !acyclic_order.is_empty() {
                let mut session = SemanticSession::new(Some(image_dir.clone()));
                let common_pos = acyclic_order
                    .iter()
                    .position(|&i| cyclic.graph.modules[i].name == heather_elab::COMMON_MODULE);
                let acyclic_pos: HashMap<usize, usize> = acyclic_order
                    .iter()
                    .enumerate()
                    .map(|(pos, &i)| (i, pos))
                    .collect();
                let acyclic_imports: Vec<Vec<String>> = acyclic_order
                    .iter()
                    .enumerate()
                    .map(|(pos, &i)| {
                        let m = &cyclic.graph.modules[i];
                        let mut imps: Vec<String> = cyclic.graph.imports[i]
                            .iter()
                            .filter(|&&d| acyclic_pos.get(&d).is_some_and(|&dp| dp < pos))
                            .map(|&d| cyclic.graph.modules[d].name.clone())
                            .collect();
                        let common = heather_elab::COMMON_MODULE;
                        if common_pos.is_some_and(|c| c < pos)
                            && m.name != common
                            && !imps.iter().any(|d| d == common)
                        {
                            imps.push(common.to_string());
                        }
                        imps
                    })
                    .collect();
                session.expect_load(
                    acyclic_order
                        .iter()
                        .zip(&acyclic_imports)
                        .map(|(&i, imps)| (cyclic.graph.modules[i].name.as_str(), imps.as_slice())),
                );
                for (pos, &i) in acyclic_order.iter().enumerate() {
                    let m = &cyclic.graph.modules[i];
                    let outcome = session.check_with_imports(
                        &mut elab,
                        m,
                        lint_profiles[i],
                        Some(&acyclic_imports[pos]),
                    );
                    if !outcome.errors.is_empty() {
                        let shown = m.path.display().to_string();
                        for err in &outcome.errors {
                            eprint!("{}", err.render_snippet(&m.src, &shown));
                            eprintln!();
                        }
                        return ExitCode::from(1);
                    }
                    handled_acyclic[i] = true;
                }
            }

            let decl_cache = opts
                .cache
                .then(|| heather_cache::decl_cache::DeclRecordCache::new(&image_dir));
            let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
            let freshness = heather_cache::module_image::ImageFreshness::Exact;

            for scc in &cyclic.sccs {
                if scc.len() == 1 && handled_acyclic[scc[0]] {
                    continue;
                }
                let specs: Vec<(&str, &str, heather_elab::LintProfile)> = scc
                    .iter()
                    .map(|&i| {
                        let m = &cyclic.graph.modules[i];
                        (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                    })
                    .collect();
                if let Some(dcache) = &decl_cache {
                    let upstream = psi_index.world_digest(&elab);
                    let exact_key =
                        heather_cache::decl_cache::SccCacheKey::compute(&specs, &upstream, false, false);
                    let scc_id = heather_cache::decl_cache::SccId::compute(&specs);
                    if let Some(bundle) = dcache.load_exact(exact_key, freshness)
                        && heather_cache::decl_cache::replay_exact_scc(&mut elab, &bundle, &mut psi_index).is_ok()
                    {
                        continue;
                    }
                    let prev_bundle = dcache.load_latest(scc_id, freshness);
                    let res = match &prev_bundle {
                        Some(prev) => {
                            let mut prov = heather_cache::decl_cache::IncrementalDeclProvider::new(
                                prev,
                                &mut psi_index,
                            );
                            elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                        }
                        None => elab.elab_cyclic_modules_cached(&specs, None, true),
                    };
                    match res {
                        Ok(outcome) => {
                            elab.take_omega_reports();
                            let _ = dcache.save(exact_key, scc_id, &outcome, &elab, &mut psi_index);
                        }
                        Err((fail_pos, err)) => {
                            elab.take_omega_reports();
                            let m = &cyclic.graph.modules[scc[fail_pos]];
                            let shown = m.path.display().to_string();
                            eprint!("{}", err.render_snippet(&m.src, &shown));
                            eprintln!();
                            return ExitCode::from(1);
                        }
                    }
                } else {
                    match elab.elab_cyclic_modules_cached(&specs, None, true) {
                        Ok(_) => {
                            elab.take_omega_reports();
                            let _ = elab.take_warnings();
                        }
                        Err((fail_pos, err)) => {
                            elab.take_omega_reports();
                            let m = &cyclic.graph.modules[scc[fail_pos]];
                            let shown = m.path.display().to_string();
                            eprint!("{}", err.render_snippet(&m.src, &shown));
                            eprintln!();
                            return ExitCode::from(1);
                        }
                    }
                }
            }
        }
    }
    elab.set_gate(Arc::new(heather_elab::gate::NoGate));
    if let Some(c) = &cache
        && let Err(e) = c.save()
    {
        eprintln!("cache: could not write {}: {e}", opts.cache_dir.display());
    }

    // Write the K0.5 checker's executable, when asked, from the elaborated
    // `k0_5_elf_image` closure.
    if let Some(elf_path) = &opts.emit_k0_5 {
        match emit_k0_5_elf(&mut elab, elf_path) {
            Ok(n) => eprintln!("emit-k0-5: wrote {n} bytes to `{}`", elf_path.display()),
            Err(msg) => {
                eprintln!("error: emit-k0-5: {msg}");
                return ExitCode::from(1);
            }
        }
        if opts.output.is_none() && !opts.check && !opts.strict {
            return ExitCode::SUCCESS;
        }
    }

    // Translate elaborated Ψ into K0 declarations (cone-scoped when `--root` is given).
    let bridged = if opts.roots.is_empty() {
        translate_psi(&elab)
    } else {
        translate_psi_roots(&elab, &opts.roots)
    };
    let refused_count = bridged.refused.len();

    let to_export = match select_decls(bridged, &opts.roots, opts.allow_refused) {
        Ok(selected) => selected,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(1);
        }
    };

    let wire_text = encode(&to_export);
    let out_bytes: Vec<u8> = if opts.binary {
        encode_bin(&to_export, opts.fuel, false)
    } else {
        wire_text.as_bytes().to_vec()
    };

    // Write `.k0` (or `.k0b` with `--bin`) output to `-o <file>` or stdout.
    match &opts.output {
        Some(path) if path.as_os_str() != "-" => {
            if let Err(e) = std::fs::write(path, &out_bytes) {
                eprintln!("error: cannot write `{}`: {e}", path.display());
                return ExitCode::from(1);
            }
        }
        _ => {
            let mut out = std::io::stdout().lock();
            if let Err(e) = out.write_all(&out_bytes).and_then(|()| out.flush()) {
                eprintln!("error: cannot write to stdout: {e}");
                return ExitCode::from(1);
            }
        }
    }

    eprintln!(
        "export-k0: {} decls exported, {} refused, {} {} bytes",
        to_export.len(),
        refused_count,
        out_bytes.len(),
        if opts.binary { "k0b" } else { "wire" },
    );

    if opts.check || opts.strict {
        let decoded = match decode(&wire_text) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("error: failed to decode emitted .k0 wire format: {e}");
                return ExitCode::from(1);
            }
        };
        let report = check_env(
            &decoded,
            CheckConfig {
                fuel_per_decl: opts.fuel,
                allow_axioms: false,
                max_level: opts.max_level,
            },
        );
        let axioms = report
            .statuses
            .iter()
            .filter(|s| matches!(s, DeclStatus::Axiom))
            .count();

        for (i, st) in report.statuses.iter().enumerate() {
            if let DeclStatus::Rejected(err) = st {
                eprintln!("rejected\t{i}\t{}\t{err}", decoded[i].name);
            }
        }
        let mut shown_fuel = 0usize;
        for (i, st) in report.statuses.iter().enumerate() {
            if matches!(st, DeclStatus::SkippedFuel) {
                if shown_fuel < 10 {
                    eprintln!("skipped-fuel\t{i}\t{}", decoded[i].name);
                }
                shown_fuel += 1;
            }
        }
        if shown_fuel > 10 {
            eprintln!("skipped-fuel\t... and {} more", shown_fuel - 10);
        }

        eprintln!(
            "k0-check: {} decls, {} verified, {} axioms, {} skipped-fuel, {} skipped-dep, {} rejected",
            decoded.len(),
            report.verified_count(),
            axioms,
            report.skipped_fuel_count(),
            report.skipped_dep_count(),
            report.rejected_count(),
        );

        // Checked means every declaration verified: one that ran out of
        // fuel, or was skipped behind one that did, is not checked, and a
        // certificate that declares nothing has checked nothing
        // (`issues/k0-check-cli-hardening.md`).
        if decoded.is_empty() {
            eprintln!("error: the certificate declares nothing, so the core kernel checked nothing");
            return ExitCode::from(1);
        }
        if report.verified_count() != decoded.len() {
            return ExitCode::from(1);
        }
    }

    ExitCode::SUCCESS
}

/// Select the declarations to export from a [`BridgeResult`]:
///
/// - When `roots` is non-empty, locates each root (failing with a specific
///   message if any root was refused or is missing) and returns the pruned
///   dependency cone via [`prune`]. Unreferenced refused declarations in
///   unrelated modules are tolerated.
/// - When `roots` is empty, fails if any declaration was refused unless
///   `allow_refused` is true (printing a concise refusal summary to stderr).
pub fn select_decls(
    bridged: BridgeResult,
    roots: &[String],
    allow_refused: bool,
) -> Result<Vec<Decl>, String> {
    if !roots.is_empty() {
        let mut root_ids = Vec::with_capacity(roots.len());
        for name in roots {
            if let Some(pos) = bridged.decls.iter().position(|d| d.name == *name) {
                root_ids.push(pos);
            } else if let Some(refused) = bridged.refused.iter().find(|r| r.name == *name) {
                return Err(format!(
                    "requested root `{name}` was refused by the K0 bridge: {}",
                    refused.reason
                ));
            } else {
                return Err(format!(
                    "requested root `{name}` not found in elaborated environment"
                ));
            }
        }
        return Ok(prune(&bridged.decls, &root_ids));
    }

    if !bridged.refused.is_empty() {
        print_refusal_summary(&bridged.refused);
        if !allow_refused {
            return Err(format!(
                "bridge refused {} declaration{} (pass `--root <decl>` to export a supported cone or `--allow-refused` to skip refused declarations)",
                bridged.refused.len(),
                if bridged.refused.len() == 1 { "" } else { "s" },
            ));
        }
    }
    Ok(bridged.decls)
}

fn print_refusal_summary(refused: &[RefusedDecl]) {
    let n = refused.len();
    let mut cascading = 0usize;
    let mut root_counts: std::collections::BTreeMap<&str, (usize, Vec<&str>)> =
        std::collections::BTreeMap::new();
    for r in refused {
        if r.reason.starts_with("depends on refused declaration") {
            cascading += 1;
        } else {
            let entry = root_counts.entry(r.reason.as_str()).or_insert((0, Vec::new()));
            entry.0 += 1;
            if entry.1.len() < 3 {
                entry.1.push(r.name.as_str());
            }
        }
    }
    let root_total = n - cascading;
    eprintln!(
        "export-k0: bridge refused {n} declaration{} ({root_total} root, {cascading} cascading):",
        if n == 1 { "" } else { "s" },
    );
    let mut sorted: Vec<(&str, usize, Vec<&str>)> = root_counts
        .into_iter()
        .map(|(reason, (count, samples))| (reason, count, samples))
        .collect();
    sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));
    for (reason, count, samples) in sorted.iter().take(15) {
        eprintln!("  [{count}x] {reason}  (e.g. {})", samples.join(", "));
    }
    if sorted.len() > 15 {
        eprintln!("  ... and {} more distinct root reasons", sorted.len() - 15);
    }
}

fn expand_path(path: &Path, search: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    if !path.is_dir() {
        return Ok(vec![path.to_path_buf()]);
    }
    let mut roots = hthr_files(path)?;
    let answered = |stem: &std::ffi::OsStr| {
        search
            .iter()
            .any(|dir| dir.join(stem).with_extension("hthr").is_file())
    };
    let mut pending = child_dirs(path)?;
    while let Some(dir) = pending.pop() {
        for file in hthr_files(&dir)? {
            if !file.file_stem().is_some_and(answered) {
                roots.push(file);
            }
        }
        pending.extend(child_dirs(&dir)?);
    }
    roots.sort();
    if roots.is_empty() {
        return Err(format!(
            "directory `{}` contains no `.hthr` files",
            path.display()
        ));
    }
    Ok(roots)
}

fn hthr_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    std::fs::read_dir(dir)
        .map_err(|e| format!("cannot read directory `{}`: {e}", dir.display()))?
        .filter_map(|entry| match entry {
            Ok(entry)
                if entry.path().extension().is_some_and(|ext| ext == "hthr")
                    && entry.path().is_file() =>
            {
                Some(Ok(entry.path()))
            }
            Ok(_) => None,
            Err(e) => Some(Err(format!("cannot read directory `{}`: {e}", dir.display()))),
        })
        .collect()
}

fn child_dirs(dir: &Path) -> Result<Vec<PathBuf>, String> {
    std::fs::read_dir(dir)
        .map_err(|e| format!("cannot read directory `{}`: {e}", dir.display()))?
        .filter_map(|entry| match entry {
            Ok(entry)
                if entry.path().is_dir()
                    && !entry.file_name().to_string_lossy().starts_with('.') =>
            {
                Some(Ok(entry.path()))
            }
            Ok(_) => None,
            Err(e) => Some(Err(format!("cannot read directory `{}`: {e}", dir.display()))),
        })
        .collect()
}

fn same_search_dir(search: &[PathBuf], dir: &Path) -> bool {
    let canonical = dir.canonicalize().ok();
    search.iter().any(|existing| {
        existing.as_path() == dir
            || canonical
                .as_ref()
                .is_some_and(|dir| existing.canonicalize().is_ok_and(|existing| existing == *dir))
    })
}

// ---------------------------------------------------------------------------
// Untrusted Ψ → K0 bridge.

struct Bridge<'a> {
    at: usize,
    remap: &'a [Option<u32>],
    ty_memo: HashMap<usize, Expr>,
    tm_memo: HashMap<usize, Expr>,
}

fn tr_level(l: &Level) -> Result<KLevel, String> {
    match *l {
        Level::Omega => Err("level ω".into()),
        _ => l
            .as_constant()
            .ok_or_else(|| "universe variable (level polymorphism)".into()),
    }
}

impl<'a> Bridge<'a> {
    fn new(at: usize, remap: &'a [Option<u32>]) -> Self {
        Self {
            at,
            remap,
            ty_memo: HashMap::new(),
            tm_memo: HashMap::new(),
        }
    }

    fn ty(&mut self, t: &KRc<Type>) -> Result<Expr, String> {
        let key = KRc::as_ptr(t) as usize;
        if let Some(e) = self.ty_memo.get(&key) {
            return Ok(e.clone());
        }
        let out = self.ty_node(t)?;
        self.ty_memo.insert(key, out.clone());
        Ok(out)
    }

    fn tm(&mut self, t: &KRc<Term>) -> Result<Expr, String> {
        let key = KRc::as_ptr(t) as usize;
        if let Some(e) = self.tm_memo.get(&key) {
            return Ok(e.clone());
        }
        let out = self.tm_node(t)?;
        self.tm_memo.insert(key, out.clone());
        Ok(out)
    }

    fn global(&mut self, var_g: GlobalVar, subst: &LocalSubst) -> Result<Expr, String> {
        if !matches!(subst.tail, SubstTail::Empty) {
            return Err("global with weakening substitution".into());
        }
        let abs = var_g
            .position(self.at)
            .ok_or_else(|| "global variable out of scope".to_string())?;
        let Some(k0_id) = self.remap.get(abs).copied().flatten() else {
            return Err(format!("depends on refused declaration @{abs}"));
        };
        let mut out = konst(k0_id);
        for arg in &subst.terms {
            let a = self.tm(arg)?;
            out = app(out, a);
        }
        Ok(out)
    }

    fn ty_node(&mut self, t: &Type) -> Result<Expr, String> {
        Ok(match t {
            Type::Nat => rc(Node::Nat),
            Type::Pi { dom, cod, .. } => pi(self.ty(dom)?, self.ty(cod)?),
            Type::Ty(l) => sort(tr_level(l)?),
            Type::El { tm, .. } => self.tm(tm)?,
            Type::Id { ty, lhs, rhs, .. } => {
                rc(Node::Id(self.ty(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Type::SEq { ty, lhs, rhs, .. } => {
                rc(Node::SEq(self.ty(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Type::SEmpty { level } => rc(Node::SEmpty(tr_level(level)?)),
            Type::Squash { ty, .. } => rc(Node::Squash(self.ty(ty)?)),
            Type::Sigma { fst: a, snd: b, .. } => sigma(self.ty(a)?, self.ty(b)?),
            Type::Unit { level } => rc(Node::Unit(tr_level(level)?)),
            Type::Empty { level } => rc(Node::Empty(tr_level(level)?)),
            Type::Sum { lhs, rhs, .. } => rc(Node::Sum(self.ty(lhs)?, self.ty(rhs)?)),
            Type::W { shape, pos, .. } => rc(Node::W(self.ty(shape)?, self.ty(pos)?)),
            Type::Vec { level, elem, len } => {
                let l = tr_level(level)?;
                let e = self.ty(elem)?;
                let n = self.tm(len)?;
                mk_vec(l, &e, &n)
            }
            Type::Fin { len } => {
                let n = self.tm(len)?;
                mk_fin(&n)
            }
            Type::Wf { level, shape, arity } => {
                rc(Node::Wf(tr_level(level)?, self.ty(shape)?, self.tm(arity)?))
            }
            Type::DVec { .. } | Type::IWf { .. } => return Err("DVec/IWf (outside K0)".into()),
            Type::M { .. } => return Err("M codata (outside K0)".into()),
            Type::UPi { .. } => return Err("ΠΠ universe polymorphism (outside K0)".into()),
            Type::GlobalTy { .. } => return Err("GlobalTy (modal)".into()),
            Type::CtxPi { .. } | Type::TyPi { .. } => return Err("CtxPi/TyPi (modal)".into()),
            Type::CodeTy { .. } | Type::CodeTm { .. } => return Err("□ code type (modal)".into()),
        })
    }

    fn tm_node(&mut self, t: &Term) -> Result<Expr, String> {
        Ok(match t {
            Term::Var(v) => var(v.0),
            // Type codes collapse directly into Russell Exprs.
            Term::TmNat => rc(Node::Nat),
            Term::TmPi { dom, cod, .. } => pi(self.tm(dom)?, self.tm(cod)?),
            Term::TmTy(l) => sort(tr_level(l)?),
            Term::TmId { ty, lhs, rhs, .. } => {
                rc(Node::Id(self.tm(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Term::TmSEq { ty, lhs, rhs, .. } => {
                rc(Node::SEq(self.tm(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Term::TmSEmpty { level } => rc(Node::SEmpty(tr_level(level)?)),
            Term::TmSquash { ty, .. } => rc(Node::Squash(self.tm(ty)?)),
            Term::TmSigma { fst: a, snd: b, .. } => sigma(self.tm(a)?, self.tm(b)?),
            Term::TmUnit { level } => rc(Node::Unit(tr_level(level)?)),
            Term::TmEmpty { level } => rc(Node::Empty(tr_level(level)?)),
            Term::TmSum { lhs, rhs, .. } => rc(Node::Sum(self.tm(lhs)?, self.tm(rhs)?)),
            Term::TmW { shape, pos, .. } => rc(Node::W(self.tm(shape)?, self.tm(pos)?)),
            Term::TmVec { level, elem, len } => {
                let l = tr_level(level)?;
                let e = self.tm(elem)?;
                let n = self.tm(len)?;
                mk_vec(l, &e, &n)
            }
            Term::TmFin { len } => {
                let n = self.tm(len)?;
                mk_fin(&n)
            }
            Term::TmWf { level, shape, arity } => {
                rc(Node::Wf(tr_level(level)?, self.tm(shape)?, self.tm(arity)?))
            }
            Term::TmDVec { .. } | Term::TmIWf { .. } => {
                return Err("TmDVec/TmIWf (outside K0)".into());
            }
            Term::TmM { .. } => return Err("TmM (outside K0)".into()),

            Term::Zero => rc(Node::Zero),
            Term::NatLit(n) => {
                if let Some(val) = n.as_u64() {
                    if val == 0 {
                        rc(Node::Zero)
                    } else {
                        rc(Node::NatLit(val))
                    }
                } else if let Some(v128) = n.as_u128()
                    && v128 - (u64::MAX as u128) <= 64
                {
                    // Literals just above u64::MAX (notably 2^64 = u64::MAX + 1 in
                    // 64-bit word arithmetic) peel cleanly into Succ chains over NatLit(u64::MAX).
                    let extra = (v128 - (u64::MAX as u128)) as usize;
                    let mut e = rc(Node::NatLit(u64::MAX));
                    for _ in 0..extra {
                        e = rc(Node::Succ(e));
                    }
                    e
                } else {
                    return Err(format!("NatLit ({n}) exceeds u64 in K0"));
                }
            }
            Term::Succ(n) => rc(Node::Succ(self.tm(n)?)),
            Term::ElimNat { motive, base, step, scrut, .. } => rc(Node::ElimNat(
                self.ty(motive)?,
                self.tm(base)?,
                self.tm(step)?,
                self.tm(scrut)?,
            )),

            Term::Refl { ty, tm, .. } => rc(Node::Refl(self.ty(ty)?, self.tm(tm)?)),
            Term::J { motive, case, proof, .. } => {
                rc(Node::J(self.ty(motive)?, self.tm(case)?, self.tm(proof)?))
            }
            Term::SRefl { ty, tm, .. } => rc(Node::SRefl(self.ty(ty)?, self.tm(tm)?)),
            Term::ElimSEmpty { motive, scrut, .. } => {
                rc(Node::ElimSEmpty(self.ty(motive)?, self.tm(scrut)?))
            }
            Term::Squash { ty, tm, .. } => rc(Node::MkSquash(self.ty(ty)?, self.tm(tm)?)),
            Term::ElimSquash { motive, case, scrut, .. } => rc(Node::ElimSquash(
                self.ty(motive)?,
                self.tm(case)?,
                self.tm(scrut)?,
            )),
            Term::UnsquashEmpty { scrut, .. } => rc(Node::UnsquashEmpty(self.tm(scrut)?)),

            Term::VecLit { level, elem, zero, one, width, bits } => {
                if !vec_lit_in_range(*width, *bits) {
                    return Err("VecLit out of range".into());
                }
                let chain = KRc::new(vec_lit_chain(level, elem, zero, one, *width, *bits));
                self.tm(&chain)?
            }
            Term::VecItems { level, elem, items, from } => {
                let live = vec_items_live(items, *from)
                    .ok_or_else(|| "VecItems out of range".to_string())?;
                let chain = KRc::new(vec_items_chain(level, elem, live));
                self.tm(&chain)?
            }

            Term::Pair { fst_ty, snd_ty, fst: a, snd: b, .. } => {
                pair(self.ty(fst_ty)?, self.ty(snd_ty)?, self.tm(a)?, self.tm(b)?)
            }
            Term::Fst { pair: p, .. } | Term::FstAt { pair: p } => fst(self.tm(p)?),
            Term::Snd { pair: p, .. } | Term::SndAt { pair: p } => snd(self.tm(p)?),
            Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => {
                app(self.tm(fun)?, self.tm(arg)?)
            }
            Term::PairAt { .. } | Term::InlAt { .. } | Term::InrAt { .. } => {
                return Err("unspelled checked intro (PairAt/InlAt/InrAt)".into());
            }

            Term::Triv { level } => rc(Node::Triv(tr_level(level)?)),
            Term::ElimEmpty { motive, scrut, .. } => {
                rc(Node::ElimEmpty(self.ty(motive)?, self.tm(scrut)?))
            }
            Term::Inl { lhs, rhs, val, .. } => {
                rc(Node::Inl(self.ty(lhs)?, self.ty(rhs)?, self.tm(val)?))
            }
            Term::Inr { lhs, rhs, val, .. } => {
                rc(Node::Inr(self.ty(lhs)?, self.ty(rhs)?, self.tm(val)?))
            }
            Term::Case { motive, case_l, case_r, scrut, .. } => rc(Node::Case(
                self.ty(motive)?,
                self.tm(case_l)?,
                self.tm(case_r)?,
                self.tm(scrut)?,
            )),

            Term::Sup { shape_ty, pos_ty, label, children, .. } => rc(Node::Sup(
                self.ty(shape_ty)?,
                self.ty(pos_ty)?,
                self.tm(label)?,
                self.tm(children)?,
            )),
            Term::ElimW { motive, step, scrut, .. } => {
                rc(Node::ElimW(self.ty(motive)?, self.tm(step)?, self.tm(scrut)?))
            }
            Term::Supf { level, shape, arity, label, children } => rc(Node::Supf(
                tr_level(level)?,
                self.ty(shape)?,
                self.tm(arity)?,
                self.tm(label)?,
                self.tm(children)?,
            )),
            Term::ElimWf { motive, step, scrut, .. } => {
                rc(Node::ElimWf(self.ty(motive)?, self.tm(step)?, self.tm(scrut)?))
            }

            Term::Lam { dom, body, .. } => lam(self.ty(dom)?, self.tm(body)?),
            Term::GlobalTm { var: v, subst } => self.global(*v, subst)?,

            Term::Supi { .. } | Term::ElimIWf { .. } => {
                return Err("Supi/ElimIWf (outside K0)".into());
            }
            Term::Corec { .. } | Term::Out { .. } => {
                return Err("Corec/Out codata (outside K0)".into());
            }
            Term::ULam { .. } | Term::UApp { .. } => {
                return Err("ULam/UApp (universe poly)".into());
            }
            Term::CtxLam { .. }
            | Term::CtxApp { .. }
            | Term::TyLam { .. }
            | Term::TyApp { .. }
            | Term::BoxTy { .. }
            | Term::BoxTm { .. }
            | Term::LetBoxTy { .. }
            | Term::LetBoxTm { .. }
            | Term::ElimCodeTy { .. }
            | Term::ElimCodeTm { .. } => return Err("modal term (outside K0)".into()),
        })
    }
}

/// Translate every declaration in `e`'s elaborated global context `Ψ` that
/// falls within `K0`'s layer-free fragment.
pub fn translate_psi(e: &Elaborator) -> BridgeResult {
    translate_psi_filtered(e, None)
}

/// Cone-scoped variant of [`translate_psi`]: computes the backward-reachable
/// dependency cone of `roots` in `Ψ` first and only spells/translates those
/// bindings, skipping unreachable declarations and leaving their lazy
/// `export_proofs` unopened.
pub fn translate_psi_roots(e: &Elaborator, roots: &[String]) -> BridgeResult {
    if roots.is_empty() {
        return translate_psi_filtered(e, None);
    }
    let psi: &GlobalCtx = e.psi();
    let total = psi.bindings.len();
    let profile = std::env::var_os("HEATHER_EXPORT_PROFILE").is_some();
    let t0 = std::time::Instant::now();
    let mut name_to_abs: HashMap<String, usize> = HashMap::with_capacity(total);
    for abs in 0..total {
        let name = e
            .global_key_at(abs)
            .map(str::to_string)
            .or_else(|| e.generated_key_at(abs))
            .unwrap_or_else(|| format!("g{abs}"));
        name_to_abs.entry(name).or_insert(abs);
    }
    let mut reachable = vec![false; total];
    let mut work: Vec<usize> = Vec::new();
    for root in roots {
        if let Some(&abs) = name_to_abs.get(root)
            && !reachable[abs]
        {
            reachable[abs] = true;
            work.push(abs);
        }
    }
    while let Some(abs) = work.pop() {
        let GlobalBinding::Tm { ctx, ty, body, .. } = &psi.bindings[abs] else {
            continue;
        };
        for entry in &ctx.entries {
            for dep in global_positions_ty(&entry.ty, abs) {
                if dep < abs && !reachable[dep] {
                    reachable[dep] = true;
                    work.push(dep);
                }
            }
        }
        for dep in global_positions_ty(ty, abs) {
            if dep < abs && !reachable[dep] {
                reachable[dep] = true;
                work.push(dep);
            }
        }
        let proof = body
            .as_ref()
            .or_else(|| psi.sealed_proof(abs))
            .or_else(|| e.export_proof(abs));
        if let Some(p) = proof {
            for dep in global_positions_tm(p, abs) {
                if dep < abs && !reachable[dep] {
                    reachable[dep] = true;
                    work.push(dep);
                }
            }
        }
    }
    if profile {
        let n_reach = reachable.iter().filter(|&&b| b).count();
        eprintln!(
            "[export-k0 profile] reachability: {n_reach}/{total} decls in {:.3}s",
            t0.elapsed().as_secs_f64()
        );
    }
    translate_psi_filtered(e, Some(&reachable))
}

fn translate_psi_filtered(e: &Elaborator, filter: Option<&[bool]>) -> BridgeResult {
    let profile = std::env::var_os("HEATHER_EXPORT_PROFILE").is_some();
    let t_all = std::time::Instant::now();
    let psi: &GlobalCtx = e.psi();
    let total = psi.bindings.len();
    let mut remap: Vec<Option<u32>> = vec![None; total];
    let mut decls = Vec::new();
    let mut refused = Vec::new();

    struct SpellTask {
        abs: usize,
        name: String,
        ctx: heather_kernel::term::LocalCtx,
        ty: KRc<Type>,
        level: Level,
        proof: Option<KRc<Term>>,
    }

    enum SpellOutcome {
        Ok {
            spelled_ctx: Vec<KRc<Type>>,
            spelled_ty: KRc<Type>,
            spelled_body: Option<KRc<Term>>,
            elapsed: std::time::Duration,
        },
        Refused(String),
    }

    let t_collect = std::time::Instant::now();
    let mut tasks: Vec<SpellTask> = Vec::new();
    for abs in 0..total {
        if let Some(mask) = filter
            && !mask[abs]
        {
            continue;
        }
        let name = e
            .global_key_at(abs)
            .map(str::to_string)
            .or_else(|| e.generated_key_at(abs))
            .unwrap_or_else(|| format!("g{abs}"));

        let GlobalBinding::Tm { ctx, ty, level, body, .. } = &psi.bindings[abs] else {
            refused.push(RefusedDecl {
                abs,
                name,
                reason: "context/type global binding".into(),
            });
            continue;
        };
        if ctx.base != CtxBase::Nil {
            refused.push(RefusedDecl {
                abs,
                name,
                reason: "global over context variable".into(),
            });
            continue;
        }
        let proof = body
            .clone()
            .or_else(|| psi.sealed_proof(abs).cloned())
            .or_else(|| e.export_proof(abs).cloned());
        tasks.push(SpellTask {
            abs,
            name,
            ctx: ctx.clone(),
            ty: ty.clone(),
            level: level.clone(),
            proof,
        });
    }
    let dt_collect = t_collect.elapsed();

    let spell_one = |task: &SpellTask| -> SpellOutcome {
        let t_start = std::time::Instant::now();
        let prefix = psi.prefix(task.abs);
        let mut spelled_ctx = Vec::with_capacity(task.ctx.entries.len());
        for (i, entry) in task.ctx.entries.iter().enumerate() {
            match spell_checked_for_export_ty(
                &prefix,
                0,
                Layer::Prog,
                &task.ctx.prefix(i),
                entry.ty.clone(),
                &entry.level,
                KERNEL_EXPORT_FUEL,
            ) {
                Ok(t) => spelled_ctx.push(t),
                Err(err) => return SpellOutcome::Refused(format!("ctx spelling: {err:?}")),
            }
        }
        let spelled_ty = match spell_checked_for_export_ty(
            &prefix,
            0,
            Layer::Prog,
            &task.ctx,
            task.ty.clone(),
            &task.level,
            KERNEL_EXPORT_FUEL,
        ) {
            Ok(t) => t,
            Err(err) => return SpellOutcome::Refused(format!("ty spelling: {err:?}")),
        };
        let spelled_body = match &task.proof {
            Some(p) => match spell_checked_for_export(
                &prefix,
                0,
                Layer::Code,
                &task.ctx,
                p.clone(),
                &task.ty,
                &task.level,
                KERNEL_EXPORT_FUEL,
            ) {
                Ok(b) => Some(b),
                Err(err) => return SpellOutcome::Refused(format!("body spelling: {err:?}")),
            },
            None => None,
        };
        SpellOutcome::Ok {
            spelled_ctx,
            spelled_ty,
            spelled_body,
            elapsed: t_start.elapsed(),
        }
    };

    let t_spell = std::time::Instant::now();
    let workers = heather_elab::kernel_workers_from_env()
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get().min(8))
                .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS)
        })
        .clamp(1, tasks.len().max(1));

    let outcomes: Vec<SpellOutcome> = if workers <= 1 || tasks.len() < 8 {
        tasks.iter().map(spell_one).collect()
    } else {
        // Schedule later (generally larger) declarations first so heavy
        // theorems start immediately instead of trailing at the end.
        let next = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<std::sync::Mutex<Option<SpellOutcome>>> =
            (0..tasks.len()).map(|_| std::sync::Mutex::new(None)).collect();
        std::thread::scope(|s| {
            for _ in 0..workers {
                let next = &next;
                let tasks = &tasks;
                let slots = &slots;
                let spell_one = &spell_one;
                std::thread::Builder::new()
                    .stack_size(32 * 1024 * 1024)
                    .spawn_scoped(s, move || loop {
                        let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if k >= tasks.len() {
                            break;
                        }
                        let idx = tasks.len() - 1 - k;
                        let out = spell_one(&tasks[idx]);
                        *slots[idx].lock().unwrap() = Some(out);
                    })
                    .expect("spawn export-k0 spelling worker");
            }
        });
        slots
            .into_iter()
            .map(|m| m.into_inner().unwrap().expect("spelled slot"))
            .collect()
    };
    let dt_spell = t_spell.elapsed();

    let t_bridge = std::time::Instant::now();
    let mut slow: Vec<(std::time::Duration, String, usize)> = Vec::new();
    for (task, outcome) in tasks.into_iter().zip(outcomes) {
        let (spelled_ctx, spelled_ty, spelled_body) = match outcome {
            SpellOutcome::Ok {
                spelled_ctx,
                spelled_ty,
                spelled_body,
                elapsed,
            } => {
                if profile && elapsed.as_millis() >= 20 {
                    slow.push((elapsed, task.name.clone(), task.abs));
                }
                (spelled_ctx, spelled_ty, spelled_body)
            }
            SpellOutcome::Refused(reason) => {
                refused.push(RefusedDecl {
                    abs: task.abs,
                    name: task.name,
                    reason,
                });
                continue;
            }
        };

        let mut bridge = Bridge::new(task.abs, &remap);
        let tr = (|| -> Result<(Expr, Option<Expr>), String> {
            let mut k_ctx = Vec::with_capacity(spelled_ctx.len());
            for c in &spelled_ctx {
                k_ctx.push(bridge.ty(c)?);
            }
            let mut k_ty = bridge.ty(&spelled_ty)?;
            let mut k_body = match &spelled_body {
                Some(b) => Some(bridge.tm(b)?),
                None => None,
            };
            // Close over any local context entries as Π / λ.
            for dom in k_ctx.into_iter().rev() {
                k_ty = pi(dom.clone(), k_ty);
                k_body = k_body.map(|b| lam(dom, b));
            }
            Ok((k_ty, k_body))
        })();

        match tr {
            Ok((k_ty, k_body)) => {
                let k0_id = decls.len() as u32;
                remap[task.abs] = Some(k0_id);
                decls.push(Decl {
                    name: task.name,
                    ty: k_ty,
                    body: k_body,
                });
            }
            Err(reason) => {
                refused.push(RefusedDecl {
                    abs: task.abs,
                    name: task.name,
                    reason,
                });
            }
        }
    }
    let dt_bridge = t_bridge.elapsed();

    if profile {
        slow.sort_by(|a, b| b.0.cmp(&a.0));
        eprintln!(
            "[export-k0 profile] translate_psi_filtered total={:.3}s (workers={workers}) collect={:.3}s spell={:.3}s bridge={:.3}s ({} decls, {} refused)",
            t_all.elapsed().as_secs_f64(),
            dt_collect.as_secs_f64(),
            dt_spell.as_secs_f64(),
            dt_bridge.as_secs_f64(),
            decls.len(),
            refused.len(),
        );
        for (d, n, a) in slow.iter().take(15) {
            eprintln!("  slow {:7.3}s  abs={a}  {n}", d.as_secs_f64());
        }
    }

    BridgeResult { decls, refused }
}

/// A second x86-64 assembler, over `x86_64_asm::Prog::numbers()`, written
/// here independently of the one in `lib/std/arch/x86_64/x86_64_asm.hthr`.
///
/// It is a cross-check and nothing else: `emit_k0_5_elf` writes the bytes
/// Heather's own assembler gives and refuses to write them unless this one
/// gives the same. A jump to a label the program does not define, or one whose
/// displacement does not fit its field, is an error here.
fn assemble_prog_numbers(nums: &[u64]) -> Result<Vec<u8>, String> {
    fn rex_w(rm: u8, reg: u8) -> u8 { 0x48 | ((reg >> 3) << 2) | (rm >> 3) }
    fn rex_plain(rm: u8, reg: u8) -> u8 { 0x40 | ((reg >> 3) << 2) | (rm >> 3) }
    fn modrm(md: u8, reg: u8, rm: u8) -> u8 { (md << 6) | ((reg & 7) << 3) | (rm & 7) }
    fn push_load(out: &mut Vec<u8>, prefix: &[u8], dst: u8, base: u8) {
        let displaced = (base & 7) == 5;
        out.push(rex_w(base, dst));
        out.extend_from_slice(prefix);
        out.push(modrm(u8::from(displaced), dst, base));
        if (base & 7) == 4 {
            out.push(0x24);
        }
        if displaced {
            out.push(0);
        }
    }
    fn shift_digit(op: u64) -> Result<u8, String> {
        match op {
            0 => Ok(4), // OpShl
            1 => Ok(5), // OpShr
            2 => Ok(7), // OpSar
            _ => Err(format!("invalid shift op tag {op}")),
        }
    }

    enum Patch {
        JccNear { pos: usize, end: usize, target: u64 },
        JmpNear { pos: usize, end: usize, target: u64 },
        CallNear { pos: usize, end: usize, target: u64 },
        JccShort { pos: usize, end: usize, target: u64 },
        JmpShort { pos: usize, end: usize, target: u64 },
    }

    let mut labels = std::collections::HashMap::<u64, usize>::new();
    let mut patches = Vec::<Patch>::new();
    let mut out = Vec::<u8>::with_capacity(nums.len() * 2);
    let mut i = 0usize;
    let take = |i: &mut usize| -> Result<u64, String> {
        let v = *nums.get(*i).ok_or_else(|| "unexpected end of Prog::numbers()".to_string())?;
        *i += 1;
        Ok(v)
    };
    let take_u8 = |i: &mut usize| -> Result<u8, String> {
        let v = take(i)?;
        u8::try_from(v).map_err(|_| format!("u8 out of range in Prog::numbers(): {v}"))
    };

    while i < nums.len() {
        let lbl = take(&mut i)?;
        let start = out.len();
        if lbl != 0 {
            // `asm_target` resolves to the LAST (outermost) `At` with this name.
            labels.insert(lbl, start);
        }
        let kind = take(&mut i)?;
        match kind {
            0 | 16 => {
                // Block / Guarded
                let count = take(&mut i)? as usize;
                for _ in 0..count {
                    let tag = take(&mut i)?;
                    match tag {
                        0 | 2 | 3 | 4 | 5 | 6 | 7 | 11 => {
                            let op = match tag {
                                0 => 0x89,  // MovRR
                                2 => 0x01,  // AddRR
                                3 => 0x29,  // SubRR
                                4 => 0x21,  // AndRR
                                5 => 0x09,  // OrRR
                                6 => 0x31,  // XorRR
                                7 => 0x39,  // CmpRR
                                11 => 0x85, // TestRR
                                _ => unreachable!(),
                            };
                            let a = take_u8(&mut i)?;
                            let b = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(a, b), op, modrm(3, b, a)]);
                        }
                        1 => {
                            let d = take_u8(&mut i)?;
                            let imm = take(&mut i)?;
                            out.push(rex_w(d, 0));
                            out.push(0xb8 + (d & 7));
                            out.extend_from_slice(&imm.to_le_bytes());
                        }
                        8..=10 => {
                            let op = match tag {
                                8 => 0x92,  // SetBelow
                                9 => 0x9c,  // SetLess
                                10 => 0x94, // SetEqual
                                _ => unreachable!(),
                            };
                            let d = take_u8(&mut i)?;
                            match d {
                                0..=3 => {}
                                5..=7 => out.push(0x40),
                                _ => out.push(0x41),
                            }
                            out.extend_from_slice(&[0x0f, op, 0xc0 + (d & 7)]);
                        }
                        12 => {
                            let d = take_u8(&mut i)?;
                            let imm = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, 0), 0x83, modrm(3, 0, d), imm]);
                        }
                        13 => {
                            let d = take_u8(&mut i)?;
                            let imm = take(&mut i)? as u32;
                            out.extend_from_slice(&[rex_w(d, 0), 0x81, modrm(3, 0, d)]);
                            out.extend_from_slice(&imm.to_le_bytes());
                        }
                        14 => {
                            let digit = shift_digit(take(&mut i)?)?;
                            let d = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, digit), 0xd1, modrm(3, digit, d)]);
                        }
                        15 => {
                            let digit = shift_digit(take(&mut i)?)?;
                            let d = take_u8(&mut i)?;
                            let imm = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, digit), 0xc1, modrm(3, digit, d), imm]);
                        }
                        16 => {
                            let d = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_plain(d, 0), 0x0f, 0xc8 + (d & 7)]);
                        }
                        17 => {
                            let d = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_plain(d, d), 0x89, modrm(3, d, d)]);
                        }
                        18 => {
                            let d = take_u8(&mut i)?;
                            let imm = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_plain(d, 1), 0xc1, modrm(3, 1, d), imm]);
                        }
                        19 => {
                            let l = take_u8(&mut i)?;
                            let imm = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(l, 7), 0x83, modrm(3, 7, l), imm]);
                        }
                        20 => {
                            let l = take_u8(&mut i)?;
                            let imm = take(&mut i)? as u32;
                            out.extend_from_slice(&[rex_w(l, 7), 0x81, modrm(3, 7, l)]);
                            out.extend_from_slice(&imm.to_le_bytes());
                        }
                        21 => {
                            let d = take_u8(&mut i)?;
                            let imm = take(&mut i)? as u32;
                            out.extend_from_slice(&[rex_plain(d, 0), 0xb8 + (d & 7)]);
                            out.extend_from_slice(&imm.to_le_bytes());
                        }
                        22 => {
                            let d = take_u8(&mut i)?;
                            let s = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(s, d), 0x0f, 0xaf, modrm(3, d, s)]);
                        }
                        23 => {
                            let s = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(s, 4), 0xf7, modrm(3, 4, s)]);
                        }
                        24 => {
                            let digit = shift_digit(take(&mut i)?)?;
                            let d = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, digit), 0xd3, modrm(3, digit, d)]);
                        }
                        25 => {
                            let s = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(s, 6), 0xf7, modrm(3, 6, s)]);
                        }
                        27 => {
                            let op = match take(&mut i)? {
                                0 => 0xbc, // CountTrailing (TZCNT)
                                1 => 0xbd, // CountLeading (LZCNT)
                                2 => 0xb8, // CountOnes (POPCNT)
                                other => return Err(format!("invalid BitCount op {other}")),
                            };
                            let d = take_u8(&mut i)?;
                            let s = take_u8(&mut i)?;
                            out.extend_from_slice(&[0xf3, rex_w(s, d), 0x0f, op, modrm(3, d, s)]);
                        }
                        33 => {
                            let d = take_u8(&mut i)?;
                            let s = take_u8(&mut i)?;
                            // 89 /r to itself is reserved for MovSelf32.
                            out.extend_from_slice(&[rex_w(d, s) & !8, if d == s { 0x8b } else { 0x89 }, modrm(3, s, d)]);
                        }
                        34 | 35 => {
                            let d = take_u8(&mut i)?;
                            let s = take_u8(&mut i)?;
                            let op = if tag == 34 { 0x11 } else { 0x19 };
                            out.extend_from_slice(&[rex_w(d, s), op, modrm(3, s, d)]);
                        }
                        36 => {
                            let d = take_u8(&mut i)?;
                            let imm = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, 2), 0x83, modrm(3, 2, d), imm]);
                        }
                        30 => {
                            let d = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, 2), 0xf7, modrm(3, 2, d)]);
                        }
                        31 | 32 => {
                            let digit = take_u8(&mut i)?;
                            if !matches!(digit, 1 | 4 | 6) { return Err("invalid logical operation".to_string()); }
                            let d = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(d, digit), if tag == 31 { 0x83 } else { 0x81 }, modrm(3, digit, d)]);
                            if tag == 31 { out.push(take_u8(&mut i)?); }
                            else { out.extend_from_slice(&(take(&mut i)? as u32).to_le_bytes()); }
                        }
                        29 => {
                            let d = take_u8(&mut i)?;
                            let base = take_u8(&mut i)?;
                            let index = take_u8(&mut i)?;
                            let shift = take_u8(&mut i)?;
                            if d >= 16 || base >= 16 || base & 7 == 5 || index >= 16 || shift > 3 {
                                return Err("invalid LEA operand".to_string());
                            }
                            let rex = rex_w(base, d) | ((index >> 3) << 1);
                            out.extend_from_slice(&[rex, 0x8d, modrm(0, d, 4), modrm(shift, index, base)]);
                        }
                        28 => {
                            // Cmov(cc, d, s): REX.W 0F 40+cc /r
                            let cc = take_u8(&mut i)?;
                            let d = take_u8(&mut i)?;
                            let s = take_u8(&mut i)?;
                            out.extend_from_slice(&[rex_w(s, d), 0x0f, 0x40 + cc, modrm(3, d, s)]);
                        }
                        other => return Err(format!("unsupported Instruction::numbers tag {other}")),
                    }
                }
            }
            1 => {
                // Jcc near
                let cc = take_u8(&mut i)?;
                let target = take(&mut i)?;
                out.extend_from_slice(&[0x0f, 0x80 + cc]);
                let pos = out.len();
                out.extend_from_slice(&[0, 0, 0, 0]);
                patches.push(Patch::JccNear { pos, end: out.len(), target });
            }
            2 => {
                // Jmp near
                let target = take(&mut i)?;
                out.push(0xe9);
                let pos = out.len();
                out.extend_from_slice(&[0, 0, 0, 0]);
                patches.push(Patch::JmpNear { pos, end: out.len(), target });
            }
            3 => {
                // CallTo
                let target = take(&mut i)?;
                out.push(0xe8);
                let pos = out.len();
                out.extend_from_slice(&[0, 0, 0, 0]);
                patches.push(Patch::CallNear { pos, end: out.len(), target });
            }
            4 => out.push(0xc3), // Ret
            5 => {
                // Spill
                let src = take_u8(&mut i)?;
                let off = take_u8(&mut i)?;
                out.extend_from_slice(&[rex_w(4, src), 0x89, modrm(1, src, 4), 0x24, off]);
            }
            6 => {
                // Reload
                let dst = take_u8(&mut i)?;
                let off = take_u8(&mut i)?;
                out.extend_from_slice(&[rex_w(4, dst), 0x8b, modrm(1, dst, 4), 0x24, off]);
            }
            8 => {
                // Load
                let dst = take_u8(&mut i)?;
                let base = take_u8(&mut i)?;
                push_load(&mut out, &[0x8b], dst, base);
            }
            9 => {
                // Store
                let base = take_u8(&mut i)?;
                let src = take_u8(&mut i)?;
                out.extend_from_slice(&[rex_w(base, src), 0x89, modrm(0, src, base)]);
            }
            10 => {
                // LoadByte
                let dst = take_u8(&mut i)?;
                let base = take_u8(&mut i)?;
                push_load(&mut out, &[0x0f, 0xb6], dst, base);
            }
            11 => {
                // StoreByte
                let base = take_u8(&mut i)?;
                let src = take_u8(&mut i)?;
                out.extend_from_slice(&[rex_plain(base, src), 0x88, modrm(0, src, base)]);
            }
            12 => out.extend_from_slice(&[0x0f, 0x05]), // Syscall
            13 => {
                // Piece
                let len = take(&mut i)? as usize;
                for _ in 0..len {
                    out.push(take_u8(&mut i)?);
                }
            }
            14 => {
                // JccShort
                let cc = take_u8(&mut i)?;
                let target = take(&mut i)?;
                out.push(0x70 + cc);
                let pos = out.len();
                out.push(0);
                patches.push(Patch::JccShort { pos, end: out.len(), target });
            }
            15 => {
                // JmpShort
                let target = take(&mut i)?;
                out.push(0xeb);
                let pos = out.len();
                out.push(0);
                patches.push(Patch::JmpShort { pos, end: out.len(), target });
            }
            17 => {
                // SpillFar
                let src = take_u8(&mut i)?;
                let off = take(&mut i)? as u32;
                out.extend_from_slice(&[rex_w(4, src), 0x89, modrm(2, src, 4), 0x24]);
                out.extend_from_slice(&off.to_le_bytes());
            }
            18 => {
                // ReloadFar
                let dst = take_u8(&mut i)?;
                let off = take(&mut i)? as u32;
                out.extend_from_slice(&[rex_w(4, dst), 0x8b, modrm(2, dst, 4), 0x24]);
                out.extend_from_slice(&off.to_le_bytes());
            }
            other => return Err(format!("unsupported Asm::numbers tag {other}")),
        }
    }

    let resolve = |end: usize, target: u64| -> Result<i64, String> {
        let to = *labels
            .get(&target)
            .ok_or_else(|| format!("the jump ending at code offset {end} names label {target}, which the program does not define"))?;
        Ok(to as i64 - end as i64)
    };
    for patch in patches {
        match patch {
            Patch::JccNear { pos, end, target }
            | Patch::JmpNear { pos, end, target }
            | Patch::CallNear { pos, end, target } => {
                let by = resolve(end, target)?;
                let rel = i32::try_from(by).map_err(|_| {
                    format!("the jump ending at code offset {end} is {by} bytes from label {target}, which does not fit 32 bits")
                })?;
                out[pos..pos + 4].copy_from_slice(&rel.to_le_bytes());
            }
            Patch::JccShort { pos, end, target } | Patch::JmpShort { pos, end, target } => {
                let by = resolve(end, target)?;
                let rel = i8::try_from(by).map_err(|_| {
                    format!("the short jump ending at code offset {end} is {by} bytes from label {target}, which does not fit 8 bits")
                })?;
                out[pos] = rel as u8;
            }
        }
    }
    Ok(out)
}

/// Write the K0.5 checker as a static Linux x86-64 executable.
///
/// The file's bytes are the numbers `k0_5_elf_image::k0_5_elf_file_nats()`
/// evaluates to. `lib/c0/k0_5_elf_image.hthr` proves, under the kernel, that
/// those are the header followed by `assemble(no_fills(), k0_5_elf_prog(),
/// Nil)`, the bytes the K0.5 theorems are stated over. What is not proved is
/// the evaluation itself: it is done by the evaluator behind
/// `function_ir_source::with_reads`. So the program is also assembled a second
/// time, by `assemble_prog_numbers` from its serialization, and nothing is
/// written unless the two agree byte for byte.
pub fn emit_k0_5_elf(elab: &mut Elaborator, out_path: &Path) -> Result<usize, String> {
    let probe_src = "import k0_5_elf;\nimport k0_5_elf_image;\nimport x86_64;\nimport x86_64_asm;\nimport list;\n\
        fn k0_ins_nums(ins: Instruction) → List<Nat> {\n\
            match ins {\n\
                Cmov(cc, d, s) => [28, cc.number(), d.index(), s.index()],\n\
                _ => ins.numbers(),\n\
            }\n\
        }\n\
        fn k0_inss_nums(inss: List<Instruction>) → List<Nat> {\n\
            match inss { Nil => [], Cons(h, t) => k0_ins_nums(h) ++ k0_inss_nums(t) }\n\
        }\n\
        fn k0_asm_nums(item: Asm) → List<Nat> {\n\
            match item {\n\
                Block(inss) => Cons(0, Cons(inss.len(), k0_inss_nums(inss))),\n\
                Guarded(inss) => Cons(16, Cons(inss.len(), k0_inss_nums(inss))),\n\
                _ => item.numbers(),\n\
            }\n\
        }\n\
        fn k0_prog_nums(p: Prog, after: List<Nat>) → List<Nat> {\n\
            match p { Start => after, At(before, name, item) => k0_prog_nums(before, Cons(name, k0_asm_nums(item) ++ after)) }\n\
        }\n\
        fn emit_len() → List<Nat> { [prog_len(k0_5_elf_prog())] }\n\
        fn emit_file() → List<Nat> { k0_5_elf_file_nats() }\n\
        fn emit_nums() → List<Nat> { k0_prog_nums(k0_5_elf_prog(), []) }\n";
    elab.elab_module_source("k0_5_emit_probe", probe_src).map_err(|e| {
        format!("the K0.5 image is not loaded (give `lib/c0/k0_5_elf_image.hthr` as the path): {e}")
    })?;

    // 2 MiB of numbers is twice what the header can describe (`k0_5_elf_file_fits_1m`).
    const FILE_CAP: usize = 1 << 21;
    let (len_nums, file_nums, file_cut, prog_nums, prog_cut) =
        function_ir_source::with_reads(elab, |reads| -> Result<_, function_ir_source::SourceError> {
            let (lens, _) = reads.numbers_up_to("k0_5_emit_probe::emit_len", 4)?;
            let (file, file_cut) = reads.numbers_up_to("k0_5_emit_probe::emit_file", FILE_CAP)?;
            let (nums, prog_cut) = reads.numbers_up_to("k0_5_emit_probe::emit_nums", FILE_CAP)?;
            Ok((lens, file, file_cut, nums, prog_cut))
        })
        .map_err(|e| format!("evaluate k0_5_elf_image: {e}"))?;

    if file_cut || prog_cut {
        return Err(format!("the K0.5 image is longer than the {FILE_CAP} numbers read"));
    }
    let code_len = usize::try_from(*len_nums.first().ok_or("emit_len returned empty list")?)
        .map_err(|_| "prog_len does not fit a usize".to_string())?;
    let mut elf = Vec::with_capacity(file_nums.len());
    for (at, n) in file_nums.iter().enumerate() {
        elf.push(u8::try_from(*n).map_err(|_| format!("byte {at} of the image is {n}, not a byte"))?);
    }
    const HEADER_LEN: usize = 232;
    if elf.len() < HEADER_LEN || &elf[..4] != b"\x7fELF" {
        return Err(format!("the image does not start with an ELF64 header ({} bytes in all)", elf.len()));
    }
    if elf.len() - HEADER_LEN != code_len {
        return Err(format!(
            "the image holds {} code bytes after its header, but prog_len is {code_len}",
            elf.len() - HEADER_LEN
        ));
    }
    let again = assemble_prog_numbers(&prog_nums).map_err(|e| format!("cross-check assembler: {e}"))?;
    let code = &elf[HEADER_LEN..];
    if again.as_slice() != code {
        let at = again.iter().zip(code).position(|(a, b)| a != b).unwrap_or(again.len().min(code.len()));
        return Err(format!(
            "the two assemblers disagree: Heather's gives {} code bytes, the cross-check {}, first difference at code offset {at}",
            code.len(),
            again.len()
        ));
    }

    std::fs::write(out_path, &elf)
        .map_err(|e| format!("write `{}`: {e}", out_path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let perms = std::fs::Permissions::from_mode(0o755);
        std::fs::set_permissions(out_path, perms)
            .map_err(|e| format!("chmod +x `{}`: {e}", out_path.display()))?;
    }
    Ok(elf.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn strs(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn parse_args_parses_all_flags() {
        let action = parse_args(&strs(&[
            "-L",
            "dir1",
            "-Ldir2",
            "--cache",
            "--cache-dir",
            "/tmp/c",
            "-o",
            "out.k0",
            "--bin",
            "--emit-k0-5",
            "out_k0_5",
            "--root",
            "m::a",
            "--root=m::b",
            "--strict",
            "--fuel=1234",
            "--allow-refused",
            "foo.hthr",
            "bar.hthr",
        ]))
        .expect("parse");
        let ExportAction::Run(opts) = action else {
            panic!("expected Run");
        };
        assert_eq!(opts.search, vec![PathBuf::from("dir1"), PathBuf::from("dir2")]);
        assert!(opts.cache);
        assert_eq!(opts.cache_dir, PathBuf::from("/tmp/c"));
        assert_eq!(opts.output, Some(PathBuf::from("out.k0")));
        assert!(opts.binary);
        assert_eq!(opts.emit_k0_5, Some(PathBuf::from("out_k0_5")));
        assert_eq!(opts.roots, vec!["m::a", "m::b"]);
        assert!(opts.check);
        assert!(opts.strict);
        assert_eq!(opts.fuel, 1234);
        assert!(opts.allow_refused);
        assert_eq!(opts.paths, vec!["foo.hthr", "bar.hthr"]);
    }

    #[test]
    fn parse_args_rejects_missing_path_and_unknown_flag() {
        assert!(parse_args(&strs(&["--check"])).is_err());
        assert!(parse_args(&strs(&["--bogus", "a.hthr"])).is_err());
        assert!(parse_args(&strs(&["--fuel", "abc", "a.hthr"])).is_err());
    }

    #[test]
    fn the_cross_check_assembler_resolves_jumps_or_fails() {
        // `jmp short 5`, three bytes, then `ret` at label 5.
        assert_eq!(
            assemble_prog_numbers(&[0, 15, 5, 0, 13, 3, 1, 2, 3, 5, 4]),
            Ok(vec![0xeb, 0x03, 1, 2, 3, 0xc3])
        );
        // A backward near jump: `ret` at label 5, then `jmp 5`.
        assert_eq!(
            assemble_prog_numbers(&[5, 4, 0, 2, 5]),
            Ok(vec![0xc3, 0xe9, 0xfa, 0xff, 0xff, 0xff])
        );
        // A label nothing defines used to assemble as a jump to offset 0.
        let err = assemble_prog_numbers(&[0, 2, 7]).unwrap_err();
        assert!(err.contains("names label 7, which the program does not define"), "{err}");
        // A short jump over 200 bytes used to be cut to its low byte.
        let mut far = vec![0, 15, 5, 0, 13, 200];
        far.extend(std::iter::repeat_n(0, 200));
        far.extend([5, 4]);
        let err = assemble_prog_numbers(&far).unwrap_err();
        assert!(err.contains("200 bytes from label 5, which does not fit 8 bits"), "{err}");
    }

    #[test]
    fn parse_args_help() {
        assert_eq!(parse_args(&strs(&["--help"])), Ok(ExportAction::Help));
        assert_eq!(parse_args(&strs(&["-h"])), Ok(ExportAction::Help));
    }
}
