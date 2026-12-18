//! `heather compile-owned <file.hthr> <function>`: an `owned fn`
//! (lib/lang/ownership/owned.hthr) compiled to native code by the bytes
//! level, and written as a static Linux ELF (`--elf`) or a System V
//! assembly file (`--asm`) (docs/native/owned-native-cli.md).
//!
//! The pipeline is the library's, run on the function's published
//! `<name>::schema` and `<name>::program` (or `[<name>::ir]` for a function
//! with no loops): `owned::place_program` (placement), `Program::plan` (the
//! register plan), and `Program::lower_started` (the lowering, its static
//! room check against the stack budget, and the start code). Each stage's
//! refusal is reported with what refused and why: placement's by where its
//! own walk refused (`place_diag`: the function, node and check, following
//! an inlined loop into its walk) and the first construct outside its
//! fragment (`place_why`), both untrusted diagnoses,
//! the plan's by routine, the lowering's and the start's by their checks.
//!
//! The bytes are read on the untrusted evaluator (as `heather eval` reads,
//! `function_ir_source::Reads`), then stated in a certificate module the
//! kernel checks before anything is written: that the function places to a
//! program `q`, that `q.lower_started(ps, 0, budget)` is the program and
//! start code whose assembly is the literal bytes written (`ps` the plan
//! `q.plan_short()` the untrusted evaluator read, written out: the planner is not
//! re-run in the kernel, and the lowering checks every place), and, at
//! them, the lowering's theorems: `lower_started_runs` (the whole process
//! from the start code meets the program's meaning or stops spent,
//! `StartRuns`) and `lower_program_tracks` (every routine meets its meaning
//! at its label, `LowerProgramSpends`, which is what the `.s` file's callers
//! rely on), and the composed `EndToEnd` (placement_seam.hthr) at them for
//! every level-2 specification of the program that places to the same
//! program (`placement_sound::spec_end_to_end`).
//! A certificate that reaches an axiom is refused (`native::refuse_assumptions`).
//! The System V certificate and assembly share one adapter. It handles
//! narrow register and stack words, recursion guards, scratch arrays and
//! up to nine scalar or borrowed result words, including indirect returns.
//! A published source pin can add an assertion at the source signature.
//! ELF headers, the argument prelude and `--report` remain outside that proof.
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use heather_cache::module_image::ImageFreshness;
use heather_cli::owned_image::{self as image, Arg, Harness, Layout, Lowered, Mode, Param};
use heather_cli::loader;
use heather_elab::{function_ir_source, Elaborator, LintProfile};

use crate::color;
use crate::native::verified::{places_literal, spelled_text};
use crate::native::{answers::ElfAnswers, load_cyclic_modules, load_prefix_and_modules, resolve_in, NativeDaemonCtx};
use crate::perf_heatmap::{self, ExplainJsonMeta};
use crate::perf_obj::{self, CoreProfile};

#[path = "owned/entry.rs"]
mod entry;
#[path = "owned/staged.rs"]
mod staged;

/// The modules the probe and the certificate import besides the file's own
/// (named in `heather_cli::linked`, whose `scripts/linked` memo keys on
/// them). What the certificate imports besides: the composed theorem
/// (`placement_sound::spec_end_to_end`) and the level-2 names it states,
/// loaded only when the certificate is checked. What a refusal's report
/// imports besides (`bytes_level_refusal`), read only when the planner or
/// the lowering refuses.
use heather_cli::linked::{OWNED_CERT_IMPORTS as CERT_IMPORTS, OWNED_IMPORTS as IMPORTS, OWNED_REFUSAL_IMPORTS as REFUSAL_IMPORTS, OWNED_SYSV_IMPORTS as SYSV_IMPORTS};
const PROBE: &str = "heather_owned_probe";
/// The start code's stack budget unless `--stack` names one: room for the
/// entry's frames, its calls and their guards.
const DEFAULT_BUDGET: u64 = 1 << 20;
/// An allocating function's arena unless `--arena` names one
/// (issues/owned-io-fresh-buffers.md, Stage 5).
const DEFAULT_ARENA: u64 = 1 << 20;

const USAGE: &str = "usage: heather compile-owned <file.hthr> <function> [<function>... --asm-dir <dir>] [--elf <output>] [--asm <output.s>] [--symbol <name>] [--stack <bytes>] [--arena <bytes>] [--arg <value>]... [--report] [--run] [--no-certify] [--no-optimize] [--explain-optimizer[=all|json]] [-L <dir>]... [--cache | --cache-dir <dir>] [--accept-stale-images] [--kernel-workers <n>]";

#[derive(Clone, Copy, PartialEq, Eq)]
enum OwnedExplain {
    No,
    Used,
    All,
    Json,
}

pub fn run(args: &[String]) -> ExitCode {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut stdout = std::io::stdout();
    let mut stderr = std::io::stderr();
    let result = heather_elab::stats::with_env_timings("compile-owned", || {
        compile_in(&cwd, args, None, false, color::stdout_enabled(), &mut stdout, &mut stderr)
    });
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) if error.starts_with("error: ") || error.starts_with("usage: ") => {
            eprintln!("{error}");
            ExitCode::from(if error.starts_with("usage: ") { 2 } else { 1 })
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(1)
        }
    }
}

fn owned_daemon_response(
    result: Result<(), String>,
    out: Vec<u8>,
    mut err: Vec<u8>,
) -> Option<(u8, String, String)> {
    let code = match result {
        Ok(()) => 0,
        Err(error) if error == crate::native::FAST_LANE_MISS => return None,
        Err(error) if error.starts_with("usage: ") => {
            let _ = writeln!(err, "{error}");
            2
        }
        Err(error) if error.starts_with("error: ") => {
            let _ = writeln!(err, "{error}");
            1
        }
        Err(error) => {
            let _ = writeln!(err, "error: {error}");
            1
        }
    };
    Some((
        code,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    ))
}

pub(crate) fn run_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> (u8, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = compile_in(cwd, args, Some(daemon), false, false, &mut out, &mut err);
    owned_daemon_response(res, out, err).expect("non-vouched-only compile_in never returns FAST_LANE_MISS")
}

pub(crate) fn try_vouched_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> Option<(u8, String, String)> {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = compile_in(cwd, args, Some(daemon), true, false, &mut out, &mut err);
    owned_daemon_response(res, out, err)
}

#[derive(Clone)]
struct Options {
    source: PathBuf,
    function: String,
    elf: Option<PathBuf>,
    asm: Option<PathBuf>,
    symbol: Option<String>,
    budget: u64,
    arena: u64,
    args: Vec<String>,
    harness: Harness,
    run: bool,
    certify: bool,
    optimize: bool,
    explain: OwnedExplain,
    search: Vec<PathBuf>,
    cache: Option<PathBuf>,
    freshness: ImageFreshness,
    kernel_workers: Option<usize>,
}

fn options_in(cwd: &Path, args: &[String]) -> Result<Vec<Options>, String> {
    let mut asm_dir = None;
    let mut positional = Vec::new();
    let mut o = Options {
        source: PathBuf::new(),
        function: String::new(),
        elf: None,
        asm: None,
        symbol: None,
        budget: DEFAULT_BUDGET,
        arena: DEFAULT_ARENA,
        args: Vec::new(),
        harness: Harness::Start,
        run: false,
        certify: true,
        optimize: true,
        explain: OwnedExplain::No,
        // A workspace's `[paths] search` where there is one (`.heather/config.toml`).
        search: heather_cli::config::workspace_search(cwd)
            .unwrap_or_else(|| vec![resolve_in(cwd, Path::new("lib/std")), resolve_in(cwd, Path::new("lib"))]),
        cache: None,
        freshness: ImageFreshness::Exact,
        kernel_workers: None,
    };
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().cloned().ok_or_else(|| format!("{arg} needs a value\n{USAGE}"));
        match arg.as_str() {
            "--daemon" | "--no-daemon" => {}
            "--socket" => { let _ = it.next(); }
            _ if arg.starts_with("--socket=") => {}
            "--elf" => o.elf = Some(resolve_in(cwd, Path::new(&value()?))),
            "--asm-dir" => asm_dir = Some(resolve_in(cwd, Path::new(&value()?))),
            "--asm" | "-o" => o.asm = Some(resolve_in(cwd, Path::new(&value()?))),
            "--symbol" => o.symbol = Some(value()?),
            "--stack" => o.budget = value()?.parse().ok().filter(|&n: &u64| n >= 8).ok_or("--stack needs a number of bytes, at least 8")?,
            "--arena" => o.arena = value()?.parse().ok().filter(|&n: &u64| n < 1 << 40).ok_or("--arena needs a number of bytes, below 2^40")?,
            "--arg" => o.args.push(value()?),
            "--report" => o.harness = Harness::Report,
            "--run" => o.run = true,
            "--no-certify" => o.certify = false,
            "--no-optimize" => o.optimize = false,
            "--explain-optimizer" => o.explain = OwnedExplain::Used,
            "--explain-optimizer=all" => o.explain = OwnedExplain::All,
            "--explain-optimizer=json" => o.explain = OwnedExplain::Json,
            s if s.starts_with("--explain-optimizer=") => return Err("use --explain-optimizer, --explain-optimizer=all, or --explain-optimizer=json".into()),
            "--cache" => { o.cache.get_or_insert_with(|| resolve_in(cwd, &heather_cache::default_dir())); }
            "--accept-stale-images" => o.freshness = ImageFreshness::AcceptStale,
            "-L" => { let dir = resolve_in(cwd, Path::new(&value()?)); if !o.search.contains(&dir) { o.search.push(dir); } }
            "--cache-dir" => o.cache = Some(resolve_in(cwd, Path::new(&value()?))),
            "--kernel-workers" => o.kernel_workers = Some(value()?.parse().ok().filter(|&n: &usize| n > 0).ok_or("--kernel-workers needs a positive integer")?),
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`\n{USAGE}")),
            _ => positional.push(arg.clone()),
        }
    }
    let [source, functions @ ..] = &positional[..] else { return Err(USAGE.into()) };
    if functions.is_empty() || (functions.len() > 1 && asm_dir.is_none()) {
        return Err(USAGE.into());
    }
    if let Some(dir) = &asm_dir {
        if o.asm.is_some() || o.elf.is_some() || o.run || o.symbol.is_some() || !o.certify || o.explain != OwnedExplain::No {
            return Err("--asm-dir writes certified assembly only. Omit --asm, --elf, --run, --symbol, --no-certify and --explain-optimizer".into());
        }
        if !dir.is_dir() { return Err(format!("--asm-dir expects an existing directory: {}", dir.display())); }
    }
    o.source = resolve_in(cwd, Path::new(source));
    if (!o.args.is_empty() || o.harness == Harness::Report) && o.elf.is_none() && !o.run {
        return Err("--arg and --report are for the ELF: name it with --elf (or --run it)".into());
    }
    // Reject collisions before the first export writes anything.
    let mut symbols = std::collections::HashSet::new();
    functions.iter().map(|function| {
        if !function.split("::").all(|part| !part.is_empty() && part.chars().all(|c| c.is_alphanumeric() || c == '_')) {
            return Err(format!("`{function}` is not a function's name"));
        }
        let mut export = o.clone();
        export.function = function.clone();
        if let Some(dir) = &asm_dir {
            let symbol = function.replace("::", "_");
            if !valid_symbol(&symbol) { return Err(format!("`{symbol}` is not an assembly symbol")); }
            if !symbols.insert(symbol.clone()) { return Err(format!("duplicate export `{symbol}`")); }
            export.asm = Some(dir.join(format!("{symbol}.s")));
        }
        Ok(export)
    }).collect()
}

fn valid_symbol(symbol: &str) -> bool {
    symbol.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && symbol.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

struct CachedOwned {
    has_program: bool,
    lowered: Lowered,
    params: Vec<Param>,
    results: Vec<Layout>,
    staging: staged::Staging,
    stack: Vec<u64>,
    abi: Vec<u64>,
}

/// Try to reconstruct the probe's untrusted read-back payload from a cached
/// [`ElfAnswers`] file. Any missing or unparseable entry returns `None` so
/// the caller falls back to running the probe live.
fn cached_owned_reads(
    answers: &ElfAnswers,
    budget: u64,
    names: &Option<Vec<String>>,
) -> Option<CachedOwned> {
    let has_program = match answers.get("has_program")? {
        [1] => true,
        [0] => false,
        _ => return None,
    };
    let layout = answers.get("oc_layout")?;
    let kinds = answers.get("oc_kinds")?;
    let shapes = answers.get("oc_params")?;
    let bytes = answers.get("oc_bytes")?.to_vec();
    let places = places_literal(answers.get("oc_places")?).ok()?;
    let routines = staged::routines(answers.get("oc_routines")?).ok()?;
    let inputs = staged::replay_inputs(answers.get("oc_inputs")?, routines.len()).ok()?;
    let preps = staged::replay_inputs(answers.get("oc_preps")?, routines.len()).ok()?;
    let mids = staged::replay_inputs(answers.get("oc_mids")?, routines.len()).ok()?;
    let post1s = staged::replay_inputs(answers.get("oc_post1s")?, routines.len()).ok()?;
    let post2s = staged::replay_inputs(answers.get("oc_post2s")?, routines.len()).ok()?;
    let post2_starts = answers.get("oc_post2_starts")?.to_vec();
    if post2_starts.len() != routines.len() { return None; }
    let post_chains = staged::post_chains(answers.get("oc_post_as")?, routines.len()).ok()?;
    let replay_steps = staged::replay_steps(answers.get("oc_replay_steps")?, routines.len()).ok()?;
    let emits = staged::emits(answers.get("oc_emits")?, routines.len()).ok()?;
    let cyclic = match layout.get(2) {
        Some(&1) => {
            let (stop, stop_lens) = staged::stop(answers.get("oc_stop")?).ok()?;
            Some(staged::Cyclic {
                guards: staged::lists(answers.get("oc_guards")?).ok()?,
                rooms: answers.get("oc_rooms")?.to_vec(),
                stop,
                stop_lens,
            })
        }
        _ => None,
    };
    let parts = staged::parts(answers.get("oc_parts")?, routines.len()).ok()?;
    let callees = staged::lists(answers.get("oc_callees")?).ok()?;
    let frames = answers.get("oc_frames")?.to_vec();
    let actual = answers.get("oc_actual_frames")?.to_vec();
    if [frames.len(), actual.len(), callees.len()].iter().any(|&n| n != routines.len()) { return None; }
    let plans = plans_literal(answers.get("oc_plans")?).ok()?;
    let staging = staged::Staging { routines, inputs, preps, mids, post1s, post2s, post2_starts, post_chains, replay_steps, emits, parts, cyclic, places, plans, callees, frames, actual };
    // Empty is an explicit answer. A missing field could change the public
    // signature (for example by exposing a private array as an argument).
    let eff_names = match answers.get("oc_pnames")? {
        [] => names.clone(),
        codes => Some(decode_pnames(codes)?),
    };
    let (lowered, params, results) = lowered_of(layout, kinds, shapes, bytes, budget, &eff_names).ok()?;
    let stack = answers.get("oc_stack")?.to_vec();
    let abi = answers.get("oc_abi")?.to_vec();
    Some(CachedOwned { has_program, lowered, params, results, staging, stack, abi })
}

// Part of the cached read-back, shared by cold checking and voucher replay.
// A precondition at a source encoder need only cover inputs in its domain.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SourceProof { Reflected = 0, Pinned = 1, PinnedWithPres = 2 }

struct ProofFlags { closed: bool, source: SourceProof }

impl ProofFlags {
    fn read(answers: &ElfAnswers) -> Option<Self> {
        let closed = match answers.get("has_pres")? {
            [0] => false,
            [1] => true,
            _ => return None,
        };
        let source = match answers.get("source_proof")? {
            [0] => SourceProof::Reflected,
            [1] => SourceProof::Pinned,
            [2] => SourceProof::PinnedWithPres,
            _ => return None,
        };
        Some(Self { closed, source })
    }
}

fn compile_in(
    cwd: &Path,
    args: &[String],
    daemon: Option<&NativeDaemonCtx<'_>>,
    vouched_only: bool,
    use_color: bool,
    out: &mut dyn std::io::Write,
    err: &mut dyn std::io::Write,
) -> Result<(), String> {
    let exports = options_in(cwd, args)?;
    let o = &exports[0];
    // A fast-lane probe cannot write a partial batch before handing a
    // later miss to a worker. Execute a multi-export request exactly once.
    if vouched_only && exports.len() > 1 {
        crate::daemon::miss("batch");
        return Err(crate::native::FAST_LANE_MISS.into());
    }
    // Rendering the explanation needs the client's registrations, even
    // when a cached certificate can be accepted without loading the world.
    let explaining = o.explain != OwnedExplain::No && o.optimize;
    let json_explain = o.explain == OwnedExplain::Json;
    if !o.certify || o.cache.is_none() || explaining {
        crate::daemon::miss(if explaining { "explain" } else if !o.certify { "no-certify" } else { "no-cache" });
    }
    if vouched_only && (!o.certify || o.cache.is_none() || explaining || json_explain) {
        return Err(crate::native::FAST_LANE_MISS.into());
    }
    let mut imports: Vec<&str> = IMPORTS.iter().chain(if o.certify { CERT_IMPORTS } else { &[] }).copied().collect();
    if o.certify && o.asm.is_some() { imports.extend_from_slice(SYSV_IMPORTS); }
    if explaining { imports.push("owned_explain"); }
    let scan = crate::daemon::phase("sources");
    let (sources, source_hashes, base_len, cyclic_graph) =
        crate::native::load_with_support(daemon, &o.source, &o.search, &imports)?;
    let canonical = o.source.canonicalize().map_err(|e| format!("{}: {e}", o.source.display()))?;
    let root = sources.iter().find(|m| m.path == canonical).ok_or("the file is not in its own closure")?;

    drop(scan);
    let lookup = crate::daemon::phase("lookup");
    let (cache_scope, verdicts): (Option<PathBuf>, Option<Arc<heather_cache::Cache>>) = match (&o.cache, daemon) {
        (Some(dir), Some(d)) => {
            let (scope, store) = (d.open_cache)(dir, err);
            (Some(scope), Some(store))
        }
        (Some(dir), None) => {
            let (store, rejected) = heather_cache::Cache::open(dir.clone());
            if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
                let _ = writeln!(err, "{msg}");
            }
            (None, Some(Arc::new(store)))
        }
        (None, _) => (None, None),
    };
    let gate: Arc<dyn heather_elab::gate::KernelGate> = match (&verdicts, daemon) {
        (Some(store), _) => Arc::clone(store) as Arc<dyn heather_elab::gate::KernelGate>,
        (None, Some(d)) => Arc::new(d.in_process_cache.fork()),
        (None, None) => Arc::new(heather_cache::Cache::in_process()),
    };
    let keys: Vec<(String, [u8; 32])> = sources
        .iter()
        .zip(source_hashes.iter())
        .map(|(m, &h)| (m.name.clone(), h))
        .collect();

    drop(lookup);
    let inputs = ExportInputs { cwd, daemon, root, sources: &sources, keys: &keys, base_len, cyclic_graph: cyclic_graph.as_ref(),
        cache_scope: &cache_scope, gate: &gate, verdicts: &verdicts, use_color, vouched_only };
    let mut base = None;
    for o in &exports {
        if exports.len() > 1 { let _ = writeln!(out, "export {}", o.function); }
        compile_export(&inputs, o, (exports.len() > 1).then_some(&mut base), out, err)?;
    }
    Ok(())
}

/// All functions in an assembly batch see the same immutable inputs.
/// Cache lookups, generated certificates and kernel verdicts are per export.
struct ExportInputs<'a> {
    cwd: &'a Path,
    daemon: Option<&'a NativeDaemonCtx<'a>>,
    root: &'a loader::Module,
    sources: &'a [loader::Module],
    keys: &'a [(String, [u8; 32])],
    base_len: usize,
    cyclic_graph: Option<&'a loader::CyclicGraph>,
    cache_scope: &'a Option<PathBuf>,
    gate: &'a Arc<dyn heather_elab::gate::KernelGate>,
    verdicts: &'a Option<Arc<heather_cache::Cache>>,
    use_color: bool,
    vouched_only: bool,
}

fn compile_export(
    inputs: &ExportInputs<'_>,
    o: &Options,
    mut base: Option<&mut Option<Elaborator>>,
    out: &mut dyn std::io::Write,
    err: &mut dyn std::io::Write,
) -> Result<(), String> {
    let ExportInputs { cwd, daemon, root, sources, keys, base_len, cyclic_graph, cache_scope, gate,
        verdicts, use_color, vouched_only } = *inputs;
    let explaining = o.explain != OwnedExplain::No && o.optimize;
    let json_explain = o.explain == OwnedExplain::Json;
    let lookup = crate::daemon::phase("lookup");
    let save = |verdicts: &Option<Arc<heather_cache::Cache>>, err: &mut dyn std::io::Write| {
        if let Some(store) = verdicts {
            if let (Some(d), Some(dir), Some(scope)) = (daemon, &o.cache, cache_scope) {
                (d.save_cache)(dir, scope, store, err);
            } else if let Err(e) = store.save() {
                let _ = writeln!(err, "cache: could not write verdicts: {e}");
            }
        }
    };

    let root_surface = heather_elab::surface_module_name(&root.name);
    let f_key = format!("{}::{}", root.name, o.function);
    let f = format!("{root_surface}::{}", o.function);
    let names = source_params(&root.src, o.function.rsplit("::").next().unwrap());
    let mut answers = ElfAnswers::new_owned(
        o.cache.as_deref(),
        sources.iter().map(|m| (m.name.as_str(), m.src.as_str())),
        &if o.optimize { o.function.clone() } else { format!("{}\0no-optimize", o.function) },
        o.budget,
    );
    let prefix = format!("{}_{}", root.name.replace('/', "_"), o.function.replace("::", "_"));
    let recheck = o.search.iter().map(|d| format!("-L {} ", d.display())).collect::<String>()
        + &format!("-L {}", o.source.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new(".")).display());
    let cert_module_name = format!("{prefix}_certificate");

    // Fast path: when read-back answers and both proof flags are present,
    // construct the certificate in pure Rust and check whether the exact
    // `(SemanticsIdentity, transitive source hashes, certificate)` voucher is
    // already admitted by the verdict store. A hit skips loading the module
    // world and re-checking the certificate while preserving the exact same
    // soundness guarantee (the voucher was minted only after full kernel
    // checking and `refuse_assumptions` over these exact bytes).
    let cached = cached_owned_reads(&answers, o.budget, &names);
    let replay = if o.certify && cached.is_some() { ProofFlags::read(&answers) } else { None };
    drop(lookup);
    if replay.is_none() {
        crate::daemon::miss(if cached.is_none() { "no-answer" } else { "proof-flags" });
    }
    if vouched_only && replay.is_none() {
        return Err(crate::native::FAST_LANE_MISS.into());
    }
    let mut world: Option<heather_elab::Elaborator> = None;
    let mut load_world = |world: &mut Option<heather_elab::Elaborator>,
                      err: &mut dyn std::io::Write|
     -> Result<(), String> {
        let _imports = crate::daemon::phase("imports");
        if world.is_none() {
            if let Some(Some(snapshot)) = base.as_deref() {
                *world = Some(snapshot.fork());
                return Ok(());
            }
            let stdlib_dir = cwd.join(loader::STDLIB_DIR).canonicalize().ok();
            let loaded_elab = if let Some(cg) = cyclic_graph {
                load_cyclic_modules(
                    daemon,
                    o.cache.as_deref(),
                    o.freshness,
                    o.kernel_workers,
                    Arc::clone(gate),
                    cg,
                    stdlib_dir.as_deref(),
                    err,
                )
            } else {
                let to_load: Vec<(loader::Module, LintProfile, bool)> = sources
                    .iter()
                    .map(|m| (m.clone(), m.lint_profile_with(stdlib_dir.as_deref()), false))
                    .collect();
                load_prefix_and_modules(
                    daemon,
                    o.cache.as_deref(),
                    cache_scope,
                    o.freshness,
                    o.kernel_workers,
                    Arc::clone(gate),
                    &to_load,
                    keys,
                    base_len,
                    err,
                )
                .map(|(elab, _)| elab)
            };
            match loaded_elab {
                Ok(elab) => {
                    // Snapshot before introducing any probe or certificate
                    // names. An export must never see a sibling's proof.
                    if let Some(snapshot) = base.as_deref_mut() { *snapshot = Some(elab.fork()); }
                    *world = Some(elab);
                }
                Err(e) => {
                    save(verdicts, err);
                    return Err(e);
                }
            }
        }
        Ok(())
    };

    // Even a cached lowering needs the checked source when proof flags
    // are missing or the caller explicitly requested --no-certify.
    if replay.is_none() { load_world(&mut world, err)?; }
    let definitions = |has_program| Defs {
        root: &root_surface,
        schema: format!("{f}::schema"),
        program: if has_program { format!("{f}::program") } else { format!("[{f}::ir]") },
        budget: o.budget,
        places: None, staging: None, plans: None, pres: None,
        optimize: o.optimize,
        arena: image::arena_code(o.arena), allocates: false, arena_staging: None,
        certify: o.certify,
    };
    let (mut defs, lowered, params, results, stack, abi) =
        match cached {
            Some(CachedOwned { has_program, lowered, params, results, staging, stack, abi }) => {
                let mut defs = definitions(has_program);
                defs.places = Some(staging.places.join(", "));
                defs.plans = Some(staging.plans.clone());
                defs.staging = Some(staging);
                (defs, lowered, params, results, stack, abi)
            }
            None => {
                let elab = world.as_mut().unwrap();
                let probe_setup = crate::daemon::phase("probe-setup");
                // The function's published program: `<name>::program` where it has
                // loops, else its one function. Short-circuit absent names in
                // O(1) via `has_global` before forking the elaborator to type-check
                // the expected signature.
                let names_it = |ty: &str, suffix: &str| {
                    if !elab.has_global(&format!("{f_key}{suffix}")) {
                        return false;
                    }
                    let mut fork = elab.fork();
                    fork.elab_module_source("heather_owned_exists", &format!("import {root_surface};\nimport owned;\nfn e() → {ty} {{ {f}{suffix} }}\n")).is_ok()
                };
                if !names_it("List<owned::TypeDesc>", "::schema") {
                    return Err(format!("`{}` is not an `owned fn` of `{root_surface}`: there is no `{f}::schema` (an `owned fn` the ownership check refused publishes nothing; `heather check` names why)",
                        o.function));
                }
                let has_program = names_it("List<body::Func>", "::program");
                // Its stack arrays (owned_stack.hthr), published only where it has some.
                let has_stack = names_it("List<Nat>", "::stack");
                // Its optional rich ABI tags (`SInt` / niche `Option`), published only where used.
                let has_abi = names_it("List<Nat>", "::abi");
                // Its optional flattened IR parameter names (`rb_head`, `rb_len`, ...), published when any param was SoA-flattened.
                let has_pnames = names_it("List<Nat>", "::pnames");
                let mut defs = definitions(has_program);
                let probe = defs.probe();
                let mut probe_elab = elab.fork();
                probe_elab.elab_module_source(PROBE, &probe).map_err(|e| format!("the probe for `{f}` was refused (a defect of `compile-owned`):\n{}", e.render(&probe)))?;
                let read = |reads: &function_ir_source::Reads<'_, '_>, name: &str| reads.numbers(&format!("{PROBE}::{name}")).map_err(|e| format!("reading `{name}`: {e}"));
                drop(probe_setup);
                let _lowering = crate::daemon::phase("lowering");
                let read_out = function_ir_source::with_reads(&probe_elab, |reads| -> Result<_, String> {
                    let stack = if has_stack { reads.numbers(&format!("{f_key}::stack")).map_err(|e| format!("reading `{f}::stack`: {e}"))? } else { Vec::new() };
                    answers.record("oc_stack", stack.clone());
                    let abi = if has_abi { reads.numbers(&format!("{f_key}::abi")).map_err(|e| format!("reading `{f}::abi`: {e}"))? } else { Vec::new() };
                    answers.record("oc_abi", abi.clone());
                    let pnames_raw = if has_pnames { reads.numbers(&format!("{f_key}::pnames")).map_err(|e| format!("reading `{f}::pnames`: {e}"))? } else { Vec::new() };
                    answers.record("oc_pnames", pnames_raw.clone());
                    let eff_names = decode_pnames(&pnames_raw).or_else(|| names.clone());
                    let read_bundle = crate::daemon::phase("oc_bundle");
                    let bundle = read(reads, "oc_bundle")?;
                    drop(read_bundle);
                    if bundle.first() != Some(&0) { return Ok(Err(bundle)); }
                    let mut pos = 1usize;
                    let take = |pos: &mut usize, what: &str| -> Result<Vec<u64>, String> {
                        let len = *bundle.get(*pos).ok_or_else(|| format!("reading `{what}`: missing length"))? as usize;
                        *pos += 1;
                        let end = pos.checked_add(len).ok_or_else(|| format!("reading `{what}`: length overflow"))?;
                        let slice = bundle.get(*pos..end).ok_or_else(|| format!("reading `{what}`: truncated"))?;
                        *pos = end;
                        Ok(slice.to_vec())
                    };
                    let allocates = *bundle.get(pos).ok_or_else(|| "reading `oc_allocates`: missing flag".to_string())?;
                    pos += 1;
                    let layout = take(&mut pos, "oc_layout")?;
                    let kinds = take(&mut pos, "oc_kinds")?;
                    let shapes = take(&mut pos, "oc_params")?;
                    let bytes = take(&mut pos, "oc_bytes")?;
                    let raw_places = take(&mut pos, "oc_places")?;
                    let places = places_literal(&raw_places)?;
                    let raw_plans = take(&mut pos, "oc_plans_read")?;
                    let plans = plans_literal(&raw_plans)?;
                    if allocates == 1 || !o.certify {
                        let arena_staging = if allocates == 1 && o.certify {
                            let raw_routines = take(&mut pos, "oc_routines")?;
                            let routines = staged::routines(&raw_routines)?;
                            let raw_prog = take(&mut pos, "oc_arena_prog")?;
                            let (items, lens) = staged::stop(&raw_prog)?;
                            Some(staged::ArenaStaging { routines, items, lens })
                        } else {
                            None
                        };
                        let (lowered, params, results) = lowered_of(&layout, &kinds, &shapes, bytes, o.budget, &eff_names)?;
                        return Ok(Ok((lowered, params, results, places, None, arena_staging, plans, stack, abi, allocates == 1)));
                    }
                    let raw_routines = take(&mut pos, "oc_routines")?;
                    let routines = staged::routines(&raw_routines)?;
                    let raw_inputs = take(&mut pos, "oc_inputs")?;
                    let inputs = staged::replay_inputs(&raw_inputs, routines.len())?;
                    let raw_preps = take(&mut pos, "oc_preps")?;
                    let preps = staged::replay_inputs(&raw_preps, routines.len())?;
                    let raw_mids = take(&mut pos, "oc_mids")?;
                    let mids = staged::replay_inputs(&raw_mids, routines.len())?;
                    let raw_post1s = take(&mut pos, "oc_post1s")?;
                    let post1s = staged::replay_inputs(&raw_post1s, routines.len())?;
                    let raw_post2s = take(&mut pos, "oc_post2s")?;
                    let post2s = staged::replay_inputs(&raw_post2s, routines.len())?;
                    let post2_starts = take(&mut pos, "oc_post2_starts")?;
                    let raw_post_as = take(&mut pos, "oc_post_as")?;
                    let post_chains = staged::post_chains(&raw_post_as, routines.len())?;
                    let raw_replay_steps = take(&mut pos, "oc_replay_steps")?;
                    let replay_steps = staged::replay_steps(&raw_replay_steps, routines.len())?;
                    let raw_emits = take(&mut pos, "oc_emits")?;
                    let emits = staged::emits(&raw_emits, routines.len())?;
                    let raw_parts = take(&mut pos, "oc_parts")?;
                    let parts = staged::parts(&raw_parts, routines.len())?;
                    let raw_callees = take(&mut pos, "oc_callees")?;
                    let callees = staged::lists(&raw_callees)?;
                    let frames = take(&mut pos, "oc_frames")?;
                    let actual = take(&mut pos, "oc_actual_frames")?;
                    let (cyclic, raw_cyclic) = match layout.get(2) {
                        Some(&1) => {
                            let raw_stop = take(&mut pos, "oc_stop")?;
                            let (stop, stop_lens) = staged::stop(&raw_stop)?;
                            let raw_guards = take(&mut pos, "oc_guards")?;
                            let rooms = take(&mut pos, "oc_rooms")?;
                            let cyc = staged::Cyclic { guards: staged::lists(&raw_guards)?, rooms: rooms.clone(), stop, stop_lens };
                            (Some(cyc), Some((raw_stop, raw_guards, rooms)))
                        }
                        _ => (None, None),
                    };
                    let staging = staged::Staging { routines, inputs, preps, mids, post1s, post2s, post2_starts: post2_starts.clone(), post_chains, replay_steps, emits, parts, cyclic, places: places.clone(), plans: plans.clone(), callees, frames: frames.clone(), actual: actual.clone() };
                    let (lowered, params, results) = lowered_of(&layout, &kinds, &shapes, bytes.clone(), o.budget, &eff_names)?;
                    answers.record("has_program", vec![u64::from(has_program)]);
                    answers.record("oc_layout", layout);
                    answers.record("oc_kinds", kinds);
                    answers.record("oc_params", shapes);
                    answers.record("oc_bytes", bytes);
                    answers.record("oc_places", raw_places);
                    answers.record("oc_routines", raw_routines);
                    answers.record("oc_inputs", raw_inputs);
                    answers.record("oc_preps", raw_preps);
                    answers.record("oc_mids", raw_mids);
                    answers.record("oc_post1s", raw_post1s);
                    answers.record("oc_post2s", raw_post2s);
                    answers.record("oc_post2_starts", post2_starts);
                    answers.record("oc_post_as", raw_post_as);
                    answers.record("oc_replay_steps", raw_replay_steps);
                    answers.record("oc_emits", raw_emits);
                    answers.record("oc_parts", raw_parts);
                    answers.record("oc_callees", raw_callees);
                    answers.record("oc_frames", frames);
                    answers.record("oc_actual_frames", actual);
                    answers.record("oc_plans", raw_plans);
                    if let Some((raw_stop, raw_guards, rooms)) = raw_cyclic {
                        answers.record("oc_stop", raw_stop);
                        answers.record("oc_guards", raw_guards);
                        answers.record("oc_rooms", rooms);
                    }
                    Ok(Ok((lowered, params, results, places, Some(staging), None, plans, stack, abi, false)))
                })?;
                let (lowered, params, results, stack, abi) = match read_out {
                    Ok((lowered, params, results, places, staging, arena_staging, plans, stack, abi, allocates)) => {
                        defs.places = Some(places.join(", "));
                        defs.plans = Some(plans);
                        defs.allocates = allocates;
                        defs.staging = staging;
                        defs.arena_staging = arena_staging;
                        (lowered, params, results, stack, abi)
                    }
                    Err(stage) => {
                        let said = refusal(&o.function, &stage, &names, o.budget);
                        // The planner's or the lowering's own report, where one of them
                        // refused (bytes_level_refusal.hthr): the routine, the way down
                        // to the node, and what each register held.
                        let report = if needs_report(&stage) {
                            let refusal_imports: Vec<&str> = IMPORTS.iter().chain(REFUSAL_IMPORTS).copied().collect();
                            let refusal_loaded = match daemon {
                                Some(d) => {
                                    let mut scan = d.scan_cache.lock().unwrap();
                                    loader::load_extra_then_cached(&o.source, &o.search, &refusal_imports, Some(&mut scan))
                                }
                                None => loader::load_extra_then_cached(&o.source, &o.search, &refusal_imports, None),
                            };
                            match refusal_loaded {
                                Ok((ref_sources, ref_hashes, ref_base)) => {
                                    let stdlib_dir = cwd.join(loader::STDLIB_DIR).canonicalize().ok();
                                    let to_load: Vec<(loader::Module, LintProfile, bool)> = ref_sources
                                        .iter()
                                        .map(|m| (m.clone(), m.lint_profile_with(stdlib_dir.as_deref()), false))
                                        .collect();
                                    let ref_keys: Vec<(String, [u8; 32])> = ref_sources
                                        .iter()
                                        .zip(ref_hashes.iter())
                                        .map(|(m, &h)| (m.name.clone(), h))
                                        .collect();
                                    match load_prefix_and_modules(
                                        daemon,
                                        o.cache.as_deref(),
                                        cache_scope,
                                        o.freshness,
                                        o.kernel_workers,
                                        Arc::clone(gate),
                                        &to_load,
                                        &ref_keys,
                                        ref_base,
                                        err,
                                    ) {
                                        Ok((mut ref_elab, _)) => refusal_report(&mut ref_elab, &defs)
                                            .unwrap_or_else(|e| format!("\n  (the refusal report could not be read: {e})")),
                                        Err(e) => format!("\n  (the refusal report could not be read: {e})"),
                                    }
                                }
                                Err(e) if e.code() == "load/import-cycle" => {
                                    let stdlib_dir = cwd.join(loader::STDLIB_DIR).canonicalize().ok();
                                    match loader::load_extra_then_cyclic(&o.source, &o.search, &refusal_imports)
                                        .map_err(|e2| e2.msg)
                                        .and_then(|(cg, _)| {
                                            load_cyclic_modules(
                                                daemon,
                                                o.cache.as_deref(),
                                                o.freshness,
                                                o.kernel_workers,
                                                Arc::clone(gate),
                                                &cg,
                                                stdlib_dir.as_deref(),
                                                err,
                                            )
                                        }) {
                                        Ok(mut ref_elab) => refusal_report(&mut ref_elab, &defs)
                                            .unwrap_or_else(|e| format!("\n  (the refusal report could not be read: {e})")),
                                        Err(e) => format!("\n  (the refusal report could not be read: {e})"),
                                    }
                                }
                                Err(e) => format!("\n  (the refusal report could not be read: {})", e.msg),
                            }
                        } else {
                            String::new()
                        };
                        save(verdicts, err);
                        return Err(said + &report);
                    }
                };
                (defs, lowered, params, results, stack, abi)
            }
        };

    // A closed SpecTotal precondition and a proof about calls of the
    // source are independent. The certificate checks both claims again
    // unless the complete certificate already has a matching voucher.
    let prepare = crate::daemon::phase("adapter");
    let proof = if !o.certify {
        SourceProof::Reflected
    } else if let Some(flags) = replay {
        defs.pres = flags.closed.then(|| format!("{f}_pres_total"));
        flags.source
    } else {
        let elab = world.as_mut().unwrap();
        let key_name = format!("{f_key}_pres_total");
        let name = format!("{f}_pres_total");
        let closed = if !elab.has_global(&key_name) {
            false
        } else {
            let mut fork = elab.fork();
            fork.elab_module_source("heather_owned_pres", &format!("import {root_surface};\nimport owned;\nimport owned_spec;\nimport spec_closed;\n\
                theorem e(): SpecTotal(spec_tys({f}::schema), spec_strs({f}::schema), owned::program_fns({}), spec_dflt({f}::schema)) {{ {name}() }}\n",
                defs.program)).is_ok()
        };
        let source = if !elab.has_global(&format!("{f_key}::pin")) { SourceProof::Reflected }
            else if elab.has_global(&format!("{f_key}::pin_pres")) { SourceProof::PinnedWithPres }
            else { SourceProof::Pinned };
        answers.record("has_pres", vec![u64::from(closed)]);
        answers.record("source_proof", vec![source as u64]);
        defs.pres = closed.then_some(name);
        source
    };

    // Prepare exactly one adapter for this request. A cached lowering still
    // needs the current widths, private arrays and source claim. Its public
    // bytes enter the voucher key and are emitted verbatim after checking.
    let arrays = stack_arrays(&params, &stack)?;
    let signature = image::signature(&o.function, visible(&params, &stack), &results);
    let symbol = o.symbol.clone().unwrap_or_else(|| o.function.replace("::", "_"));
    if defs.allocates && o.asm.is_some() {
        return Err(format!("`{}` allocates (`List::replicate` makes a fresh buffer), so it runs on the arena its ELF reserves: compile it with --elf (or --run); \
            the `.s` shim has no arena to give it", o.function));
    }
    let narrow = image::narrow_words(&params);
    let asm = match &o.asm {
        None => None,
        Some(path) => {
            if !valid_symbol(&symbol) {
                return Err(format!("`{symbol}` is not a symbol: name one with --symbol"));
            }
            let declaration = image::c_declaration(&symbol, visible(&params, &stack), &results)
                .ok_or_else(|| format!("`{}` answers more than {} words: the `.s` shim does not say that", o.function, image::RESULT_REGISTERS.len()))?;
            let mut adapter = image::sysv_prefix(&lowered, &arrays, &narrow).ok_or_else(|| format!(
                "`{symbol}` has no supported System V adapter (private entry offset {}, {} input words, {} result words, {} scratch arrays)",
                lowered.labels.first().map_or_else(|| "missing".to_string(), usize::to_string),
                lowered.parameters.len(), lowered.results.len(), arrays.0.len()))?;
            // The process start and the guarded adapters retain their
            // original bounds. Unguarded C calls use the selected frames.
            if o.certify && !lowered.guarded {
                let stage = defs.staging.as_ref().ok_or("missing public placement")?;
                adapter.set_placed_rooms(stage.placed_rooms()?)?;
            }
            Some((path, &symbol, declaration, adapter))
        }
    };
    drop(prepare);
    let generate = crate::daemon::phase("certificate-gen");
    let certificate_text = if o.certify {
        let pin = (proof != SourceProof::Reflected).then_some((f.as_str(), proof == SourceProof::PinnedWithPres));
        let adapter = asm.as_ref().map(|(_, _, _, adapter)| adapter);
        defs.certificate(&prefix, &lowered, &signature, &recheck, adapter, pin)?
    } else { String::new() };
    let vouchers = o.certify.then(|| crate::native::cert_voucher_keys(o.freshness, keys, &cert_module_name, &certificate_text));
    let cert_vouched = vouchers.is_some_and(|v| crate::native::admits_voucher(gate.as_ref(), v));
    drop(generate);
    if !cert_vouched { crate::daemon::miss("certificate"); }
    if vouched_only && !cert_vouched {
        return Err(crate::native::FAST_LANE_MISS.into());
    }
    let cert_voucher = vouchers.map(|v| v.0);
    let source_claim = if certificate_text.contains(&format!("theorem {prefix}_source_sysv_entry<M>")) {
        Some(format!("source: public System V entry (`{prefix}_source_sysv_entry`) at the declared input and output encoders"))
    } else if certificate_text.contains(&format!("theorem {prefix}_source_entry<M>")) {
        Some(format!("source: private entry (`{prefix}_source_entry`) at the declared input and output encoders"))
    } else { None };
    let mut params = params;
    for (k, p) in params.iter_mut().rev().take(stack.len()).rev().enumerate() { p.name = format!("stack{k}"); }
    let routines = lowered.labels.len();
    if !json_explain {
        let _ = writeln!(out, "`{}` ({root_surface}): placed as {routines} routine{}, planned and lowered: {} bytes of code, the start code {} bytes after it (stack budget {})",
            o.function, if routines == 1 { "" } else { "s" }, lowered.program_len, lowered.start().len(), o.budget);
        let _ = writeln!(out, "signature: {signature}");
    }
    let explain_misp_rate: u64 = 50;
    let explain_profile = CoreProfile::by_name("zen3").unwrap_or_else(|_| CoreProfile::zen3());
    let mut explain_json_payload: Option<(perf_heatmap::ExplainSummary, perf_heatmap::PassWaterfall, perf_heatmap::SymbolHeatmap)> = None;
    let prog_bytes = &lowered.bytes[..lowered.program_len];

    if explaining {
        load_world(&mut world, err)?;
        let _explanation = crate::daemon::phase("optimizer-report");
        let detail = matches!(o.explain, OwnedExplain::All | OwnedExplain::Json);
        let (report, stage_bytes) = optimizer_report_with_stages(&mut world.as_ref().unwrap().fork(), &defs, detail)?;
        let final_rep = perf_obj::analyze_bytes(&root_surface, &o.function, prog_bytes, &explain_profile, explain_misp_rate);
        let stage_rep = |bs: &Option<Vec<u8>>| {
            bs.as_deref().map(|b| perf_obj::analyze_bytes(&root_surface, &o.function, b, &explain_profile, explain_misp_rate))
        };
        let waterfall = perf_heatmap::build_waterfall(
            vec![
                ("unoptimized", "unoptimized", stage_rep(&stage_bytes.unoptimized)),
                ("loop_and_word_passes", "loop + word passes", stage_rep(&stage_bytes.after_loop_word)),
                ("replay_rules", "replay rules", stage_rep(&stage_bytes.after_replay)),
                ("short_jumps_final", "short jumps (final)", Some(final_rep.clone())),
            ],
            &explain_profile,
            explain_misp_rate,
        );
        let heatmap = perf_heatmap::build_heatmap(final_rep, &explain_profile, explain_misp_rate);
        let summary = perf_heatmap::parse_explain_report(&report);
        if json_explain {
            explain_json_payload = Some((summary, waterfall, heatmap));
        } else {
            let _ = writeln!(out);
            let _ = write!(out, "{}", perf_heatmap::render_explain_report(&o.function, &report, use_color));
            let _ = writeln!(out);
            let _ = write!(out, "{}", perf_heatmap::render_terminal_waterfall(&waterfall, &explain_profile, explain_misp_rate, use_color));
            let _ = writeln!(out);
            let _ = write!(out, "{}", perf_heatmap::render_terminal_hotspots(&heatmap, &explain_profile, explain_misp_rate, 6, use_color));
            if detail {
                let blocked = perf_heatmap::rank_blocked_opportunities(&summary, &explain_profile, explain_misp_rate);
                if !blocked.is_empty() {
                    let _ = writeln!(out);
                    let _ = write!(out, "{}", perf_heatmap::render_terminal_blocked(&blocked, &explain_profile, 8, use_color));
                }
            }
            let _ = writeln!(out);
        }
    } else if json_explain {
        let heatmap = perf_heatmap::analyze_bytes(&root_surface, &o.function, prog_bytes, &explain_profile, explain_misp_rate);
        let waterfall = perf_heatmap::build_waterfall(
            vec![("unoptimized", "unoptimized", Some(heatmap.report.clone()))],
            &explain_profile,
            explain_misp_rate,
        );
        explain_json_payload = Some((perf_heatmap::ExplainSummary::default(), waterfall, heatmap));
    } else if o.explain != OwnedExplain::No {
        let _ = writeln!(out, "{}", color::yellow("optimizer disabled by --no-optimize", use_color));
    }

    // Parse ELF inputs before writing any outputs.
    let elf_args = if o.elf.is_some() || o.run {
        let given = visible(&params, &stack);
        if o.args.len() != given.len() {
            return Err(format!("`{}` takes {} argument{} ({signature}): --arg gave {}", o.function, given.len(),
                if given.len() == 1 { "" } else { "s" }, o.args.len()));
        }
        let mut parsed = given.iter().zip(&o.args).map(|(p, a)| image::parse_arg(p, a)).collect::<Result<Vec<Arg>, String>>()?;
        parsed.extend(arrays.args());
        Some(parsed)
    } else {
        None
    };

    // Beside the first output, named so `heather check -L <the source's
    // directory>` rechecks it: a module's name is its file's stem.
    let certificate_path = o.elf.as_ref().or(o.asm.as_ref()).filter(|_| o.certify).map(|out| {
        let stem: String = out.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
            .chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
        let stem = if stem.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') { stem } else { format!("_{stem}") };
        out.with_file_name(format!("{stem}_certificate.hthr"))
    });
    if o.certify {
        if !cert_vouched {
            load_world(&mut world, err)?;
            let elab = world.as_mut().unwrap();
            let unchecked = certificate_path.clone().map(|p| p.with_extension("unchecked")).unwrap_or_else(|| PathBuf::from("<certificate>"));
            if let Some(path) = certificate_path.as_ref() { let _ = std::fs::write(path.with_extension("unchecked"), &certificate_text); }
            let cert_module = loader::Module {
                name: cert_module_name.clone(),
                path: unchecked.clone(),
                src: certificate_text.clone(),
            };
            let check = crate::daemon::phase("certificate-check");
            let accepted = crate::native::check_certificate_direct(
                elab,
                &cert_module,
                LintProfile::Default,
            );
            if let Err(e) = accepted {
                save(verdicts, err);
                return Err(format!("the kernel refused the certificate for `{f}` (nothing was written; the unchecked certificate is {}):\n{e}",
                    unchecked.display()));
            }
            if let Err(e) = crate::native::refuse_assumptions(elab, &cert_module_name, &unchecked) {
                save(verdicts, err);
                return Err(e);
            }
            drop(check);
            if let Some(path) = certificate_path.as_ref() { let _ = std::fs::remove_file(path.with_extension("unchecked")); }
            if let Some(voucher) = cert_voucher {
                gate.replay_accepted(&voucher);
            }
            save(verdicts, err);
            let _ = answers.save();
        }
        let claims = if defs.allocates {
            "placed, replayed at its plan to a program that runs the same, lowered at its arena with its start, the bytes, `StartRunsDone`, `LowerArenaTracks` and `EndToEndArena` at them"
        } else if asm.as_ref().is_some_and(|(_, _, _, a)| a.placed_rooms().is_some()) {
            "placed, lowered with its start, the bytes, `StartRuns`, `SysvTracks` at the selected frames and `EndToEnd` at them"
        } else {
            "placed, lowered with its start, the bytes, `StartRuns`, `LowerProgramSpends` and `EndToEnd` at them"
        };
        if let Some(path) = &certificate_path {
            std::fs::write(path, &certificate_text).map_err(|e| format!("{}: {e}", path.display()))?;
            if !json_explain {
                let _ = writeln!(out, "certificate: {} (kernel-checked: {claims})", path.display());
            }
        } else if !json_explain {
            let _ = writeln!(out, "certificate: kernel-checked ({claims}); name an output to keep it");
        }
        if !json_explain {
            let _ = writeln!(out, "{}", source_claim.as_deref().unwrap_or("source: reflected program only"));
        }
    } else {
        save(verdicts, err);
        if !json_explain {
            let _ = writeln!(out, "certificate: not checked (--no-certify): the bytes are the untrusted evaluator's reading of the lowering");
        }
    }
    // Release the loaded library world before writing outputs or spawning `--run`.
    drop(world);

    if let Some((path, symbol, declaration, adapter)) = asm {
        let about = vec![
            format!("Heather `owned fn` {f}, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower)."),
            match &certificate_path {
                // Named by its file, which is beside this one: the text is
                // the same wherever it was written (`scripts/linked` compiles
                // into a scratch directory and compares).
                Some(cert) => {
                    let name = cert.file_name().unwrap_or_default().to_string_lossy();
                    adapter.stack.frame.certified_by(&name)
                }
                None => "The program and System V entry bytes are NOT certified (--no-certify).".to_string(),
            },
            // The symbol's signature, as `crates/linked` reads it
            // (`heather_cli::linked::OwnedSignature::read`).
            format!("signature: {}", image::signature(symbol, visible(&params, &stack), &results)),
            format!("C: {declaration}"),
            "the shim clears the bits above a narrow word parameter, which System V leaves unspecified.".to_string(),
            adapter.stack.line(),
            // Whether the certificate states the precondition in closed form,
            // as `crates/linked` reads it (`OwnedSignature::read`).
            match (&defs.pres, &certificate_path) {
                (_, None) => "precondition: unchecked (--no-certify)".to_string(),
                (Some(_), Some(_)) => format!("precondition: closed (`{prefix}_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list \
                    coded at the signature whose sequences' lengths fit a word"),
                (_, Some(_)) if certificate_text.contains(&format!("theorem {prefix}_source_pres(")) =>
                    format!("precondition: open for arbitrary calls. `{prefix}_source_pres` proves `spec_pres` for the declared source inputs"),
                _ => format!("precondition: open: no `{}_pres_total` (`SpecTotal`) states `spec_pres` in closed form; the caller meets it", o.function),
            },
        ];
        let mut about = about;
        if let Some(claim) = source_claim { about.push(claim); }
        if let Some(abi_line) = format_abi_line(visible(&params, &stack), &results, &abi) {
            about.push(format!("abi: {abi_line}"));
        }
        if let Some(soa_line) = format_soa_line(&names, visible(&params, &stack)) {
            about.push(format!("soa: {soa_line}"));
        }
        if !adapter.arrays.0.is_empty() { about.push(adapter.arrays.header()); }
        let text = adapter.assembly(symbol, &about);
        std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        if !json_explain {
            let _ = writeln!(out, "wrote {} (`{symbol}`: {declaration})", path.display());
        }
    }

    let built = if let Some(args) = elf_args {
        let arena = defs.allocates.then_some(o.arena);
        let data = image::lay_data(&args);
        let words = image::entry_words(&params, &args, &data);
        let written = image::written_buffers(&params, &args, &data);
        let (code, entry) = image::elf_code(&lowered, &words, &written, o.harness);
        let file = image::elf_file_with(&code, entry, &data.bytes, arena);
        let path = match &o.elf {
            Some(path) => path.clone(),
            None => {
                static RUN_NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
                let n = RUN_NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                std::env::temp_dir().join(format!("heather-owned-{}-{n}-{symbol}", std::process::id()))
            }
        };
        write_executable(&path, &file)?;
        if o.elf.is_some() && !json_explain {
            let _ = writeln!(out, "wrote {} (static ELF: {}; arguments {})", path.display(), match o.harness {
                Harness::Start => "the certified start code, entered through an unverified prelude that loads the arguments",
                Harness::Report => "an unverified --report harness around the certified program",
            }, if o.args.is_empty() { "none".to_string() } else { o.args.join(" ") });
        }
        Some((path, args))
    } else {
        None
    };

    if o.run {
        let _execution = crate::daemon::phase("execute");
        let (path, args) = built.unwrap();
        let output = std::process::Command::new(&path).output().map_err(|e| format!("running {}: {e}", path.display()))?;
        if o.elf.is_none() { let _ = std::fs::remove_file(&path); }
        let status = output.status.code();
        if !json_explain {
            if status == Some(SPENT_STATUS as i32) {
                let _ = writeln!(out, "ran: out of room (status {SPENT_STATUS}): {}", if defs.allocates {
                    "a guarded call found less than its need above the floor, or an allocation found the arena spent (raise --stack or --arena)"
                } else {
                    "a guarded call found less than its need above the floor (raise --stack)"
                });
            }
            match o.harness {
                Harness::Start => {
                    let _ = writeln!(out, "ran: exit status {}", status.map_or("none (killed by a signal)".to_string(), |s| s.to_string()));
                }
                Harness::Report if status != Some(SPENT_STATUS as i32) => {
                    let (words, buffers) = image::read_report(&output.stdout, results_words(&lowered), &params, &args)?;
                    let _ = writeln!(out, "ran: answer {words:?}");
                    for (name, values) in buffers { let _ = writeln!(out, "ran: {name} = {values:?}"); }
                    let _ = writeln!(out, "ran: exit status {}", status.map_or("none (killed by a signal)".to_string(), |s| s.to_string()));
                }
                Harness::Report => {}
            }
        }
    }

    if let Some((explain_summary, waterfall, heatmap)) = explain_json_payload {
        let cert_s = o.certify.then(|| certificate_path.as_ref().map(|p| p.display().to_string())).flatten();
        let asm_s = o.asm.as_ref().map(|p| p.display().to_string());
        let elf_s = o.elf.as_ref().map(|p| p.display().to_string());
        let meta = ExplainJsonMeta {
            module: &root_surface,
            function: &o.function,
            signature: &signature,
            routines,
            program_bytes: lowered.program_len,
            start_bytes: lowered.start().len(),
            stack_budget: o.budget,
            optimized: o.optimize,
            certified: o.certify,
            certificate_path: cert_s.as_deref(),
            asm_path: asm_s.as_deref(),
            elf_path: elf_s.as_deref(),
        };
        let json = perf_heatmap::render_explain_json(
            &meta,
            &explain_profile,
            explain_misp_rate,
            &explain_summary,
            &waterfall,
            &heatmap,
        );
        let _ = write!(out, "{json}");
    }
    Ok(())
}

fn results_words(lowered: &Lowered) -> usize { lowered.results.len() }

/// The parameters a caller passes: all but the stack arrays, the last.
fn visible<'a>(params: &'a [Param], stack: &[u64]) -> &'a [Param] { &params[..params.len().saturating_sub(stack.len())] }

/// Format the optional `# abi:` overlay line from `<function>::abi` tags
/// (`[tag, aux]` per visible parameter and result word: `0` unsigned,
/// `1` signed `SInt`, `2` niche-packed `Option` at `aux`, or
/// `[3, k, tag_0, aux_0, ...]` for a record parameter with `k` fields when at
/// least one field is signed or niche-packed).
fn format_abi_line(params: &[Param], results: &[image::Layout], abi: &[u64]) -> Option<String> {
    if abi.is_empty() {
        return None;
    }
    let mut pos = 0usize;
    let take_pair = |pos: &mut usize| -> Option<(u64, u64)> {
        let tag = *abi.get(*pos)?;
        let aux = *abi.get(*pos + 1)?;
        *pos += 2;
        Some((tag, aux))
    };
    let fmt_word = |bytes: u8, tag: u64, aux: u64| match tag {
        1 => format!("i{}", 8 * bytes as u32),
        2 => format!("Option<u{}, niche={aux}>", 8 * bytes as u32),
        _ => format!("u{}", 8 * bytes as u32),
    };
    let mut ps = Vec::with_capacity(params.len());
    for p in params {
        let (tag, aux) = take_pair(&mut pos)?;
        let s = match &p.layout {
            image::Layout::Word(b) => {
                let w = fmt_word(*b, tag, aux);
                match p.mode {
                    image::Mode::Write => format!("&mut {w}"),
                    _ => w,
                }
            }
            image::Layout::Seq(image::SeqElem::Word(e)) => {
                let elem = fmt_word(*e, tag, aux);
                match p.mode {
                    image::Mode::Read => format!("&[{elem}]"),
                    image::Mode::Write => format!("&mut [{elem}]"),
                    image::Mode::Take => format!("move [{elem}]"),
                }
            }
            image::Layout::Seq(image::SeqElem::Record(fs)) => {
                let fields: Vec<String> = match tag {
                    0 => fs.iter().map(|b| format!("u{}", 8 * *b as u32)).collect(),
                    3 => {
                        if aux as usize != fs.len() {
                            return None;
                        }
                        let mut out = Vec::with_capacity(fs.len());
                        for &b in fs {
                            let (ftag, faux) = take_pair(&mut pos)?;
                            out.push(fmt_word(b, ftag, faux));
                        }
                        out
                    }
                    _ => return None,
                };
                let body = format!("[{{{}}}]", fields.join(", "));
                match p.mode {
                    image::Mode::Read => format!("&{body}"),
                    image::Mode::Write => format!("&mut {body}"),
                    image::Mode::Take => format!("move {body}"),
                }
            }
            image::Layout::Record(fs) => {
                let fields: Vec<String> = match tag {
                    0 => fs.iter().map(|b| format!("u{}", 8 * *b as u32)).collect(),
                    3 => {
                        if aux as usize != fs.len() {
                            return None;
                        }
                        let mut out = Vec::with_capacity(fs.len());
                        for &b in fs {
                            let (ftag, faux) = take_pair(&mut pos)?;
                            out.push(fmt_word(b, ftag, faux));
                        }
                        out
                    }
                    _ => return None,
                };
                let body = format!("{{{}}}", fields.join(", "));
                match p.mode {
                    image::Mode::Read => format!("&{body}"),
                    image::Mode::Write => format!("&mut {body}"),
                    image::Mode::Take => format!("move {body}"),
                }
            }
        };
        ps.push(s);
    }
    let mut rs = Vec::with_capacity(results.len());
    for r in results {
        let (tag, aux) = take_pair(&mut pos)?;
        match r {
            image::Layout::Word(b) => rs.push(fmt_word(*b, tag, aux)),
            _ => return None,
        }
    }
    if pos != abi.len() {
        return None;
    }
    let ret = match rs.len() {
        0 => String::new(),
        1 => format!(" -> {}", rs[0]),
        _ => format!(" -> ({})", rs.join(", ")),
    };
    Some(format!("({}){ret}", ps.join(", ")))
}

/// Align original Heather source parameter names (`src`) against flattened IR
/// parameter names (`flat`) to recover exact SoA-flattened record groups
/// (`(group_name, [field_0, ...])`). Prefers 1-to-1 matches for unflattened
/// parameters so unrelated prefix-sharing parameters (`rb`, `rb_extra`) are
/// never merged.
fn soa_groups_from_names(src: &[String], flat: &[String]) -> Option<Vec<(String, Vec<String>)>> {
    if src.is_empty() && flat.is_empty() {
        return Some(Vec::new());
    }
    if src.is_empty() || flat.is_empty() {
        return None;
    }
    let s = &src[0];
    if flat[0] == *s {
        if let Some(rest) = soa_groups_from_names(&src[1..], &flat[1..]) {
            return Some(rest);
        }
    }
    let prefix = format!("{s}_");
    let max_k = flat
        .iter()
        .take_while(|f| f.starts_with(&prefix) && f.len() > prefix.len())
        .count();
    for take in (1..=max_k).rev() {
        if flat.len() - take < src.len() - 1 {
            continue;
        }
        if let Some(mut rest) = soa_groups_from_names(&src[1..], &flat[take..]) {
            let fields = flat[..take]
                .iter()
                .map(|f| f[prefix.len()..].to_string())
                .collect();
            let mut out = Vec::with_capacity(rest.len() + 1);
            out.push((s.clone(), fields));
            out.append(&mut rest);
            return Some(out);
        }
    }
    None
}

/// Format the optional `# soa:` metadata line (`group(f0, f1, ...), ...`)
/// emitted when one or more source record parameters were SoA-flattened into
/// field-level IR parameters (`::pnames`).
fn format_soa_line(source_names: &Option<Vec<String>>, params: &[Param]) -> Option<String> {
    let src = source_names.as_ref()?;
    let flat: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let groups = soa_groups_from_names(src, &flat)?;
    if groups.is_empty() {
        return None;
    }
    Some(
        groups
            .into_iter()
            .map(|(g, fs)| format!("{g}({})", fs.join(", ")))
            .collect::<Vec<_>>()
            .join(", "),
    )
}

/// The stack arrays' elements and counts, from the entry's last
/// parameters and `<function>::stack`.
fn stack_arrays(params: &[Param], stack: &[u64]) -> Result<image::StackArrays, String> {
    let defect = || "the stack arrays did not read back as the entry's last parameters (a defect of `compile-owned`)".to_string();
    if stack.len() > params.len() { return Err(defect()); }
    let hidden = &params[params.len() - stack.len()..];
    hidden.iter().zip(stack).map(|(p, &n)| match (&p.layout, p.mode) {
        (image::Layout::Seq(image::SeqElem::Word(e)), image::Mode::Write) => Ok((*e, n)),
        _ => Err(defect()),
    }).collect::<Result<Vec<_>, _>>().map(image::StackArrays)
}

/// Whether `stage` is a refusal the library's report explains: the
/// planner's (but not an entry exceeding the frame, which `refusal` says
/// better) or the lowering's.
fn needs_report(stage: &[u64]) -> bool {
    match stage {
        [2, _, arities @ ..] => !arities.iter().any(|&n| n > image::MAX_WORDS as u64),
        [3, ..] => true,
        _ => false,
    }
}

struct StageBytes {
    unoptimized: Option<Vec<u8>>,
    after_loop_word: Option<Vec<u8>>,
    after_replay: Option<Vec<u8>>,
}

/// Read the optimizer explanation report AND lower the intermediate pipeline
/// snapshots (`unoptimized`, `after loop/word passes`, `after replay near`) in
/// one forked untrusted-evaluator pass. Never included in any certificate.
fn optimizer_report_with_stages(elab: &mut Elaborator, defs: &Defs<'_>, all: bool) -> Result<(String, StageBytes), String> {
    let mut text = format!("import {};\n", defs.root);
    for module in IMPORTS.iter().chain(&["owned_explain", "x86_64", "x86_64_block", "x86_64_layout", "linux_x86_64_io", "nat_map", "pair"]) {
        text.push_str(&format!("import {module};\n"));
    }
    let detail = if all { "True" } else { "False" };
    let (head, end) = defs.arena;
    text.push_str(&format!("\n\
fn oce_arena() → ArenaCode {{ ArenaCode(BitVec::ofNat({head}), BitVec::ofNat({end})) }}\n\
fn oce_ds() → List<owned::TypeDesc> {{ {} }}\n\
fn oce_fs() → List<body::Func> {{ {} }}\n\
{}\
", defs.schema, defs.program, defs.plans_def("oce")));
    text.push_str(r#"
fn oce_emit_one(nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, r: bytes_level::Routine, k: Nat,
    placement: List<function_ir_lower::Place>, names: Nat) → Option<function_ir_lower_structured::Emitted> {
    match cyclic {
        False => r.emit(Start, k, nr, placement, names),
        True => r.emit_by(CallGuards(guards_at(guards, k), rooms, nr + 1, None), Start, k, nr, placement, names),
    }
}
fn oce_emitted_from(nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, rs: List<bytes_level::Routine>, k: Nat,
    placement: List<function_ir_lower::Place>, names: Nat) → List<function_ir_lower_structured::Emitted> {
    match rs {
        Nil => Nil,
        Cons(r, rest) => match oce_emit_one(nr, cyclic, guards, rooms, r, k, placement, names) {
            None => Nil,
            Some(e) => Cons(e, oce_emitted_from(nr, cyclic, guards, rooms, rest, k + 1, e.placement, e.names)),
        },
    }
}
fn oce_prog_items(p: Prog, acc: List<Pair<Nat, Asm>>) → List<Pair<Nat, Asm>> {
    match p { Start => acc, At(before, name, item) => oce_prog_items(before, Cons(Pair(name, item), acc)) }
}
fn oce_join_items(base: Prog, xs: List<Pair<Nat, Asm>>) → Prog {
    match xs { Nil => base, Cons(q, rest) => oce_join_items(At(base, q.fst, q.snd), rest) }
}
fn oce_join_emitted(es: List<function_ir_lower_structured::Emitted>, acc: Prog) → Prog {
    match es { Nil => acc, Cons(e, rest) => oce_join_emitted(rest, oce_join_items(acc, oce_prog_items(e.prog, Nil))) }
}
record OceScan { labels: NatMap<Nat>, total: Nat, ok: Bool }
fn oce_scan_items(xs: List<Pair<Nat, Asm>>, off: Nat, m: NatMap<Nat>, ok: Bool) → OceScan {
    match xs {
        Nil => OceScan(m, off, ok),
        Cons(q, rest) => {
            let name = q.fst;
            let item = q.snd;
            let no_hole: Bool = match item { Hole(_, _) => False, _ => True };
            let uniq: Bool = match name { Zero => True, Succ(_) => (nat_map_get(m, name)).is_none() };
            let m1: NatMap<Nat> = match name { Zero => m, Succ(_) => nat_map_set(m, name, off) };
            oce_scan_items(rest, off + asm_len(item), m1, ok && no_hole && uniq)
        },
    }
}
fn oce_bytes_fast(xs: List<Pair<Nat, Asm>>, labels: Nat → Nat, here: Nat, tail: List<BitVec(8)>) → List<BitVec(8)> {
    match xs {
        Nil => tail,
        Cons(q, rest) => {
            let bs = asm_bytes(no_fills(), labels, here, q.snd);
            bs ++ oce_bytes_fast(rest, labels, here + asm_len(q.snd), tail)
        },
    }
}
fn oce_pack_prog(prog: Prog) → List<Nat> {
    shared(oce_prog_items(prog, Nil), λ items =>
    shared(oce_scan_items(items, 0, NatMap::empty(), True), λ sc =>
    shared(λ (name: Nat) => (nat_map_get(sc.labels, name)).unwrap_or(0), λ lbls =>
    shared(oce_bytes_fast(items, lbls, 0, Nil).map(λ (b: BitVec(8)) => b.toNat()), λ bs =>
    Cons(1, Cons(bs.len(), bs))))))
}
fn oce_lower_near(q: bytes_level::Program) → List<Nat> {
    match q.allocates() {
        True => match q.plan() {
            None => [0],
            Some(ps) => match q.lower_arena(oce_arena(), ps) {
                None => [0],
                Some(prog) => oce_pack_prog(prog),
            },
        },
        False => match q.plan_parts() {
            None => [0],
            Some(parts) =>
                shared(q.routines.len(), λ nr =>
                shared(program_guards(q.routines), λ guards =>
                shared(any_guard(guards), λ cyclic =>
                shared(room_table(rooms_rounds(q.routines, guards, nr + 1)), λ rooms =>
                shared(rooms_settled(q.routines, guards, rooms), λ settled =>
                match settled && q.valid() {
                    False => [0],
                    True =>
                        shared(match cyclic as λ _ => Nat { False => nr, True => nr + 1 }, λ init_names =>
                        shared(oce_emitted_from(nr, cyclic, guards, rooms, q.routines, 0, placed_parts(parts, Nil, 0), init_names), λ es =>
                        match es.len().same(nr) {
                            False => [0],
                            True =>
                                shared(oce_join_emitted(es, Start), λ p0 =>
                                shared(match cyclic as λ _ => Prog { False => p0, True => p0.stopped_at(nr + 1) }, λ prog =>
                                oce_pack_prog(prog))),
                        })),
                }))))),
        },
    }
}
fn oce_plans_move(ps: List<bytes_level_replay::RoutinePlan>) → Bool {
    match ps {
        Nil => False,
        Cons(plan, rest) => owned_plans::leaves_move(plan.leaves) || oce_plans_move(rest),
    }
}
fn oce_stages_of(r_opt: Option<bytes_level::Program>, plans: List<bytes_level_replay::RoutinePlan>) → List<Nat> {
    match r_opt {
        None => [0, 0, 0],
        Some(q0) =>
            shared(oce_lower_near(q0), λ s0 =>
            shared(match q0.allocates() as λ _ => List<Nat> { True => [2], False => oce_lower_near(owned_plans::owned_base(q0, True)) }, λ s1 =>
            shared(match oce_plans_move(plans) as λ _ => List<Nat> {
                False => [2],
                True => match owned_plans::placed_replayed(Some(q0), True, plans) as λ _ => List<Nat> {
                    None => [0],
                    Some(q2) => oce_lower_near(q2),
                },
            }, λ s2 => s0 ++ (s1 ++ s2)))),
    }
}
"#);
    text.push_str(&format!(
        "fn oce_bundle() → List<Nat> {{\n\
            shared(owned::place_program(oce_ds(), oce_fs()), λ r_opt =>\n\
            shared(oce_plans(), λ plans =>\n\
            shared(owned_explain::explanation(r_opt, plans, {detail}), λ rep =>\n\
            Cons(rep.len(), rep) ++ oce_stages_of(r_opt, plans))))\n\
        }}\n"
    ));
    elab.elab_module_source("heather_owned_explain", &text).map_err(|e| e.render(&text))?;
    function_ir_source::with_reads(elab, |reads| {
        let bundle = reads.numbers("heather_owned_explain::oce_bundle").map_err(|e| format!("reading the optimizer report: {e}"))?;
        let rep_len = *bundle.first().ok_or_else(|| "the optimizer report bundle was empty".to_string())? as usize;
        let rep_end = 1usize.checked_add(rep_len).ok_or_else(|| "optimizer report length overflow".to_string())?;
        let rep_slice = bundle.get(1..rep_end).ok_or_else(|| "optimizer report was truncated".to_string())?;
        let report = spelled_text(rep_slice).ok_or_else(|| "the optimizer report did not read back".to_string())?;

        let mut pos = rep_end;
        let mut take_stage = |prev: &Option<Vec<u8>>| -> Option<Vec<u8>> {
            let status = *bundle.get(pos)?;
            pos += 1;
            match status {
                0 => None,
                1 => {
                    let len = *bundle.get(pos)? as usize;
                    pos += 1;
                    let end = pos.checked_add(len)?;
                    let slice = bundle.get(pos..end)?;
                    pos = end;
                    Some(slice.iter().map(|&b| b as u8).collect())
                }
                2 => prev.clone(),
                _ => None,
            }
        };
        let unoptimized = take_stage(&None);
        let after_loop_word = take_stage(&unoptimized);
        let after_replay = take_stage(&after_loop_word);
        Ok((report, StageBytes { unoptimized, after_loop_word, after_replay }))
    })
}

/// `Program::lower_planned_refusal` (bytes_level_refusal.hthr) of the placed
/// program, and the refused routine's body as the report names its ids,
/// read on the untrusted evaluator.
fn refusal_report(elab: &mut Elaborator, defs: &Defs<'_>) -> Result<String, String> {
    let mut text = defs.head("ocr", REFUSAL_IMPORTS);
    text.push_str(r#"
fn ocr_text(s: String) → List<Nat> { function_ir_refusal::bytes_numbers(utf8::encode(s)) }
fn ocr_why() → List<Nat> { ocr_text(ocr_q().lower_planned_refusal()) }
// The first routine the planner refuses (the lowering's report names its
// routine itself), and its body as the report reads ids.
fn ocr_routine() → Nat { match ocr_q().plan_fail() { Nil => 0, Cons(k, _) => k } }
fn ocr_routines() → List<Nat> { [ocr_routine()] }
fn ocr_body() → List<Nat> {
    ocr_text(match ocr_q().routines.nth(ocr_routine()) { None => "", Some(r) => r.body.shown() })
}
"#);
    let module = "heather_owned_refusal";
    elab.elab_module_source(module, &text).map_err(|e| e.render(&text))?;
    let said = |bytes: Vec<u64>| String::from_utf8_lossy(&bytes.iter().map(|&b| b as u8).collect::<Vec<u8>>()).trim_end().to_string();
    function_ir_source::with_reads(elab, |reads| -> Result<String, String> {
        let read = |name: &str| reads.numbers(&format!("{module}::{name}")).map_err(|e| format!("reading `{name}`: {e}"));
        let why = said(read("ocr_why")?);
        let (planner, why) = match (why.strip_prefix("the planner: "), why.strip_prefix("the lowering: ")) {
            (Some(rest), _) => (true, rest.to_string()),
            (_, Some(rest)) => (false, rest.to_string()),
            _ => (false, why.clone()),
        };
        let mut out = format!("\n  {} report (bytes_level_refusal.hthr): {why}", if planner { "the planner's" } else { "the lowering's" });
        if planner {
            let routine = read("ocr_routines")?.first().copied().unwrap_or(0);
            out += &format!("\n  routine {routine}'s body, its values by id: {}", said(read("ocr_body")?));
        }
        Ok(out)
    })
}

use image::SPENT_STATUS;

fn write_executable(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    let _ = std::fs::remove_file(path);
    std::fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).map_err(|e| format!("{}: {e}", path.display()))
}

/// The definitions the probe and the certificate share.
/// `places`: the plan written out, once the probe has read it (the
/// certificate's); `None` plans in the module (the probe's and the refusal
/// report's, read on the untrusted evaluator).
// `pres`: the source's theorem stating the level-2 precondition in closed
// form at the program (`SpecTotal`, spec_closed.hthr), where it has one.
// `plans`: the optimizer's plan (owned_plans.hthr) written out, once the
// probe has read it; `None` computes it in the module (`optimize`: the
// search's, else the plan that keeps every node).
/// `arena`: the arena's code (`ArenaCode`'s bump word and end, from
/// `--arena`); `allocates`: the function allocates, so it is lowered and
/// certified at it.
/// Render a 64-bit word as a Heather `BitVec(64)` term without large unary
/// `Nat` literals (so pure unary `K0` evaluates it in ~100 steps rather than
/// `v` steps).
fn u64_bv_expr(v: u64) -> String {
    if v < 256 {
        return format!("BitVec::ofNat({v})");
    }
    let b = v.to_le_bytes();
    let mut s = format!("@bitvec::BitVec::ofNat(8, {})", b[7]);
    for &byte in b[..7].iter().rev() {
        s = format!("(@bitvec::BitVec::ofNat(8, {byte})).concat({s})");
    }
    s
}

struct Defs<'a> { root: &'a str, schema: String, program: String, budget: u64, places: Option<String>, staging: Option<staged::Staging>, arena_staging: Option<staged::ArenaStaging>, pres: Option<String>,
    plans: Option<Vec<staged::RoutinePlanLit>>, optimize: bool, arena: (u64, u64), allocates: bool, certify: bool }

impl Defs<'_> {
    /// `{p}_plans()`: the plan written out, or computed from the placed
    /// program in the module.
    fn plans_def(&self, p: &str) -> String {
        let merge = format!("fn {p}_merge() → Bool {{ {} }}\n", if self.optimize { "True" } else { "False" });
        merge + &match &self.plans {
            Some(plans) => format!("fn {p}_plans() → List<bytes_level_replay::RoutinePlan> {{ [{}] }}\n", staged::format_plans(plans)),
            None => format!("fn {p}_plans() → List<bytes_level_replay::RoutinePlan> {{ owned_plans::owned_plans(owned::place_program({p}_ds(), {p}_fs()), {}) }}\n",
                if self.optimize { "True" } else { "False" }),
        }
    }

    fn head(&self, p: &str, extra: &[&str]) -> String {
        let mut text = format!("import {};\n", self.root);
        for module in IMPORTS.iter().chain(extra) { text.push_str(&format!("import {module};\n")); }
        let Defs { schema, program, budget, places, .. } = self;
        let places = match places { Some(literal) => format!("[{literal}]"), None => format!("{p}_q().plan().unwrap_or(Nil)") };
        let plans = self.plans_def(p);
        text.push_str(&format!("\n\
fn {p}_ds() → List<owned::TypeDesc> {{ {schema} }}\n\
fn {p}_fs() → List<body::Func> {{ {program} }}\n\
fn {p}_budget() → Nat {{ {budget} }}\n\
{plans}\
fn {p}_q() → bytes_level::Program {{ owned_plans::placed_replayed(owned::place_program({p}_ds(), {p}_fs()), {p}_merge(), {p}_plans()).unwrap_or(bytes_level::Program(Nil)) }}\n\
fn {p}_ps() → List<function_ir_lower::Place> {{ {places} }}\n\
fn {p}_started() → Started {{ {p}_q().lower_started({p}_ps(), 0, {p}_budget()).unwrap_or(Started(Start, Nil)) }}\n"));
        text
    }

    /// The reads: computed in one single linear-time `oc_bundle()` pass so
    /// `place_program`, `owned_plans`, `plan_parts`, and `emit` each run once
    /// and assembly/layout checks use a `NatMap` label table instead of the
    /// quadratic `asm_target`/`asm_code` walks.
    fn probe(&self) -> String {
        let mut text = format!("import {};\n", self.root);
        for module in IMPORTS.iter().chain(&["function_ir_replay", "x86_64", "x86_64_block", "x86_64_layout", "linux_x86_64_io", "nat_map", "pair"]) { text.push_str(&format!("import {module};\n")); }
        let Defs { schema, program, budget, arena: (head, end), .. } = self;
        let head_bv = u64_bv_expr(*head);
        let end_bv = u64_bv_expr(*end);
        let merge = if self.optimize { "True" } else { "False" };
        let need_cert = if self.certify { "True" } else { "False" };
        let plans_from_r = match &self.plans {
            Some(plans) => format!("[{}]", staged::format_plans(plans)),
            None => format!("owned_plans::owned_plans(r_opt, {merge})"),
        };
        text.push_str(&format!("\n\
fn oc_arena() → ArenaCode {{ ArenaCode({head_bv}, {end_bv}) }}\n\
fn oc_ds() → List<owned::TypeDesc> {{ {schema} }}\n\
fn oc_fs() → List<body::Func> {{ {program} }}\n\
fn oc_budget() → Nat {{ {budget} }}\n\
fn oc_merge() → Bool {{ {merge} }}\n\
fn oc_certify() → Bool {{ {need_cert} }}\n\
fn oc_plans_of(r_opt: Option<bytes_level::Program>) → List<bytes_level_replay::RoutinePlan> {{ {plans_from_r} }}\n\
fn oc_lower(q: bytes_level::Program, ps: List<function_ir_lower::Place>) → Option<Prog> {{\n\
    match q.allocates() {{ True => q.lower_arena(oc_arena(), ps), False => q.lower(ps) }}\n\
}}\n\
fn oc_lower_started(q: bytes_level::Program, ps: List<function_ir_lower::Place>) → Option<Started> {{\n\
    match q.allocates() {{ True => q.lower_started_arena(oc_arena(), ps, 0, oc_budget()), False => q.lower_started(ps, 0, oc_budget()) }}\n\
}}\n"));
        text.push_str(include_str!("owned_probe.hthr"));
        text.push_str(r#"
fn oc_bool(b: Bool) → Nat { match b { True => 1, False => 0 } }
fn oc_pack(xs, rest: List<Nat>) → List<Nat> { Cons(xs.len(), xs ++ rest) }

fn oc_arities(rs: List<bytes_level::Routine>) → List<Nat> { rs.map(λ (r: bytes_level::Routine) => r.parameters.len()) }

// Why placement refused: `place_why`'s fragment fault (counted), each
// placed function's kind (counted: 0 the entry, 1 a loop, 2 a callee),
// then `place_diag`'s frames, read off placement's own walk of the
// program as `owned::place_program` places it (`owned::program_fns`).
fn oc_kind_of(f: body::Func) → Nat { match placement::body_jumps(f.body) { True => 1, False => 2 } }
fn oc_place_report(ds: List<owned::TypeDesc>, fs0: List<body::Func>) → List<Nat> {
    let why = place_why(owned::schema_tys(), owned::schema_strs(ds), λ _ => False, fs0);
    let fs = owned::program_fns(fs0);
    let kinds = match fs { Nil => Nil, Cons(_, rest) => Cons(0, rest.map(oc_kind_of)) };
    Cons(why.len(), why) ++ (Cons(kinds.len(), kinds) ++ place_diag(owned::schema_tys(), owned::schema_strs(ds), λ _ => False, fs))
}

fn oc_labels(p: Prog, k, n: Nat) → List<Nat> { match n { Zero => Nil, Succ(m) => Cons(asm_labels(p)(k + 1), oc_labels(p, k + 1, m)) } }

fn oc_kind(t: bytes_level::Typed) → Nat { match t.kind { WordKind => 0, RefKind => 1 } }

fn oc_kinds_of(q: bytes_level::Program) → List<Nat> {
    match q.routines.nth(0) {
        None => Nil,
        Some(r) => Cons(r.parameters.len(), r.parameters.map(oc_kind)) ++ Cons(r.results.len(), r.results.map(oc_kind)),
    }
}

fn oc_sizes(cs: List<Shape>) → List<Nat> { match cs { Nil => Nil, Cons(c, rest) => Cons(c.word_size().unwrap_or(0), oc_sizes(rest)) } }

// A code: `[0, size]` a word, `[1, size]` a sequence of words, `[2, n,
// sizes…]` a record, `[3]` none here, `[4, n, sizes…]` a sequence of records.
fn oc_code(strs: Strs(owned::schema_tys()), c: Shape) → List<Nat> {
    match c.word_size() {
        Some(s) => [0, s],
        None => match Shape::layout(owned::schema_tys(), strs, c) {
            LSeq(el, s, _) => match el.word_size() {
                Some(_) => [1, s],
                None => match Shape::layout(owned::schema_tys(), strs, el) {
                    LRecord(fs) => Cons(4, Cons(fs.len(), oc_sizes(fs))),
                    _ => [1, s],
                },
            },
            LRecord(fs) => Cons(2, Cons(fs.len(), oc_sizes(fs))),
            LNone => [3],
        },
    }
}

fn oc_mode(m: body::PMode) → Nat { match m { ByTake => 0, ByRead => 1, ByWrite => 2 } }

fn oc_param_codes(strs: Strs(owned::schema_tys()), ps: List<body::Param>) → List<Nat> {
    match ps { Nil => Nil, Cons(p, rest) => Cons(oc_mode(p.mode), oc_code(strs, p.code)) ++ oc_param_codes(strs, rest) }
}

fn oc_result_codes(strs: Strs(owned::schema_tys()), rs: List<body::Result>) → List<Nat> {
    match rs { Nil => Nil, Cons(r, rest) => oc_code(strs, r.code) ++ oc_result_codes(strs, rest) }
}

fn oc_params_of(ds: List<owned::TypeDesc>, fs: List<body::Func>) → List<Nat> {
    let strs = owned::schema_strs(ds);
    match fs.nth(0) {
        None => Nil,
        Some(f) => Cons(f.sig.params.len(), oc_param_codes(strs, f.sig.params)) ++ Cons(f.sig.results.len(), oc_result_codes(strs, f.sig.results)),
    }
}

fn oc_body_leaves(b: bytes_level::Body) → Nat {
    match b {
        Leaf(_) => 1,
        Seq(a, c) => oc_body_leaves(a) + oc_body_leaves(c),
        Branch(_, y, n) => oc_body_leaves(y) + oc_body_leaves(n),
        Loop(_, _, inner, _) => oc_body_leaves(inner),
        _ => 0,
    }
}

fn oc_body_has_big_leaf(b: bytes_level::Body) → Bool {
    match b {
        Leaf(xs) => !xs.len().leb(16),
        Seq(a, c) => oc_body_has_big_leaf(a) || oc_body_has_big_leaf(c),
        Branch(_, y, n) => oc_body_has_big_leaf(y) || oc_body_has_big_leaf(n),
        Loop(_, _, inner, _) => oc_body_has_big_leaf(inner),
        _ => False,
    }
}

fn oc_has_big_loop(b: bytes_level::Body) → Bool {
    match b {
        Seq(a, c) => oc_has_big_loop(a) || oc_has_big_loop(c),
        Branch(_, y, n) => oc_has_big_loop(y) || oc_has_big_loop(n),
        Loop(_, _, inner, _) => !oc_body_leaves(inner).leb(12),
        _ => False,
    }
}

fn oc_has_loop(b: bytes_level::Body) → Bool {
    match b {
        Seq(a, c) => oc_has_loop(a) || oc_has_loop(c),
        Branch(_, y, n) => oc_has_loop(y) || oc_has_loop(n),
        Loop(_, _, _, _) => True,
        _ => False,
    }
}

fn oc_needs_stage_with(r: bytes_level::Routine, passes: List<bytes_level_agree::LoopPass>) → Bool {
    let mb = match oc_merge() { True => r.merged_with(passes), False => r }.body;
    !r.body.size().leb(REPLAY_LIMIT) || (oc_has_big_loop(mb) || oc_body_has_big_leaf(mb))
}

record OcReplayRes { tree: List<Nat>, out: bytes_level_replay::Shaped }

record OcChunkRes { count: Nat, spelled: List<Nat>, out_ys: List<bytes_level::Instr>, out_known: bytes_level_replay::Known }

record OcReplayPack {
    inputs: List<Nat>,
    preps: List<Nat>,
    mids: List<Nat>,
    post1s: List<Nat>,
    post2s: List<Nat>,
    post2_starts: List<Nat>,
    post_as: List<Nat>,
    steps: List<Nat>,
}

fn oc_spell_rel(r: bytes_level_replay::Rel) → List<Nat> {
    match r {
        ScaleLe(s, l, a, b) => [0, s, l, a, b],
        AtMost(x, hi) => [1, x, hi],
    }
}

fn oc_spell_header_fact(f: bytes_level_replay::HeaderFact) → List<Nat> {
    match f {
        HEqual(x, y) => [0, x, y],
        HConst(x, c) => [1, x, c],
        HShr(x, y, sh) => [2, x, y, sh],
        HNonZero(x, b, z) => [3, x, b, z],
        HBelow(x, y, lb, nb) => [4, x, y, lb, nb],
        HRel(r) => Cons(5, oc_spell_rel(r)),
    }
}

fn oc_spell_header_facts(fs: List<bytes_level_replay::HeaderFact>, tail: List<Nat>) → List<Nat> {
    Cons(fs.len(), fs.foldr(λ (f: bytes_level_replay::HeaderFact) (acc: List<Nat>) => oc_spell_header_fact(f) ++ acc, tail))
}

fn oc_spell_rels(rs: List<bytes_level_replay::Rel>, tail: List<Nat>) → List<Nat> {
    Cons(rs.len(), rs.foldr(λ (r: bytes_level_replay::Rel) (acc: List<Nat>) => oc_spell_rel(r) ++ acc, tail))
}

fn oc_spell_guard(g: bytes_level_replay::Guard, tail: List<Nat>) → List<Nat> {
    Cons(g.id, Cons(g.excluded, oc_spell_rels(g.rels, tail)))
}

fn oc_spell_guards(gs: List<bytes_level_replay::Guard>, tail: List<Nat>) → List<Nat> {
    Cons(gs.len(), gs.foldr(λ (g: bytes_level_replay::Guard) (acc: List<Nat>) => oc_spell_guard(g, acc), tail))
}

fn oc_spell_known(k: bytes_level_replay::Known) → List<Nat> {
    let tail = oc_spell_guards(k.guards, oc_spell_rels(k.rels, Nil));
    Cons(k.facts.len(), k.facts.foldr(λ (n: function_ir::Node) (acc: List<Nat>) => n.spelled_node() ++ acc,
        match k.stored { None => Cons(0, tail), Some(s) => Cons(1, Cons(s.place, Cons(s.value, Cons(s.bytes, tail)))) }))
}

fn oc_replay_leaf_res(table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    b: bytes_level::Body, leaves: List<List<bytes_level_replay::Edit>>) → Option<OcReplayRes> {
    match bytes_level_replay::replay_body(table, live, known, b, leaves) {
        None => None,
        Some(s) => Some(OcReplayRes([0, s.leaves.len()], s)),
    }
}

fn oc_leaf_chunks_go(fuel: Nat, table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    xs: List<bytes_level::Instr>, edits: List<bytes_level_replay::Edit>) → Option<OcChunkRes> {
    match fuel {
        Zero => match bytes_level_replay::replay_instrs(table, live, known, xs, edits) {
            None => None,
            Some(ys) => Some(OcChunkRes(0, bytes_level::Leaf(ys).spelled(), ys, known.through(xs))),
        },
        Succ(more) => match !xs.len().leb(16) && (!edits.len().leb(16) && bytes_level_replay::edits_plain(edits.take(16))) {
            False => match bytes_level_replay::replay_instrs(table, live, known, xs, edits) {
                None => None,
                Some(ys) => Some(OcChunkRes(0, bytes_level::Leaf(ys).spelled(), ys, known.through(xs))),
            },
            True => {
                let xs1 = xs.take(16);
                let e1 = edits.take(16);
                match bytes_level_replay::replay_instrs(table, live, known, xs1, e1) {
                    None => None,
                    Some(y1) => {
                        let k1 = known.through(xs1);
                        match oc_leaf_chunks_go(more, table, live, k1, xs.drop(16), edits.drop(16)) {
                            None => None,
                            Some(p) => Some(OcChunkRes(Succ(p.count),
                                bytes_level::Leaf(y1).spelled() ++ (oc_spell_known(k1) ++ p.spelled),
                                y1 ++ p.out_ys, p.out_known)),
                        }
                    },
                }
            },
        },
    }
}

fn oc_replay_leaf_chunked_res(table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    xs: List<bytes_level::Instr>, leaves: List<List<bytes_level_replay::Edit>>) → Option<OcReplayRes> {
    let edits = bytes_level_replay::next_edits(leaves);
    match !xs.len().leb(16) && (!edits.len().leb(16) && bytes_level_replay::edits_plain(edits.take(16))) {
        False => oc_replay_leaf_res(table, live, known, bytes_level::Leaf(xs), leaves),
        True => match oc_leaf_chunks_go(xs.len(), table, live, known, xs, edits) {
            None => None,
            Some(p) => {
                let rest = bytes_level_replay::rest_edits(leaves);
                Some(OcReplayRes(
                    Cons(5, Cons(rest.len(), Cons(p.count, p.spelled))),
                    bytes_level_replay::Shaped(bytes_level::Leaf(p.out_ys), rest, p.out_known)))
            },
        },
    }
}

// Single-pass staged replay tree + final `Shaped` output: each leaf runs
// `replay_body` once instead of O(depth) times. A loop (tag 3) records the
// candidate lists, both intermediate rounds and the final header facts,
// then the checked knowledge and subtree. See staged::HeaderRounds.
fn oc_replay_tree_res(shaped: Bool, table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    body: bytes_level::Body, leaves: List<List<bytes_level_replay::Edit>>) → Option<OcReplayRes> {
    match body {
        Seq(first, rest) => match (oc_body_leaves(first) + oc_body_leaves(rest)).leb(20) && (!oc_has_loop(Seq(first, rest)) && !oc_body_has_big_leaf(Seq(first, rest))) {
            True => oc_replay_leaf_res(table, live, known, Seq(first, rest), leaves),
            False => match oc_replay_tree_res(True, table, live, known, first, leaves) {
                None => None,
                Some(rf) => match oc_replay_tree_res(shaped, table, live, rf.out.known, rest, rf.out.leaves) {
                    None => None,
                    Some(rr) => Some(OcReplayRes(
                        Cons(1, rf.tree ++ (Cons(rf.out.leaves.len(), oc_spell_known(rf.out.known)) ++ rr.tree)),
                        bytes_level_replay::Shaped(bytes_level::Seq(rf.out.body, rr.out.body), rr.out.leaves, rr.out.known))),
                },
            },
        },
        Branch(cond, yes, no) => match ((oc_body_leaves(yes) + oc_body_leaves(no)).leb(20) && (!oc_has_loop(Branch(cond, yes, no)) && !oc_body_has_big_leaf(Branch(cond, yes, no)))) || (bytes_level_replay::is_prune(bytes_level_replay::next_edits(leaves)) || !live.has(1, cond)) {
            True => oc_replay_leaf_res(table, live, known, Branch(cond, yes, no), leaves),
            False => match oc_replay_tree_res(shaped, table, live, known.when(cond, True), yes, leaves) {
                None => None,
                Some(ry) => match oc_replay_tree_res(shaped, table, live, known.when(cond, False), no, ry.out.leaves) {
                    None => None,
                    Some(rn) => match shaped {
                        False => Some(OcReplayRes(
                            Cons(2, Cons(cond, ry.tree ++ rn.tree)),
                            bytes_level_replay::Shaped(bytes_level::Branch(cond, ry.out.body, rn.out.body), rn.out.leaves, bytes_level_replay::Known::none()))),
                        True => Some(OcReplayRes(
                            Cons(4, Cons(cond, Cons(ry.out.leaves.len(), oc_spell_known(ry.out.known) ++ (ry.tree ++ (Cons(rn.out.leaves.len(), oc_spell_known(rn.out.known) ++ rn.tree)))))),
                            bytes_level_replay::Shaped(bytes_level::Branch(cond, ry.out.body, rn.out.body), rn.out.leaves, ry.out.known.meet(rn.out.known)))),
                    },
                },
            },
        },
        Loop(ins, ps, inner, outs) => match live.covers(bytes_level_agree::word_views(ins)) && live.covers(inner.turn_views()) {
            False => None,
            True => {
                let cs = bytes_level_replay::header_candidates(known, ins, ps, inner);
                let first = bytes_level_replay::header_filter(ps, inner, cs.base, cs.step);
                let second = bytes_level_replay::header_second(ps, inner, cs, first);
                let hfs = bytes_level_replay::header_finish(ps, inner, cs, first, second);
                let hk = bytes_level_replay::header_use(known, ins, ps, inner, hfs);
                match oc_replay_tree_res(False, table, live, hk, inner, leaves) {
                    None => None,
                    Some(ri) => Some(OcReplayRes(
                        Cons(3, oc_spell_header_facts(cs.base, oc_spell_header_facts(cs.step,
                            oc_spell_header_facts(first, oc_spell_header_facts(second,
                            oc_spell_header_facts(hfs, oc_spell_known(hk) ++ ri.tree)))))),
                        bytes_level_replay::Shaped(bytes_level::Loop(ins, ps, ri.out.body, outs), ri.out.leaves, known.returned(outs)))),
                }
            },
        },
        Leaf(xs) => oc_replay_leaf_chunked_res(table, live, known, xs, leaves),
        Call(f, a, o) => oc_replay_leaf_res(table, live, known, Call(f, a, o), leaves),
        Sys(c) => oc_replay_leaf_res(table, live, known, Sys(c), leaves),
        Exit(s) => oc_replay_leaf_res(table, live, known, Exit(s), leaves),
        Again(a) => oc_replay_leaf_res(table, live, known, Again(a), leaves),
        Leave(l) => oc_replay_leaf_res(table, live, known, Leave(l), leaves),
    }
}

fn oc_hoist_chain(k: Nat, r: bytes_level::Routine) → List<Nat> {
    match k {
        Zero => Nil,
        Succ(rest) => match r.hoist_once_count() {
            Zero => Nil,
            Succ(_) => shared(r.hoist_once_with(None), λ r1 =>
                shared(r1.spelled(), λ s1 => oc_pack(s1, oc_hoist_chain(rest, r1)))),
        },
    }
}

fn oc_pack_post(ins, prs, mds: List<Nat>, mid_r: bytes_level::Routine, sts_opt: Option<List<Nat>>, tail: OcReplayPack) → OcReplayPack {
    shared(owned_plans::post_branchless(mid_r), λ p1 =>
    shared(p1.spelled(), λ sp1 =>
    shared(owned_plans::post_prune(p1), λ p2 =>
    shared(p2.spelled(), λ sp2 =>
    shared(owned_plans::post_hoist_start(p2), λ p2s =>
    shared(oc_hoist_chain(4, p2), λ pas =>
    OcReplayPack(
        oc_pack(ins, tail.inputs),
        oc_pack(prs, tail.preps),
        oc_pack(mds, tail.mids),
        oc_pack(sp1, tail.post1s),
        oc_pack(sp2, tail.post2s),
        Cons(p2s, tail.post2_starts),
        oc_pack(pas, tail.post_as),
        match sts_opt { None => Cons(0, tail.steps), Some(sts) => oc_pack(sts, tail.steps) })))))))
}

fn oc_pack_no_mid(ins, prs: List<Nat>, tail: OcReplayPack) → OcReplayPack {
    OcReplayPack(oc_pack(ins, tail.inputs), oc_pack(prs, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps))
}

fn oc_replay_pack_of(passes: List<bytes_level_agree::LoopPass>, patches: bytes_level_staged::StagedWordPasses(), rules: bytes_level_staged::StagedRules(),
    rs: List<bytes_level::Routine>, ps: List<bytes_level_replay::RoutinePlan>) → OcReplayPack {
    match rs {
        Nil => OcReplayPack(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil),
        Cons(r, rrest) => match ps {
            Nil => {
                let tail = oc_replay_pack_of(passes, patches, rules, rrest, Nil);
                match owned_plans::stage_input(r, oc_merge(), oc_needs_stage_with(r, passes), passes := passes, patches := patches) {
                    None => OcReplayPack(Cons(0, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                    Some(input) => shared(input.spelled(), λ ins => match oc_merge() {
                        False => OcReplayPack(oc_pack(ins, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                        True => shared(owned_plans::prep_words(input, True, patches := patches).spelled(), λ prs =>
                            oc_pack_no_mid(ins, prs, tail)),
                    }),
                }
            },
            Cons(plan, prest) => {
                let tail = oc_replay_pack_of(passes, patches, rules, rrest, prest);
                match owned_plans::stage_input(r, oc_merge(), oc_needs_stage_with(r, passes), passes := passes, patches := patches) {
                    None => OcReplayPack(Cons(0, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                    Some(input) => shared(input.spelled(), λ ins => match oc_merge() {
                        False => OcReplayPack(oc_pack(ins, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                        True => shared(owned_plans::prep_words(input, True, patches := patches), λ prep =>
                            shared(prep.spelled(), λ prs =>
                            match oc_body_leaves(prep.body).leb(45) && (!oc_has_big_loop(prep.body) && !oc_body_has_big_leaf(prep.body)) {
                                True => match bytes_level_replay::replay_routine(rules, prep, plan) {
                                    None => oc_pack_no_mid(ins, prs, tail),
                                    Some(mid) => shared(mid.spelled(), λ mds =>
                                        oc_pack_post(ins, prs, mds, mid, None, tail)),
                                },
                                False => match plan.live.covers(bytes_level_agree::word_views(prep.results)) {
                                    False => oc_pack_no_mid(ins, prs, tail),
                                    True => match oc_replay_tree_res(False, rules, plan.live, bytes_level_replay::Known::none(), prep.body, plan.leaves) {
                                        None => oc_pack_no_mid(ins, prs, tail),
                                        Some(res) =>
                                            shared(bytes_level::Routine(prep.parameters, res.out.body, prep.results), λ mid_r =>
                                            shared(mid_r.spelled(), λ mds =>
                                            match res.tree {
                                                Nil => oc_pack_post(ins, prs, mds, mid_r, None, tail),
                                                Cons(h, t) => oc_pack_post(ins, prs, mds, mid_r, Some(Cons(plan.leaves.len(), Cons(h, t))), tail),
                                            })),
                                    },
                                },
                            })),
                    }),
                }
            },
        },
    }
}

fn oc_replay_pack(placed: Option<bytes_level::Program>, plans: List<bytes_level_replay::RoutinePlan>) → OcReplayPack {
    match placed {
        None => OcReplayPack(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil),
        Some(p) => oc_replay_pack_of(bytes_level_staged::staged_loop_passes(), bytes_level_staged::staged_word_passes(), owned_plans::owned_rules(), p.routines, plans),
    }
}

fn oc_routines_of(rs: List<bytes_level::Routine>) → List<Nat> {
    rs.foldr(λ (r: bytes_level::Routine) (acc: List<Nat>) => { let s = r.spelled(); Cons(s.len(), s) ++ acc }, Nil)
}
fn oc_emit_one(nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, r: bytes_level::Routine, k: Nat,
    placement: List<function_ir_lower::Place>, names: Nat) → Option<function_ir_lower_structured::Emitted> {
    match cyclic {
        False => r.emit(Start, k, nr, placement, names),
        True => r.emit_by(CallGuards(guards_at(guards, k), rooms, nr + 1, None), Start, k, nr, placement, names),
    }
}
fn oc_emitted_from(nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, rs: List<bytes_level::Routine>, k: Nat,
    placement: List<function_ir_lower::Place>, names: Nat) → List<function_ir_lower_structured::Emitted> {
    match rs {
        Nil => Nil,
        Cons(r, rest) => match oc_emit_one(nr, cyclic, guards, rooms, r, k, placement, names) {
            None => Nil,
            Some(e) => Cons(e, oc_emitted_from(nr, cyclic, guards, rooms, rest, k + 1, e.placement, e.names)),
        },
    }
}
fn oc_emits_of(es: List<function_ir_lower_structured::Emitted>) → List<Nat> {
    match es {
        Nil => Nil,
        Cons(e, rest) => {
            let ls = asm_lens(e.prog);
            let ns = e.prog.numbers();
            [ls.len(), e.placement.len(), e.names, ns.len()] ++ (ls ++ (ns ++ oc_emits_of(rest)))
        },
    }
}
fn oc_guard(nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, k: Nat) → CallGuards {
    match cyclic {
        False => CallGuards::none(),
        True => CallGuards(guards_at(guards, k), rooms, nr + 1, None),
    }
}
fn oc_parts_from(nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, rs: List<bytes_level::Routine>,
    es: List<function_ir_lower_structured::Emitted>, k: Nat, placement: List<function_ir_lower::Place>, names: Nat) → List<Nat> {
    match rs {
        Nil => Nil,
        Cons(r, rest) => match es {
            Nil => Nil,
            Cons(e, erest) => {
                let p = r.staged_parts(oc_guard(nr, cyclic, guards, rooms, k), nr, k, placement, names, PART_LIMIT);
                Cons(p.len(), p ++ oc_parts_from(nr, cyclic, guards, rooms, rest, erest, k + 1, e.placement, e.names))
            },
        },
    }
}

fn oc_prog_items(p: Prog, acc: List<Pair<Nat, Asm>>) → List<Pair<Nat, Asm>> {
    match p { Start => acc, At(before, name, item) => oc_prog_items(before, Cons(Pair(name, item), acc)) }
}

fn oc_join_items(base: Prog, xs: List<Pair<Nat, Asm>>) → Prog {
    match xs { Nil => base, Cons(q, rest) => oc_join_items(At(base, q.fst, q.snd), rest) }
}

fn oc_join_emitted(es: List<function_ir_lower_structured::Emitted>, acc: Prog) → Prog {
    match es { Nil => acc, Cons(e, rest) => oc_join_emitted(rest, oc_join_items(acc, oc_prog_items(e.prog, Nil))) }
}

record OcScan { labels: NatMap<Nat>, total: Nat, ok: Bool }

fn oc_scan_items(xs: List<Pair<Nat, Asm>>, off: Nat, m: NatMap<Nat>, ok: Bool) → OcScan {
    match xs {
        Nil => OcScan(m, off, ok),
        Cons(q, rest) => {
            let name = q.fst;
            let item = q.snd;
            let no_hole: Bool = match item { Hole(_, _) => False, _ => True };
            let uniq: Bool = match name { Zero => True, Succ(_) => (nat_map_get(m, name)).is_none() };
            let m1: NatMap<Nat> = match name { Zero => m, Succ(_) => nat_map_set(m, name, off) };
            oc_scan_items(rest, off + asm_len(item), m1, ok && no_hole && uniq)
        },
    }
}

fn oc_target_has(m: NatMap<Nat>, target: Nat) → Bool {
    match target { Zero => False, Succ(_) => (nat_map_get(m, target)).is_some() }
}

fn oc_item_target_ok(m: NatMap<Nat>, item: Asm) → Bool {
    match item {
        Jcc(_, t) => oc_target_has(m, t),
        Jmp(t) => oc_target_has(m, t),
        JccShort(_, t) => oc_target_has(m, t),
        JmpShort(t) => oc_target_has(m, t),
        CallTo(t) => oc_target_has(m, t),
        _ => True,
    }
}

fn oc_check_items(xs: List<Pair<Nat, Asm>>, m: NatMap<Nat>, labels: Nat → Nat, here: Nat) → Bool {
    match xs {
        Nil => True,
        Cons(q, rest) => {
            let item = q.snd;
            item_lands(labels, here, item) && oc_item_target_ok(m, item) && oc_check_items(rest, m, labels, here + asm_len(item))
        },
    }
}

fn oc_bytes_fast(xs: List<Pair<Nat, Asm>>, labels: Nat → Nat, here: Nat, tail: List<BitVec(8)>) → List<BitVec(8)> {
    match xs {
        Nil => tail,
        Cons(q, rest) => {
            let bs = asm_bytes(no_fills(), labels, here, q.snd);
            bs ++ oc_bytes_fast(rest, labels, here + asm_len(q.snd), tail)
        },
    }
}

fn oc_labels_fast(labels: Nat → Nat, k, n: Nat) → List<Nat> {
    match n { Zero => Nil, Succ(m) => Cons(labels(k + 1), oc_labels_fast(labels, k + 1, m)) }
}

fn oc_start_bytes_fast(total_len, entry_off, budget: Nat) → List<BitVec(8)> {
    let head = start_head(budget);
    let call_at = total_len + block_length(head);
    canonical_block_bytes(head) ++ (CallNear(near_rel(call_at + 5, entry_off)).bytes() ++ (canonical_block_bytes(start_tail()) ++ syscall_bytes()))
}

fn oc_start_lands_fast(total_len, entry_off, budget: Nat) → Bool {
    let call_at = total_len + block_length(start_head(budget));
    asm_same(call_at + 5 + near_rel(call_at + 5, entry_off).sign_extend(32).toNat(), entry_off + Nat::pow(2, 64))
}

record OcFast {
    ps: List<function_ir_lower::Place>,
    emitted: List<function_ir_lower_structured::Emitted>,
    prog: Prog,
    items: List<Pair<Nat, Asm>>,
    scan: OcScan,
    ok: Bool,
}

fn oc_emit_fast(q: bytes_level::Program, nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat,
    ps: List<function_ir_lower::Place>, init_names: Nat) → Option<OcFast> {
    shared(oc_emitted_from(nr, cyclic, guards, rooms, q.routines, 0, ps, init_names), λ es =>
    match es.len().same(nr) {
        False => None,
        True =>
            shared(oc_join_emitted(es, Start), λ p0 =>
            shared(match cyclic as λ _ => Prog { False => p0, True => p0.stopped_at(nr + 1) }, λ prog =>
            shared(oc_prog_items(prog, Nil), λ items =>
            shared(oc_scan_items(items, 0, NatMap::empty(), True), λ sc =>
            shared(λ (name: Nat) => (nat_map_get(sc.labels, name)).unwrap_or(0), λ lbls =>
            Some(OcFast(ps, es, prog, items, sc, sc.ok && oc_check_items(items, sc.labels, lbls, 0) && prog.blocks_read_own()))))))),
    })
}

fn oc_finish_fast(placed: Option<bytes_level::Program>, ds: List<owned::TypeDesc>, fs: List<body::Func>, q: bytes_level::Program, plans: List<bytes_level_replay::RoutinePlan>,
    nr: Nat, cyclic: Bool, guards: List<List<Nat>>, rooms: Nat → Nat, room_list: List<Nat>, init_names: Nat, placement: List<bytes_level_plan::RoutinePlan>, fast: OcFast) → List<Nat> {
    shared(λ (name: Nat) => (nat_map_get(fast.scan.labels, name)).unwrap_or(0), λ lbls =>
    shared(lbls(1), λ entry_off =>
    shared(fast.scan.total, λ total_len =>
    shared(oc_start_lands_fast(total_len, entry_off, oc_budget()), λ lands =>
    match (1).leb(nr) && (rooms(0) + 8).leb(oc_budget()) && lands {
        False => [4, rooms(0) + 8, oc_bool(lands), 1],
        True => {
            let layout = [nr, total_len, oc_bool(cyclic), rooms(0)] ++ oc_labels_fast(lbls, 0, nr);
            let kinds = oc_kinds_of(q);
            let params = oc_params_of(ds, fs);
            let start_bs = oc_start_bytes_fast(total_len, entry_off, oc_budget());
            let bytes = oc_bytes_fast(fast.items, lbls, 0, start_bs).map(λ (b: BitVec(8)) => b.toNat());
            let places = bytes_level_shared_plan::place_codes(fast.ps);
            let plans_read = owned_plans::plans_numbers(plans);
            let tail: List<Nat> = match oc_certify() {
                False => Nil,
                True => {
                    let routines = oc_routines_of(q.routines);
                    let emits = oc_emits_of(fast.emitted);
                    let parts_out = oc_parts_from(nr, cyclic, guards, rooms, q.routines, fast.emitted, 0, fast.ps, init_names);
                    let callees_out = q.routines.foldr(λ (r: bytes_level::Routine) (acc: List<Nat>) =>
                        shared(r.body.callees(), λ cs => Cons(cs.len(), cs) ++ acc), Nil);
                    let frames_out = q.routines.map(λ (r: bytes_level::Routine) => r.frame(r.slot_cap(), 6));
                    let actual = bytes_level_shared_plan::placement_frames(q.routines, placement);
                    let cyc_tail: List<Nat> = match cyclic {
                        False => Nil,
                        True => shared(Start.stopped_at(nr + 1), λ sp =>
                            shared(asm_lens(sp), λ sls =>
                            oc_pack(Cons(sls.len(), sls ++ sp.numbers()),
                                oc_pack(guards.foldr(λ (gs: List<Nat>) (acc: List<Nat>) => Cons(gs.len(), gs) ++ acc, Nil),
                                    oc_pack(room_list, Nil))))),
                    };
                    shared(oc_replay_pack(placed, plans), λ rp =>
                    oc_pack(routines, oc_pack(rp.inputs, oc_pack(rp.preps, oc_pack(rp.mids, oc_pack(rp.post1s, oc_pack(rp.post2s, oc_pack(rp.post2_starts, oc_pack(rp.post_as, oc_pack(rp.steps, oc_pack(emits, oc_pack(parts_out, oc_pack(callees_out, oc_pack(frames_out, oc_pack(actual, cyc_tail)))))))))))))))
                },
            };
            Cons(0, Cons(0, oc_pack(layout, oc_pack(kinds, oc_pack(params, oc_pack(bytes, oc_pack(places, oc_pack(plans_read, tail))))))))
        },
    }))))
}

fn oc_bundle() → List<Nat> {
    shared(oc_ds(), λ ds =>
    shared(oc_fs(), λ fs =>
    shared(owned::place_program(ds, fs), λ r_opt =>
    shared(oc_plans_of(r_opt), λ plans =>
    match owned_plans::placed_replayed(r_opt, oc_merge(), plans) {
        None => Cons(1, oc_place_report(ds, fs)),
        Some(q) => match q.allocates() {
            True => match q.plan() {
                None => Cons(2, q.plan_fail() ++ oc_arities(q.routines)),
                Some(ps) =>
                    shared(program_guards(q.routines), λ guards =>
                    shared(room_table(rooms_rounds(q.routines, guards, q.routines.len() + 1)), λ rooms =>
                    shared(any_guard(guards), λ cyclic =>
                    match oc_lower_started(q, ps) {
                        None => match oc_lower(q, ps) {
                            None => [3, oc_bool(rooms_settled(q.routines, guards, rooms)), 1],
                            Some(prog) => match start_fits(q, prog, 0, oc_budget()) {
                                False => [4, rooms(0) + 8, oc_bool(start_lands(prog, 0, oc_budget())), oc_bool(prog.no_holes())],
                                True => [3, oc_bool(rooms_settled(q.routines, guards, rooms)), 1],
                            },
                        },
                        Some(started) => {
                            let nr = q.routines.len();
                            let layout = [nr, prog_len(started.program), oc_bool(cyclic), rooms(0)] ++ oc_labels(started.program, 0, nr);
                            let kinds = oc_kinds_of(q);
                            let params = oc_params_of(ds, fs);
                            let bytes = assemble(no_fills(), started.program, started.start).map(λ (b: BitVec(8)) => b.toNat());
                            let places = bytes_level_shared_plan::place_codes(ps);
                            let plans_read = owned_plans::plans_numbers(plans);
                            let tail: List<Nat> = match oc_certify() {
                                False => Nil,
                                True => shared(asm_lens(started.program), λ sls =>
                                    oc_pack(oc_routines_of(q.routines),
                                        oc_pack(Cons(sls.len(), sls ++ started.program.numbers()), Nil))),
                            };
                            Cons(0, Cons(1, oc_pack(layout, oc_pack(kinds, oc_pack(params, oc_pack(bytes, oc_pack(places, oc_pack(plans_read, tail))))))))
                        },
                    }))),
            },
            False => shared(oc_guards(q.routines), λ guards => match oc_plan_parts(q, guards) {
                None => Cons(2, q.plan_fail() ++ oc_arities(q.routines)),
                Some(parts) =>
                    shared(q.routines.len(), λ nr =>
                    shared(any_guard(guards), λ cyclic =>
                    shared(oc_rooms_rounds(q.routines, guards, nr + 1), λ room_list =>
                    shared(room_table(room_list), λ rooms =>
                    shared(rooms_settled(q.routines, guards, rooms), λ settled =>
                    match settled && q.valid() {
                        False => [3, oc_bool(settled), 0],
                        True =>
                            shared(match cyclic as λ _ => Nat { False => nr, True => nr + 1 }, λ init_names =>
                            match oc_emit_fast(q, nr, cyclic, guards, rooms, placed_parts(parts, Nil, 0), init_names) {
                                None => [3, oc_bool(settled), 0],
                                Some(near) =>
                                    shared(short_pairs(near.prog, nr, init_names), λ pairs =>
                                    match pairs.is_empty() {
                                        True => match near.ok { True => oc_finish_fast(r_opt, ds, fs, q, plans, nr, cyclic, guards, rooms, room_list, init_names, parts, near), False => [3, oc_bool(settled), 0] },
                                        False => match oc_emit_fast(q, nr, cyclic, guards, rooms, placed_parts(parts, pairs, 0), init_names) {
                                            Some(sh) => match sh.ok {
                                                True => oc_finish_fast(r_opt, ds, fs, q, plans, nr, cyclic, guards, rooms, room_list, init_names, parts, sh),
                                                False => match near.ok { True => oc_finish_fast(r_opt, ds, fs, q, plans, nr, cyclic, guards, rooms, room_list, init_names, parts, near), False => [3, oc_bool(settled), 0] },
                                            },
                                            None => match near.ok { True => oc_finish_fast(r_opt, ds, fs, q, plans, nr, cyclic, guards, rooms, room_list, init_names, parts, near), False => [3, oc_bool(settled), 0] },
                                        },
                                    }),
                            }),
                    }))))),
            }),
        },
    }))))
}
"#);
        text.replace("PART_LIMIT", &staged::PART.to_string()).replace("REPLAY_LIMIT", &staged::REPLAY_LIMIT.to_string())
    }

    /// The certificate: what the bytes are, and the lowering's theorems at
    /// them.
    fn certificate(&self, p: &str, lowered: &Lowered, signature: &str, recheck: &str,
        adapter: Option<&image::SysvPrefix<'_>>, pin: Option<(&str, bool)>) -> Result<String, String> {
        let bytes = &lowered.bytes;
        let program_len = lowered.program_len;
        let boundary = if adapter.is_some() {
            format!("// `{p}_sysv_entry` covers the public System V symbol under its argument and stack premises.")
        } else {
            "// Any System V shim is outside the proof.".to_string()
        };
        if self.allocates { return self.arena_certificate(p, bytes, program_len, signature, recheck); }
        let budget = self.budget;
        let pres = if self.pres.is_some() { format!("// - `{p}_pres_total`: that precondition (`spec_pres`) holds at every argument list coded\n\
//   at the signature whose sequences' lengths fit a word (`SpecTotal`, spec_closed.hthr): a\n\
//   Rust caller's words and slices meet it by type. The source's own theorem, restated.\n") } else { String::new() };
        let mut text = format!("// Certificate for `owned fn` {signature}, written by `heather compile-owned`\n\
// (crates/cli/src/owned.rs) and checked by the kernel before its outputs were written.\n\
//\n\
// - `{p}_placed`: the function's program places to a program that replays at the\n\
//   optimizer's plan `{p}_plans()` (the search's, written out: an untrusted claim the\n\
//   replay checks node by node) to `{p}_q()` (owned::place_program, owned_plans.hthr).\n\
// - `{p}_lowered`: `{p}_q()` lowers at its register plan `{p}_ps()` (the planner's, written\n\
//   out: an untrusted claim the lowering checks place by place) with its start code for a\n\
//   stack budget of {budget} bytes (`Program::lower_started`), and `{p}_lowers` without it.\n\
// - `{p}_bytes`: the program's and the start code's bytes are the literal written.\n\
// - `{p}_runs`: the whole process from the start code meets the program's meaning or\n\
//   stops spent (`lower_started_runs`, `Site::StartRuns`).\n\
// - `{p}_tracks`: every routine meets its meaning at its label, with room for its\n\
//   frame and the calls below it. Process startup has a separate stack budget.\n\
// - `{p}_end_to_end`: the composed `EndToEnd` (placement_seam.hthr) at these bytes, with no\n\
//   hypothesis on the program: at the level-2 specification `owned_spec` builds for it\n\
//   (owned_spec.hthr, spec_world.hthr: the data-carrying schema `spec_strs`, lawful and laid\n\
//   out for every schema; the world each function's meaning at the depth its recursion\n\
//   ends; that depth its measure; the checker's residuals its precondition). Entered with\n\
//   its room at inputs meeting that precondition, the code returns an answer lowering the\n\
//   reflected program's meaning, or stops spent out of room. It rests on `{p}_checks_spec`\n\
//   (the checker accepts every function, all measured unless one performs a world\n\
//   statement) and `{p}_placed_spec` (the program places and replays to `{p}_q()` at\n\
//   that schema too), both by computation, and on the replayed program running as the\n\
//   placed one (owned_optimized.hthr). Loops are inlined\n\
//   into their callers' routines (`Callee::Inline`); an entry that is itself a loop is\n\
//   called by `owned::loop_entry` (`owned::program_fns`), whose program this states.\n\
{pres}//\n\
// Outside the proof are the ELF headers, argument prelude and `--report` harness.\n\
{boundary}\n\
//\n\
// Recheck: heather check {recheck} <this file>\n");
        let staging = self.staging.as_ref().ok_or("the certificate is written after the probe's reads")?;
        text.push_str(&format!("import {};\n", self.root));
        for module in IMPORTS.iter().chain(CERT_IMPORTS).chain(if adapter.is_some() { SYSV_IMPORTS } else { &[] }) {
            text.push_str(&format!("import {module};\n"));
        }
        text.push_str(&format!("\nfn {p}_ds() → List<owned::TypeDesc> {{ {} }}\nfn {p}_fs() → List<body::Func> {{ {} }}\nfn {p}_pf() → List<body::Func> {{ owned::program_fns({p}_fs()) }}\n", self.schema, self.program));
        if self.plans.is_none() { return Err("the certificate is written after the probe's reads".into()); }
        if staging.compact_placement() {
            text.push_str(&self.plans_def(p));
        } else {
            text.push_str(&format!("fn {p}_merge() → Bool {{ {} }}\n", if self.optimize { "True" } else { "False" }));
        }
        let public = adapter.and_then(|a| a.placed_rooms());
        text.push_str(&staged::state(p, staging, bytes, program_len, self.budget, public)?);
        // The placed table tightens the public call without changing
        // the conservative standalone start or the guarded stop rule.
        let site = format!("Site<M>(fetch, data, {p}_started().program, last, origin)");
        let machine = "fetch, data, last, origin, stack, top, spans, blocks";
        let (tracks, tracks_proof, room_opts) = if public.is_some() {
            (
                format!("SysvTracks<M>({p}_q(), {site}, stack, top, spans, blocks, {p}_entry_rooms, constant_rooms({p}_entry_rooms))"),
                format!("rewrite({p}_acyclic(), placed_tracks<M>({p}_q(), {p}_ps(), {site}, {p}_entry_rooms, {p}_checked_placement(), stack, top, spans, blocks))"),
                format!(", rooms := {p}_entry_rooms, depth := constant_rooms({p}_entry_rooms)"),
            )
        } else {
            (
                format!("LowerProgramSpends<M>({p}_q(), {p}_started().program, {machine})"),
                format!("lower_program_tracks<M>({p}_q(), {p}_ps(), {p}_started().program, {p}_lowers(), {machine})"),
                String::new(),
            )
        };
        let n = staging.routines.len();
        text.push_str(&format!(r#"
theorem {p}_runs<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),
    spans: Spans, blocks: Blocks):
    Site<M>(fetch, data, {p}_started().program, {p}_started().start ++ last, origin).StartRuns(stack, spans, blocks.Lent(spans),
        stop_rooms({p}_q().routines), program_peak({p}_q(), blocks), {p}_q().routines.len(), program_meaning({p}_q(), blocks), 0, {p}_budget()) {{
    lower_started_runs<M>({p}_q(), {p}_ps(), 0, {p}_budget(), {p}_started(), {p}_lowered(), fetch, data, last, origin, stack, spans, blocks)
}}

theorem {p}_tracks<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),
    top: Nat, spans: Spans, blocks: Blocks): {tracks} {{
    {tracks_proof}
}}
"#));
        if staging.compact_placement() {
            text.push_str(&format!(r#"
theorem {p}_checks_spec(): spec_checks_below(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), {p}_pf().len()) = True {{ refl }}

theorem {p}_placed_spec(): owned_plans::placed_replayed(place(spec_tys({p}_ds()), spec_strs({p}_ds()), λ _ => False, {p}_pf()), {p}_merge(), {p}_plans()) = Some({p}_q()) {{ refl }}
"#));
        } else {
            text.push_str(&format!("\ntheorem {p}_cks_0(): spec_checks_below(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), 0) = True {{ refl }}\n"));
            for k in 0..n {
                text.push_str(&format!("theorem {p}_ck_{k}(): spec_check_one(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), {k}) = True {{ refl }}\n"));
                text.push_str(&format!("theorem {p}_cks_{}(): spec_checks_below(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), {}) = True {{\n    spec_checks_below_succ(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), {k}, {p}_cks_{k}(), {p}_ck_{k}())\n}}\n", k + 1, k + 1));
            }
            text.push_str(&format!("theorem {p}_checks_spec(): spec_checks_below(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), {p}_pf().len()) = True {{ {p}_cks_{n}() }}\n"));
            let opts_all = format!("passes := {p}_passes(), patches := {p}_patches(), table := {p}_rules()");
            text.push_str(&format!("\nfn {p}_spec_cx() → PCx(spec_tys({p}_ds())) {{ place_cx(spec_tys({p}_ds()), spec_strs({p}_ds()), λ _ => False, {p}_pf()) }}\n"));
            staging.placement_proofs(&mut text, p, true);
            text.push_str(&format!("theorem {p}_spec_place_all_{n}(): PlaceReplayAll(spec_tys({p}_ds()), {p}_spec_cx(), {p}_merge(), {p}_pf().drop({n}), {p}_plans().drop({n}), {p}_rs_{n}(), {opts_all}) {{\n    place_replay_tail_nil(spec_tys({p}_ds()), {p}_spec_cx(), {p}_merge(), {p}_pf(), {p}_plans(), {n}, refl, refl, {opts_all})\n}}\n"));
            for k in (0..n).rev() {
                text.push_str(&format!("theorem {p}_spec_place_all_{k}(): PlaceReplayAll(spec_tys({p}_ds()), {p}_spec_cx(), {p}_merge(), {p}_pf().drop({k}), {p}_plans().drop({k}), {p}_rs_{k}(), {opts_all}) {{\n    place_replay_tail_step(spec_tys({p}_ds()), {p}_spec_cx(), {p}_merge(), {p}_pf(), {p}_plans(), {k}, {p}_r{k}(), {p}_rs_{}(), refl, refl, {p}_spec_place_one_{k}(), {p}_spec_place_all_{}(), {opts_all})\n}}\n", k + 1, k + 1));
            }
            text.push_str(&format!("theorem {p}_placed_spec(): owned_plans::placed_replayed(place(spec_tys({p}_ds()), spec_strs({p}_ds()), λ _ => False, {p}_pf()), {p}_merge(), {p}_plans(), {opts_all}) = Some({p}_q()) {{\n    placed_replayed_of_all(spec_tys({p}_ds()), spec_strs({p}_ds()), λ _ => False, {p}_merge(), {p}_pf(), {p}_plans(), {p}_rs_0(), {p}_spec_place_all_0(), {opts_all})\n}}\n"));
        }
        let end_opts = if staging.compact_placement() {
            String::new()
        } else {
            format!(", passes := {p}_passes(), patches := {p}_patches(), table := {p}_rules()")
        };
        let checked = format!("{p}_ds(), {p}_pf(), {p}_checks_spec(), {p}_merge(), {p}_plans(), {p}_q(), {p}_placed_spec()");
        let end = if public.is_some() {
            format!("owned_end_to_end_tracked<M>({checked},
        {site}, stack, top, spans, blocks, {p}_entry_rooms, constant_rooms({p}_entry_rooms),
        {p}_tracks<M>({machine}){end_opts})")
        } else {
            format!("owned_end_to_end_replayed<M>({checked}, {p}_ps(), {p}_started().program, {p}_lowers(),
        {machine}{end_opts})")
        };
        text.push_str(&format!(r#"
theorem {p}_end_to_end<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),
    top: Nat, spans: Spans, blocks: Blocks):
    EndToEnd<M>(spec_tys({p}_ds()), spec_prog(spec_tys({p}_ds()), spec_strs({p}_ds()), {p}_pf(), spec_dflt({p}_ds()), spec_quiet({p}_pf())), {p}_q(),
        {site}, stack, top, spans, blocks{room_opts}) {{
    {end}
}}
"#));
        entry::emit(&mut text, p, adapter, pin, &room_opts);
        if let Some(name) = &self.pres {
            text.push_str(&format!("\ntheorem {p}_pres_total(): SpecTotal(spec_tys({p}_ds()), spec_strs({p}_ds()), {p}_pf(), spec_dflt({p}_ds())) {{ {name}() }}\n"));
        }
        Ok(text)
    }
}

impl Defs<'_> {
    /// The certificate of an allocating function: lowered at the arena
    /// (`Program::lower_started_arena`), checked whole by computation (an
    /// allocating program is small: no staging), and the arena's theorems
    /// at its bytes.
    fn arena_certificate(&self, p: &str, bytes: &[u8], program_len: usize, signature: &str, recheck: &str) -> Result<String, String> {
        let Defs { budget, arena: (head, end), .. } = self;
        let places = self.places.as_deref().unwrap_or_default();
        let arena_staging = self.arena_staging.as_ref().ok_or("the arena certificate is written after the probe's reads")?;
        let mut text = format!("// Certificate for `owned fn` {signature}, written by `heather compile-owned`\n\
// (crates/cli/src/owned.rs) and checked by the kernel before its outputs were written.\n\
// The function allocates: its fresh blocks are bumped out of the arena whose bump word\n\
// is at {head} and whose end is {end} (`{p}_code`, the ELF's arena segment).\n\
//\n\
// - `{p}_placed`: the function's program places and replays at the optimizer's plan\n\
//   `{p}_plans()` to the literal `{p}_q()`.\n\
// - `{p}_lowered`: `{p}_q()` lowers at its register plan `{p}_ps()` and the arena, with its\n\
//   start code for a stack budget of {budget} bytes (`Program::lower_started_arena`), and\n\
//   `{p}_lowers` without the start.\n\
// - `{p}_bytes`: the program's and the start code's bytes are the literal written.\n\
// - `{p}_runs`: the whole process from the start code, where the spans' arena is the\n\
//   code's and the run is done at a heap the arena's prophecy holds of, exits with the\n\
//   answer's word or stops spent (`lower_started_arena_runs`, `Site::StartRunsDone`).\n\
// - `{p}_tracks`: every routine meets its meaning so at its label (`lower_arena_tracks`).\n\
// - `{p}_end_to_end`: the composed statement with an arena (`EndToEndArena`,\n\
//   placement_seam.hthr) at these bytes, with no hypothesis on the program: at the\n\
//   level-2 specification `owned_spec` builds for it, where the spans' arena is the\n\
//   code's, entered with its room at inputs meeting that precondition, the code's\n\
//   answer lowers the reflected program's meaning and is the placed program's, and where\n\
//   the spans' arena lays out that answer's heap (its prophecy, chosen from that heap:\n\
//   `Spans::prophesy`) the code returns it, or stops spent. It rests on\n\
//   `{p}_checks_spec` and `{p}_placed_spec` (the program places and replays to `{p}_q()`\n\
//   at that schema too), both by computation (`owned_end_to_end_arena`).\n\
//\n\
// Outside the proof: the ELF's headers, its arena segment (the bump word holding the\n\
// arena's start, the rest zero filled: `Injected`'s arena clause), and its argument prelude.\n\
//\n\
// Recheck: heather check {recheck} <this file>\n");
        text.push_str(&format!("import {};\n", self.root));
        for module in IMPORTS.iter().chain(CERT_IMPORTS).chain(&["bytes_level_alloc"]) { text.push_str(&format!("import {module};\n")); }
        let (schema, program) = (&self.schema, &self.program);
        let plans = self.plans_def(p);
        let head_bv = u64_bv_expr(*head);
        let end_bv = u64_bv_expr(*end);
        text.push_str(&format!(r#"
fn {p}_ds() → List<owned::TypeDesc> {{ {schema} }}
fn {p}_fs() → List<body::Func> {{ {program} }}
{plans}fn {p}_ps() → List<function_ir_lower::Place> {{ [{places}] }}
fn {p}_budget() → Nat {{ {budget} }}
fn {p}_code() → ArenaCode {{ ArenaCode({head_bv}, {end_bv}) }}
"#));
        text.push_str(&staged::arena_state(p, arena_staging, bytes, program_len)?);
        text.push_str(&format!(r#"
theorem {p}_runs<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),
    spans: Spans, blocks: Blocks, has: ArenaHas(spans, {p}_code())):
    Site<M>(fetch, data, {p}_started().program, {p}_started().start ++ last, origin).StartRunsDone(stack, spans, blocks.Lent(spans),
        {p}_q().routines.len(), program_meaning({p}_q(), blocks), 0, {p}_budget()) {{
    lower_started_arena_runs<M>({p}_q(), {p}_code(), {p}_ps(), 0, {p}_budget(), {p}_started(), {p}_lowered(), fetch, data, last, origin, stack, spans,
        blocks, has)
}}

theorem {p}_tracks<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),
    top: Nat, spans: Spans, blocks: Blocks): LowerArenaTracks<M>({p}_q(), {p}_started().program, fetch, data, last, origin, stack, top, spans, blocks,
        {p}_code()) {{
    lower_arena_tracks<M>({p}_q(), {p}_code(), {p}_ps(), {p}_started().program, {p}_lowers(), fetch, data, last, origin, stack, top, spans, blocks)
}}

fn {p}_pf() → List<body::Func> {{ owned::program_fns({p}_fs()) }}

theorem {p}_checks_spec(): spec_checks_below(spec_tys({p}_ds()), spec_strs({p}_ds()), funcs_at({p}_pf()), spec_quiet({p}_pf()), {p}_pf().len()) = True {{ refl }}

theorem {p}_placed_spec(): owned_plans::placed_replayed(place(spec_tys({p}_ds()), spec_strs({p}_ds()), λ _ => False, {p}_pf()), {p}_merge(), {p}_plans()) = Some({p}_q()) {{ refl }}

theorem {p}_end_to_end<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, last: List<BitVec(8)>, origin: BitVec(64), stack: Stack<M>(fetch, data),
    top: Nat, spans: Spans, blocks: Blocks):
    EndToEndArena<M>(spec_tys({p}_ds()), spec_prog(spec_tys({p}_ds()), spec_strs({p}_ds()), {p}_pf(), spec_dflt({p}_ds()), spec_quiet({p}_pf())), {p}_q(),
        Site<M>(fetch, data, {p}_started().program, last, origin), stack, top, spans, blocks, {p}_code()) {{
    owned_end_to_end_arena<M>({p}_ds(), {p}_pf(), {p}_checks_spec(), {p}_merge(), {p}_plans(), {p}_q(), {p}_placed_spec(), {p}_code(), {p}_ps(),
        {p}_started().program, {p}_lowers(), fetch, data, last, origin, stack, top, spans, blocks)
}}
"#));
        Ok(text)
    }
}

/// The probe's optimizer plan (`oc_plans_read`, owned_plans::plans_numbers)
/// as structured per-routine literals for the certificate.
fn plans_literal(codes: &[u64]) -> Result<Vec<staged::RoutinePlanLit>, String> {
    fn instance(next: &mut impl FnMut() -> Result<u64, String>) -> Result<String, String> {
        let k = next()?;
        let n = next()?;
        let args = (0..n).map(|_| next().map(|a| a.to_string())).collect::<Result<Vec<_>, String>>()?;
        Ok(format!("{k}, [{}]", args.join(", ")))
    }

    fn inferences(next: &mut impl FnMut() -> Result<u64, String>) -> Result<String, String> {
        let mut steps = Vec::new();
        for _ in 0..next()? {
            steps.push(format!("bytes_level_replay::Inference({})", instance(next)?));
        }
        Ok(format!("[{}]", steps.join(", ")))
    }
    let bad = || format!("the optimizer's plan does not read back at {codes:?} (a defect of `compile-owned`)");
    let mut it = codes.iter().copied();
    let mut next = || it.next().ok_or_else(bad);
    let mut plans = Vec::new();
    let mut first = next();
    while let Ok(live) = first {
        let live = match live {
            0 => "Live::All".to_string(),
            1 => {
                let n = next()?;
                let views = (0..n).map(|_| Ok(format!("View({}, {})", next()?, next()?))).collect::<Result<Vec<_>, String>>()?;
                format!("Live::Only([{}])", views.join(", "))
            }
            2 => {
                enum Vt { Empty, Node(Vec<u64>, Box<Vt>, Box<Vt>) }
                fn put(t: &mut Vt, id: u64, w: u64) {
                    if let Vt::Empty = t {
                        *t = Vt::Node(Vec::new(), Box::new(Vt::Empty), Box::new(Vt::Empty));
                    }
                    let Vt::Node(widths, odd, even) = t else { unreachable!() };
                    if id == 0 {
                        widths.insert(0, w);
                    } else {
                        let k = id - 1;
                        if k & 1 == 0 { put(odd, k >> 1, w); } else { put(even, k >> 1, w); }
                    }
                }
                fn fmt_vt(t: &Vt) -> String {
                    match t {
                        Vt::Empty => "ViewTable::Empty".to_string(),
                        Vt::Node(ws, odd, even) => format!(
                            "ViewTable::Node([{}], {}, {})",
                            ws.iter().map(u64::to_string).collect::<Vec<_>>().join(", "),
                            fmt_vt(odd),
                            fmt_vt(even),
                        ),
                    }
                }
                let n = next()?;
                let mut pairs = Vec::with_capacity(n as usize);
                for _ in 0..n { pairs.push((next()?, next()?)); }
                let mut vt = Vt::Empty;
                for &(w, id) in pairs.iter().rev() { put(&mut vt, id, w); }
                format!("Live::Table({})", fmt_vt(&vt))
            }
            _ => return Err(bad()),
        };
        let leaves = next()?;
        let mut ls = Vec::new();
        for _ in 0..leaves {
            let edits = next()?;
            let mut es = Vec::new();
            for _ in 0..edits {
                es.push(match next()? {
                    0 => "Edit::Keep".to_string(),
                    1 => "Edit::Drop".to_string(),
                    2 => format!("Edit::Rule({})", instance(&mut next)?),
                    3 => format!("Edit::Forward({})", next()?),
                    4 => "Edit::DropStore".to_string(),
                    5 => "Edit::Fold".to_string(),
                    6 => "Edit::Prune".to_string(),
                    7 => format!("Edit::Reuse({})", next()?),
                    8 => {
                        let rewrite = instance(&mut next)?;
                        format!("Edit::Using({}, {rewrite})", inferences(&mut next)?)
                    }
                    9 => {
                        let bit = match next()? { 0 => "False", 1 => "True", _ => return Err(bad()) };
                        format!("Edit::PruneBy(bytes_level_replay::Decision({bit}, {}))", inferences(&mut next)?)
                    }
                    _ => return Err(bad()),
                });
            }
            ls.push(format!("[{}]", es.join(", ")));
        }
        plans.push(staged::RoutinePlanLit { live, leaves: ls });
        first = next();
    }
    Ok(plans)
}

fn decode_pnames(codes: &[u64]) -> Option<Vec<String>> {
    if codes.is_empty() {
        return None;
    }
    let mut out = Vec::new();
    let mut cur = Vec::new();
    for &c in codes {
        if c == 0 {
            out.push(String::from_utf8(std::mem::take(&mut cur)).ok()?);
        } else {
            cur.push(u8::try_from(c).ok()?);
        }
    }
    out.push(String::from_utf8(cur).ok()?);
    Some(out)
}

fn lowered_of(layout: &[u64], kinds: &[u64], shapes: &[u64], bytes: Vec<u64>, budget: u64, names: &Option<Vec<String>>)
    -> Result<(Lowered, Vec<Param>, Vec<Layout>), String> {
    let defect = |what: &str| format!("the lowering's {what} did not read back (a defect of `compile-owned`)");
    let [routines, program_len, guarded, room, ref labels @ ..] = layout[..] else { return Err(defect("layout")) };
    if labels.len() != routines as usize || routines == 0 { return Err(defect("labels")); }
    if guarded > 1 { return Err(defect("guard")); }
    let bytes = bytes.into_iter().map(|b| u8::try_from(b).map_err(|_| defect("bytes"))).collect::<Result<Vec<u8>, _>>()?;
    let mut k = kinds.iter().copied();
    let take_kinds = |k: &mut dyn Iterator<Item = u64>| -> Option<Vec<bool>> {
        let n = k.next()?;
        (0..n).map(|_| match k.next()? { 0 => Some(false), 1 => Some(true), _ => None }).collect()
    };
    let parameters = take_kinds(&mut k).ok_or_else(|| defect("entry"))?;
    let results = take_kinds(&mut k).ok_or_else(|| defect("entry"))?;
    if k.next().is_some() { return Err(defect("entry")); }

    let mut s = shapes.iter().copied();
    let code = |s: &mut dyn Iterator<Item = u64>| -> Result<Layout, String> {
        let size = |v: u64| u8::try_from(v).map_err(|_| defect("parameters"));
        match s.next() {
            Some(0) => Ok(Layout::Word(size(s.next().ok_or_else(|| defect("parameters"))?)?)),
            Some(1) => Ok(Layout::Seq(image::SeqElem::Word(size(s.next().ok_or_else(|| defect("parameters"))?)?))),
            Some(2) => {
                let n = s.next().ok_or_else(|| defect("parameters"))?;
                Ok(Layout::Record((0..n).map(|_| s.next().ok_or_else(|| defect("parameters")).and_then(size)).collect::<Result<_, _>>()?))
            }
            Some(4) => {
                let n = s.next().ok_or_else(|| defect("parameters"))?;
                Ok(Layout::Seq(image::SeqElem::Record((0..n).map(|_| s.next().ok_or_else(|| defect("parameters")).and_then(size)).collect::<Result<_, _>>()?)))
            }
            _ => Err(defect("parameters")),
        }
    };
    let count = s.next().ok_or_else(|| defect("parameters"))?;
    let mut params = Vec::new();
    for i in 0..count as usize {
        let mode = match s.next() { Some(0) => Mode::Take, Some(1) => Mode::Read, Some(2) => Mode::Write, _ => return Err(defect("parameters")) };
        let layout = code(&mut s)?;
        let name = names.as_ref().and_then(|ns| ns.get(i).cloned()).unwrap_or_else(|| format!("p{}", i + 1));
        params.push(Param { name, layout, mode });
    }
    let count = s.next().ok_or_else(|| defect("results"))?;
    let result_layouts = (0..count).map(|_| code(&mut s)).collect::<Result<Vec<_>, _>>()?;
    if s.next().is_some() { return Err(defect("results")); }
    let flat = params.iter().flat_map(|p| p.layout.kinds());
    if !flat.eq(&parameters) {
        return Err(format!("the placed entry takes {} words, which are not its source's parameters' (a defect of `compile-owned` or of placement)", parameters.len()));
    }
    if parameters.len() > image::MAX_WORDS {
        return Err(format!("the entry takes {} words, which exceeds the private frame limit of {} input words", parameters.len(), image::MAX_WORDS));
    }
    let mut_word_count = params.iter().filter(|p| p.mode == Mode::Write && matches!(p.layout, Layout::Word(_))).count();
    // The ABI appends scalar write-backs after the source results. A
    // reference and a scalar have equal width but different loan obligations.
    let returned = result_layouts.iter().flat_map(|r| r.kinds().iter().copied())
        .chain(std::iter::repeat_n(false, mut_word_count));
    if !returned.eq(results.iter().copied()) {
        return Err(format!("the placed entry answers {} words, which are not its source's results and `&mut` words (a defect of `compile-owned` or of placement)", results.len()));
    }
    let labels: Vec<usize> = labels.iter().map(|&l| l as usize).collect();
    let program_len = program_len as usize;
    if program_len > bytes.len() || labels[0] >= program_len.max(1) { return Err(defect("layout")); }
    Ok((Lowered { bytes, program_len, labels, parameters, results, budget, guarded: guarded == 1, room }, params, result_layouts))
}

/// A stage's refusal, said.
fn refusal(function: &str, stage: &[u64], names: &Option<Vec<String>>, budget: u64) -> String {
    let head = format!("`owned fn {function}` cannot be compiled to native code");
    match stage {
        [1, rest @ ..] => match place_report(rest, names) {
            Some(said) => format!("{head}: placement (`owned::place_program`) refused it: {said}"),
            None => format!("{head}: placement (`owned::place_program`) refused it, and its report did not read back (a defect of `compile-owned`)"),
        },
        [2, _, arities @ ..] if arities.iter().any(|&n| n > image::MAX_WORDS as u64) => {
            let (wide, words) = arities.iter().enumerate().find(|(_, n)| **n > image::MAX_WORDS as u64).unwrap();
            format!("{head}: {} takes {words} words, exceeding the {} input words that fit in registers and private frame slots; {}",
                routine_name(wide as u64), image::MAX_WORDS, if wide == 0 { "pass fewer parameters (a sequence is two words: its address and length)" } else {
                    "a loop takes the function's words and its own, so the function must leave it room: pass fewer parameters (a sequence is two words), or carry less state through the loop" })
        }
        [2, routine, ..] => format!("{head}: the register plan (`Program::plan`, bytes_level_plan.hthr) found no registers for {} (routine {routine}); the planner is untrusted and partial: a plan it cannot find is a gap in it, not in the lowering",
            routine_name(*routine)),
        [2] => format!("{head}: the register plan (`Program::plan`) refused it"),
        [3, 0, 1, ..] => format!("{head}: the lowering (`Program::lower`) refused it: it allocates (`List::replicate` makes a fresh buffer), and the x86 lowering does not place an allocation yet (issues/owned-io-fresh-buffers.md, Stage 5)"),
        [3, settled, ..] => if *settled == 0 {
            format!("{head}: the lowering (`Program::lower`) refused it: its table of stack room by routine does not settle")
        } else {
            format!("{head}: the lowering (`Program::lower`) refused the register plan (a plan `Program::plan` should not give: a defect of the planner)")
        },
        [4, need, lands, holes, ..] => if *need > budget {
            format!("{head}: the entry needs {need} bytes of stack (its frames, calls and return address) and the budget is {budget}: raise --stack to at least {need}")
        } else {
            format!("{head}: the start code does not fit (its call lands: {}, the code has no holes: {})", *lands == 1, *holes == 1)
        },
        _ => format!("{head}: the pipeline's verdict did not read back (a defect of `compile-owned`)"),
    }
}

fn routine_name(k: u64) -> String { if k == 0 { "the function itself".into() } else { format!("its function {k}: a loop or a callee") } }

/// Placement's refusal said (`oc_place_report`): where its walk refused
/// (`place_diag`'s frames, lib/lang/ownership/place_diag.hthr), then the
/// first construct outside the fragment `place` covers where `place_why`
/// found one.
fn place_report(numbers: &[u64], names: &Option<Vec<String>>) -> Option<String> {
    let (&nwhy, rest) = numbers.split_first()?;
    let why = rest.get(..nwhy as usize)?;
    let rest = &rest[nwhy as usize..];
    let (&nkinds, rest) = rest.split_first()?;
    let kinds = rest.get(..nkinds as usize)?;
    let frames = &rest[nkinds as usize..];
    if frames.is_empty() || frames.len() % 6 != 0 { return None; }
    let function = |f: u64| match kinds.get(f as usize) {
        Some(0) => "the function itself".to_string(),
        Some(1) => format!("function {f} (one of its loops)"),
        _ => format!("function {f} (an `owned fn` it calls)"),
    };
    let said: Vec<String> = frames.chunks(6).map(|fr| {
        let [f, at, reason, a, b, c] = fr[..] else { unreachable!() };
        format!("in {}, at node {at}: {}", function(f), place_fault(reason, a, b, c, &function, f, names))
    }).collect();
    let mut out = said.join(";\n  then ");
    out.push_str("\n  (where: placement's own walk, `place_diag`, lib/lang/ownership/place_diag.hthr; nodes count each statement, `if` test and leaf of the function's body in order)");
    if let Some(hint) = place_why(why, names) {
        out.push_str(&format!("\n  outside the fragment placement covers: {hint}\n  (placement keeps the bytes level's fragment: fixed-width words and their arithmetic, sequences and records of words lent to read or write, views of parameters; docs/language/ownership-design.md §25)"));
    }
    Some(out)
}

/// One frame's refusal (`place_diag`'s reasons).
fn place_fault(reason: u64, a: u64, b: u64, c: u64, function: &dyn Fn(u64) -> String, f: u64, names: &Option<Vec<String>>) -> String {
    let kind = |k: u64| match k {
        1 => "an arithmetic statement", 2 => "a literal", 3 => "a read", 4 => "a write", 5 => "a write-back", 6 => "a length", 7 => "a view",
        8 => "a take", 9 => "an allocation", 10 => "a call", 11 => "a release", 13 => "a width conversion", 14 => "a table read", _ => "a world statement",
    };
    let param = |i: u64| match (f, names.as_ref().and_then(|ns| ns.get(i as usize))) {
        (0, Some(name)) => format!("parameter `{name}`"),
        _ => format!("parameter {}", i + 1),
    };
    match reason {
        1 if a == 10 => format!("a call of {}: {}", function(c), match b {
            1 => "a primitive, or past the program's functions".to_string(),
            2 => "its arguments do not fit its parameters (an argument unbound here, of another type, or an object taken)".into(),
            3 => "its results have no slots (a type with no layout at the bytes level)".into(),
            4 => "its written arguments have no slots".into(),
            5 => "it binds another count of values than its results and written words".into(),
            6 => "a loop nested deeper than placement inlines".into(),
            7 => "the loop is inlined there, and its own walk refused".into(),
            8 => "the loop's routine is not the shape inlining takes".into(),
            9 => "the loop's parameters, zeros or results are not the ids inlining takes (`inlines`)".into(),
            _ => "the loop's outputs do not route to the call's results (`outs_ok`)".into(),
        }),
        1 => format!("{} {}", kind(a), match b {
            1 => "reads a variable not bound here",
            3 => "whose words are not `u64`s or whose buffer is not a sequence of bytes",
            _ => "of a value with no layout or of the wrong type here (a `Nat` word, a sequence read or written whole, or a place whose steps are not laid out)",
        }),
        2 => "an `if`'s test: a word it compares is unbound or not a fixed-width word, or the two differ".into(),
        3 => format!("its answer: {}", match a { 1 => "a value unbound here", 2 => "the values are not of the function's answers' types", _ => "the answer is not copied out" }),
        4 => format!("its loop's next pass: {}", match a { 1 => "a value unbound here", 2 => "the values are not of the parameters' types", _ => "the next state is not copied in" }),
        5 => format!("an `if` arm's values: {}", match a { 1 => "no join to give them to", 2 => "a value unbound here", _ => "the second arm gives other types than the first" }),
        6 => format!("an `if`'s join: {}", match a { 1 => "an arm left no frame", 2 => "an arm left the other kind of frame", _ => "neither arm gave values" }),
        7 => "the walk ran out of fuel".into(),
        8 => format!("{} is not placed: only fixed-width words and objects lent to read or write are (not a `Nat`, nor an object taken by `move`)", param(a)),
        9 => format!("its slots: {}", match a {
            1 => "its parameters have none (a type with no layout at the bytes level, or a `Nat` word)", 2 => "its answers have none",
            3 => "a loop's zero results have none", 4 => "a loop's zero results are not words", 5 => "a loop's pass parameters have none",
            6 => "a loop's pass results have none", 7 => "a loop's next state has none", 8 => "a loop's outputs have none",
            _ => "the answer is not among the loop's outputs",
        }),
        _ => "`place` refused this function, and its walk found nothing it refused (a gap of `place_diag`)".into(),
    }
}

/// `place_why`'s answer (lib/lang/ownership/place_why.hthr), said.
fn place_why(why: &[u64], names: &Option<Vec<String>>) -> Option<String> {
    let [function, kind, a, b, c] = why[..] else { return None };
    let at = routine_name(function);
    let param = |i: u64| match (function, names.as_ref().and_then(|ns| ns.get(i as usize))) {
        (0, Some(name)) => format!("parameter `{name}`"),
        _ => format!("parameter {}", i + 1),
    };
    let width = |w: u64| if w == 0 { "`Nat`".to_string() } else { format!("{w}-bit") };
    Some(match kind {
        1 => format!("in {at}, {} {}", param(a), match b {
            1 => "is a `Nat`: a word of no fixed width has no register; use `u64`",
            2 => "is a word of a width other than 8, 16, 32 or 64 bits",
            3 => "has a type with no layout at the bytes level (only sequences of fixed-width words and records of them)",
            _ => "is a sequence or record taken by `move`: only lending (read or `&mut`) is placed",
        }),
        2 => format!("in {at}, result {} {}", a + 1, if b == 1 { "has a type with no layout at the bytes level" } else { "is a sequence or record made or moved out: only a view of a parameter is answered" }),
        3 => format!("in {at}, a loop carries a sequence or record in its state"),
        4 => format!("in {at}, statement {} {}", a + 1, match b {
            1 => format!("is {} arithmetic: a word of no fixed width has no register; use a fixed-width word", width(c)),
            2 => "is a `Nat` literal: a word of no fixed width has no register".into(),
            3 => "reads a whole sequence or record (a copy)".into(),
            4 => "writes a whole sequence or record (a copy)".into(),
            5 => format!("takes a length as a {} word: lengths are 64-bit", width(c)),
            6 => "takes a view of a word".into(),
            7 => "takes a part that is not a word".into(),
            8 => "makes a fresh sequence other than of bytes at a `u64` count (the one allocation placed)".into(),
            9 => format!("calls {}, a primitive or a function outside the fragment", routine_name(c)),
            10 => "steps through a place that is not laid out (an index that is not a word variable, or a part its type does not have)".into(),
            11 => format!("makes a value with no layout at the bytes level{}", if c == 0 { " (a `Nat`)" } else { "" }),
            13 => format!("converts a word to a {} word: placed widths are 8, 16, 32 and 64 bits", width(c)),
            14 => format!("reads a constant table indexed by {c} bits: placed tables take at most 64"),
            _ => "is outside the fragment".into(),
        }),
        _ => format!("in {at}, its body has a shape the walk does not follow"),
    })
}

/// The parameters' names, as the source spells them, best effort: the
/// text between `owned fn <name>(` and its closing parenthesis, split at
/// top-level commas.
fn source_params(src: &str, name: &str) -> Option<Vec<String>> {
    let needle = format!("owned fn {name}(");
    let at = src.match_indices(&needle).map(|(i, _)| i).find(|&i| i == 0 || src.as_bytes()[i - 1] == b'\n' || src.as_bytes()[i - 1] == b' ')? + needle.len();
    let mut depth = 0i32;
    let mut pieces = vec![String::new()];
    for c in src[at..].chars() {
        match c {
            '(' | '[' | '<' | '{' => depth += 1,
            ')' if depth == 0 => break,
            ')' | ']' | '>' | '}' => depth -= 1,
            ',' if depth == 0 => { pieces.push(String::new()); continue; }
            _ => {}
        }
        pieces.last_mut().unwrap().push(c);
    }
    // The world (`io::World`, `&mut io::World`) is erased from the program
    // (owned.hthr's `erase_world`), so it names no parameter here.
    let is_world = |piece: &str| {
        let ty = piece.split_once(':').map(|(_, t)| t.trim()).unwrap_or("");
        let ty = ty.strip_prefix("&mut ").unwrap_or(ty).trim();
        ty == "io::World" || ty == "World"
    };
    let names: Vec<String> = pieces.iter().filter(|piece| !is_world(piece)).map(|piece| {
        let piece = piece.trim();
        let piece = piece.strip_prefix("move ").or_else(|| piece.strip_prefix("mut ")).unwrap_or(piece);
        piece.split(':').next().unwrap_or("").trim().to_string()
    }).collect();
    (!names.iter().any(|n| n.is_empty() || !n.chars().all(|c| c.is_alphanumeric() || c == '_'))).then_some(names)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batch_validates_all_export_names_before_compiling() {
        let cwd = std::env::current_dir().unwrap();
        let parse = |args: &str| options_in(&cwd, &args.split_whitespace().map(String::from).collect::<Vec<_>>());
        let exports = parse("file.hthr f T::g --asm-dir .").unwrap();
        assert_eq!(exports.len(), 2);
        assert!(exports[0].asm.as_ref().unwrap().ends_with("f.s"));
        assert!(exports[1].asm.as_ref().unwrap().ends_with("T_g.s"));
        for bad in [
            "file.hthr f g --asm both.s",
            "file.hthr f f --asm-dir .",
            "file.hthr T::g T_g --asm-dir .",
            "file.hthr f ../escape --asm-dir .",
            "file.hthr f g --asm-dir . --symbol one",
            "file.hthr f g --asm-dir . --no-certify",
            "file.hthr f g --asm-dir . --run",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn parameter_names_are_read_off_the_source() {
        let src = "owned fn ident_end(text: List<u8>, n, start: u64) → u64 {\n}\nowned fn f(dst: &mut List<u64>, move xs: Map<u8, u8>) {}\n";
        assert_eq!(source_params(src, "ident_end"), Some(vec!["text".into(), "n".into(), "start".into()]));
        let io = "owned fn wc_c(w: &mut io::World, buf: &mut List<u8>) → u64 {\n}\n";
        assert_eq!(source_params(io, "wc_c"), Some(vec!["buf".into()]));
        assert_eq!(source_params(src, "f"), Some(vec!["dst".into(), "xs".into()]));
        assert_eq!(source_params(src, "end"), None);
    }

    #[test]
    fn cached_proof_flags_are_independent_and_must_be_complete() {
        let path = std::env::temp_dir().join(format!("heather-proof-flags-{}", std::process::id()));
        let mut answers = ElfAnswers::new_owned(Some(&path), [], "proof_flags", 4096);
        assert!(ProofFlags::read(&answers).is_none());
        for closed in [false, true] {
            answers.record("has_pres", vec![u64::from(closed)]);
            assert!(ProofFlags::read(&answers).is_none());
            for source in [SourceProof::Reflected, SourceProof::Pinned, SourceProof::PinnedWithPres] {
                answers.record("source_proof", vec![source as u64]);
                let flags = ProofFlags::read(&answers).unwrap();
                assert!(flags.source == source && flags.closed == closed);
            }
            answers.record("source_proof", vec![3]);
            assert!(ProofFlags::read(&answers).is_none());
        }
        answers.record("source_proof", vec![1]);
        answers.record("has_pres", vec![1, 1]);
        assert!(ProofFlags::read(&answers).is_none());
    }

    #[test]
    fn placed_results_track_references_and_mutable_write_backs() {
        // A mutable u64, returning a record address and a u64 sequence.
        let read = |kinds: &[u64]| lowered_of(&[1, 1, 0, 0, 0], kinds,
            &[1, 2, 0, 8, 2, 2, 2, 8, 8, 1, 8], vec![0xc3], 4096, &None);
        let (code, _, _) = read(&[1, 0, 4, 1, 1, 0, 0]).unwrap();
        assert_eq!(code.results, [true, true, false, false]);
        for bad in [[0, 1, 0, 0], [1, 0, 1, 0], [1, 1, 0, 1], [1, 1, 2, 0]] {
            let mut kinds = vec![1, 0, 4];
            kinds.extend(bad);
            assert!(read(&kinds).is_err(), "{kinds:?}");
        }
        assert!(read(&[1, 0, 4, 1, 1, 0, 0, 0]).is_err());
        assert!(lowered_of(&[1, 1, 2, 0, 0], &[0, 0], &[0, 0], vec![0xc3], 4096, &None).is_err());
    }

    #[test]
    fn placement_refusals_name_the_construct() {
        let names = Some(vec!["xs".to_string(), "n".to_string()]);
        // `[1, why.., kinds.., frames..]`: place_why's guess, each function's
        // kind, then place_diag's frames (here a refusal followed into a loop).
        let said = refusal("f", &[1, 5, 1, 4, 1, 1, 0, 2, 0, 1, 0, 3, 1, 10, 7, 1, 1, 2, 1, 2, 2, 0], &names, 4096);
        assert!(said.contains("in the function itself, at node 3: a call of function 1 (one of its loops): the loop is inlined there, and its own walk refused;\n  then in function 1 (one of its loops), at node 2: a literal of a value with no layout"), "{said}");
        assert!(said.contains("its function 1: a loop or a callee, statement 2 is `Nat` arithmetic"), "{said}");
        let said = refusal("f", &[1, 5, 0, 1, 1, 1, 0, 1, 0, 0, 0, 8, 1, 0, 0], &names, 4096);
        assert!(said.contains("in the function itself, at node 0: parameter `n` is not placed"), "{said}");
        assert!(said.contains("parameter `n` is a `Nat`"), "{said}");
        // A walk with no frame is never silent.
        let said = refusal("f", &[1, 0, 1, 0, 0, 0, 0, 0, 0, 0], &names, 4096);
        assert!(said.contains("a gap of `place_diag`"), "{said}");
        let wide = image::MAX_WORDS as u64 + 1;
        let said = refusal("axpy", &[2, 0, 8, wide], &names, 4096);
        assert!(said.contains(&format!("its function 1: a loop or a callee takes {wide} words")), "{said}");
        let said = refusal("f", &[2, 1, 3, 4], &names, 4096);
        assert!(said.contains("found no registers for its function 1"), "{said}");
        let said = refusal("f", &[4, 9000, 1, 1], &names, 4096);
        assert!(said.contains("raise --stack to at least 9000"), "{said}");
    }

    // The library's report is read where the planner or the lowering
    // refused, not where `refusal` already says it all.
    #[test]
    fn forwarded_load_round_trips_its_temporary() {
        let plans = plans_literal(&[0, 1, 2, 3, 42, 0]).unwrap();
        assert_eq!(plans[0].leaves, ["[Edit::Forward(42), Edit::Keep]"]);
        assert!(plans_literal(&[0, 1, 1, 3]).is_err());
    }

    #[test]
    fn retired_uniform_width_plan_is_rejected() {
        assert!(plans_literal(&[3, 2, 64, 8, 0]).is_err());
    }

    #[test]
    fn plans_are_read_as_place_literals() {
        assert_eq!(places_literal(&[0, 0, 1, 2, 6, 3, 5, 4, 127, 5, 9, 6, 2, 15, 1, 6, 0, 1, 0]).unwrap().join(", "),
            "Into(Rax), Folded, Saving(6), CallSlots(5), Spilling(127), Short(9), Slot(2, R15, True), Slot(0, Rcx, False)");
        assert!(places_literal(&[6, 1]).is_err());
        assert!(places_literal(&[0, 16]).is_err());
        assert!(places_literal(&[]).unwrap().is_empty());
    }

    #[test]
    fn pnames_and_mut_word_abi_format_cleanly() {
        let codes: Vec<u64> = b"rb_head\0rb_len\0rb_buf\0v".iter().map(|&b| u64::from(b)).collect();
        assert_eq!(decode_pnames(&codes), Some(vec!["rb_head".into(), "rb_len".into(), "rb_buf".into(), "v".into()]));
        assert_eq!(decode_pnames(&[]), None);
        let params = vec![
            Param { name: "rb_head".into(), layout: Layout::Word(8), mode: Mode::Write },
            Param { name: "rb_buf".into(), layout: Layout::Seq(image::SeqElem::Word(8)), mode: Mode::Write },
            Param { name: "v".into(), layout: Layout::Word(8), mode: Mode::Read },
        ];
        // Tags: rb_head (u64: 0,0), rb_buf (List<i64>: 1,0), v (i64: 1,0)
        assert_eq!(
            format_abi_line(&params, &[], &[0, 0, 1, 0, 1, 0]),
            Some("(&mut u64, &mut [i64], i64)".to_string())
        );
        // `# soa:` recovers exact flattened record groups without merging unrelated prefix names.
        assert_eq!(
            format_soa_line(&Some(vec!["rb".into(), "v".into()]), &params),
            Some("rb(head, buf)".to_string())
        );
        let plain = vec![
            Param { name: "rb".into(), layout: Layout::Word(8), mode: Mode::Read },
            Param { name: "rb_extra".into(), layout: Layout::Word(8), mode: Mode::Read },
        ];
        assert_eq!(format_soa_line(&Some(vec!["rb".into(), "rb_extra".into()]), &plain), None);
        let multi = vec![
            Param { name: "a_len".into(), layout: Layout::Word(8), mode: Mode::Write },
            Param { name: "a_buf".into(), layout: Layout::Seq(image::SeqElem::Word(8)), mode: Mode::Write },
            Param { name: "b_meta".into(), layout: Layout::Record(vec![8, 8]), mode: Mode::Read },
            Param { name: "b_vals".into(), layout: Layout::Seq(image::SeqElem::Word(8)), mode: Mode::Read },
            Param { name: "k".into(), layout: Layout::Word(8), mode: Mode::Read },
        ];
        assert_eq!(
            format_soa_line(&Some(vec!["a".into(), "b".into(), "k".into()]), &multi),
            Some("a(len, buf), b(meta, vals)".to_string())
        );
    }

    #[test]
    fn refusal_reports_are_read_for_the_planner_and_the_lowering() {
        assert!(needs_report(&[2, 1, 3, 4]));
        assert!(needs_report(&[3, 1]));
        assert!(needs_report(&[2, 0, 8, 9]));
        assert!(needs_report(&[2, 0, 8, image::MAX_WORDS as u64]));
        assert!(!needs_report(&[2, 0, 8, image::MAX_WORDS as u64 + 1]));
        assert!(!needs_report(&[1, 0, 1, 1, 1, 0]));
        assert!(!needs_report(&[4, 9000, 1, 1]));
    }

    #[test]
    fn abi_line_formats_signed_and_niche_overlays() {
        let params = vec![
            Param { name: "xs".into(), layout: image::Layout::Seq(image::SeqElem::Word(8)), mode: image::Mode::Read },
            Param { name: "x".into(), layout: image::Layout::Word(8), mode: image::Mode::Take },
            Param { name: "o".into(), layout: image::Layout::Word(4), mode: image::Mode::Take },
        ];
        let results = vec![image::Layout::Word(8), image::Layout::Word(8)];
        assert_eq!(format_abi_line(&params, &results, &[]), None);
        assert_eq!(
            format_abi_line(&params, &results, &[1, 0, 1, 0, 2, 0xffff_ffff, 1, 0, 2, 0]).as_deref(),
            Some("(&[i64], i64, Option<u32, niche=4294967295>) -> (i64, Option<u64, niche=0>)")
        );
        // Record with typed fields (`tag = 3, count = 2, [0, 0, 1, 0]`): `&mut {u64, i64}`.
        let rec_params = vec![
            Param { name: "s".into(), layout: image::Layout::Record(vec![8, 8]), mode: image::Mode::Write },
            Param { name: "delta".into(), layout: image::Layout::Word(8), mode: image::Mode::Take },
        ];
        assert_eq!(
            format_abi_line(&rec_params, &[image::Layout::Word(8)], &[3, 2, 0, 0, 1, 0, 1, 0, 1, 0]).as_deref(),
            Some("(&mut {u64, i64}, i64) -> i64")
        );
        // Mixed-width record sequence with typed field (`&mut [{u32, i64}]`).
        let rseq_params = vec![
            Param { name: "xs".into(), layout: image::Layout::Seq(image::SeqElem::Record(vec![4, 8])), mode: image::Mode::Write },
            Param { name: "i".into(), layout: image::Layout::Word(8), mode: image::Mode::Take },
        ];
        assert_eq!(
            format_abi_line(&rseq_params, &[image::Layout::Word(8)], &[3, 2, 0, 0, 1, 0, 0, 0, 1, 0]).as_deref(),
            Some("(&mut [{u32, i64}], u64) -> i64")
        );
    }
}
