//! `heather` — the CLI face of the checker (issues/cli-check-diagnostics.md).
//!
//! `heather check [-L <dir>]… [--cache] [--cache-dir <dir>] <path>…`
//! elaborates each root file **and everything it imports** against a fresh
//! prelude'd elaborator, and prints diagnostics. A directory path checks its
//! immediate `.hthr` files as one deduplicated import closure, so
//! `heather check lib/std` checks the whole standard library. Exit codes: 0 every file
//! checked, 1 some file had diagnostics, 2 the run itself failed (usage, an
//! unreadable file, an import that does not resolve, a cycle, a prelude that
//! does not check).
//!
//! `--cache` opts into the content-addressed declaration cache
//! (docs/infrastructure/cache-v1-design.md): declarations whose interface-closure hash a
//! previous run recorded as kernel-accepted skip the kernel gate. It is opt-in
//! precisely so that an unflagged `heather check` — the merge gate, and what
//! `scripts/bench-frontend` drives — keeps meaning exactly what it always
//! meant, byte for byte. When it *is* on, the result line says so and counts
//! what was trusted: a green partial check must never read like a green full
//! check (the Coq `vos` scar, issues/parallel-checking-and-caching.md).
//!
//! `--expectations` reads `// expect-error…` directives (`expect.rs`): a
//! declaration under one must be refused for the reason it names, and is
//! then not an error. Opt-in for the same reason as `--cache`, and its green
//! line counts the refusals it matched.
//!
//! The import closure is one elaboration into one shared Ψ
//! (docs/language/modules-design.md §3.2): the loader orders the modules, this file
//! feeds them in that order, and each module's diagnostics are rendered
//! against its *own* source.
//!
//! Human terminal output uses a small ANSI palette; redirected streams,
//! `TERM=dumb`, and the conventional `NO_COLOR` environment variable keep
//! the byte-for-byte plain rendering used by tools and tests.
//!
//! Argument parsing is by hand: the interface is one subcommand, and the
//! workspace above the kernel stays dependency-light until the policy round
//! (issues/dependency-policy.md) says otherwise.

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use heather_cache::Cache;
use heather_cache::module_image::ImageFreshness;
use heather_elab::{Elaborator, stats};

// The loader lives in this crate's `lib` target so that the frontend bench
// corpus computes its import closure with the *same* code the CLI does
// (see `lib.rs`, issues/frontend-bench-ir-closure-stale.md).
use heather_cli::{expect, loader, semantic::SemanticSession};

mod color;
mod daemon;
mod eval;
mod fix;
mod fmt;
mod limits;
mod lift_obj;
mod audit_obj;
mod native;
mod owned;
mod probe;
mod sat;
mod web_bundle;

/// Where the standard library lives when nobody says otherwise
/// (docs/language/modules-design.md §3.2). Defaulted only if it exists, so a run from
/// a directory without one behaves exactly as it did before modules.
const DEFAULT_LIB: &str = loader::STDLIB_DIR;
const DEFAULT_LIB_ROOT: &str = "lib";

/// `HEATHER_LEXER=linked` has every source cut into tokens by Heather's own
/// scanner, compiled from `lib/lang/lexer/lexer_span.hthr` and linked into
/// this binary, in place of the Rust lexer's own loop
/// (`heather_syntax::lexer::install_scanner`, `issues/self-lexer-linked.md`).
/// Off unless asked for. With it on, a token's value is still read by the
/// Rust lexer from the token's bytes, and a source the scanner refuses is
/// refused with the Rust lexer's message for the scanner's reason
/// (`heather_syntax::lexer::ScanRefusal`), so every message is unchanged.
fn choose_lexer() {
    match std::env::var("HEATHER_LEXER").as_deref() {
        Ok("linked") => {
            #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
            heather_syntax::lexer::install_scanner(heather_linked::scanner::token);
            #[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
            eprintln!("warning: HEATHER_LEXER=linked: the linked scanner is compiled for x86-64 Linux; using the Rust lexer");
        }
        Ok("rust" | "") | Err(_) => {}
        Ok(other) => eprintln!("warning: HEATHER_LEXER={other}: expected `linked` or `rust`; using the Rust lexer"),
    }
}

/// `HEATHER_LEXER_REPORT` (set to anything) says on stderr, as the process
/// ends, how many sources the linked scanner answered for (tokens or a
/// refusal) and how many were left to the Rust lexer: the one way to see the switch, since it changes nothing
/// else.
fn report_lexer() {
    if std::env::var_os("HEATHER_LEXER_REPORT").is_none() {
        return;
    }
    if !heather_syntax::lexer::scanner_installed() {
        eprintln!("lexer: the Rust lexer (no scanner installed)");
        return;
    }
    let (cut, left) = heather_syntax::lexer::scanner_counts();
    eprintln!("lexer: the linked scanner answered for {cut} sources; {left} were left to the Rust lexer");
}

/// `HEATHER_KERNEL_SELF_CHECKS`: how often this process re-derives what the
/// kernel's memos let it skip (`heather_kernel::checks`): `off` (the
/// kernel's default), `sampled` or `full`. The checks exist only in a build with
/// debug assertions, so a release binary ignores the level. The kernel reads
/// no environment itself; the binary owns its process and sets the policy.
///
/// A check walks the whole subtree a skip stepped over, so its cost is the
/// subtree's size while the skip's was constant. One in sixteen of them is
/// a few percent of most checks and over twenty times a module of `runtime
/// fn` generators, which shift the same large closed terms again and again
/// (`issues/kernel-self-check-cost-on-skipped-terms.md`), so no lane of
/// `scripts/test` asks for the sample; this is how a run opts in.
fn choose_kernel_self_checks() -> Result<(), String> {
    use heather_kernel::checks::{set_skip_verification, SkipVerification};
    let Ok(level) = std::env::var("HEATHER_KERNEL_SELF_CHECKS") else { return Ok(()) };
    set_skip_verification(match level.as_str() {
        "off" => SkipVerification::Off,
        "sampled" => SkipVerification::Sampled,
        "full" => SkipVerification::Full,
        _ => return Err(format!("HEATHER_KERNEL_SELF_CHECKS is `{level}`; it is `off`, `sampled` or `full`")),
    });
    Ok(())
}

/// One arena for glibc's `malloc`, by running this binary again with
/// `MALLOC_ARENA_MAX=1` where it was not set.
///
/// Rust's allocations go to mimalloc, but glibc still `calloc`s a record
/// for every thread-local destructor a thread registers, and a thread's
/// first `malloc` makes it an arena of its own: 64 MiB of address space
/// reserved for a few bytes. A kernel gate of eight workers and the pools
/// beside it held sixteen of them, a gibibyte of the 8 GiB `ulimit -v` the
/// scripts run `compile-x86` under, and of the suite's 6 GiB rail
/// (issues/compile-x86-address-space-margin.md). glibc reads the setting
/// when the process starts, so it cannot be set from here, and `mallopt`
/// is `unsafe`, which the workspace forbids. `exec` returns only when it
/// failed, and then this process goes on as it is.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn one_malloc_arena() {
    use std::os::unix::process::CommandExt;
    if std::env::var_os("MALLOC_ARENA_MAX").is_some() { return; }
    let (Ok(exe), Some(name)) = (std::env::current_exe(), std::env::args_os().next()) else { return };
    let _ = std::process::Command::new(exe).arg0(name).args(std::env::args_os().skip(1)).env("MALLOC_ARENA_MAX", "1").exec();
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn one_malloc_arena() {}

fn main() -> ExitCode {
    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    if let Some(code) = daemon::try_client_fast_path(&raw_args) {
        return code;
    }
    one_malloc_arena();
    let mut args = raw_args;
    if let Err(msg) = limits::choose(&mut args).and_then(|limits| limits.apply()) {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        return ExitCode::from(2);
    }
    if let Err(msg) = choose_kernel_self_checks() {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        return ExitCode::from(2);
    }
    choose_lexer();
    let code = heather_elab::run_on_decode_stack(move || run(args));
    report_lexer();
    code
}

fn run(args: Vec<String>) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    match args.split_first() {
        Some((cmd, rest)) if cmd == "check" => match parse_check_args(rest) {
            Ok((opts, files)) if opts.build_worker && files.is_empty() && opts.cache => build_worker(&opts),
            Ok((opts, files)) if !files.is_empty() => check(&opts, &files),
            Ok(_) => usage(),
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                eprintln!("{USAGE}");
                ExitCode::from(2)
            }
        },
        Some((cmd, rest)) if cmd == "obligations" => match parse_check_args(rest) {
            Ok((opts, files)) if !files.is_empty() => obligations(&opts, &files),
            Ok(_) => usage(),
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                eprintln!("{USAGE}");
                ExitCode::from(2)
            }
        },
        Some((cmd, rest)) if cmd == "axioms" => match rest.split_first() {
            Some((target, args)) => match parse_check_args(args) {
                Ok((opts, files)) if !files.is_empty() => axioms(&opts, target, &files),
                Ok(_) => usage(),
                Err(msg) => {
                    eprintln!("{}: {msg}", color::error_label(stderr_color));
                    eprintln!("{USAGE}");
                    ExitCode::from(2)
                }
            },
            None => usage(),
        },
        Some((cmd, rest)) if cmd == "daemon" => daemon::run_daemon(rest),
        Some((cmd, rest)) if cmd == "watch" => daemon::run_watch(rest),
        Some((cmd, rest)) if cmd == "eval" => eval::run(rest),
        Some((cmd, rest)) if cmd == "fmt" => fmt::run(rest),
        Some((cmd, rest)) if cmd == "sat" => sat::run(rest),
        Some((cmd, rest)) if cmd == "compile-x86" => native::run(rest),
        Some((cmd, rest)) if cmd == "reflect" => native::reflect(rest),
        Some((cmd, rest)) if cmd == "warm-native" => native::warm(rest),
        Some((cmd, rest)) if cmd == "write-elf" => native::write_elf(rest),
        Some((cmd, rest)) if cmd == "compile-owned" => owned::run(rest),
        Some((cmd, rest)) if cmd == "linked-exports" => native::linked_exports(rest),
        Some((cmd, rest)) if cmd == "lift-obj" => lift_obj::run(rest),
        Some((cmd, rest)) if cmd == "audit-obj" => audit_obj::run(rest),
        Some((cmd, rest)) if cmd == "export-k0" => heather_cli::export_k0::run(rest),
        Some((cmd, rest)) if cmd == "probe" => probe::run(rest),
        Some((cmd, rest)) if cmd == "web-bundle" => web_bundle::run(rest),
        _ => usage(),
    }
}

pub(crate) const USAGE: &str = "usage: heather check [-L <dir>]... [--no-daemon | --daemon] [--socket <path>] [--cache] [--cache-dir <dir>] [--accept-stale-images] [--deny-axioms] [--review] [--fix] [--meaning-check] [--expectations] [--build-jobs <n> [--build-only] [--build-first <dir>]... [--build-times <file.tsv>]] [--unbuilt] [--world <dir>] [--timings <file.tsv>] [--kernel-workers <n>] <file-or-dir>...\n\
                     \x20      heather daemon [--socket <path>] [--idle-secs <n>] | status [--socket <path>] | stop [--socket <path>]\n\
                     \x20      heather watch [-L <dir>]... [--cache] [--cache-dir <dir>] [--review] [--meaning-check] [--expectations] [--deny-axioms] [--interval-ms <n>] <file-or-dir>...\n\
                     \x20      heather obligations [-L <dir>]... [--cache] [--cache-dir <dir>] [--json] <file.hthr>...\n\
                     \x20      heather axioms <target> [-L <dir>]... [--cache] [--cache-dir <dir>] [--json] <file-or-dir>...\n\
                     \x20      heather eval <file.hthr> <term> [--type <type>] [-L <dir>]... [--cache | --cache-dir <dir>] [--accept-stale-images] [--limit <n>] [--check] [--kernel-workers <n>]\n\
                     \x20      heather fmt [--check] <file-or-dir>...\n\
                     \x20      heather sat <file.cnf>\n\
                     \x20      heather compile-x86 <file.hthr> <function> -o <output.s> [--symbol <name>] [--entry <module>::<function>]... [--stack <bytes>] [--explain-optimizer[=all]] [--support-dir <dir>] [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--timings <file.tsv>] [--kernel-workers <n>]\n\
                     \x20      heather reflect <file.hthr> <function> -o <output.hthr> [--support-dir <dir>] [-L <dir>]... [--cache-dir <dir>] [--kernel-workers <n>]\n\
                     \x20      heather warm-native <file.hthr>... (--cache-dir <dir> [--through <module> | --unbuilt] | --list) [--support-dir <dir>] [-L <dir>]... [--kernel-workers <n>]\n\
                     \x20      heather write-elf <file.hthr> [<program>] -o <output> [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--world <dir>]\n\
                     \x20      heather compile-owned <file.hthr> <function> [--elf <output>] [--asm <output.s>] [--symbol <name>] [--stack <bytes>] [--arg <value>]... [--report] [--run] [--no-certify] [-L <dir>]... [--cache | --cache-dir <dir>] [--accept-stale-images] [--kernel-workers <n>]\n\
                     \x20      heather linked-exports <generated dir> [--check | --rows | --owned-rows]\n\
                     \x20      heather lift-obj <file.o> <symbol> [-o <output.hthr>] [--name <prefix>]\n\
                     \x20      heather audit-obj <file.o | dir>... [--json | --tsv] [--proofs <dir>]... [--no-check] [--work <dir>] [--cache-dir <dir>] [--accept-stale-images]\n\
                     \x20      heather export-k0 [-L <dir>]... [--cache] [--cache-dir <dir>] [-o <file.k0>] [--bin] [--emit-k0-5 <elf>] [--root <decl>]... [--check] [--strict] [--fuel <n>] [--allow-refused] <path>...\n\
                     \x20      heather probe [-L <dir>]... [--cache | --cache-dir <dir>] [--accept-stale-images] [--min-lines <n>] [--max-depth <n>] [--timeout-ms <ms>] [--max-requests <n>] [--ladder <t1,t2,...>] [--only <decl>[,<decl>...]] [--json <file>] [--apply] <file-or-dir>...\n\
                     \x20      heather web-bundle [-L <dir>]... [--cache-dir <dir>] -o <out-dir> <file-or-dir>...\n\
                     \n\
                     \x20      Every command also takes --limits <dev | off | memory=<size>,cpu=<seconds>,core=<size>> (or HEATHER_LIMITS):\n\
                     \x20      resource limits for development runs, off unless asked for (`dev` is memory=8G,cpu=120,core=0).";

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}

/// Everything the flags decide.
#[derive(Clone)]
pub(crate) struct Opts {
    pub(crate) search: Vec<PathBuf>,
    /// `--cache`: trust cache entries and record new ones. Off means the run
    /// neither reads nor writes anything and behaves exactly as before.
    pub(crate) cache: bool,
    pub(crate) cache_dir: PathBuf,
    /// `--json`: structured output for inspection subcommands.
    pub(crate) json: bool,
    /// Fail a check when any proved/computing declaration reaches a user
    /// axiom. The axiom declaration itself is an explicit policy input, not a
    /// violation until something depends on it.
    pub(crate) deny_axioms: bool,
    /// `--review`: the review-mode lints too (a second elaboration per
    /// written match motive), off for an ordinary check.
    pub(crate) review: bool,
    /// `--fix`: apply mechanically fixable lint edits to the explicitly
    /// checked target files, then re-check them (`issues/lint-mechanical-fix-mode.md`).
    pub(crate) fix: bool,
    /// `--meaning-check`: refuse a structurally recursive `fn` whose compiled
    /// definition does not unfold to its source
    /// (issues/recursion-meaning-check.md). Off for an ordinary check until
    /// its cost comes down; it checks only what this run elaborates, so a
    /// module replayed from `--cache` is not checked again.
    pub(crate) meaning_check: bool,
    /// `--only a,b,mod::c`: elaborate and kernel-check exactly these
    /// declarations over a replayed prefix, publish nothing, and label the
    /// run so its numbers cannot pass for a whole-run's
    /// (`docs/infrastructure/check-only-design.md`). Needs `--cache`.
    pub(crate) only: Option<Vec<String>>,
    /// `--timings <path.tsv>` (`-` for stderr), or `HEATHER_TIMINGS` in the
    /// environment: write the attribution table — one row per declaration, per
    /// module and for the run (`docs/infrastructure/instrumentation-design.md` §4).
    /// Diagnostic only; it can never change a verdict.
    pub(crate) timings: Option<stats::Dest>,
    /// `--accept-stale-images`: replay semantic module images another build
    /// of this compiler wrote (kernel-rechecked, reported per module) instead
    /// of rebuilding them. The inner-loop policy after editing the compiler's
    /// own sources; a final verification runs without it.
    pub(crate) images: ImageFreshness,
    /// `--kernel-workers N` (or `HEATHER_KERNEL_WORKERS`): check declarations'
    /// proofs on N kernel worker threads, joined before the module is accepted
    /// (`docs/kernel/parallel-kernel-gate-design.md`). 1 is exactly the serial gate.
    pub(crate) kernel_workers: Option<usize>,
    /// `--expectations`: read `// expect-error…` directives, so a declaration
    /// they mark must be refused for the reason they name, and is then not
    /// an error (`expect.rs`). Off, a directive is a comment.
    pub(crate) expectations: bool,
    /// `--world <dir>`: accepted and ignored. It loaded the library's shared
    /// modules in one order before each root's own, so that the gate's
    /// processes keyed each module alike; a module is now checked over its
    /// own closure in every process (`docs/infrastructure/module-dag-design.md`).
    #[allow(dead_code)]
    pub(crate) world: Option<PathBuf>,
    /// `--build-jobs N`: before checking, elaborate every module of the load
    /// that has no image yet, over N worker processes, a module once its
    /// closure's images exist and the longest chain first
    /// (`docs/infrastructure/module-dag-design.md` §12). A worker is retired well inside
    /// its CPU and memory rails; the check that follows replays.
    pub(crate) build_jobs: Option<usize>,
    /// `--build-only`: stop after `--build-jobs`' builds.
    pub(crate) build_only: bool,
    /// `--build-times <file.tsv>`: a row per module `--build-jobs` built,
    /// with when it became ready, started and finished and the import that
    /// readied it, so the chain that set the build step's length can be
    /// read back (`docs/infrastructure/module-dag-design.md` §12).
    pub(crate) build_times: Option<PathBuf>,
    /// `--build-first <dir>`: among modules ready to build, those below a
    /// named directory and their closures start before the rest, so a
    /// reader waiting on that folder's images (the test runner's native
    /// gates) is released while the rest of the step still runs.
    pub(crate) build_first: Vec<PathBuf>,
    /// `--unbuilt`: name the modules of the load that have no image yet,
    /// one per line, and exit 1 when there are any; nothing is elaborated
    /// (the plan `--build-jobs` schedules from, [`BuildPlan`]). The test
    /// runner asks it when a target may start reading the gate's store.
    ///
    /// [`BuildPlan`]: heather_cli::semantic::BuildPlan
    pub(crate) unbuilt: bool,
    /// `--build-worker`: build the modules `--build-jobs`' scheduler names
    /// on standard input, one after another in one session
    /// ([`build_worker`]). Not for a command line: the scheduler starts it.
    pub(crate) build_worker: bool,
}

/// `-L <dir>` (repeatable) and the cache flags may appear before, after or
/// between the paths; everything else is a root file or a directory whose
/// immediate `.hthr` files form one check.
fn parse_check_args(args: &[String]) -> Result<(Opts, Vec<String>), String> {
    parse_check_args_in(args, Path::new("."))
}

pub(crate) fn parse_check_args_in(args: &[String], cwd: &Path) -> Result<(Opts, Vec<String>), String> {
    let mut opts = Opts {
        search: Vec::new(),
        cache: false,
        cache_dir: heather_cache::default_dir(),
        json: false,
        deny_axioms: false,
        review: false,
        fix: false,
        meaning_check: false,
        only: None,
        timings: stats::Dest::from_env(),
        images: ImageFreshness::Exact,
        kernel_workers: None,
        expectations: false,
        world: None,
        build_jobs: None,
        build_only: false,
        build_times: None,
        build_first: Vec::new(),
        unbuilt: false,
        build_worker: false,
    };
    let mut files = Vec::new();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if let Some(dir) = a.strip_prefix("-L") {
            let dir = if dir.is_empty() {
                it.next().ok_or("`-L` needs a directory")?.clone()
            } else {
                dir.to_string()
            };
            let p = PathBuf::from(&dir);
            let p = if p.is_absolute() || cwd == Path::new(".") { p } else { cwd.join(p) };
            opts.search.push(p);
            continue;
        }
        if a == "--daemon" || a == "--no-daemon" {
            continue;
        }
        if let Some(rest) = a.strip_prefix("--socket") {
            if rest.is_empty() {
                let _ = it.next().ok_or("`--socket` needs a path")?;
            } else if !rest.starts_with('=') {
                return Err(format!("unknown option `{a}`"));
            }
            continue;
        }
        if a == "--cache" {
            opts.cache = true;
            continue;
        }
        if a == "--json" {
            opts.json = true;
            continue;
        }
        if a == "--accept-stale-images" {
            opts.cache = true;
            opts.images = ImageFreshness::AcceptStale;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--kernel-workers") {
            let spec = match rest.strip_prefix('=') {
                Some(n) if !n.is_empty() => n.to_string(),
                _ if rest.is_empty() => {
                    it.next().ok_or("`--kernel-workers` needs a count")?.clone()
                }
                _ => return Err(format!("unknown option `{a}`")),
            };
            let n: usize = spec
                .parse()
                .map_err(|_| "`--kernel-workers` needs a positive integer".to_string())?;
            if n == 0 {
                return Err("`--kernel-workers` needs a positive integer".into());
            }
            opts.kernel_workers = Some(n);
            continue;
        }
        if a == "--deny-axioms" {
            opts.deny_axioms = true;
            continue;
        }
        if a == "--review" {
            opts.review = true;
            continue;
        }
        if a == "--fix" {
            opts.fix = true;
            continue;
        }
        if a == "--meaning-check" {
            opts.meaning_check = true;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--world") {
            let dir = match rest.strip_prefix('=') {
                Some(d) if !d.is_empty() => d.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--world` needs a directory")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.world = Some(PathBuf::from(dir));
            continue;
        }
        if a == "--expectations" {
            opts.expectations = true;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--build-jobs") {
            let spec = match rest.strip_prefix('=') {
                Some(n) if !n.is_empty() => n.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--build-jobs` needs a count")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            match spec.parse::<usize>() {
                Ok(n) if n > 0 => opts.build_jobs = Some(n),
                _ => return Err("`--build-jobs` needs a positive integer".into()),
            }
            continue;
        }
        if a == "--build-only" {
            opts.build_only = true;
            continue;
        }
        if a == "--build-first" {
            opts.build_first.push(PathBuf::from(it.next().ok_or("`--build-first` needs a directory")?));
            continue;
        }
        if a == "--build-times" {
            opts.build_times = Some(PathBuf::from(it.next().ok_or("`--build-times` needs a file")?));
            continue;
        }
        if a == "--unbuilt" {
            opts.unbuilt = true;
            continue;
        }
        if a == "--build-worker" {
            opts.build_worker = true;
            continue;
        }
        if let Some(rest) = a.strip_prefix("--only") {
            let spec = match rest.strip_prefix('=') {
                Some(d) if !d.is_empty() => d.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--only` needs a declaration name")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            let names: Vec<String> = spec.split(',').map(str::trim).filter(|n| !n.is_empty()).map(String::from).collect();
            if names.is_empty() {
                return Err("`--only` needs a declaration name".into());
            }
            opts.only.get_or_insert_with(Vec::new).extend(names);
            continue;
        }
        // `--item-timings` is the spelling the native commands grew
        // first; it is the same flag and writes the same table.
        if let Some(rest) = a.strip_prefix("--timings").or_else(|| a.strip_prefix("--item-timings"))
        {
            let spec = match rest.strip_prefix('=') {
                Some(d) if !d.is_empty() => d.to_string(),
                _ if rest.is_empty() => it.next().ok_or("`--timings` needs a file")?.clone(),
                _ => return Err(format!("unknown option `{a}`")),
            };
            opts.timings = Some(stats::Dest::parse(&spec));
            continue;
        }
        // `--cache-dir` implies `--cache`: naming a cache and not using it is
        // never what anyone meant.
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
        if a.starts_with('-') {
            return Err(format!("unknown option `{a}`"));
        }
        files.push(a.clone());
    }
    // The standard library, then the rest of `lib/` (the native compiler,
    // certgen), as the native builder and the editor search: modules there
    // import each other across folders. The lint profile keys on `lib/std`
    // alone.
    if opts.search.is_empty() {
        for dir in [DEFAULT_LIB, DEFAULT_LIB_ROOT] {
            let p = if cwd == Path::new(".") { PathBuf::from(dir) } else { cwd.join(dir) };
            if p.is_dir() {
                opts.search.push(p);
            }
        }
    }
    if opts.build_jobs.is_some() && !opts.cache {
        return Err("`--build-jobs` builds module images: pass `--cache` (or `--cache-dir`)".into());
    }
    if opts.unbuilt && !opts.cache {
        return Err("`--unbuilt` reads module images: pass `--cache` (or `--cache-dir`)".into());
    }
    if opts.unbuilt && opts.build_jobs.is_some() {
        return Err("`--unbuilt` builds nothing: drop `--build-jobs`".into());
    }
    if opts.build_only && opts.build_jobs.is_none() {
        return Err("`--build-only` needs `--build-jobs`".into());
    }
    if (opts.build_times.is_some() || !opts.build_first.is_empty()) && opts.build_jobs.is_none() {
        return Err("`--build-times` and `--build-first` need `--build-jobs`".into());
    }
    if opts.only.is_some() && !opts.cache {
        return Err("`--only` replays the rest of the module from the cache: pass `--cache` (or `--cache-dir`)".into());
    }
    Ok((opts, files))
}

type PendingFixes = std::collections::BTreeMap<PathBuf, (String, Vec<heather_elab::LintFix>)>;

fn check(opts: &Opts, files: &[String]) -> ExitCode {
    if opts.unbuilt {
        return unbuilt(opts, files);
    }
    let stderr_color = color::stderr_enabled();
    let (code, mut pending_fixes) = check_pass(opts, files);
    if !opts.fix || code != ExitCode::SUCCESS || pending_fixes.is_empty() {
        return code;
    }

    const MAX_FIX_PASSES: usize = 6;
    let mut originals: std::collections::BTreeMap<PathBuf, String> =
        std::collections::BTreeMap::new();
    let mut total_applied = 0usize;
    let mut passes = 0usize;
    let mut last_skipped = 0usize;
    let mut recheck_opts = opts.clone();
    recheck_opts.timings = None;
    recheck_opts.build_jobs = None;

    while passes < MAX_FIX_PASSES && !pending_fixes.is_empty() {
        let mut modified_this_pass: Vec<PathBuf> = Vec::new();
        let mut pass_applied = 0usize;
        let mut pass_skipped = 0usize;
        for (file_path, (orig_src, fixes)) in std::mem::take(&mut pending_fixes) {
            match fix::apply_fixes(&orig_src, &fixes) {
                Ok(applied) if applied.text != orig_src => {
                    originals.entry(file_path.clone()).or_insert_with(|| orig_src.clone());
                    if let Err(e) = std::fs::write(&file_path, &applied.text) {
                        for (p, orig) in &originals {
                            let _ = std::fs::write(p, orig);
                        }
                        eprintln!(
                            "{}: could not write {}: {e}",
                            color::error_label(stderr_color),
                            file_path.display(),
                        );
                        return ExitCode::from(1);
                    }
                    pass_applied += applied.applied;
                    pass_skipped += applied.skipped_nested;
                    modified_this_pass.push(file_path);
                }
                Ok(_) => {}
                Err(msg) => {
                    for (p, orig) in &originals {
                        let _ = std::fs::write(p, orig);
                    }
                    eprintln!(
                        "{}: {}: {msg}",
                        color::error_label(stderr_color),
                        file_path.display(),
                    );
                    return ExitCode::from(1);
                }
            }
        }
        if modified_this_pass.is_empty() {
            break;
        }
        passes += 1;
        total_applied += pass_applied;
        last_skipped = pass_skipped;
        let modified_files: Vec<String> = modified_this_pass
            .iter()
            .map(|p| p.to_string_lossy().into_owned())
            .collect();
        let (recheck, next_pending) = check_pass(&recheck_opts, &modified_files);
        if recheck != ExitCode::SUCCESS {
            for (file_path, orig_src) in &originals {
                let _ = std::fs::write(file_path, orig_src);
            }
            eprintln!(
                "{}: --fix produced code that failed to re-check; restored {} file{}",
                color::error_label(stderr_color),
                originals.len(),
                if originals.len() == 1 { "" } else { "s" },
            );
            return ExitCode::from(1);
        }
        pending_fixes = next_pending;
    }

    if !originals.is_empty() {
        let pass_note = if passes > 1 {
            format!(" across {passes} passes")
        } else {
            String::new()
        };
        let remaining: usize = if !pending_fixes.is_empty() {
            pending_fixes.values().map(|(_, f)| f.len()).sum()
        } else {
            last_skipped
        };
        let deferred = if remaining > 0 && !pending_fixes.is_empty() {
            format!(
                " ({remaining} fix{} remaining — re-run with `--fix` to continue)",
                if remaining == 1 { "" } else { "es" },
            )
        } else {
            String::new()
        };
        println!(
            "fix: applied {total_applied} fix{} in {} file{}{pass_note} (re-checked ok){deferred}",
            if total_applied == 1 { "" } else { "es" },
            originals.len(),
            if originals.len() == 1 { "" } else { "s" },
        );
    }
    ExitCode::SUCCESS
}

fn check_pass(opts: &Opts, files: &[String]) -> (ExitCode, PendingFixes) {
    let stderr_color = color::stderr_enabled();
    let stdout_color = color::stdout_enabled();
    if opts.timings.is_some() {
        stats::enable();
    }
    // A file table is live: a run killed at the CPU rail leaves the rows of
    // every scope that closed, and the scopes still open beside them.
    if let Some(stats::Dest::File(path)) = &opts.timings
        && let Err(e) = stats::live_table(path)
    {
        eprintln!("timings: could not write: {e}");
    }
    // A `--only` run's row is labelled, so `scripts/timings` can refuse to
    // read its numbers as a whole run's (`docs/infrastructure/check-only-design.md` §3).
    let run_label = opts.only.as_ref().map(|names| format!("only={}", names.join(","))).unwrap_or_default();
    let run_scope = opts.timings.as_ref().map(|_| stats::scope(stats::ScopeKind::Run, "", &run_label));
    // One cache for the whole run, shared across roots: a declaration two
    // roots have in common is checked once. Loading says out loud when it
    // threw an existing file away (a stale kernel, a corrupted file) — the
    // one thing a cache must never do is quietly do nothing.
    let cache = opts.cache.then(|| {
        let (c, rejected) = Cache::open(opts.cache_dir.clone());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            eprintln!("{msg}");
        }
        Arc::new(c)
    });
    // A run without `--cache` still asks a gate: one with nothing behind it
    // and nothing saved, so the only verdicts it holds are the ones this
    // process's own kernel gave, and the bare `ok` still says that every
    // declaration faced the kernel in this run. A module is checked once,
    // in its own world, and then loaded into each world that imports it
    // beside another chain; without a gate every such load checked the
    // module again (`issues/cacheless-run-rechecks-loaded-modules.md`).
    let own = (!opts.cache).then(|| Arc::new(Cache::in_process()));
    let mut failed = false;
    let mut pending_fixes: std::collections::BTreeMap<PathBuf, (String, Vec<heather_elab::LintFix>)> =
        std::collections::BTreeMap::new();
    for path in files {
        // A fresh elaborator per **path**: two file paths re-elaborate a shared
        // import, which at prelude sizes costs milliseconds (caching is
        // docs/language/modules-design.md §8's round, not this one).
        let mut elab = match Elaborator::with_prelude() {
            Ok(e) => e,
            Err(e) => {
                eprintln!(
                    "{}: the prelude failed to check: {e}",
                    color::internal_error_label(stderr_color)
                );
                return (ExitCode::from(2), PendingFixes::new());
            }
        };
        elab.set_review_lints(opts.review);
        elab.set_meaning_check(opts.meaning_check);
        elab.set_kernel_workers(
            opts.kernel_workers
                .or_else(heather_elab::kernel_workers_from_env)
                .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
        );
        // After the prelude, deliberately: the prelude is elaborated inside
        // `with_prelude` and is milliseconds, so it is hashed but never
        // cached (docs/infrastructure/cache-v1-design.md §4).
        if let Some(c) = &own {
            c.begin_run();
            elab.set_gate(Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>);
        }
        let before = cache.as_ref().map(|c| {
            // Each root is a fresh Ψ, so the cache's view of it restarts too;
            // the recorded entries, being content-addressed, do not.
            c.begin_run();
            let store = Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>;
            // `--only`: the named declarations face the kernel every time
            // and the store never learns that they passed.
            let gate: Arc<dyn heather_elab::gate::KernelGate> = match &opts.only {
                Some(names) => Arc::new(heather_elab::gate::Except::new(
                    store,
                    names.iter().map(|n| n.rsplit("::").next().unwrap_or(n).to_string()).collect(),
                )),
                None => store,
            };
            elab.set_gate(gate);
            c.counts()
        });
        let root_path = Path::new(path);
        let search = search_for_path(root_path, &opts.search);
        let roots = match roots_for_path(root_path, &search) {
            Ok(roots) => roots,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return (ExitCode::from(2), PendingFixes::new());
            }
        };
        let root_refs = roots.iter().map(PathBuf::as_path).collect::<Vec<_>>();
        let target_paths: std::collections::HashSet<PathBuf> = roots
            .iter()
            .map(|r| r.canonicalize().unwrap_or_else(|_| r.clone()))
            .collect();
        // Every module is checked over its own import closure
        // (`docs/infrastructure/module-dag-design.md`), so the closure is all a check loads:
        // `--world` no longer changes what a module means or how its image is
        // keyed, and is accepted for the callers that still pass it.
        let loaded = loader::load_graph(&root_refs, &search);
        let graph = match loaded {
            Ok(g) => g,
            Err(e) => {
                eprintln!("{}: {}", color::error_label(stderr_color), e.msg);
                return (ExitCode::from(2), PendingFixes::new());
            }
        };
        let modules = graph.modules;
        let raw_imports = graph.raw_imports;
        if let Some(jobs) = opts.build_jobs {
            build_ahead(opts, &search, modules.clone(), jobs);
            if opts.build_only {
                continue;
            }
        }
        let mut root_ok = true;
        // `--only`'s names, per module: `mod::name` names a module of the
        // closure, any other name the root module. Module names are stems,
        // so the module is the first segment, and only when the closure has
        // one by that name: `nat::Nat::add_comm` is nat's `Nat::add_comm`,
        // and a bare `Nat::add_comm` is the root's.
        let only: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> = opts
            .only
            .iter()
            .flatten()
            .map(|spec| match spec.split_once("::") {
                Some((module, name)) if modules.iter().any(|m| m.name == module) => {
                    (module.to_string(), name.to_string())
                }
                _ => (modules.last().map(|m| m.name.clone()).unwrap_or_default(), spec.clone()),
            })
            .fold(Default::default(), |mut map, (module, name)| {
                map.entry(module).or_default().insert(name);
                map
            });
        let mut semantic = SemanticSession::new(opts.cache.then(|| opts.cache_dir.clone()))
            .with_freshness(opts.images)
            .with_only(only)
            .with_force_fresh(
                opts.review
                    .then(|| modules.last().map(|m| m.name.clone()))
                    .flatten(),
            );
        // Only `--deny-axioms` reads the checked world back.
        if !opts.deny_axioms {
            semantic = semantic.without_process_world();
        }
        if opts.expectations {
            semantic = semantic.with_expectations();
        }
        let mut forced_items = 0;
        let mut refusals_matched = 0;
        // `HEATHER_VALUE_METRICS`: print the kernel's value-machine counters
        // per module (meaningful with the `value-metrics` feature; zeros
        // otherwise). Observational only — it cannot change a verdict.
        let report_metrics = std::env::var_os("HEATHER_VALUE_METRICS").is_some();
        if report_metrics {
            // The collector pins the kernel gate to this thread
            // (`docs/kernel/parallel-kernel-gate-design.md` §4), so asking for both
            // it and a worker pool silently yields the serial gate. Say which
            // one won rather than leaving the flag looking honoured.
            if elab.kernel_workers() > 1 {
                eprintln!(
                    "HEATHER_VALUE_METRICS with --kernel-workers {}: the kernel gate stays serial",
                    elab.kernel_workers(),
                );
            }
            elab.enable_value_metrics();
        }
        // In the loader's order, except that a module another process is
        // building is set aside while one whose imports are checked can go
        // first (`docs/infrastructure/module-dag-design.md` §7): the library gate's
        // children share one store, and without this one waits on another's
        // build lock with modules of its own ready.
        let stdlib_dir = Path::new(loader::STDLIB_DIR).canonicalize().ok();
        let lint_profiles: Vec<heather_elab::LintProfile> =
            modules.iter().map(|m| m.lint_profile_with(stdlib_dir.as_deref())).collect();
        let common_at = modules.iter().position(|m| m.name == heather_elab::COMMON_MODULE);
        let imports: Vec<Vec<String>> = modules
            .iter()
            .enumerate()
            .map(|(i, m)| {
                // Not a module after it: a written path (§3.8) can name one,
                // which the loader did not load for it.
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
        // What each module still to come needs, so a finished module's world
        // goes once nothing left imports it (`docs/infrastructure/module-dag-design.md` §8).
        semantic.expect_load(modules.iter().zip(&imports).map(|(m, i)| (m.name.as_str(), i.as_slice())));
        let position: std::collections::HashMap<&str, usize> =
            modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
        let mut emit_outcome = |m: &loader::Module, outcome: heather_cli::semantic::ModuleOutcome, blocked: bool| {
            for notice in &outcome.notices {
                eprintln!("{notice}");
            }
            forced_items += outcome.forced_items;
            // A module refused for its import's failure is not checked, and
            // not reported as ok; the error was that import's, shown with it.
            if blocked {
                root_ok = false;
                failed = true;
                return;
            }
            let mut hint = None;
            let errs = if outcome.expected_refusals > 0 {
                // Judged by the session, which published the module with them.
                refusals_matched += outcome.expected_refusals;
                outcome.errors
            } else if opts.expectations {
                let verdict = expect::judge(&m.src, outcome.errors);
                refusals_matched += verdict.matched;
                verdict.errors
            } else {
                let n = expect::count(&m.src);
                if n > 0 && !outcome.errors.is_empty() {
                    hint = Some(n);
                }
                outcome.errors
            };
            // Warnings are drained per module, before the next one is checked:
            // a span indexes into the source it came from
            // (docs/elaborator/diagnostic-warnings-design.md §3). They do not fail the
            // run and they do not touch the `ok` line — a warned file is a
            // checked file (§4).
            let mut warns = outcome.warnings;
            if !opts.review {
                warns.retain(|w| !w.lint.is_review_only());
            }
            if opts.fix && errs.is_empty() {
                let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                if target_paths.contains(&canonical) {
                    let fixes: Vec<heather_elab::LintFix> =
                        warns.iter().filter_map(|w| w.fix.clone()).collect();
                    if !fixes.is_empty() {
                        pending_fixes
                            .entry(m.path.clone())
                            .or_insert_with(|| (m.src.clone(), Vec::new()))
                            .1
                            .extend(fixes);
                    }
                }
            }
            if !warns.is_empty() {
                let shown = display_path(&m.path, path);
                for w in &warns {
                    eprint!(
                        "{}",
                        color::diagnostic(
                            &w.render_snippet(&m.src, &shown),
                            color::Severity::Warning,
                            stderr_color,
                        )
                    );
                    eprintln!();
                }
                let n = warns.len();
                let count = format!("{n} warning{}", if n == 1 { "" } else { "s" });
                eprintln!("{shown}: {}", color::warning_count(&count, stderr_color));
            }
            if errs.is_empty() {
                return;
            }
            root_ok = false;
            failed = true;
            // Rendered against the module's own source and its own path: an
            // error in an imported file is that file's error.
            let shown = display_path(&m.path, path);
            // One source span elaborated for several declarations reports its
            // error once per declaration: a `section` head binder is spliced
            // into every member (docs/language/sections-design.md §5.3), a class field's
            // type into every projection. Identical renderings are shown once,
            // with their count.
            let mut distinct: Vec<(String, usize)> = Vec::new();
            for e in &errs {
                let text = e.render_snippet(&m.src, &shown);
                match distinct.iter_mut().find(|(t, _)| *t == text) {
                    Some((_, k)) => *k += 1,
                    None => distinct.push((text, 1)),
                }
            }
            for (i, (text, k)) in distinct.iter().enumerate() {
                if i > 0 {
                    eprintln!();
                }
                eprint!("{}", color::diagnostic(text, color::Severity::Error, stderr_color));
                if *k > 1 {
                    eprintln!("  = this error was reported {k} times at this span, once per declaration elaborating it");
                }
            }
            let n = distinct.len();
            let count = format!("{n} error{}", if n == 1 { "" } else { "s" });
            eprintln!("\n{shown}: {}", color::error_count(&count, stderr_color));
            if let Some(n) = hint {
                eprintln!(
                    "{shown}: {n} `// expect-error` directive{} here; `heather check --expectations` reads them",
                    if n == 1 { "" } else { "s" },
                );
            }
        };

        let max_module_workers: usize = if opts.deny_axioms
            || report_metrics
            || opts.timings.is_some()
            || opts.only.is_some()
            || modules.len() <= 1
            || opts.kernel_workers == Some(1)
        {
            1
        } else {
            std::env::var("HEATHER_MODULE_WORKERS")
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
                .map(|n| n.max(1))
                .unwrap_or_else(|| {
                    std::thread::available_parallelism()
                        .map_or(1, |n| n.get())
                        .min(8)
                })
        };

        if max_module_workers > 1 {
            let n = modules.len();
            let total_budget = elab.kernel_workers().max(1);
            let mut remaining_deps = vec![0usize; n];
            let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
            for i in 0..n {
                for d in &imports[i] {
                    if let Some(&j) = position.get(d.as_str())
                        && j != i
                    {
                        remaining_deps[i] += 1;
                        dependents[j].push(i);
                    }
                }
            }
            // Critical-path weight: schedule modules on the longest chain first.
            let mut chain = vec![0usize; n];
            for i in (0..n).rev() {
                chain[i] = modules[i].src.len()
                    + dependents[i].iter().map(|&d| chain[d]).max().unwrap_or(0);
            }
            let mut ready_queue: Vec<usize> =
                (0..n).filter(|&i| remaining_deps[i] == 0).collect();
            let mut outcomes: Vec<Option<(heather_cli::semantic::ModuleOutcome, bool)>> =
                (0..n).map(|_| None).collect();
            let mut next_emit = 0usize;
            let mut in_flight = 0usize;
            let mut total_done = 0usize;
            let collect_timings = heather_elab::stats::collecting();

            std::thread::scope(|scope| {
                let (tx, rx) = std::sync::mpsc::channel::<
                    Result<heather_cli::semantic::CompletedModule, Box<dyn std::any::Any + Send>>,
                >();
                while total_done < n {
                    while in_flight < max_module_workers && !ready_queue.is_empty() {
                        // Pick the highest critical-path ready module, preferring one not
                        // currently locked by another process when alternatives exist.
                        let pick_pos = if ready_queue.len() >= 2 {
                            ready_queue
                                .iter()
                                .enumerate()
                                .filter(|&(_, &i)| {
                                    !semantic.built_elsewhere(&modules[i], &imports[i], lint_profiles[i])
                                })
                                .max_by_key(|&(_, &i)| (chain[i], std::cmp::Reverse(i)))
                                .or_else(|| {
                                    ready_queue
                                        .iter()
                                        .enumerate()
                                        .max_by_key(|&(_, &i)| (chain[i], std::cmp::Reverse(i)))
                                })
                                .map(|(pos, _)| pos)
                                .unwrap_or(0)
                        } else {
                            0
                        };
                        let i = ready_queue.swap_remove(pick_pos);
                        let wave = (in_flight + ready_queue.len() + 1).min(max_module_workers);
                        let worker_kw = (total_budget / wave).max(1);
                        match semantic.prepare_parallel(
                            &mut elab,
                            i,
                            &modules[i],
                            lint_profiles[i],
                            Some(&imports[i]),
                            worker_kw,
                        ) {
                            heather_cli::semantic::ParallelPlan::Done(outcome) => {
                                let blocked = semantic.blocked_by_import(&modules[i].name);
                                outcomes[i] = Some((outcome, blocked));
                                total_done += 1;
                                for &d in &dependents[i] {
                                    remaining_deps[d] -= 1;
                                    if remaining_deps[d] == 0 {
                                        ready_queue.push(d);
                                    }
                                }
                                while next_emit < n && outcomes[next_emit].is_some() {
                                    let (out, blk) = outcomes[next_emit].take().unwrap();
                                    emit_outcome(&modules[next_emit], out, blk);
                                    next_emit += 1;
                                }
                            }
                            heather_cli::semantic::ParallelPlan::Serial => {
                                let outcome = semantic.check_with_imports(
                                    &mut elab,
                                    &modules[i],
                                    lint_profiles[i],
                                    Some(&imports[i]),
                                );
                                let blocked = semantic.blocked_by_import(&modules[i].name);
                                outcomes[i] = Some((outcome, blocked));
                                total_done += 1;
                                for &d in &dependents[i] {
                                    remaining_deps[d] -= 1;
                                    if remaining_deps[d] == 0 {
                                        ready_queue.push(d);
                                    }
                                }
                                while next_emit < n && outcomes[next_emit].is_some() {
                                    let (out, blk) = outcomes[next_emit].take().unwrap();
                                    emit_outcome(&modules[next_emit], out, blk);
                                    next_emit += 1;
                                }
                            }
                            heather_cli::semantic::ParallelPlan::Spawn(prepared) => {
                                let tx = tx.clone();
                                std::thread::Builder::new()
                                    .name("module-worker".into())
                                    .stack_size(heather_elab::DECODE_THREAD_STACK)
                                    .spawn_scoped(scope, move || {
                                        heather_elab::mark_thread_has_decode_stack();
                                        let done = std::panic::catch_unwind(
                                            std::panic::AssertUnwindSafe(move || {
                                                prepared.execute(collect_timings)
                                            }),
                                        );
                                        let _ = tx.send(done);
                                    })
                                    .expect("spawn module worker");
                                in_flight += 1;
                            }
                        }
                    }
                    if total_done == n || in_flight == 0 {
                        break;
                    }
                    let done = match rx.recv().expect("module worker finished") {
                        Ok(done) => done,
                        Err(panic) => std::panic::resume_unwind(panic),
                    };
                    in_flight -= 1;
                    let idx = done.index;
                    let outcome = semantic.commit_parallel(done);
                    let blocked = semantic.blocked_by_import(&modules[idx].name);
                    outcomes[idx] = Some((outcome, blocked));
                    total_done += 1;
                    for &d in &dependents[idx] {
                        remaining_deps[d] -= 1;
                        if remaining_deps[d] == 0 {
                            ready_queue.push(d);
                        }
                    }
                    while next_emit < n && outcomes[next_emit].is_some() {
                        let (out, blk) = outcomes[next_emit].take().unwrap();
                        emit_outcome(&modules[next_emit], out, blk);
                        next_emit += 1;
                    }
                }
            });
        } else {
            let mut checked = vec![false; modules.len()];
            let mut pending: Vec<usize> = (0..modules.len()).collect();
            while !pending.is_empty() {
                let ready = |i: usize, checked: &[bool]| {
                    imports[i].iter().all(|d| position.get(d.as_str()).is_none_or(|&j| checked[j]))
                };
                let first_ready = pending.iter().position(|&i| ready(i, &checked));
                let has_second_ready = first_ready.is_some_and(|pos| {
                    pending[pos + 1..].iter().any(|&i| ready(i, &checked))
                });
                let pick = if has_second_ready {
                    pending
                        .iter()
                        .position(|&i| {
                            ready(i, &checked)
                                && !semantic.built_elsewhere(&modules[i], &imports[i], lint_profiles[i])
                        })
                        .or(first_ready)
                        .unwrap_or(0)
                } else {
                    first_ready.unwrap_or(0)
                };
                let i = pending.remove(pick);
                checked[i] = true;
                let m = &modules[i];
                elab.reset_value_metrics();
                let outcome = semantic.check_with_imports(&mut elab, m, lint_profiles[i], Some(&imports[i]));
                if report_metrics {
                    if let Some(snapshot) = elab.value_metrics() {
                        eprintln!("value metrics {}: {snapshot:?}", display_path(&m.path, path));
                    }
                    // The typing seam's conversion-miss table for this module
                    // (non-empty only under the `value-metrics` feature). A
                    // replayed import records nothing, so with `--cache` the
                    // excerpts are the root module's own.
                    if let Some(report) = elab.value_conv_miss_report().filter(|r| !r.is_empty()) {
                        eprint!("{report}");
                    }
                }
                let blocked = semantic.blocked_by_import(&m.name);
                emit_outcome(m, outcome, blocked);
            }
        }
        if root_ok && opts.only.is_some() {
            let unmet = semantic.only_unmet();
            if !unmet.is_empty() {
                root_ok = false;
                failed = true;
                eprintln!(
                    "{}: --only named {} that no module of the closure declares",
                    color::error_label(stderr_color),
                    unmet.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "),
                );
            }
        }
        if root_ok && opts.deny_axioms {
            let violations = elab.axiom_violations();
            if !violations.is_empty() {
                root_ok = false;
                failed = true;
                for report in violations {
                    let names = report
                        .axioms
                        .iter()
                        .map(|a| a.axiom.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    eprintln!(
                        "{}: `{}` depends on forbidden axiom{} {names}",
                        color::error_label(stderr_color),
                        report.target,
                        if report.axioms.len() == 1 { "" } else { "s" },
                    );
                }
            }
        }
        // A green line that leaned on directives says how many refusals it
        // matched, so it never reads like a file where everything checked.
        let refusals = match refusals_matched {
            0 => String::new(),
            n => format!(", {n} expected refusal{} matched", if n == 1 { "" } else { "s" }),
        };
        if root_ok && opts.only.is_some() {
            // Reserved wording, like `(cache)`: a `--only` run never reads
            // as a check of the module (`docs/infrastructure/check-only-design.md` §3).
            println!(
                "{path}: {} (only) — {} declaration{} elaborated for --only, {} replayed{refusals}",
                color::success("ok", stdout_color),
                forced_items,
                if forced_items == 1 { "" } else { "s" },
                semantic.replayed_items(),
            );
        } else if root_ok {
            match (&cache, before) {
                // The bare `ok` is reserved for a full check, so a green line
                // from a cached run can never be mistaken for one — and a gate
                // can mechanically demand the absence of `(cache)`.
                (Some(c), Some(before)) => {
                    let n = c.counts().since(&before);
                    // Modules moved onto a changed world are replays too,
                    // and said so only when there are any
                    // (`docs/infrastructure/module-interface-cutoff-design.md`).
                    let relocated = match semantic.relocated() {
                        0 => String::new(),
                        k => format!(" ({k} moved onto a changed dependency world)"),
                    };
                    // A replay a stored verdict vouched for whole asked
                    // nothing about its declarations
                    // (`docs/infrastructure/module-dag-design.md` §13).
                    let relocated = match n.replay_hits {
                        0 => relocated,
                        k => format!("{relocated} ({k} vouched for whole)"),
                    };
                    println!(
                        "{path}: {} (cache) — {} declaration{} kernel-checked, {} accepted \
                         from cache, {} semantic module{} replayed{relocated}, {} declaration{} \
                         replayed after an edit{refusals}",
                        color::success("ok", stdout_color),
                        n.checked,
                        if n.checked == 1 { "" } else { "s" },
                        n.hits,
                        semantic.hits(),
                        if semantic.hits() == 1 { "" } else { "s" },
                        semantic.replayed_items(),
                        if semantic.replayed_items() == 1 { "" } else { "s" },
                    );
                }
                _ if refusals_matched > 0 => println!(
                    "{path}: {} — {}",
                    color::success("ok", stdout_color),
                    &refusals[2..],
                ),
                _ => println!("{path}: {}", color::success("ok", stdout_color)),
            }
        }
    }
    // Dumped before the cache is saved, and unconditionally: a run that ends
    // in diagnostics is exactly when attribution is consulted.
    drop(run_scope);
    if let Some(dest) = &opts.timings
        && let Err(e) = stats::dump(dest, &stats::take_rows())
    {
        eprintln!("timings: could not write: {e}");
    }
    if let Some(c) = &cache
        && let Err(e) = c.save()
    {
        // Not a check failure: the answer stands, only the next run pays for
        // it again. Loud anyway, since a cache that silently never persists
        // looks exactly like a cache that never helps.
        eprintln!("cache: could not write {}: {e}", opts.cache_dir.display());
    }
    (ExitCode::from(if failed { 1 } else { 0 }), pending_fixes)
}

/// Populate an elaborator for a read-only inspection command. These commands
/// deliberately do not use the declaration cache's trusted quick gate: a
/// semantic module hit is decoded, kernel-checked and replayed exactly as it
/// is for `check`, while a miss takes the ordinary source path and publishes
/// the resulting image for the next inspection.
fn check_inspection_modules(
    opts: &Opts,
    elab: &mut Elaborator,
    modules: &[loader::Module],
) -> Result<(), (usize, Vec<heather_elab::ElabError>)> {
    let mut semantic = SemanticSession::new(opts.cache.then(|| opts.cache_dir.clone()))
        .with_freshness(opts.images);
    let mod_refs: Vec<&loader::Module> = modules.iter().collect();
    semantic.expect_modules(&mod_refs);
    for (i, m) in modules.iter().enumerate() {
        let outcome = semantic.check(elab, m, m.lint_profile());
        for notice in &outcome.notices {
            eprintln!("{notice}");
        }
        if !outcome.errors.is_empty() {
            return Err((i, outcome.errors));
        }
        // Inspection commands have historically omitted warnings. The shared
        // session has already drained them at their source boundary.
    }
    Ok(())
}

/// `heather axioms <target> [--json] <root>` checks the import closure and
/// reports the deterministic shortest path from `target` to every assumption.
fn axioms(opts: &Opts, target: &str, files: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    for path in files {
        let mut elab = match Elaborator::with_prelude() {
            Ok(e) => e,
            Err(e) => {
                eprintln!(
                    "{}: the prelude failed to check: {e}",
                    color::internal_error_label(stderr_color)
                );
                return ExitCode::from(2);
            }
        };
        let root_path = Path::new(path);
        let search = search_for_path(root_path, &opts.search);
        let roots = match roots_for_path(root_path, &search) {
            Ok(roots) => roots,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        };
        let root_refs = roots.iter().map(PathBuf::as_path).collect::<Vec<_>>();
        let modules = match loader::load_many(&root_refs, &search) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("{}: {}", color::error_label(stderr_color), e.msg);
                return ExitCode::from(2);
            }
        };
        if let Err((module, errs)) =
            check_inspection_modules(opts, &mut elab, &modules)
        {
            let m = &modules[module];
            let shown = display_path(&m.path, path);
            for e in &errs {
                eprint!(
                    "{}",
                    color::diagnostic(
                        &e.render_snippet(&m.src, &shown),
                        color::Severity::Error,
                        stderr_color,
                    )
                );
            }
            eprintln!("\n{shown}: not checked, so there is no axiom report");
            return ExitCode::from(1);
        }
        let report = match elab.axiom_report(target) {
            Ok(r) => r,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(1);
            }
        };
        if opts.json {
            println!("{{");
            println!("  \"target\": {},", json_str(&report.target));
            println!("  \"is_axiom\": {},", report.is_axiom);
            println!(
                "  \"direct\": [{}],",
                report.direct.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", ")
            );
            println!("  \"axioms\": [");
            for (i, a) in report.axioms.iter().enumerate() {
                let path = a.path.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(", ");
                println!(
                    "    {{\"name\": {}, \"kind\": {}, \"path\": [{}]}}{}",
                    json_str(&a.axiom),
                    json_str(a.kind.as_str()),
                    path,
                    if i + 1 == report.axioms.len() { "" } else { "," }
                );
            }
            println!("  ]");
            println!("}}");
        } else if report.axioms.is_empty() {
            println!("{}: no axioms", report.target);
        } else {
            println!("{}:", report.target);
            for a in &report.axioms {
                println!("  {} ({})", a.axiom, a.kind.as_str());
                println!("    {}", a.path.join(" -> "));
            }
        }
    }
    ExitCode::from(0)
}

/// `heather obligations [--json] <file>` — every obligation-bearing field of
/// every such declaration in the file, with its state, its provenance and the
/// statement it owes (`docs/language/classes/obligation-records-design.md` §6).
///
/// It **checks the file first**, and prints nothing if the check fails: under
/// inline-first a listed file is a certified file, so the `state` column never
/// says "open" and a listing is never a to-do list. What it is for is the
/// Q2 verdict's "distinguish provenance on inspection" — and, for an AI-facing
/// tool, knowing what a declaration owes and who discharged it before editing
/// it.
fn obligations(opts: &Opts, files: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    for path in files {
        let mut elab = match Elaborator::with_prelude() {
            Ok(e) => e,
            Err(e) => {
                eprintln!(
                    "{}: the prelude failed to check: {e}",
                    color::internal_error_label(stderr_color)
                );
                return ExitCode::from(2);
            }
        };
        let modules = match loader::load(Path::new(path), &opts.search) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("{}: {}", color::error_label(stderr_color), e.msg);
                return ExitCode::from(2);
            }
        };
        if let Err((module, errs)) =
            check_inspection_modules(opts, &mut elab, &modules)
        {
            let m = &modules[module];
            let shown = display_path(&m.path, path);
            for e in &errs {
                eprint!(
                    "{}",
                    color::diagnostic(
                        &e.render_snippet(&m.src, &shown),
                        color::Severity::Error,
                        stderr_color,
                    )
                );
            }
            eprintln!("\n{shown}: not checked, so there is nothing to list");
            return ExitCode::from(1);
        }
        let rows = elab.obligations();
        if opts.json {
            println!("[");
            for (i, o) in rows.iter().enumerate() {
                println!(
                    "  {{\"owner\": {}, \"path\": {}, \"field\": {}, \"state\": {}, \
                     \"provenance\": {}, \"statement\": {}}}{}",
                    json_str(&o.owner),
                    json_str(&o.path),
                    json_str(&o.field),
                    json_str(o.state),
                    match o.provenance {
                        Some(p) => json_str(p.as_str()),
                        None => "null".to_string(),
                    },
                    json_str(&o.statement),
                    if i + 1 == rows.len() { "" } else { "," }
                );
            }
            println!("]");
            continue;
        }
        let w = |f: fn(&heather_elab::Obligation) -> &str| {
            rows.iter().map(|o| f(o).chars().count()).max().unwrap_or(0)
        };
        let (wo, wf, ws) = (w(|o| &o.owner).max(5), w(|o| &o.field).max(5), w(|o| o.state).max(5));
        println!(
            "{:wo$}  {:wf$}  {:ws$}  {:10}  statement",
            "owner", "field", "state", "provenance"
        );
        for o in rows {
            println!(
                "{:wo$}  {:wf$}  {:ws$}  {:10}  {}",
                o.owner,
                o.field,
                o.state,
                o.provenance.map(|p| p.as_str()).unwrap_or("—"),
                o.statement
            );
        }
        if rows.is_empty() {
            println!("(no obligation-bearing declarations)");
        }
    }
    ExitCode::from(0)
}

/// JSON string escaping, by hand: the workspace above the kernel stays
/// dependency-light (`issues/dependency-policy.md`), and this is the whole of
/// what a serializer would do for these six fields.
fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The root keeps the spelling the user typed; an imported module is named by
/// its resolved path, since the user never wrote one.
fn display_path(module_path: &Path, root_arg: &str) -> String {
    match Path::new(root_arg).canonicalize() {
        Ok(c) if c == module_path => root_arg.to_string(),
        Ok(c) if c.is_dir() => match module_path.strip_prefix(&c) {
            Ok(rel) => Path::new(root_arg).join(rel).display().to_string(),
            Err(_) => module_path.display().to_string(),
        },
        _ => module_path.display().to_string(),
    }
}

/// A file is one root. A directory is the deterministic set of modules it
/// can name: its own `.hthr` files, and every file in a folder below it
/// (dot-folders aside, as in the loader's lower tier) whose stem no search
/// directory answers itself. Such a file is exactly what `import <stem>` from
/// the directory reaches, so the library keeps its modules in folders and
/// `heather check lib/std` still checks all of them. A nested file shadowed by
/// a search directory's own (a private `shadow/base.hthr` under a public
/// `base.hthr`) is no root: no import from outside can name it.
pub(crate) fn roots_for_path(path: &Path, search: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    if !path.is_dir() {
        return Ok(vec![path.to_path_buf()]);
    }
    let mut roots = hthr_files(path)?;
    let answered = |stem: &std::ffi::OsStr| {
        search.iter().any(|dir| dir.join(stem).with_extension("hthr").is_file())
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
        return Err(format!("directory `{}` contains no `.hthr` files", path.display()));
    }
    Ok(roots)
}

fn hthr_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    std::fs::read_dir(dir)
        .map_err(|e| format!("cannot read directory `{}`: {e}", dir.display()))?
        .filter_map(|entry| match entry {
            Ok(entry) if entry.path().extension().is_some_and(|ext| ext == "hthr") && entry.path().is_file() => {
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
            Ok(entry) if entry.path().is_dir() && !entry.file_name().to_string_lossy().starts_with('.') => {
                Some(Ok(entry.path()))
            }
            Ok(_) => None,
            Err(e) => Some(Err(format!("cannot read directory `{}`: {e}", dir.display()))),
        })
        .collect()
}

/// One of `--build-jobs`' worker processes, as its scheduler sees it.
struct BuildWorker {
    child: std::process::Child,
    /// Closed to let the worker leave.
    stdin: Option<std::process::ChildStdin>,
    /// Its standard error, a file: the diagnostics of every module it built.
    log: PathBuf,
    /// The module it is building (its index in the plan) and where that
    /// build's diagnostics begin in the log.
    job: Option<(usize, u64)>,
    jobs_done: usize,
    /// The plan's modules its session has loaded: what it built, and their
    /// closures.
    held: Vec<bool>,
}

/// When a build worker has done enough: every process under `scripts/test`
/// has a CPU rail and an address-space rail of its own, and a worker spends
/// them on every module it builds.
struct Retire {
    cpu_ms: u64,
    rss_kb: u64,
}

impl Retire {
    /// A third of the CPU rail and a quarter of the address-space rail this
    /// process (and so its children) runs under, as `/proc/self/limits`
    /// states them; with no address-space rail, a quarter of the suite's
    /// 6 GiB.
    fn from_rails() -> Retire {
        let limits = std::fs::read_to_string("/proc/self/limits").unwrap_or_default();
        let rail = |name: &str| -> Option<u64> {
            limits.lines().find_map(|line| line.strip_prefix(name)?.split_whitespace().next()?.parse().ok())
        };
        Retire {
            cpu_ms: rail("Max cpu time").map_or(u64::MAX, |seconds: u64| seconds.saturating_mul(1000) / 3),
            rss_kb: rail("Max address space").unwrap_or(6 << 30) / 4 / 1024,
        }
    }

    fn due(&self, cpu_ms: u64, rss_kb: u64) -> bool {
        cpu_ms > self.cpu_ms || rss_kb > self.rss_kb
    }
}

/// `--build-worker`: build each module named on standard input, in one
/// session, and answer each on standard output. A request is a line holding
/// a module's file; the module is checked over its closure as `heather
/// check <module file>` checks it, with the diagnostics on standard error,
/// and the answer is a line `ok|failed\t<cpu ms>\t<rss kB>`, the
/// CPU this process has used and the memory it holds, which the scheduler
/// retires it by ([`Retire`]). The session keeps every module it has
/// checked, so a later module's closure is loaded only where it is new. The
/// verdicts it recorded are saved after each module, as a process per
/// module saved them.
fn build_worker(opts: &Opts) -> ExitCode {
    use std::io::{BufRead, Write};
    let (cache, rejected) = Cache::open(opts.cache_dir.clone());
    let cache = Arc::new(cache);
    let mut elab = match Elaborator::with_prelude() {
        Ok(e) => e,
        Err(e) => {
            eprintln!("the prelude failed to check: {e}");
            return ExitCode::from(2);
        }
    };
    elab.set_review_lints(opts.review);
    elab.set_meaning_check(opts.meaning_check);
    elab.set_kernel_workers(
        opts.kernel_workers.or_else(heather_elab::kernel_workers_from_env).unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
    );
    cache.begin_run();
    elab.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    let mut semantic =
        SemanticSession::new(Some(opts.cache_dir.clone())).with_freshness(opts.images).without_process_world();
    if opts.expectations {
        semantic = semantic.with_expectations();
    }
    // Every module given to the session, and those of them that did not
    // check.
    let mut given = std::collections::HashSet::new();
    let mut unchecked = std::collections::HashSet::new();
    let mut rejected = rejected.as_ref().and_then(|r| r.message());
    let file_stamp = |p: &Path| {
        std::fs::metadata(p).ok().map(|m| (m.modified().ok(), m.len()))
    };
    let entries_path = opts.cache_dir.join("entries-v1.tsv");
    let journal_path = opts.cache_dir.join("entries-v1.d");
    let mut entries_stamp = file_stamp(&entries_path);
    let mut journal_stamp = file_stamp(&journal_path);
    for line in std::io::stdin().lock().lines().map_while(Result::ok) {
        let cur_entries = file_stamp(&entries_path);
        let cur_journal = file_stamp(&journal_path);
        if cur_entries != entries_stamp {
            if let Ok(loaded) = heather_cache::store::Store::load(
                opts.cache_dir.clone(),
                heather_cache::KERNEL_SEMANTICS,
            ) {
                cache.merge_store(loaded);
            }
            entries_stamp = cur_entries;
            journal_stamp = cur_journal;
        } else if cur_journal != journal_stamp {
            cache.refresh_journal();
            journal_stamp = cur_journal;
        }
        let path = line.as_str();
        if let Some(message) = rejected.take() {
            eprintln!("{message}");
        }
        let mut ok = true;
        match loader::load(Path::new(path), &opts.search) {
            Err(e) => {
                eprintln!("{}", e.msg);
                ok = false;
            }
            Ok(modules) => {
                for m in &modules {
                    if !given.insert(m.name.clone()) {
                        ok &= !unchecked.contains(&m.name);
                        continue;
                    }
                    let outcome = semantic.check(&mut elab, m, m.lint_profile());
                    for notice in &outcome.notices {
                        eprintln!("{notice}");
                    }
                    let errors = if semantic.blocked_by_import(&m.name) {
                        outcome.errors
                    } else if outcome.expected_refusals > 0 || !opts.expectations {
                        outcome.errors
                    } else {
                        expect::judge(&m.src, outcome.errors).errors
                    };
                    if errors.is_empty() {
                        continue;
                    }
                    ok = false;
                    unchecked.insert(m.name.clone());
                    let shown = m.path.display().to_string();
                    for e in &errors {
                        eprintln!("{}\n", e.render_snippet(&m.src, &shown));
                    }
                    eprintln!("{shown}: {} error{}", errors.len(), if errors.len() == 1 { "" } else { "s" });
                }
                semantic.trim_states(6, true);
            }
        }
        if let Err(e) = cache.save() {
            eprintln!("cache: could not write {}: {e}", opts.cache_dir.display());
        } else {
            entries_stamp = file_stamp(&entries_path);
            journal_stamp = file_stamp(&journal_path);
        }
        let (cpu_ms, rss_kb) = process_use();
        let mut out = std::io::stdout().lock();
        if writeln!(out, "{}\t{cpu_ms}\t{rss_kb}", if ok { "ok" } else { "failed" }).and_then(|()| out.flush()).is_err() {
            break;
        }
    }
    ExitCode::SUCCESS
}

/// The CPU this process has used, in milliseconds, and the memory it holds
/// now, in kilobytes, as `/proc` states them (zero where there is none).
/// The scheduler retires a worker by them, so neither has to be exact: the
/// clock tick is taken to be Linux's hundredth of a second.
fn process_use() -> (u64, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    // After the command's closing parenthesis, `utime` and `stime` are the
    // twelfth and thirteenth fields.
    let ticks: u64 = stat
        .rsplit_once(')')
        .map(|(_, rest)| rest.split_whitespace().skip(11).take(2).filter_map(|f| f.parse::<u64>().ok()).sum())
        .unwrap_or(0);
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let rss_kb = status
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:")?.split_whitespace().next()?.parse().ok())
        .unwrap_or(0);
    (ticks * 10, rss_kb)
}

/// A directory target's imports may name modules kept below it, beside the
/// roots `roots_for_path` takes from there:
/// the target joins the search directories, and the loader looks below every
/// search directory after a miss in them (so a private `shadow/base.hthr`
/// cannot shadow or conflict with the public `base.hthr`). Module names
/// remain flat: duplicate names below are still ambiguous.
/// `--build-jobs`: elaborate the modules of `modules` that have no image,
/// over `jobs` worker processes (`docs/infrastructure/module-dag-design.md` §12). A
/// module is started once every module of its closure has an image, longest
/// remaining chain first, measured in source bytes. One that fails is
/// reported with the tail of its output and leaves its dependents unbuilt;
/// the check that follows elaborates and reports them as usual.
///
/// A worker ([`build_worker`]) builds one module after another in one
/// session, so a closure it has loaded for one module is not loaded again
/// for the next: a process per module replayed every module's closure,
/// which was two fifths of the step's CPU. A module goes to the idle worker
/// that holds most of its closure. A worker is retired once it has spent a
/// third of its CPU rail or holds a quarter of its address-space rail
/// ([`Retire`]), so a module still has most of a rail to itself; one whose
/// worker dies under it after other modules is built again by a worker of
/// its own before it is called failed.
fn build_ahead(opts: &Opts, search: &[PathBuf], modules: Vec<loader::Module>, jobs: usize) {
    use heather_cli::semantic::{BuildPlan, BuildState};
    let mut plan = BuildPlan::new(opts.cache_dir.clone(), opts.images, modules);
    let n = plan.modules().len();
    let mut dependents = vec![Vec::new(); n];
    for i in 0..n {
        for d in plan.imports(i) {
            dependents[d].push(i);
        }
    }
    // In the loader's order every importer comes after what it imports.
    let mut chain = vec![0usize; n];
    for i in (0..n).rev() {
        chain[i] = plan.modules()[i].src.len() + dependents[i].iter().map(|&d| chain[d]).max().unwrap_or(0);
    }
    // `--build-first`: the modules below a named directory, and their
    // closures (an importer comes after its imports, so walking back reaches
    // every import after its importers).
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let firsts: Vec<PathBuf> = opts.build_first.iter().map(|d| canon(d)).collect();
    let mut first = vec![false; n];
    for i in (0..n).rev() {
        first[i] |= firsts.iter().any(|d| canon(&plan.modules()[i].path).starts_with(d));
        if first[i] {
            for d in plan.imports(i).collect::<Vec<_>>() {
                first[d] = true;
            }
        }
    }
    // What each module's closure holds, for placing a module with the
    // worker that already has most of it loaded.
    let mut closure: Vec<Vec<usize>> = Vec::with_capacity(n);
    for i in 0..n {
        let mut held: Vec<usize> = plan.imports(i).flat_map(|d| closure[d].iter().copied().chain([d])).collect();
        held.sort_unstable();
        held.dedup();
        closure.push(held);
    }
    let exe = std::env::current_exe().expect("the running binary");
    let logs = std::env::temp_dir().join(format!("heather-build-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&logs);
    let retire = Retire::from_rails();
    let (tx, rx) = std::sync::mpsc::channel::<(usize, Option<String>)>();
    let mut workers: std::collections::BTreeMap<usize, BuildWorker> = Default::default();
    let mut next_worker = 0usize;
    let mut started = vec![false; n];
    let mut retried = vec![false; n];
    // Seconds since the step began: when each module started and finished.
    let clock = std::time::Instant::now();
    let (mut start, mut end) = (vec![None; n], vec![None::<f64>; n]);
    let (mut built, mut failed) = (0usize, Vec::new());
    let tail = |log: &Path, from: u64| {
        let text = std::fs::read(log).unwrap_or_default();
        let text = String::from_utf8_lossy(text.get(from as usize..).unwrap_or_default());
        let tail: Vec<&str> = text.lines().rev().take(12).collect();
        tail.into_iter().rev().collect::<Vec<_>>().join("\n")
    };
    loop {
        plan.refresh();
        while workers.len() < jobs || workers.values().any(|w| w.job.is_none()) {
            let Some(i) = (0..n)
                .filter(|&i| !started[i] && plan.state(i) == BuildState::Ready)
                .max_by_key(|&i| (first[i], chain[i], std::cmp::Reverse(i)))
            else {
                break;
            };
            // The idle worker holding most of the module's closure; a new
            // one when every worker is busy.
            let idle = workers
                .iter()
                .filter(|(_, w)| w.job.is_none())
                .max_by_key(|(id, w)| (closure[i].iter().filter(|&&d| w.held[d]).count(), std::cmp::Reverse(**id)))
                .map(|(id, _)| *id);
            let id = match idle {
                Some(id) => id,
                None => {
                    let mut cmd = std::process::Command::new(&exe);
                    cmd.arg("check").arg("--cache-dir").arg(&opts.cache_dir);
                    if opts.images == ImageFreshness::AcceptStale {
                        cmd.arg("--accept-stale-images");
                    }
                    if opts.expectations {
                        cmd.arg("--expectations");
                    }
                    for dir in search {
                        cmd.arg("-L").arg(dir);
                    }
                    cmd.arg("--build-worker");
                    let id = next_worker;
                    let log = logs.join(format!("worker-{id}.log"));
                    let spawned = std::fs::File::create(&log).and_then(|err| {
                        cmd.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(err).spawn()
                    });
                    let mut child = match spawned {
                        Ok(child) => child,
                        Err(e) => {
                            started[i] = true;
                            failed.push(format!("{}: could not start: {e}", plan.modules()[i].name));
                            continue;
                        }
                    };
                    next_worker += 1;
                    let (stdin, stdout) = (child.stdin.take().expect("piped"), child.stdout.take().expect("piped"));
                    let tx = tx.clone();
                    std::thread::spawn(move || {
                        use std::io::BufRead;
                        for line in std::io::BufReader::new(stdout).lines().map_while(Result::ok) {
                            if tx.send((id, Some(line))).is_err() {
                                return;
                            }
                        }
                        let _ = tx.send((id, None));
                    });
                    workers.insert(id, BuildWorker { child, stdin: Some(stdin), log, job: None, jobs_done: 0, held: vec![false; n] });
                    id
                }
            };
            let m = &plan.modules()[i];
            let w = workers.get_mut(&id).expect("chosen");
            let from = std::fs::metadata(&w.log).map_or(0, |log| log.len());
            let sent = {
                use std::io::Write;
                let stdin = w.stdin.as_mut().expect("open while it serves");
                writeln!(stdin, "{}", m.path.display()).and_then(|()| stdin.flush())
            };
            if sent.is_err() {
                // It died between jobs; its reader says so, and the module
                // goes to another.
                w.stdin = None;
                w.job = Some((usize::MAX, from));
                continue;
            }
            started[i] = true;
            start[i] = Some(clock.elapsed().as_secs_f64());
            w.job = Some((i, from));
        }
        if workers.values().all(|w| w.job.is_none()) {
            break;
        }
        let Ok((id, message)) = rx.recv() else { break };
        // A worker already retired closes its output as it leaves.
        let Some(w) = workers.get_mut(&id) else { continue };
        match message {
            Some(line) => {
                let Some((i, from)) = w.job.take() else { continue };
                let mut fields = line.split('\t');
                let ok = fields.next() == Some("ok");
                let cpu_ms: u64 = fields.next().and_then(|f| f.parse().ok()).unwrap_or(0);
                let rss_kb: u64 = fields.next().and_then(|f| f.parse().ok()).unwrap_or(0);
                end[i] = Some(clock.elapsed().as_secs_f64());
                w.jobs_done += 1;
                w.held[i] = true;
                for &d in &closure[i] {
                    w.held[d] = true;
                }
                if ok {
                    built += 1;
                } else {
                    failed.push(format!("{} (failed):\n{}", plan.modules()[i].name, tail(&w.log, from)));
                }
                if retire.due(cpu_ms, rss_kb) {
                    let mut w = workers.remove(&id).expect("present");
                    drop(w.stdin.take());
                    let _ = w.child.wait();
                    let _ = std::fs::remove_file(&w.log);
                }
            }
            None => {
                let mut w = workers.remove(&id).expect("present");
                drop(w.stdin.take());
                let status = w.child.wait().map(|s| s.to_string()).unwrap_or_else(|e| e.to_string());
                let lines = w.job.filter(|(i, _)| *i != usize::MAX).map(|(i, from)| (i, tail(&w.log, from)));
                let _ = std::fs::remove_file(&w.log);
                let Some((i, lines)) = lines else { continue };
                if w.jobs_done > 0 && !retried[i] {
                    // It may have died of what it had spent on the modules
                    // before this one: a worker of its own decides.
                    retried[i] = true;
                    started[i] = false;
                } else {
                    end[i] = Some(clock.elapsed().as_secs_f64());
                    failed.push(format!("{} ({status}):\n{lines}", plan.modules()[i].name));
                }
            }
        }
    }
    for (_, mut w) in workers {
        drop(w.stdin.take());
        let _ = w.child.wait();
        let _ = std::fs::remove_file(&w.log);
    }
    let _ = std::fs::remove_dir(&logs);
    if let Some(path) = &opts.build_times {
        // A module was ready when the last of its imports built here finished
        // (at the start if none was); the gap to its start is the wait for a
        // job. Following `readied_by` back from the last row is the chain
        // that set the step's length.
        let mut rows: Vec<usize> = (0..n).filter(|&i| end[i].is_some()).collect();
        rows.sort_by(|&a, &b| end[a].partial_cmp(&end[b]).expect("finite"));
        let mut tsv = String::from("module\tready_s\tstart_s\tend_s\twall_s\treadied_by\n");
        for i in rows {
            let by = plan.imports(i).filter(|&d| end[d].is_some()).max_by(|&a, &b| end[a].partial_cmp(&end[b]).expect("finite"));
            let ready = by.and_then(|d| end[d]).unwrap_or(0.0);
            let (s, e) = (start[i].expect("started"), end[i].expect("finished"));
            let by = by.map_or("-".to_string(), |d| plan.modules()[d].name.to_string());
            tsv.push_str(&format!("{}\t{ready:.1}\t{s:.1}\t{e:.1}\t{:.1}\t{by}\n", plan.modules()[i].name, e - s));
        }
        if let Err(e) = std::fs::write(path, tsv) {
            eprintln!("build: cannot write `{}`: {e}", path.display());
        }
    }
    for f in &failed {
        eprintln!("build: {f}");
    }
    eprintln!("build: {built} module{} built ahead, {} failed", if built == 1 { "" } else { "s" }, failed.len());
}

/// `--unbuilt`: the modules of every path's load without an image, read off
/// image headers as [`build_ahead`] plans, in the loader's order.
fn unbuilt(opts: &Opts, files: &[String]) -> ExitCode {
    use heather_cli::semantic::{BuildPlan, BuildState};
    let stderr_color = color::stderr_enabled();
    let mut missing = std::collections::BTreeSet::new();
    for path in files {
        let root_path = Path::new(path);
        let search = search_for_path(root_path, &opts.search);
        let roots = match roots_for_path(root_path, &search) {
            Ok(roots) => roots,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        };
        let root_refs = roots.iter().map(PathBuf::as_path).collect::<Vec<_>>();
        let modules = match loader::load_many(&root_refs, &search) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("{}: {}", color::error_label(stderr_color), e.msg);
                return ExitCode::from(2);
            }
        };
        let plan = BuildPlan::new(opts.cache_dir.clone(), opts.images, modules);
        for (i, m) in plan.modules().iter().enumerate() {
            if plan.state(i) != BuildState::Built && missing.insert(m.name.clone()) {
                println!("{}", m.name);
            }
        }
    }
    ExitCode::from(if missing.is_empty() { 0 } else { 1 })
}

pub(crate) fn search_for_path(path: &Path, configured: &[PathBuf]) -> Vec<PathBuf> {
    let mut search = configured.to_vec();
    if path.is_dir() && !same_search_dir(&search, path) {
        search.push(path.to_path_buf());
    }
    search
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
