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
mod env_cmd;
mod eval;
mod fix;
mod fmt;
mod limits;
mod lift_obj;
mod audit_obj;
mod perf_obj;
mod perf_heatmap;
mod perf_fit;
mod perf_sim;
mod perf_superopt;
mod perf_mine_rules;
mod native;
mod owned;
mod probe;
mod rails;
mod report;
mod sat;
mod show;
mod web_bundle;

/// `HEATHER_LEXER=linked` has every source cut into tokens by Heather's own
/// scanner, compiled from `lib/lang/lexer/lexer_span.hthr` and linked into
/// this binary, in place of the Rust lexer's own loop
/// (`issues/self-lexer-linked.md`). The linked literal reader decodes
/// escapes. Heather also decodes numerals and checks slot indices. Rust
/// constructs the tokens and formats diagnostics.
fn choose_lexer() {
    match std::env::var("HEATHER_LEXER").as_deref() {
        Ok("linked") => {
            #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
            heather_syntax::lexer::ScannedLexer {
                scan: heather_linked::scanner::token,
                literal: Some(heather_linked::scanner::literal),
                numeral: Some(heather_linked::owned::lex_numeral),
                slot: Some(heather_linked::owned::lex_slot),
            }.install();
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

/// Set allocator defaults once at process startup, keeping explicit overrides.
/// Use one glibc arena (`MALLOC_ARENA_MAX=1`) on every local command.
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
///
/// A local owned compile also needs mimalloc to release large mappings
/// between collections. Reserving arenas kept enough virtual address space
/// to stop CutSat's cold lowering at 6 GiB with less than 3 GiB resident
/// (issues/native-linked-gate-fails-under-load.md).
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn one_malloc_arena(command: Option<&str>) {
    use std::os::unix::process::CommandExt;
    let glibc = std::env::var_os("MALLOC_ARENA_MAX").is_none();
    let owned = command == Some("compile-owned") && std::env::var_os("MIMALLOC_ARENA_RESERVE").is_none();
    if !glibc && !owned { return; }
    let (Ok(exe), Some(name)) = (std::env::current_exe(), std::env::args_os().next()) else { return };
    let mut child = std::process::Command::new(exe);
    if glibc { child.env("MALLOC_ARENA_MAX", "1"); }
    if owned { child.env("MIMALLOC_ARENA_RESERVE", "0"); }
    let _ = child.arg0(name).args(std::env::args_os().skip(1)).exec();
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn one_malloc_arena(_command: Option<&str>) {}

fn main() -> ExitCode {
    if let Some(ro) = heather_cli::toolchain::discover_toolchain_cache(std::env::current_exe().ok().as_deref()) {
        heather_cache::set_readonly_dir(ro);
    }
    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    heather_cli::runs::set_typed(raw_args.clone());
    rails::quiet_broken_pipe();
    // The front door (`heather_cli::args`, docs/infrastructure/cli-design.md
    // §4): the command line is checked against its command's declaration
    // and handed on in one spelling, or refused here with a coded
    // diagnostic, or answered (help, version). Everything after this reads
    // the canonical line.
    let mut raw_args = match heather_cli::args::front_door(&raw_args) {
        Ok(heather_cli::args::Outcome::Run(line)) => line,
        Ok(heather_cli::args::Outcome::Print { text, stdout, code }) => {
            if stdout { print!("{text}") } else { eprint!("{text}") }
            return ExitCode::from(code);
        }
        Err(refusal) => {
            eprint!("{}", color::cli_error(&refusal.render(), color::stderr_enabled()));
            return ExitCode::from(2);
        }
    };
    // `heather x <task>`: the task, in place of this process, with none of
    // a check's rails (the task sets its own) (`heather_cli::x`).
    if raw_args.first().map(String::as_str) == Some("x") {
        return run_task(&raw_args[1..]);
    }
    // `-Z` and `--trace` (and `HEATHER_TRACE`) become the variables they
    // name, before anything reads one and while the process has one
    // thread (`heather_cli::switches`).
    if let Err(refusal) = heather_cli::switches::take(&mut raw_args) {
        eprint!("{}", color::cli_error(&refusal.render(), color::stderr_enabled()));
        return ExitCode::from(2);
    }
    if let Some(code) = daemon::try_client_fast_path(&raw_args) {
        return code;
    }
    let mut args = raw_args;
    // The limits are set before `one_malloc_arena` executes this binary
    // again: a limit survives `exec`, and the second process then finds
    // `HEATHER_LIMITS_INHERITED` and applies no workspace default over them.
    let cwd = std::env::current_dir().unwrap_or_default();
    match limits::choose(&mut args, &cwd).and_then(|(limits, source)| limits.apply().map(|()| (limits, source))) {
        Ok((limits, source)) => {
            // `--limits off` is passed on too: a child of a run told to have
            // no limits takes no workspace default either.
            if matches!(source, limits::Source::Flag) || (matches!(source, limits::Source::Workspace(_)) && !limits.is_empty()) {
                limits::mark_inherited();
            }
            limits::set_chosen(limits, source);
        }
        Err(msg) => {
            eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
            return ExitCode::from(2);
        }
    }
    one_malloc_arena(args.first().map(String::as_str));
    for note in heather_cli::args::take_notes() {
        eprintln!("{note}");
    }
    if let Err(msg) = choose_kernel_self_checks() {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        return ExitCode::from(2);
    }
    choose_lexer();
    // From here the process has a second thread: the rails' watcher
    // (`rails.rs`), which reports a stop at a rail (exit 3) or an
    // interrupt (130). A panic that reaches here is an internal error
    // (exit 4), said as one.
    rails::install(args.first().map_or("", String::as_str));
    let code = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        heather_elab::run_on_decode_stack(move || daemon::run_local(args, run))
    })) {
        Ok(code) => code,
        Err(payload) => return rails::panicked(payload.as_ref()),
    };
    report_lexer();
    code
}

fn stdlib_cache_only(
    before: Option<(u64, u64)>,
    from_cache: usize,
    modules_replayed: usize,
    replayed_items: usize,
) -> bool {
    let Some((b_rw, b_ro)) = before else {
        return false;
    };
    let (rw, ro) = heather_cache::hit_sources();
    let d_rw = rw.saturating_sub(b_rw);
    let d_ro = ro.saturating_sub(b_ro);
    d_ro > 0 && d_rw == 0 && (from_cache > 0 || modules_replayed > 0 || replayed_items > 0)
}

/// Runs `heather cache status` or `heather cache prune`.
fn run_cache(args: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    let sub = args.first().map(String::as_str).unwrap_or("status");
    let rest = if args.is_empty() { &[] } else { &args[1..] };
    let writable = heather_cache::default_dir();
    let source = heather_cache::default_dir_source();
    match sub {
        "status" => {
            let json_out = rest.iter().any(|a| a == "--json");
            let st = heather_cli::cache_cmd::status(writable, source);
            if json_out {
                println!("{}", st.render_json());
            } else {
                print!("{}", st.render_human());
            }
            ExitCode::SUCCESS
        }
        "prune" => {
            let mut max_age_days = 30u64;
            let mut max_size: Option<u64> = None;
            let mut dry_run = false;
            let mut it = rest.iter();
            while let Some(arg) = it.next() {
                match arg.as_str() {
                    "--dry-run" => dry_run = true,
                    "--max-age-days" => match it.next().and_then(|v| v.parse::<u64>().ok()) {
                        Some(n) => max_age_days = n,
                        None => {
                            eprintln!("{}: `--max-age-days` needs a non-negative integer", color::error_label(stderr_color));
                            return ExitCode::from(2);
                        }
                    },
                    "--max-size" => match it.next() {
                        Some(v) => match heather_cli::config::parse_size(v) {
                            Ok(n) => max_size = Some(n),
                            Err(msg) => {
                                eprintln!("{}: {msg}", color::error_label(stderr_color));
                                return ExitCode::from(2);
                            }
                        },
                        None => {
                            eprintln!("{}: `--max-size` needs a size (e.g. `500MiB`, `2GiB`)", color::error_label(stderr_color));
                            return ExitCode::from(2);
                        }
                    },
                    other => {
                        eprintln!("{}: unknown option `{other}`", color::error_label(stderr_color));
                        return ExitCode::from(2);
                    }
                }
            }
            let report = heather_cli::cache_cmd::prune_with_max_size(&writable, max_age_days, max_size, dry_run);
            print!("{}", report.render_human(&writable, max_age_days, max_size));
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("{}: unknown `cache` subcommand `{other}` (expected `status` or `prune`)", color::error_label(stderr_color));
            ExitCode::from(2)
        }
    }
}

/// Runs `heather new` or `heather init`.
fn run_new(args: &[String], init: bool) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    let mut dir: Option<PathBuf> = None;
    let mut name: Option<String> = None;
    let mut template = heather_cli::new_cmd::Template::Hybrid;
    let mut picked: Option<&str> = None;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--name" => match it.next() {
                Some(v) => name = Some(v.clone()),
                None => {
                    eprintln!("{}: `--name` needs a value", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
            },
            "--bin" | "--math" | "--lib" | "--dropin" => {
                if let Some(prev) = picked {
                    eprintln!("{}: pick one template flag (got both `{prev}` and `{arg}`)", color::error_label(stderr_color));
                    return ExitCode::from(2);
                }
                picked = Some(arg.as_str());
                template = match arg.as_str() {
                    "--bin" => heather_cli::new_cmd::Template::Bin,
                    "--math" => heather_cli::new_cmd::Template::Math,
                    "--lib" => heather_cli::new_cmd::Template::Lib,
                    "--dropin" => heather_cli::new_cmd::Template::Dropin,
                    _ => unreachable!(),
                };
            }
            other if !other.starts_with('-') => dir = Some(PathBuf::from(other)),
            other => {
                eprintln!("{}: unknown option `{other}`", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        }
    }
    let dir = dir.unwrap_or_else(|| PathBuf::from("."));
    let req = heather_cli::new_cmd::Request { dir, name, template, init };
    match heather_cli::new_cmd::create(&req) {
        Ok(summary) => {
            print!("{summary}");
            ExitCode::SUCCESS
        }
        Err(refusal) => {
            eprint!("{}", color::cli_error(&refusal.render(), stderr_color));
            ExitCode::from(2)
        }
    }
}

/// Builds every active `[targets.<name>]` in `heather.toml` (skipping deleted
/// `optional = true` targets). If no active targets remain, checks `src/`.
fn run_project_build(args: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    let cwd = std::env::current_dir().unwrap_or_default();
    let project = match heather_cli::project::discover(&cwd) {
        Ok(Some(p)) => p,
        Ok(None) => {
            eprintln!("{}: no `{}` found above {}", color::error_label(stderr_color), heather_cli::project::FILE, cwd.display());
            return ExitCode::from(2);
        }
        Err(refusal) => {
            eprint!("{}", color::cli_error(&refusal.render(), stderr_color));
            return ExitCode::from(2);
        }
    };
    let ws = heather_cli::config::workspace(&cwd);
    let search = project.search_roots(&cwd, ws.as_ref());
    let active = project.active_targets(&search);
    if active.is_empty() {
        eprintln!("build: project `{}` has no active targets; checking {}", project.name, project.src.display());
        let mut check_args = vec![project.src.display().to_string()];
        if project.deny_axioms {
            check_args.push("--deny-axioms".into());
        }
        return match parse_check_args(&check_args) {
            Ok((opts, files)) => check(&opts, &files),
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                ExitCode::from(2)
            }
        };
    }
    for target in active {
        let (file, func) = match project.resolve_entry(target, &search) {
            Ok(pair) => pair,
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        };
        let out_default = target.out.as_ref().map(|p| p.display().to_string()).unwrap_or_else(|| target.name.clone());
        let mut owned_args = vec![file.display().to_string(), func];
        match target.kind {
            heather_cli::project::TargetKind::Elf => owned_args.extend(["--elf".to_string(), out_default]),
            heather_cli::project::TargetKind::Asm => owned_args.extend(["--asm".to_string(), format!("{out_default}.s")]),
        }
        if !target.certify {
            owned_args.push("--no-certify".into());
        }
        if let Some(s) = &target.stack {
            owned_args.extend(["--stack".to_string(), s.clone()]);
        }
        if let Some(a) = &target.arena {
            owned_args.extend(["--arena".to_string(), a.clone()]);
        }
        for a in &target.args {
            owned_args.extend(["--arg".to_string(), a.clone()]);
        }
        if !args.iter().any(|a| a == "--cache" || a == "--cache-dir" || a == "--no-cache") {
            owned_args.push("--cache".into());
        }
        for extra in args {
            owned_args.push(extra.clone());
        }
        eprintln!("build: target `{}` ({})", target.name, target.entry);
        let code = owned::run(&owned_args);
        if code != ExitCode::SUCCESS {
            return code;
        }
    }
    ExitCode::SUCCESS
}

/// Runs task `args[0]` of the workspace with the rest of `args`, as
/// `sh -c '<run> "$@"'`, replacing this process.
fn run_task(args: &[String]) -> ExitCode {
    let cwd = std::env::current_dir().unwrap_or_default();
    let ws = heather_cli::config::discover(&cwd).ok().flatten();
    let task = match heather_cli::x::find(ws.as_ref(), &args[0]) {
        Ok(t) => t,
        Err(refusal) => {
            eprint!("{}", color::cli_error(&refusal.render(), color::stderr_enabled()));
            return ExitCode::from(2);
        }
    };
    let root = ws.as_ref().map(|w| w.root.clone()).unwrap_or_default();
    let line = heather_cli::x::shell_line(task, &root);
    let mut cmd = std::process::Command::new("sh");
    cmd.arg("-c").arg(&line).arg(format!("heather x {}", task.name)).args(&args[1..]);
    use std::os::unix::process::CommandExt;
    let err = cmd.exec();
    eprintln!("{}: could not run `{}`: {err}", color::error_label(color::stderr_enabled()), task.run);
    ExitCode::from(2)
}

fn run(args: Vec<String>) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    match args.split_first() {
        Some((cmd, rest)) if cmd == "new" => run_new(rest, false),
        Some((cmd, rest)) if cmd == "init" => run_new(rest, true),
        Some((cmd, rest)) if cmd == "cache" => run_cache(rest),
        Some((cmd, rest)) if cmd == "project-build" => run_project_build(rest),
        Some((cmd, rest)) if cmd == "check" => match parse_check_args(rest) {
            Ok((opts, files)) if opts.build_worker && files.is_empty() && opts.cache => build_worker(&opts),
            Ok((opts, files)) if !files.is_empty() => check(&opts, &files),
            Ok(_) => usage(),
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                eprint!("{}", usage_text());
                ExitCode::from(2)
            }
        },
        Some((cmd, rest)) if cmd == "goals" => match parse_check_args(rest) {
            Ok((mut opts, files)) if !files.is_empty() => {
                opts.goals = true;
                opts.argv[0] = "goals".into();
                check(&opts, &files)
            }
            Ok(_) => usage(),
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                ExitCode::from(2)
            }
        },
        Some((cmd, rest)) if cmd == "obligations" => match parse_check_args(rest) {
            Ok((opts, files)) if !files.is_empty() => obligations(&opts, &files),
            Ok(_) => usage(),
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                eprint!("{}", usage_text());
                ExitCode::from(2)
            }
        },
        Some((cmd, rest)) if cmd == "axioms" => match rest.split_first() {
            Some((target, args)) => match parse_check_args(args) {
                Ok((opts, files)) if !files.is_empty() => axioms(&opts, target, &files),
                Ok(_) => usage(),
                Err(msg) => {
                    eprintln!("{}: {msg}", color::error_label(stderr_color));
                    eprint!("{}", usage_text());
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
        Some((cmd, rest)) if cmd == "explain-import" => explain_import_cmd(rest),
        Some((cmd, rest)) if cmd == "explain" => explain(rest),
        Some((cmd, rest)) if cmd == "env" => env_cmd::run(rest),
        Some((cmd, rest)) if cmd == "show" => show::run(rest),
        Some((cmd, rest)) if cmd == "compile-x86" => native::run(rest),
        Some((cmd, rest)) if cmd == "reflect" => native::reflect(rest),
        Some((cmd, rest)) if cmd == "warm-native" => native::warm(rest),
        Some((cmd, rest)) if cmd == "write-elf" => native::write_elf(rest),
        Some((cmd, rest)) if cmd == "compile-owned" => owned::run(rest),
        Some((cmd, rest)) if cmd == "linked-exports" => native::linked_exports(rest),
        Some((cmd, rest)) if cmd == "lift-obj" => lift_obj::run(rest),
        Some((cmd, rest)) if cmd == "audit-obj" => audit_obj::run(rest),
        Some((cmd, rest)) if cmd == "perf-obj" => perf_obj::run(rest),
        Some((cmd, rest)) if cmd == "perf-fit" => perf_fit::run(rest),
        Some((cmd, rest)) if cmd == "sim-obj" => perf_sim::run(rest),
        Some((cmd, rest)) if cmd == "superopt-obj" => perf_superopt::run(rest),
        Some((cmd, rest)) if cmd == "mine-rules-obj" => perf_mine_rules::run(rest),
        Some((cmd, rest)) if cmd == "export-k0" => heather_cli::export_k0::run(rest),
        Some((cmd, rest)) if cmd == "probe" => probe::run(rest),
        Some((cmd, rest)) if cmd == "web-bundle" => web_bundle::run(rest),
        _ => usage(),
    }
}

/// The usage lines, written from the declarations (`heather_cli::args`):
/// the hand-kept list this replaced had drifted from the parsers.
pub(crate) fn usage_text() -> String {
    heather_cli::args::help::overview()
}

fn usage() -> ExitCode {
    eprint!("{}", usage_text());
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
    /// `--json`: structured output for inspection subcommands; for `check`,
    /// the same as `--format json`.
    pub(crate) json: bool,
    /// `--format human|short|json`: how `check` prints its run
    /// (`report.rs`). Never changes a verdict.
    pub(crate) format: report::Format,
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
    /// `--max-output <size>`: print at most this many bytes of diagnostics;
    /// the run's record keeps them all (`report.rs`, `heather_cli::runs`).
    pub(crate) max_output: Option<usize>,
    /// The command line after `heather` (`check …`), for the run's record.
    pub(crate) argv: Vec<String>,
    /// `heather goals`: the run prints its open goals (`report.rs`).
    pub(crate) goals: bool,
    /// `-e <source>` or `-`: the source, written to a file of its own.
    pub(crate) scratch: Option<Arc<Scratch>>,
    /// `--dry-run` and `--diff`, with `--fix`.
    pub(crate) fix_dry_run: bool,
    /// `--all-warnings`: print the warnings of imported modules too, not
    /// only the targets' (`report.rs`).
    pub(crate) all_warnings: bool,
    /// `--only-fallback`, which declaration targets add: a module with no
    /// stored image is checked whole rather than refused.
    pub(crate) only_fallback: bool,
    pub(crate) fix_diff: bool,
    /// `--plan`: say what the check would do, and do nothing.
    pub(crate) plan: bool,
}

/// The module `check -e` or `check -` checks (docs/infrastructure/cli-design.md
/// §7.5): the source in a directory of its own, removed when the run ends,
/// and shown under the name it was given by rather than its file's.
pub(crate) struct Scratch {
    pub(crate) dir: PathBuf,
    pub(crate) file: String,
    pub(crate) shown: &'static str,
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // Shared by every copy of the options: the directory goes with the
        // last.
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// The scratch module's stem: what `import` would call it, so not a name the
/// library's search answers.
const SCRATCH_MODULE: &str = "scratch_input";

/// `-e <source>`, `-`, and the `--import`s they take, as the scratch module
/// a run checks; `None` when the line has neither. The imports are written
/// ahead of the source on its first line, so every later line keeps its
/// number.
fn scratch_source(source: Option<String>, stdin: bool, imports: &[String], files: &[String], opts: &Opts) -> Result<Option<Scratch>, String> {
    let (src, shown) = match (source, stdin) {
        (Some(_), true) => return Err("`-e` and `-` each give the source to check: pass one".into()),
        (Some(src), false) => (src, "<-e>"),
        (None, true) => {
            let mut src = String::new();
            std::io::Read::read_to_string(&mut std::io::stdin(), &mut src).map_err(|e| format!("cannot read stdin: {e}"))?;
            (src, "<stdin>")
        }
        (None, false) if imports.is_empty() => return Ok(None),
        (None, false) => return Err("`--import` names what the source of `-e` or `-` imports: pass one of them".into()),
    };
    if !files.is_empty() {
        return Err(format!("`{shown}` is checked on its own: drop the other targets ({})", files.join(", ")));
    }
    if opts.fix {
        return Err(format!("`--fix` edits files, and `{shown}` is not one"));
    }
    if opts.only.is_some() {
        return Err(format!("`--only` picks declarations of a file a check has seen before; `{shown}` is checked whole"));
    }
    if let Some(bad) = imports.iter().find(|m| !m.chars().all(|c| c.is_alphanumeric() || c == '_') || m.starts_with(|c: char| c.is_ascii_digit())) {
        return Err(format!("`--import {bad}`: a module is named by its stem, such as `list`"));
    }
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let dir = std::env::temp_dir().join(format!("heather-scratch-{}-{stamp}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("cannot write {}: {e}", dir.display()))?;
    let scratch = Scratch { file: dir.join(SCRATCH_MODULE).with_extension("hthr").display().to_string(), dir, shown };
    let prefix: String = imports.iter().map(|m| format!("import {m}; ")).collect();
    std::fs::write(&scratch.file, format!("{prefix}{src}")).map_err(|e| format!("cannot write {}: {e}", scratch.file))?;
    Ok(Some(scratch))
}

/// How a run shows a module's path: under the name its source was given by
/// for the scratch module, else as [`display_path`] reads it against the
/// root it was named by.
fn shown_path(opts: &Opts, module_path: &Path, root_arg: &str) -> String {
    match &opts.scratch {
        Some(s) if module_path == Path::new(&s.file) || Path::new(&s.file).canonicalize().is_ok_and(|c| c == module_path) => s.shown.to_string(),
        _ => display_path(module_path, root_arg),
    }
}

/// `-L <dir>` (repeatable) and the cache flags may appear before, after or
/// between the paths; everything else is a root file or a directory whose
/// immediate `.hthr` files form one check.
fn parse_check_args(args: &[String]) -> Result<(Opts, Vec<String>), String> {
    parse_check_args_in(args, Path::new("."))
}

/// A `--max-output` size, in bytes.
fn output_size(text: &str) -> Result<usize, String> {
    let n = heather_cli::config::parse_size(text).map_err(|e| format!("`--max-output`: {e}"))?;
    Ok(usize::try_from(n).unwrap_or(usize::MAX))
}

pub(crate) fn parse_check_args_in(args: &[String], cwd: &Path) -> Result<(Opts, Vec<String>), String> {
    let mut opts = Opts {
        search: Vec::new(),
        cache: false,
        cache_dir: heather_cache::default_dir(),
        json: false,
        format: report::Format::Human,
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
        max_output: None,
        argv: std::iter::once("check".to_string()).chain(args.iter().cloned()).collect(),
        goals: false,
        scratch: None,
        fix_dry_run: false,
        all_warnings: false,
        only_fallback: false,
        fix_diff: false,
        plan: false,
    };
    // The words are read by the spec (`heather_cli::args`): `check`'s
    // declaration says which flags exist and which take a value, in every
    // spelling (`--x v`, `--x=v`, `-L<dir>`, an alias). What each one means
    // is this loop's. The front door has already refused a bad line; this
    // reading also serves lines that reach it another way (the daemon's
    // forwarded requests, `watch`, `web-bundle`).
    let matches = heather_cli::args::read(vec![&heather_cli::args::spec::CHECK], args).map_err(|e| e.message)?;
    let mut files = Vec::new();
    let mut format_given = false;
    let mut cache_explicit = false;
    let mut no_cache = false;
    let mut source: Option<String> = None;
    let mut stdin = false;
    let mut imports: Vec<String> = Vec::new();
    for item in &matches.items {
        let (name, value) = match item {
            heather_cli::args::Item::Positional(p) if p == "-" => {
                if stdin {
                    return Err("`-` reads stdin once: name it once".into());
                }
                stdin = true;
                continue;
            }
            heather_cli::args::Item::Positional(p) => {
                files.push(p.clone());
                continue;
            }
            heather_cli::args::Item::DoubleDash => continue,
            heather_cli::args::Item::Flag { flag, value } => (flag.name, value.as_deref().unwrap_or("")),
        };
        match name {
            "-L" => {
                let p = PathBuf::from(value);
                let p = if p.is_absolute() || cwd == Path::new(".") { p } else { cwd.join(p) };
                opts.search.push(p);
            }
            // The daemon's client reads these; the resource rail is the
            // process's own (`limits.rs`).
            "--daemon" | "--no-daemon" | "--socket" | "--limits" => {}
            "--cache" => {
                opts.cache = true;
                cache_explicit = true;
            }
            "--no-cache" => {
                opts.cache = false;
                opts.images = ImageFreshness::Exact;
                no_cache = true;
            }
            "--json" => {
                opts.json = true;
                opts.format = report::Format::Json;
                format_given = true;
            }
            "--format" => {
                opts.format = report::Format::parse(value)?;
                format_given = true;
            }
            "--max-output" => opts.max_output = Some(output_size(value)?),
            "--accept-stale-images" => {
                opts.cache = true;
                cache_explicit = true;
                opts.images = ImageFreshness::AcceptStale;
            }
            "--kernel-workers" => match value.parse::<usize>() {
                Ok(n) if n > 0 => opts.kernel_workers = Some(n),
                _ => return Err("`--kernel-workers` needs a positive integer".into()),
            },
            "--deny-axioms" => opts.deny_axioms = true,
            "--review" => opts.review = true,
            "--all-warnings" => opts.all_warnings = true,
            "--only-fallback" => opts.only_fallback = true,
            "--fix" => opts.fix = true,
            "--dry-run" => opts.fix_dry_run = true,
            "--plan" => opts.plan = true,
            "--diff" => opts.fix_diff = true,
            "--meaning-check" => opts.meaning_check = true,
            "--world" => opts.world = Some(PathBuf::from(value)),
            "--expectations" => opts.expectations = true,
            "--build-jobs" => match value.parse::<usize>() {
                Ok(n) if n > 0 => opts.build_jobs = Some(n),
                _ => return Err("`--build-jobs` needs a positive integer".into()),
            },
            "--build-only" => opts.build_only = true,
            "--build-first" => opts.build_first.push(PathBuf::from(value)),
            "--build-times" => opts.build_times = Some(PathBuf::from(value)),
            "--unbuilt" => opts.unbuilt = true,
            "--build-worker" => opts.build_worker = true,
            "-e" => source = Some(value.to_string()),
            "--import" => imports.extend(value.split(',').map(str::trim).filter(|m| !m.is_empty()).map(String::from)),
            "--only" => {
                let names: Vec<String> = value.split(',').map(str::trim).filter(|n| !n.is_empty()).map(String::from).collect();
                if names.is_empty() {
                    return Err("`--only` needs a declaration name".into());
                }
                opts.only.get_or_insert_with(Vec::new).extend(names);
            }
            // `--item-timings`, the spelling the native commands grew
            // first, reaches here as `--timings`: the spec names it an alias.
            "--timings" => opts.timings = Some(stats::Dest::parse(value)),
            // `--cache-dir` implies `--cache`: naming a cache and not using it
            // is never what anyone meant.
            "--cache-dir" => {
                opts.cache_dir = PathBuf::from(value);
                opts.cache = true;
                cache_explicit = true;
            }
            other => return Err(format!("unknown option `{other}`")),
        }
    }
    // The standard library, then the rest of `lib/` (the native compiler,
    // certgen), as the native builder and the editor search: modules there
    // import each other across folders. The lint profile keys on `lib/std`
    // alone.
    //
    // Inside a workspace (`.heather/config.toml`, found from `cwd`) its
    // `[paths] search` replaces that default, joined to the workspace's
    // root, so a run means the same from any directory of the checkout; its
    // `[defaults]` give `--kernel-workers` and `--format` where neither the
    // line nor the environment does. The daemon reads the client's `cwd`
    // here, so it finds the client's workspace.
    let workspace = heather_cli::config::workspace(cwd);
    let project = heather_cli::project::current(cwd);
    // Standalone `heather.toml` projects (and binaries shipped with a
    // pre-warmed `<exe>/../share/heather/cache`) read the unified cache by
    // default unless `--no-cache` (`heather verify`) is passed.
    if !cache_explicit && !no_cache {
        let exe = std::env::current_exe().ok();
        if project.is_some() || heather_cli::toolchain::discover_toolchain_cache(exe.as_deref()).is_some() {
            opts.cache = true;
        }
    }
    if opts.search.is_empty() {
        opts.search = match project {
            Some(proj) => proj.search_roots(cwd, workspace.as_ref()),
            None => heather_cli::config::default_search(cwd, workspace.as_ref()),
        };
    }
    if opts.kernel_workers.is_none() && std::env::var_os("HEATHER_KERNEL_WORKERS").is_none() {
        opts.kernel_workers = workspace.as_ref().and_then(|w| w.defaults.kernel_workers);
    }
    if !format_given && !opts.fix {
        let configured = workspace.as_ref().and_then(|w| w.defaults.format.clone())
            .or_else(|| heather_cli::config::user().ok().flatten().and_then(|u| u.format));
        if let Some(f) = configured {
            opts.format = report::Format::parse(&f)?;
        }
    }
    if opts.max_output.is_none()
        && let Some(m) = workspace.as_ref().and_then(|w| w.defaults.max_output.as_deref())
    {
        opts.max_output = Some(output_size(m)?);
    }
    if let Some(scratch) = scratch_source(source, stdin, &imports, &files, &opts)? {
        files.push(scratch.file.clone());
        opts.scratch = Some(Arc::new(scratch));
    }
    if (opts.fix_dry_run || opts.fix_diff) && !opts.fix {
        return Err("`--dry-run` and `--diff` are for `--fix` (or `heather fix`)".into());
    }
    if opts.fix && opts.format != report::Format::Human {
        return Err("`--fix` reports in the human format: drop `--format`".into());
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

fn collect_axiom_names(violations: &[heather_elab::AxiomReport]) -> Vec<String> {
    let mut names = std::collections::BTreeSet::new();
    for v in violations {
        for a in &v.axioms {
            names.insert(a.axiom.clone());
        }
    }
    names.into_iter().collect()
}

/// True when any module in `modules` declares a top-level `axiom`. Fast
/// substring pre-filter skips parsing modules that never mention `axiom`.
/// Used to route axiom-bearing closures through `.hmi` (which persists full
/// provenance) so warm `heather check` never drops `uses axiom: ...`.
fn closure_has_axiom(modules: &[loader::Module]) -> bool {
    modules.iter().any(|m| {
        if !m.src.contains("axiom") {
            return false;
        }
        let Ok(file) = heather_syntax::parse_file(&m.src) else {
            return true;
        };
        file.items.iter().any(|item| {
            matches!(item, heather_syntax::ast::Item::Decl(d) if d.kind == heather_syntax::ast::DeclKind::Axiom)
        })
    })
}

fn check(opts: &Opts, files: &[String]) -> ExitCode {
    if opts.unbuilt {
        return unbuilt(opts, files);
    }
    if opts.plan {
        return plan(opts, files);
    }
    let stderr_color = color::stderr_enabled();
    let (code, mut pending_fixes) = check_pass(opts, files);
    if !opts.fix || code != ExitCode::SUCCESS || pending_fixes.is_empty() {
        if opts.fix && code == ExitCode::SUCCESS {
            println!("fix: nothing to fix");
        }
        return code;
    }
    if opts.fix_dry_run {
        return fix_dry_run(opts, &pending_fixes);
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
        let modified_files: Vec<String> = modified_this_pass.iter().map(|p| relative_to_cwd(p)).collect();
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
        if opts.fix_diff {
            for (path, orig) in &originals {
                let now = std::fs::read_to_string(path).unwrap_or_default();
                print!("{}", heather_cli::diff::unified(orig, &now, &relative_to_cwd(path)));
            }
        }
        println!(
            "fix: applied {total_applied} fix{} in {} file{}{pass_note} (re-checked ok){deferred}",
            if total_applied == 1 { "" } else { "es" },
            originals.len(),
            if originals.len() == 1 { "" } else { "s" },
        );
    }
    ExitCode::SUCCESS
}

/// `fix --dry-run`: what the first pass would write, file by file (as a
/// diff under `--diff`), with nothing written. Later passes depend on the
/// re-check of this one's text, so they are not forecast.
fn fix_dry_run(opts: &Opts, pending: &PendingFixes) -> ExitCode {
    let (mut fixes, mut files) = (0usize, 0usize);
    for (path, (src, edits)) in pending {
        match fix::apply_fixes(src, edits) {
            Ok(applied) if applied.text != *src => {
                fixes += applied.applied;
                files += 1;
                let shown = relative_to_cwd(path);
                if opts.fix_diff {
                    print!("{}", heather_cli::diff::unified(src, &applied.text, &shown));
                } else {
                    println!("fix: would apply {} fix{} to {shown}", applied.applied, if applied.applied == 1 { "" } else { "es" });
                }
            }
            Ok(_) => {}
            Err(msg) => {
                eprintln!("{}: {}: {msg}", color::error_label(color::stderr_enabled()), path.display());
                return ExitCode::from(1);
            }
        }
    }
    println!(
        "fix: would apply {fixes} fix{} in {files} file{} (dry run: nothing written)",
        if fixes == 1 { "" } else { "es" },
        if files == 1 { "" } else { "s" },
    );
    ExitCode::SUCCESS
}

/// A path as the user would type it here.
fn relative_to_cwd(path: &Path) -> String {
    let cwd = std::env::current_dir().unwrap_or_default();
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    canonical.strip_prefix(&cwd).map(|p| p.display().to_string()).unwrap_or_else(|_| path.display().to_string())
}

/// The run's record (`heather_cli::runs`), for a check a person or an agent
/// asked for: not for `--build-jobs`' workers, nor for `--unbuilt`'s
/// question, which the test runner asks many times a run.
pub(crate) fn start_record(opts: &Opts, cwd: &Path) -> Option<heather_cli::runs::Record> {
    if opts.build_worker || opts.unbuilt {
        return None;
    }
    let timings = match &opts.timings {
        Some(stats::Dest::File(path)) => Some(path.as_path()),
        _ => None,
    };
    let here;
    let cwd = if cwd == Path::new(".") {
        here = std::env::current_dir().ok()?;
        here.as_path()
    } else {
        cwd
    };
    heather_cli::runs::Record::start(cwd, &opts.argv, env_cmd::settings_json(cwd), timings)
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
    let (mut stdout, mut stderr) = (std::io::stdout(), std::io::stderr());
    let record = start_record(opts, Path::new("."));
    rails::set_run(
        match opts.format {
            report::Format::Human => rails::FORMAT_HUMAN,
            report::Format::Short => rails::FORMAT_SHORT,
            report::Format::Json => rails::FORMAT_JSON,
        },
        record.as_ref().map(|r| (r.dir.clone(), r.id.clone())),
    );
    let mut report =
        report::Reporter::new(opts.format, &mut stdout, &mut stderr, (stdout_color, stderr_color), "process")
            .with_record(record)
            .with_max_output(opts.max_output)
            .with_all_warnings(opts.all_warnings)
            .with_goals(opts.goals);
    let cache = opts.cache.then(|| {
        let exe = std::env::current_exe().ok();
        let ro = heather_cli::toolchain::discover_toolchain_cache(exe.as_deref());
        let (c, rejected) = Cache::open_with_fallback(opts.cache_dir.clone(), ro);
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            report.notice(&msg);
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
                report.error("elab/internal", &format!("the prelude failed to check: {e}"));
                report.end(2);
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
        elab.set_theorem_workers(
            heather_elab::theorem_workers_from_env()
                .or(opts.kernel_workers)
                .or_else(heather_elab::kernel_workers_from_env)
                .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
        );
        // After the prelude, deliberately: the prelude is elaborated inside
        // `with_prelude` and is milliseconds, so it is hashed but never
        // cached (docs/infrastructure/cache-v1-design.md §4).
        if let Some(c) = &own {
            c.begin_run();
            elab.set_gate(Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>);
        }
        let before_sources = cache.as_ref().map(|_| heather_cache::hit_sources());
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
                report.error(loader::load_code(&msg), &msg);
                report.end(2);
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
        //
        // Fast path: strict acyclic load keeps `.hmi` replay and parallel
        // module workers untouched. On `load/import-cycle`, fall back to
        // cycle-tolerant SCC elaboration (`docs/language/package-order-independence-design.md`
        // §9 Stage 1c).
        let loaded = loader::load_graph(&root_refs, &search);
        let graph = match loaded {
            Ok(g) => g,
            Err(e) if e.code() == "load/import-cycle" => {
                let cyclic = match loader::load_cyclic_graph(&root_refs, &search) {
                    Ok(cg) => cg,
                    Err(e2) => {
                        report.error(e2.code(), &e2.msg);
                        report.end(2);
                        return (ExitCode::from(2), PendingFixes::new());
                    }
                };
                // Partition modules into the maximal acyclic prefix (singleton
                // SCCs whose transitive imports are all singleton SCCs) and the
                // cyclic suffix (multi-module SCCs and modules downstream of
                // them). The acyclic prefix reuses `.hmi` builds/replays and
                // `--build-jobs`, while cyclic SCCs use `DeclRecordCache`.
                let mut is_acyclic = vec![false; cyclic.graph.modules.len()];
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
                if let Some(jobs) = opts.build_jobs {
                    let acyclic_modules: Vec<loader::Module> = acyclic_order
                        .iter()
                        .map(|&i| cyclic.graph.modules[i].clone())
                        .collect();
                    if !acyclic_modules.is_empty() {
                        build_ahead(opts, &search, acyclic_modules, jobs);
                    }
                    if opts.build_only {
                        continue;
                    }
                }
                let stdlib_dir = heather_cli::toolchain::stdlib_dir(Path::new("."));
                let lint_profiles: Vec<heather_elab::LintProfile> = cyclic
                    .graph
                    .modules
                    .iter()
                    .map(|m| m.lint_profile_with(stdlib_dir.as_deref()))
                    .collect();
                let target_indices: Vec<usize> = cyclic
                    .graph
                    .modules
                    .iter()
                    .enumerate()
                    .filter(|(_, m)| {
                        let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                        target_paths.contains(&canonical)
                    })
                    .map(|(i, _)| i)
                    .collect();
                let mut failed_target = None;
                // Unified demand-first `DeclRecord` replay over cyclic graphs
                // (Waves B1 + F5): when every upstream SCC already has a
                // verified clean `.hmi` or `clean-*.hsc` stamp, elaborate ONLY
                // the targets and replay ONLY demanded upstream declarations.
                if opts.cache
                    && !opts.expectations
                    && opts.only.is_none()
                    && !opts.deny_axioms
                    && !closure_has_axiom(&cyclic.graph.modules)
                    && !opts.build_only
                    && opts.build_jobs.is_none()
                    && !opts.all_warnings
                    && std::env::var_os("HEATHER_VALUE_METRICS").is_none()
                    && let Some(plan) = heather_cli::semantic::plan_cyclic_demand_replay(
                        &opts.cache_dir,
                        opts.images,
                        &cyclic,
                        &lint_profiles,
                        &target_indices,
                        opts.review,
                        opts.meaning_check,
                    )
                {
                    let mut root_ok = true;
                    let mut emit_target = |m: &loader::Module,
                                           errors: Vec<heather_elab::ElabError>,
                                           mut warns: Vec<heather_elab::Warning>| {
                        let n = expect::count(&m.src);
                        let hint = (n > 0 && !errors.is_empty()).then_some(n);
                        if !opts.review {
                            warns.retain(|w| !w.lint.is_review_only());
                        }
                        if opts.fix && errors.is_empty() {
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
                        report.module(
                            &shown_path(opts, &m.path, path),
                            &m.src,
                            &errors,
                            &warns,
                            false,
                            hint,
                        );
                        !errors.is_empty()
                    };
                    let mut replay_fallback = false;
                    let (modules_replayed, replayed_items, deferred_tactic_modules) =
                        match heather_cli::semantic::run_cyclic_demand_replay(
                            &mut elab,
                            &opts.cache_dir,
                            opts.images,
                            &cyclic,
                            &lint_profiles,
                            &plan,
                        ) {
                            heather_cli::semantic::DemandCheckOutcome::Ok {
                                warnings,
                                modules_replayed,
                                replayed_items,
                                deferred_tactic_modules,
                            } => {
                                for &i in &target_indices {
                                    let m = &cyclic.graph.modules[i];
                                    let warns = warnings.get(i).cloned().unwrap_or_default();
                                    if emit_target(m, Vec::new(), warns) {
                                        root_ok = false;
                                        failed = true;
                                    }
                                }
                                (modules_replayed, replayed_items, deferred_tactic_modules)
                            }
                            heather_cli::semantic::DemandCheckOutcome::Err {
                                fail_pos, error, isolated_proof_edit,
                            } => {
                                // Demand replay only returns its first error. Rebuild the
                                // dependency prefix for a singleton target so the normal
                                // recovering checker can report independent failures too.
                                // A verified single proof edit already has a clean
                                // surrounding module. Rechecking it would discard the
                                // exact prefix and repeat work after the first error.
                                if !isolated_proof_edit
                                    && target_indices.as_slice() == [fail_pos] && !is_acyclic[fail_pos]
                                    && cyclic.sccs.iter().any(|scc| scc.as_slice() == [fail_pos])
                                {
                                    // Only the upstream world may be replayed. A stale
                                    // target snapshot must never override this refusal.
                                    failed_target = Some((fail_pos, error));
                                    replay_fallback = true;
                                } else if target_indices.contains(&fail_pos) {
                                    let m = &cyclic.graph.modules[fail_pos];
                                    emit_target(m, vec![error], Vec::new());
                                    root_ok = false;
                                    failed = true;
                                } else {
                                    // This also covers failures in previously clean upstream
                                    // modules caused by demand-order limitations.
                                    // Reset `elab` and fall back to topological `.hmi` + SCC replay.
                                    replay_fallback = true;
                                }
                                (0, 0, 0)
                            }
                        };
                    if replay_fallback {
                        if let Ok(mut fresh) = Elaborator::with_prelude() {
                            fresh.set_review_lints(opts.review);
                            fresh.set_meaning_check(opts.meaning_check);
                            fresh.set_kernel_workers(
                                opts.kernel_workers
                                    .or_else(heather_elab::kernel_workers_from_env)
                                    .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
                            );
                            fresh.set_theorem_workers(
                                heather_elab::theorem_workers_from_env()
                                    .or(opts.kernel_workers)
                                    .or_else(heather_elab::kernel_workers_from_env)
                                    .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
                            );
                            if let Some(c) = &own {
                                c.begin_run();
                                fresh.set_gate(
                                    Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>
                                );
                            }
                            if let Some(c) = &cache {
                                c.begin_run();
                                fresh.set_gate(
                                    Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>
                                );
                            }
                            elab = fresh;
                        }
                    } else {
                        let cache_counts = match (&cache, before) {
                            (Some(c), Some(before)) => {
                                let n = c.counts().since(&before);
                                Some(report::CacheCounts {
                                    kernel_checked: n.checked,
                                    from_cache: n.hits,
                                    modules_replayed,
                                    relocated: 0,
                                    vouched_whole: n.replay_hits,
                                    resident: 0,
                                    deferred_tactic_modules,
                                    stdlib_cache: stdlib_cache_only(before_sources, n.hits, modules_replayed, replayed_items),
                                })
                            }
                            _ => None,
                        };
                        let shown_root = match &opts.scratch {
                            Some(s) if s.file == *path => s.shown,
                            _ => path.as_str(),
                        };
                        report.verdict(&report::Verdict {
                            path: shown_root,
                            ok: root_ok,
                            only: false,
                            forced_items: 0,
                            replayed_items,
                            expected_refusals: 0,
                            cache: cache_counts,
                            stale_images: opts.images == ImageFreshness::AcceptStale,
                            decls: Vec::new(),
                            axioms: Vec::new(),
                        });
                        continue;
                    }
                }
                let mut root_ok = true;
                let mut refusals_matched = 0usize;
                let mut mod_failed = vec![false; cyclic.graph.modules.len()];
                let mut modules_replayed = 0usize;
                let mut replayed_items = 0usize;

                let mut emit_cyclic_module = |m: &loader::Module,
                                              errors: Vec<heather_elab::ElabError>,
                                              mut warns: Vec<heather_elab::Warning>,
                                              notices: &[heather_cli::semantic::CacheNotice],
                                              pre_matched: usize| {
                    for notice in notices {
                        report.cache_notice(notice);
                    }
                    let mut hint = None;
                    let errs = if pre_matched > 0 {
                        refusals_matched += pre_matched;
                        errors
                    } else if opts.expectations {
                        let verdict = expect::judge(&m.src, errors);
                        refusals_matched += verdict.matched;
                        verdict.errors
                    } else {
                        let n = expect::count(&m.src);
                        if n > 0 && !errors.is_empty() {
                            hint = Some(n);
                        }
                        errors
                    };
                    if !opts.review {
                        warns.retain(|w| !w.lint.is_review_only());
                    }
                    let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                    let target = target_paths.contains(&canonical);
                    if opts.fix && errs.is_empty() && target {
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
                    report.module(
                        &shown_path(opts, &m.path, path),
                        &m.src,
                        &errs,
                        &warns,
                        !target,
                        hint,
                    );
                    !errs.is_empty()
                };

                // Fast `.hmi` replay for the acyclic prefix when caching is on.
                let mut handled_acyclic = vec![false; cyclic.graph.modules.len()];
                if opts.cache && !acyclic_order.is_empty() {
                    let mut semantic = SemanticSession::new(Some(opts.cache_dir.clone()))
                        .with_freshness(opts.images);
                    if opts.expectations {
                        semantic = semantic.with_expectations();
                    }
                    let common_pos = acyclic_order
                        .iter()
                        .position(|&i| cyclic.graph.modules[i].name == heather_elab::COMMON_MODULE);
                    let acyclic_pos: std::collections::HashMap<usize, usize> = acyclic_order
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
                    semantic.expect_load(
                        acyclic_order
                            .iter()
                            .zip(&acyclic_imports)
                            .map(|(&i, imps)| (cyclic.graph.modules[i].name.as_str(), imps.as_slice())),
                    );
                    for (pos, &i) in acyclic_order.iter().enumerate() {
                        let m = &cyclic.graph.modules[i];
                        elab.reset_value_metrics();
                        let outcome = semantic.check_with_imports(
                            &mut elab,
                            m,
                            lint_profiles[i],
                            Some(&acyclic_imports[pos]),
                        );
                        let blocked = semantic.blocked_by_import(&m.name);
                        if blocked {
                            emit_cyclic_module(m, Vec::new(), Vec::new(), &outcome.notices, 0);
                            mod_failed[i] = true;
                            root_ok = false;
                            failed = true;
                        } else if emit_cyclic_module(
                            m,
                            outcome.errors,
                            outcome.warnings,
                            &outcome.notices,
                            outcome.expected_refusals,
                        ) {
                            mod_failed[i] = true;
                            root_ok = false;
                            failed = true;
                        }
                        handled_acyclic[i] = true;
                    }
                    modules_replayed += semantic.hits();
                    replayed_items += semantic.replayed_items();
                }

                let max_scc_workers: usize = if opts.deny_axioms
                    || opts.timings.is_some()
                    || opts.only.is_some()
                    || opts.kernel_workers == Some(1)
                    || std::env::var_os("HEATHER_VALUE_METRICS").is_some()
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
                                .min(4)
                        })
                };
                let scc_summary = heather_cli::semantic::run_cyclic_sccs(
                    &mut elab,
                    &cyclic,
                    &lint_profiles,
                    &handled_acyclic,
                    &mod_failed,
                    &heather_cli::semantic::CyclicSccRunOptions {
                        cache_dir: opts.cache.then_some(opts.cache_dir.as_path()),
                        freshness: opts.images,
                        review: opts.review,
                        all_warnings: opts.all_warnings,
                        meaning_check: opts.meaning_check,
                        expectations: opts.expectations,
                        failed_target,
                        max_module_workers: max_scc_workers,
                        target_indices: &target_indices,
                    },
                    |ev| {
                        let m = &cyclic.graph.modules[ev.mod_idx];
                        let had_err = emit_cyclic_module(m, ev.errors, ev.warnings, &[], ev.expected_refusals);
                        if had_err {
                            root_ok = false;
                            failed = true;
                        }
                        had_err
                    },
                );
                modules_replayed += scc_summary.modules_replayed;
                replayed_items += scc_summary.replayed_items;
                if scc_summary.any_failed {
                    root_ok = false;
                    failed = true;
                }
                let mut axioms_used = Vec::new();
                if root_ok {
                    let violations = elab.axiom_violations();
                    if opts.deny_axioms && !violations.is_empty() {
                        root_ok = false;
                        failed = true;
                        for violation in &violations {
                            let names = violation
                                .axioms
                                .iter()
                                .map(|a| a.axiom.as_str())
                                .collect::<Vec<_>>()
                                .join(", ");
                            report.error(
                                "check/forbidden-axiom",
                                &format!(
                                    "`{}` depends on forbidden axiom{} {names}",
                                    violation.target,
                                    if violation.axioms.len() == 1 { "" } else { "s" },
                                ),
                            );
                        }
                    }
                    axioms_used = collect_axiom_names(&violations);
                }
                let cache_counts = match (&cache, before) {
                    (Some(c), Some(before)) => {
                        let n = c.counts().since(&before);
                        Some(report::CacheCounts {
                            kernel_checked: n.checked,
                            from_cache: n.hits,
                            modules_replayed,
                            relocated: 0,
                            vouched_whole: n.replay_hits,
                            resident: 0,
                            deferred_tactic_modules: 0,
                            stdlib_cache: stdlib_cache_only(before_sources, n.hits, modules_replayed, replayed_items),
                        })
                    }
                    _ => None,
                };
                let shown_root = match &opts.scratch {
                    Some(s) if s.file == *path => s.shown,
                    _ => path.as_str(),
                };
                report.verdict(&report::Verdict {
                    path: shown_root,
                    ok: root_ok,
                    only: false,
                    forced_items: 0,
                    replayed_items,
                    expected_refusals: refusals_matched,
                    cache: cache_counts,
                    stale_images: opts.images == ImageFreshness::AcceptStale,
                    decls: Vec::new(),
                    axioms: axioms_used,
                });
                continue;
            }
            Err(e) => {
                report.error(e.code(), &e.msg);
                report.end(2);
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
        // `--only`'s names, per module: `mod::name` (or `pkg::sub::name` /
        // `pkg/sub::name`) names a module of the closure by longest matching
        // module prefix; any other name targets the root module.
        let only: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> = opts
            .only
            .iter()
            .flatten()
            .map(|spec| split_only_spec(spec, &modules))
            .fold(Default::default(), |mut map, (module, name)| {
                map.entry(module).or_default().insert(name);
                map
            });
        let only_modules: std::collections::HashSet<String> = only.keys().cloned().collect();
        let mut forced_kernel_checks: Option<Arc<std::sync::atomic::AtomicUsize>> = None;
        if opts.only.is_some()
            && let Some(c) = &cache
        {
            let store = Arc::clone(c) as Arc<dyn heather_elab::gate::KernelGate>;
            let except_names: std::collections::BTreeSet<String> =
                only.values().flatten().cloned().collect();
            let (gate, counter) =
                heather_cli::semantic::CountingExceptGate::new(store, except_names);
            elab.set_gate(Arc::new(gate));
            forced_kernel_checks = Some(counter);
        }
        let mut semantic = SemanticSession::new(opts.cache.then(|| opts.cache_dir.clone()))
            .with_freshness(opts.images)
            .with_only(only.clone())
            .with_only_fallback(opts.only_fallback)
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
        // Modules `--only` named that had no image to probe, checked whole
        // instead (`--only-fallback`): a run in which every one was is a
        // whole check, and its verdict says so.
        let mut checked_whole: std::collections::BTreeSet<String> = Default::default();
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
        let stdlib_dir = heather_cli::toolchain::stdlib_dir(Path::new("."));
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
        let tactic_only = heather_cli::semantic::tactic_only_mask(&modules, &imports, |i, m| {
            let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
            target_paths.contains(&canonical)
                || only_modules.contains(&m.name)
                || (opts.review && i + 1 == modules.len())
        });
        let target_indices: Vec<usize> = modules
            .iter()
            .enumerate()
            .filter(|(_, m)| {
                let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
                target_paths.contains(&canonical)
            })
            .map(|(i, _)| i)
            .collect();
        // Unified demand-first `DeclRecord` replay
        // (`docs/language/modules-and-demand-roadmap.md` Wave B1): when every
        // upstream module already has a verified clean `.hmi` or
        // `DeclRecordCache` clean stamp and the target missed `.hmi` (new
        // consumer, edited target with cached `DeclRecord`s, or umbrella
        // client), elaborate ONLY the target and replay ONLY the upstream
        // declarations it demands via `DeclRecordCache` +
        // `elab_modules_on_demand`, leaving unused modules and unused
        // declarations out of Ψ.
        if opts.cache
            && !opts.expectations
            && opts.only.is_none()
            && !opts.deny_axioms
            && !closure_has_axiom(&modules)
            && !opts.build_only
            && opts.build_jobs.is_none()
            && !opts.all_warnings
            && !report_metrics
            && let Some(plan) = heather_cli::semantic::plan_demand_replay(
                &opts.cache_dir,
                opts.images,
                &modules,
                &lint_profiles,
                &tactic_only,
                &target_indices,
                opts.review,
                opts.meaning_check,
            )
        {
            let mut emit_target = |m: &loader::Module,
                                   errors: Vec<heather_elab::ElabError>,
                                   mut warns: Vec<heather_elab::Warning>| {
                let n = expect::count(&m.src);
                let hint = (n > 0 && !errors.is_empty()).then_some(n);
                if !opts.review {
                    warns.retain(|w| !w.lint.is_review_only());
                }
                if opts.fix && errors.is_empty() {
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
                report.module(
                    &shown_path(opts, &m.path, path),
                    &m.src,
                    &errors,
                    &warns,
                    false,
                    hint,
                );
                !errors.is_empty()
            };
            let (modules_replayed, replayed_items, deferred_tactic_modules) =
                match heather_cli::semantic::run_demand_replay(
                    &mut elab,
                    &opts.cache_dir,
                    opts.images,
                    &modules,
                    &lint_profiles,
                    &target_indices,
                    &plan,
                ) {
                    heather_cli::semantic::DemandCheckOutcome::Ok {
                        warnings,
                        modules_replayed,
                        replayed_items,
                        deferred_tactic_modules,
                    } => {
                        for &i in &target_indices {
                            let m = &modules[i];
                            let warns = warnings.get(i).cloned().unwrap_or_default();
                            if emit_target(m, Vec::new(), warns) {
                                root_ok = false;
                                failed = true;
                            }
                        }
                        (modules_replayed, replayed_items, deferred_tactic_modules)
                    }
                    heather_cli::semantic::DemandCheckOutcome::Err { fail_pos, error, .. } => {
                        let m = &modules[fail_pos];
                        if target_indices.contains(&fail_pos) {
                            emit_target(m, vec![error], Vec::new());
                        } else {
                            report.module(
                                &shown_path(opts, &m.path, path),
                                &m.src,
                                &[error],
                                &[],
                                true,
                                None,
                            );
                        }
                        root_ok = false;
                        failed = true;
                        (0, 0, 0)
                    }
                };
            let cache_counts = match (&cache, before) {
                (Some(c), Some(before)) => {
                    let n = c.counts().since(&before);
                    Some(report::CacheCounts {
                        kernel_checked: n.checked,
                        from_cache: n.hits,
                        modules_replayed,
                        relocated: 0,
                        vouched_whole: n.replay_hits,
                        resident: 0,
                        deferred_tactic_modules,
                        stdlib_cache: stdlib_cache_only(before_sources, n.hits, modules_replayed, replayed_items),
                    })
                }
                _ => None,
            };
            let shown_root = match &opts.scratch {
                Some(s) if s.file == *path => s.shown,
                _ => path.as_str(),
            };
            report.verdict(&report::Verdict {
                path: shown_root,
                ok: root_ok,
                only: false,
                forced_items: 0,
                replayed_items,
                expected_refusals: 0,
                cache: cache_counts,
                stale_images: opts.images == ImageFreshness::AcceptStale,
                decls: Vec::new(),
                axioms: Vec::new(),
            });
            continue;
        }
        // Demand-cone `--only` checking: when the closure already has clean
        // `.hmi` headers on disk and every `--only` target resolves to a
        // static AST item in the checked target file(s), materialize ONLY
        // the transitive demand cone of the requested declaration(s), replaying
        // dependencies from `DeclRecordCache` while always elaborating and
        // kernel-checking the `--only` target(s) fresh.
        if opts.cache
            && opts.only.is_some()
            && !opts.expectations
            && !opts.deny_axioms
            && !opts.build_only
            && opts.build_jobs.is_none()
            && !opts.all_warnings
            && !opts.fix
            && !opts.meaning_check
            && !report_metrics
            && let Some(plan) = heather_cli::semantic::plan_demand_only(
                &opts.cache_dir,
                opts.images,
                &modules,
                &lint_profiles,
                &target_indices,
                &only,
            )
        {
            let outcome = heather_cli::semantic::run_demand_only(
                &mut elab,
                &opts.cache_dir,
                opts.images,
                &modules,
                &lint_profiles,
                &only,
                &plan,
            );
            let decls = heather_cli::semantic::demand_only_decls(&only, &modules, &outcome);
            let forced_count = plan.required_items.len();
            let replayed_items = match outcome {
                heather_cli::semantic::DemandCheckOutcome::Ok {
                    warnings,
                    replayed_items,
                    ..
                } => {
                    for &i in &target_indices {
                        let m = &modules[i];
                        let mut warns = warnings.get(i).cloned().unwrap_or_default();
                        if !opts.review {
                            warns.retain(|w| !w.lint.is_review_only());
                        }
                        report.module(
                            &shown_path(opts, &m.path, path),
                            &m.src,
                            &[],
                            &warns,
                            false,
                            None,
                        );
                    }
                    replayed_items
                }
                heather_cli::semantic::DemandCheckOutcome::Err { fail_pos, error, .. } => {
                    let m = &modules[fail_pos];
                    let is_target = target_indices.contains(&fail_pos);
                    report.module(
                        &shown_path(opts, &m.path, path),
                        &m.src,
                        &[error],
                        &[],
                        !is_target,
                        None,
                    );
                    root_ok = false;
                    failed = true;
                    0
                }
            };
            let extra_checked = forced_kernel_checks
                .as_ref()
                .map_or(0, |a| a.load(std::sync::atomic::Ordering::Relaxed));
            let cache_counts = match (&cache, before) {
                (Some(c), Some(before)) => {
                    let n = c.counts().since(&before);
                    Some(report::CacheCounts {
                        kernel_checked: n.checked + extra_checked,
                        from_cache: n.hits,
                        modules_replayed: 0,
                        relocated: 0,
                        vouched_whole: n.replay_hits,
                        resident: 0,
                        deferred_tactic_modules: 0,
                        stdlib_cache: stdlib_cache_only(before_sources, n.hits, 0, replayed_items),
                    })
                }
                _ => None,
            };
            let shown_root = match &opts.scratch {
                Some(s) if s.file == *path => s.shown,
                _ => path.as_str(),
            };
            report.verdict(&report::Verdict {
                path: shown_root,
                ok: root_ok,
                only: true,
                forced_items: forced_count,
                replayed_items,
                expected_refusals: 0,
                cache: cache_counts,
                stale_images: opts.images == ImageFreshness::AcceptStale,
                decls,
                axioms: Vec::new(),
            });
            continue;
        }
        let position: std::collections::HashMap<&str, usize> =
            modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
        let mut emit_outcome = |m: &loader::Module, outcome: heather_cli::semantic::ModuleOutcome, blocked: bool| {
            for notice in &outcome.notices {
                if notice.kind == heather_cli::semantic::CacheNoticeKind::CheckedWhole {
                    checked_whole.insert(notice.module.clone());
                }
                report.cache_notice(notice);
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
            let canonical = m.path.canonicalize().unwrap_or_else(|_| m.path.clone());
            let target = target_paths.contains(&canonical);
            if opts.fix && errs.is_empty() {
                if target {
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
            // Rendered against the module's own source and its own path: an
            // error in an imported file is that file's error.
            report.module(&shown_path(opts, &m.path, path), &m.src, &errs, &warns, !target, hint);
            if !errs.is_empty() {
                root_ok = false;
                failed = true;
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
            let total_thm_budget = elab.theorem_workers().max(1);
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
                        if tactic_only[i]
                            && semantic.try_defer_tactic_module(
                                &modules[i],
                                lint_profiles[i],
                                Some(&imports[i]),
                                None,
                            )
                        {
                            outcomes[i] = Some((
                                heather_cli::semantic::ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings: Vec::new(),
                                    replayed: false,
                                    replayed_items: 0,
                                    forced_items: 0,
                                    expected_refusals: 0,
                                    notices: Vec::new(),
                                },
                                false,
                            ));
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
                            continue;
                        }
                        let wave = (in_flight + ready_queue.len() + 1).min(max_module_workers);
                        let worker_kw = (total_budget / wave).max(1);
                        let worker_tw = (total_thm_budget / wave).max(1);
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
                                let prepared = prepared.with_theorem_workers(worker_tw);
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
                if tactic_only[i]
                    && semantic.try_defer_tactic_module(m, lint_profiles[i], Some(&imports[i]), None)
                {
                    continue;
                }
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
                report.error(
                    "check/only-unmet",
                    &format!(
                        "--only named {} that no module of the closure declares",
                        unmet.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "),
                    ),
                );
            }
        }
        let mut axioms_used = Vec::new();
        if root_ok {
            let violations = elab.axiom_violations();
            if opts.deny_axioms && !violations.is_empty() {
                root_ok = false;
                failed = true;
                for violation in &violations {
                    let names = violation
                        .axioms
                        .iter()
                        .map(|a| a.axiom.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    report.error(
                        "check/forbidden-axiom",
                        &format!(
                            "`{}` depends on forbidden axiom{} {names}",
                            violation.target,
                            if violation.axioms.len() == 1 { "" } else { "s" },
                        ),
                    );
                }
            }
            axioms_used = collect_axiom_names(&violations);
        }
        let extra_checked = forced_kernel_checks
            .as_ref()
            .map_or(0, |a| a.load(std::sync::atomic::Ordering::Relaxed));
        let cache_counts = match (&cache, before) {
            (Some(c), Some(before)) => {
                let n = c.counts().since(&before);
                Some(report::CacheCounts {
                    kernel_checked: n.checked + extra_checked,
                    from_cache: n.hits,
                    modules_replayed: semantic.hits(),
                    relocated: semantic.relocated(),
                    vouched_whole: n.replay_hits,
                    resident: 0,
                    deferred_tactic_modules: semantic.deferred_tactic_modules(),
                    stdlib_cache: stdlib_cache_only(before_sources, n.hits, semantic.hits(), semantic.replayed_items()),
                })
            }
            _ => None,
        };
        let shown_root = match &opts.scratch {
            Some(s) if s.file == *path => s.shown,
            _ => path.as_str(),
        };
        report.verdict(&report::Verdict {
            path: shown_root,
            ok: root_ok,
            only: opts.only.is_some() && !only_modules.iter().all(|m| checked_whole.contains(m)),
            forced_items,
            replayed_items: semantic.replayed_items(),
            expected_refusals: refusals_matched,
            cache: cache_counts,
            stale_images: opts.images == ImageFreshness::AcceptStale,
            decls: semantic
                .only_statuses()
                .into_iter()
                .map(|(module, name, status)| (format!("{module}::{name}"), status.as_str()))
                .collect(),
            axioms: axioms_used,
        });
    }
    // Dumped before the cache is saved, and unconditionally: a run that ends
    // in diagnostics is exactly when attribution is consulted.
    drop(run_scope);
    if let Some(dest) = &opts.timings
        && let Err(e) = stats::dump(dest, &stats::take_rows())
    {
        report.notice(&format!("timings: could not write: {e}"));
    }
    if let Some(c) = &cache
        && let Err(e) = c.save()
    {
        // Not a check failure: the answer stands, only the next run pays for
        // it again. Loud anyway, since a cache that silently never persists
        // looks exactly like a cache that never helps.
        report.notice(&format!("cache: could not write {}: {e}", opts.cache_dir.display()));
    }
    let code = if failed { 1 } else { 0 };
    report.end(code);
    (ExitCode::from(code), pending_fixes)
}

/// `heather explain [<code>]` (`heather_cli::explain`): a code's page, or
/// every code; on stdout, as help is.
fn explain_import_cmd(args: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    let mut search: Vec<PathBuf> = Vec::new();
    let mut json = false;
    let mut positionals: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-L" => {
                i += 1;
                if i < args.len() {
                    search.push(PathBuf::from(&args[i]));
                }
            }
            "--json" => json = true,
            other => positionals.push(other.to_string()),
        }
        i += 1;
    }
    let Some(file_arg) = positionals.first() else {
        return usage();
    };
    if search.is_empty() {
        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let workspace = heather_cli::config::workspace(&cwd);
        search = match heather_cli::project::current(&cwd) {
            Some(proj) => proj.search_roots(&cwd, workspace.as_ref()),
            None => heather_cli::config::default_search(&cwd, workspace.as_ref()),
        };
    }
    let file_path = Path::new(file_arg);
    let effective_search = search_for_path(file_path, &search);
    let opts = heather_cli::explain_import::ExplainImportOptions {
        target_import: positionals.get(1).cloned(),
        json,
    };
    match heather_cli::explain_import::run_explain_import(file_path, &effective_search, &opts) {
        Ok(out) => {
            print!("{out}");
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("{}: {msg}", color::error_label(stderr_color));
            ExitCode::from(1)
        }
    }
}

fn explain(args: &[String]) -> ExitCode {
    match args.first() {
        None => {
            print!("{}", heather_cli::explain::list());
            ExitCode::SUCCESS
        }
        Some(code) => match heather_cli::explain::explain(code) {
            Ok(page) => {
                print!("{page}");
                ExitCode::SUCCESS
            }
            Err(refusal) => {
                eprint!("{}", color::cli_error(&refusal.render(), color::stderr_enabled()));
                ExitCode::from(2)
            }
        },
    }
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

fn check_inspection_roots(
    opts: &Opts,
    root_refs: &[&Path],
    search: &[PathBuf],
    path: &str,
    suffix: &str,
) -> Result<Elaborator, ExitCode> {
    let stderr_color = color::stderr_enabled();
    match loader::load_many(root_refs, search) {
        Ok(modules) => {
            let mut elab = Elaborator::with_prelude().map_err(|e| {
                eprintln!(
                    "{}: the prelude failed to check: {e}",
                    color::internal_error_label(stderr_color)
                );
                ExitCode::from(2)
            })?;
            if let Err((module, errs)) = check_inspection_modules(opts, &mut elab, &modules) {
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
                eprintln!("\n{shown}: not checked, {suffix}");
                return Err(ExitCode::from(1));
            }
            Ok(elab)
        }
        Err(e) if e.code() == "load/import-cycle" => {
            let cg = loader::load_cyclic_graph(root_refs, search).map_err(|e2| {
                eprintln!("{}: {}", color::error_label(stderr_color), e2.msg);
                ExitCode::from(2)
            })?;
            let stdlib_dir = std::env::current_dir()
                .ok()
                .and_then(|cwd| heather_cli::toolchain::stdlib_dir(&cwd));
            let gate: Arc<dyn heather_elab::gate::KernelGate> =
                Arc::new(heather_cache::Cache::in_process());
            let mut stderr = std::io::stderr();
            native::load_cyclic_modules(
                None,
                opts.cache.then_some(opts.cache_dir.as_path()),
                opts.images,
                opts.kernel_workers,
                gate,
                &cg,
                stdlib_dir.as_deref(),
                &mut stderr,
            )
            .map_err(|msg| {
                eprintln!("\n{msg}: not checked, {suffix}");
                ExitCode::from(1)
            })
        }
        Err(e) => {
            eprintln!("{}: {}", color::error_label(stderr_color), e.msg);
            Err(ExitCode::from(2))
        }
    }
}

/// `heather axioms <target> [--json] <root>` checks the import closure and
/// reports the deterministic shortest path from `target` to every assumption.
fn axioms(opts: &Opts, target: &str, files: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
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
        let elab = match check_inspection_roots(
            opts,
            &root_refs,
            &search,
            path,
            "so there is no axiom report",
        ) {
            Ok(e) => e,
            Err(code) => return code,
        };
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
    for path in files {
        let root_path = Path::new(path);
        let search = search_for_path(root_path, &opts.search);
        let elab = match check_inspection_roots(
            opts,
            &[root_path],
            &search,
            path,
            "so there is nothing to list",
        ) {
            Ok(e) => e,
            Err(code) => return code,
        };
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
pub(crate) fn split_only_spec(spec: &str, modules: &[loader::Module]) -> (String, String) {
    let bytes = spec.as_bytes();
    let mut splits = Vec::new();
    let mut i = 0;
    while i + 2 <= bytes.len() {
        if bytes[i] == b':' && bytes[i + 1] == b':' {
            splits.push(i);
            i += 2;
        } else {
            i += 1;
        }
    }
    for &at in splits.iter().rev() {
        let canon = heather_elab::canonical_module_name(&spec[..at]);
        if modules.iter().any(|m| m.name == canon) {
            return (canon, spec[at + 2..].to_string());
        }
    }
    (modules.last().map(|m| m.name.clone()).unwrap_or_default(), spec.to_string())
}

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
            if loader::in_package_tree(&file) || !file.file_stem().is_some_and(answered) {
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

/// `check --plan` (docs/infrastructure/cli-design.md §7.6): the modules
/// the check would load, how many would replay from the store under this
/// line's image policy and how many be elaborated (and how many the other
/// policies would replay), the cost of the last recorded check of the same
/// targets, and this run's CPU rail. Elaborates nothing; the numbers of an
/// earlier run are an estimate, said as one.
fn plan(opts: &Opts, files: &[String]) -> ExitCode {
    use heather_cli::semantic::{BuildPlan, BuildState};
    let stderr_color = color::stderr_enabled();
    let mut modules: Vec<loader::Module> = Vec::new();
    for path in files {
        let root_path = Path::new(path);
        let search = search_for_path(root_path, &opts.search);
        let loaded = roots_for_path(root_path, &search).and_then(|roots| {
            let refs = roots.iter().map(PathBuf::as_path).collect::<Vec<_>>();
            loader::load_many(&refs, &search).map_err(|e| e.msg)
        });
        match loaded {
            Ok(ms) => {
                for m in ms {
                    if !modules.iter().any(|seen| seen.name == m.name) {
                        modules.push(m);
                    }
                }
            }
            Err(msg) => {
                eprintln!("{}: {msg}", color::error_label(stderr_color));
                return ExitCode::from(2);
            }
        }
    }
    let total = modules.len();
    let replayed = |dir: &Path, freshness: ImageFreshness| {
        let plan = BuildPlan::new(dir.to_path_buf(), freshness, modules.clone());
        (0..total).filter(|&i| plan.state(i) == BuildState::Built).count()
    };
    let policy = match (opts.cache, opts.images) {
        (false, _) => "no `--cache`: every module elaborated, every declaration kernel-checked",
        (true, ImageFreshness::Exact) => "`--cache`: images this build wrote",
        (true, ImageFreshness::AcceptStale) => "`--cache --accept-stale-images`: images of any build, kernel-rechecked",
    };
    let now = if opts.cache { replayed(&opts.cache_dir, opts.images) } else { 0 };
    println!("plan: {total} module{} — {now} replayed, {} elaborated ({policy})", if total == 1 { "" } else { "s" }, total - now);
    if opts.only.is_some() {
        println!("      `--only`: the named declarations elaborate over their modules' last images; the rest replays");
    }
    // What the other policies would replay, from the same store.
    let store = &opts.cache_dir;
    if !opts.cache || opts.images == ImageFreshness::Exact {
        let exact = replayed(store, ImageFreshness::Exact);
        let stale = replayed(store, ImageFreshness::AcceptStale);
        if !opts.cache && exact > 0 {
            println!("help: `-P cached` replays {exact} of them from {}", store.display());
        }
        if stale > exact.max(now) {
            println!("help: `-P inner` replays {stale} (stale images, kernel-rechecked)");
        }
    }
    // The last recorded check of these targets.
    let cwd = std::env::current_dir().unwrap_or_default();
    let mut wanted: Vec<String> = files.to_vec();
    wanted.sort();
    let last = heather_cli::runs::list(&cwd).ok().and_then(|all| {
        all.into_iter().rev().find(|r| {
            let mut paths = r.verdict_paths();
            paths.sort();
            paths.dedup();
            // A run of a few declarations (`--only`) says nothing of a whole check's cost.
            let argv = r.cmd_field("argv").map(|a| heather_cli::runs::elements(&a)).unwrap_or_default();
            r.cmd_field("command").as_deref() == Some("check") && r.end.is_some() && paths == wanted
                && !argv.iter().any(|a| heather_cli::runs::unquote(a).starts_with("--only"))
        })
    });
    let rail = limits::chosen().and_then(|(l, source)| l.cpu.map(|cpu| (cpu, source)));
    match &last {
        Some(r) => {
            let argv: Vec<String> = r.typed().iter().map(|a| heather_cli::args::shell_word(a)).collect();
            let secs = |ms: u128| if ms < 1000 { format!("{:.2}", ms as f64 / 1000.0) } else { format!("{:.1}", ms as f64 / 1000.0) };
            let cost = match (r.wall_ms(), r.cpu_ms()) {
                (Some(w), Some(c)) => format!("{} s, {} CPU-s", secs(w), secs(c)),
                (Some(w), None) => format!("{} s", secs(w)),
                _ => "an unknown time".into(),
            };
            println!("last:  {} (`heather {}`) took {cost}, exit {}; an estimate, under that run's images",
                r.id, argv.join(" "), r.exit().map_or("?".into(), |e| e.to_string()));
            if let (Some((cpu, source)), Some(used)) = (rail, r.cpu_ms())
                && used >= cpu as u128 * 1000 * 9 / 10
            {
                println!("note:  that is at or near this run's CPU rail ({cpu} CPU-s, {}): narrow the targets, \
                          or raise it (`--limits dev,cpu={}`)", limits::describe_source(source), (used / 1000 * 2).max(cpu as u128 * 2));
            }
        }
        None => println!("last:  no recorded check of these targets here"),
    }
    if let Some((cpu, source)) = rail {
        println!("rail:  {cpu} CPU-s ({})", limits::describe_source(source));
    }
    ExitCode::SUCCESS
}

pub(crate) fn search_for_path(path: &Path, configured: &[PathBuf]) -> Vec<PathBuf> {
    let mut search = configured.to_vec();
    // Never add a `<pkg>/` package subtree as a flat-stem Tier-2 search root:
    // its files are submodules (`<pkg>::<stem>`), not top-level stems, and
    // adding it would shadow top-level modules sharing a leaf stem (e.g.
    // `regex/utf8.hthr` shadowing `lib/std/text/utf8.hthr`).
    if path.is_dir() && !loader::in_package_tree(&path.join("_")) && !same_search_dir(&search, path) {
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
