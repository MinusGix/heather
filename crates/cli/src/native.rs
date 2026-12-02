//! `compile-x86`: a word function and the word functions it calls, compiled
//! by the verified lowering (`lower_program`) and certified by its theorem
//! (`compiled_returns`, issues/function-ir-verified-lowering.md round 4). The
//! certificate is checked before any output is published; the platform ABI
//! around the code is outside the proof.
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use heather_elab::{Elaborator, LintProfile};
use heather_cli::{loader, semantic::SemanticSession};

mod allocator;
mod answers;
mod elf;
mod emission;
mod labels;
mod lowered;
mod parts;
mod support;
use support::SUPPORT;
mod verified;

pub fn run(args: &[String]) -> ExitCode {
    report(compile(args, false))
}

/// `reflect`: a word function's FunctionIR program and the theorem that it
/// evaluates to the function, as a module of their own, checked before it
/// is written; no code. A builder tool names the program to call the
/// function (`native_build`'s `call`, issues/native-build-reflected-helpers.md).
pub fn reflect(args: &[String]) -> ExitCode {
    report(compile(args, true))
}

/// `warm-native`: check the modules `compile-x86` would check for the given
/// sources, the sources themselves included, through the same bundled prefix
/// and into the same stores, and nothing else: no certificate. The order is
/// every source's imports first (each module after its own), then the
/// sources. `--through M` stops after module `M`, so a caller can build a
/// long closure one module per process, each replaying the ones before it
/// under its own CPU rail; `--list` prints that order and `--unbuilt` the
/// modules in it that have no image in the store yet (read from the image
/// headers, `BuildPlan`), one per line, checking nothing.
///
/// Why it exists: a test's first `compile-x86` child over a cold store builds
/// its source and the whole closure under it before its certificate, under
/// one rail. Since the `runtime fn` examples import the generator's closure
/// and run the generator for every function, that is past the rail
/// (issues/master-red-2026-11-06.md), so `scripts/test` warms the store with
/// this first.
pub fn warm(args: &[String]) -> ExitCode {
    report(warm_closure(args))
}

fn warm_closure(args: &[String]) -> Result<(), String> {
    let mut files = Vec::new();
    let mut cache = None;
    let mut through = None;
    let mut list = false;
    let mut unbuilt = false;
    let mut kernel_workers = None;
    let mut freshness = heather_cache::module_image::ImageFreshness::Exact;
    let mut search = vec![PathBuf::from("lib/std"), PathBuf::from("lib")];
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--accept-stale-images" => freshness = heather_cache::module_image::ImageFreshness::AcceptStale,
            "-L" => {
                let value = PathBuf::from(args.next().ok_or("-L needs a path")?);
                if !search.contains(&value) { search.push(value); }
            }
            "--cache-dir" => cache = Some(PathBuf::from(args.next().ok_or("--cache-dir needs a path")?)),
            "--through" => through = Some(args.next().ok_or("--through needs a module name")?.clone()),
            "--list" => list = true,
            "--unbuilt" => unbuilt = true,
            "--kernel-workers" => {
                let value = args.next().ok_or("--kernel-workers needs a count")?;
                kernel_workers = Some(value.parse::<usize>().ok().filter(|&n| n > 0)
                    .ok_or("--kernel-workers needs a positive integer")?);
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`")),
            _ => files.push(PathBuf::from(arg)),
        }
    }
    if files.is_empty() || (!list && cache.is_none()) {
        return Err("usage: heather warm-native <file.hthr>... --cache-dir <dir> [--through <module> | --unbuilt] [--accept-stale-images] [-L <dir>]... [--kernel-workers <n>]\n\
                    \x20      heather warm-native <file.hthr>... --list [-L <dir>]...".into());
    }
    // Every file's imports in load order, each module at its first
    // appearance (which follows its own imports), the bundled modules left to
    // the prefix below; then the files themselves. Imports before every root,
    // so `--through` an import never checks a root.
    let bundled: Vec<&str> = SUPPORT.iter().map(|(name, _, _)| *name).collect();
    let mut closure: Vec<loader::Module> = Vec::new();
    let mut roots: Vec<loader::Module> = Vec::new();
    for file in &files {
        let mut sources = loader::load_providing(file, &search, &bundled).map_err(|e| e.msg)?;
        roots.extend(sources.pop());
        for module in sources {
            if bundled.contains(&module.name.as_str()) || closure.iter().any(|m| m.name == module.name) { continue; }
            closure.push(module);
        }
    }
    for root in roots {
        if !closure.iter().any(|m| m.name == root.name) { closure.push(root); }
    }
    if let Some(name) = &through {
        if !closure.iter().any(|m| &m.name == name) {
            return Err(format!("`{name}` is not in the closure of {}", files.iter().map(|f| f.display().to_string()).collect::<Vec<_>>().join(", ")));
        }
    }
    if list {
        for module in &closure { println!("{}", module.name); }
        return Ok(());
    }
    if unbuilt {
        // The bundled prefix as `compile-x86` checks it, then the rest: a
        // key chains through its imports' interface hashes.
        let mut modules: Vec<loader::Module> = bundled_modules();
        modules.extend(closure.iter().cloned());
        let plan = heather_cli::semantic::BuildPlan::new(cache.unwrap(), freshness, modules);
        for (i, m) in plan.modules().iter().enumerate() {
            if plan.state(i) != heather_cli::semantic::BuildState::Built && !bundled.contains(&m.name.as_str()) {
                println!("{}", m.name);
            }
        }
        return Ok(());
    }
    let mut elab = Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?;
    elab.set_kernel_workers(
        kernel_workers.or_else(heather_elab::kernel_workers_from_env).unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
    );
    // Both halves of the cache, as `compile-x86` opens them, so what is
    // written here is what its replay finds and vouches for.
    let dir = cache.unwrap();
    let (store, rejected) = heather_cache::Cache::open(dir.clone());
    if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
        eprintln!("{msg}");
    }
    let store = Arc::new(store);
    elab.set_gate(Arc::clone(&store) as Arc<dyn heather_elab::gate::KernelGate>);
    let mut session = SemanticSession::new(Some(dir)).with_freshness(freshness);
    for module in bundled_modules() {
        check_module(&mut elab, &mut session, &module)?;
    }
    for module in &closure {
        check_file(&mut elab, &mut session, module)?;
        if through.as_deref() == Some(module.name.as_str()) { break; }
    }
    // The verdicts too: without them the next replay re-checks every
    // declaration in the kernel, which is most of what warming saves.
    store.save().map_err(|err| format!("cache: could not write verdicts: {err}"))
}

/// `linked-exports <dir> [--check]`: write `<dir>/exports.rs`, the Rust
/// declarations of the exports `<dir>/EXPORTS.tsv` lists, from the table and
/// the signature each `<dir>/<function>.s` states
/// (`heather_cli::linked::exports_rs`), and `<dir>/constants.rs`, the
/// constants `<dir>/CONSTANTS.tsv` lists, from their `def`s
/// (`heather_cli::linked::constants_rs`), and `<dir>/kinds.rs`, the token
/// kinds of `lib/lang/lexer/lexer_kinds.hthr`'s table
/// (`heather_cli::linked::kinds_rs`). `--check` writes nothing and fails
/// where a file on disk is not that. `scripts/linked` runs it after the
/// assembly is rewritten.
///
/// `--rows` writes nothing and prints what `scripts/linked` compiles, the
/// table read as this does: a line for each row that has a file, its module,
/// its function as Heather names it, its symbol, and the entries compiled
/// with it as `compile-x86 --entry` names them, separated by spaces.
pub fn linked_exports(args: &[String]) -> ExitCode {
    report((|| {
        let (dir, check) = match args {
            [dir] => (Path::new(dir), false),
            [dir, flag] if flag == "--check" => (Path::new(dir), true),
            [dir, flag] if flag == "--rows" => {
                let path = Path::new(dir).join("EXPORTS.tsv");
                let rows = heather_cli::linked::exports(&std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?)?;
                for row in rows.iter().filter(|row| row.within.is_none()) {
                    let entries: Vec<String> = rows.iter().filter(|entry| entry.within.as_deref() == Some(row.symbol.as_str())).map(|entry| entry.entry()).collect();
                    println!("{}\t{}\t{}\t{}", row.module, row.function, row.symbol, entries.join(" "));
                }
                return Ok(());
            }
            _ => return Err("usage: heather linked-exports <generated dir> [--check | --rows]".to_string()),
        };
        let read = |name: &str| std::fs::read_to_string(dir.join(name)).map_err(|e| format!("{}: {e}", dir.join(name).display()));
        let exports = heather_cli::linked::exports_rs(&read("EXPORTS.tsv")?, &|function| read(&format!("{function}.s")))?;
        // A row's module is named from the repository's root, where
        // `scripts/linked` runs this.
        let module = |path: &str| std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"));
        let constants = heather_cli::linked::constants_rs(&read("CONSTANTS.tsv")?, &module)?;
        let kinds = heather_cli::linked::kinds_rs(&module)?;
        let mut stale = Vec::new();
        for (name, text) in [("exports.rs", exports), ("constants.rs", constants), ("kinds.rs", kinds)] {
            let path = dir.join(name);
            if std::fs::read_to_string(&path).is_ok_and(|on_disk| on_disk == text) {
                println!("{name}: unchanged");
            } else if check {
                stale.push(format!("{} is stale: run scripts/linked", path.display()));
            } else {
                std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
                println!("{name}: rewritten");
            }
        }
        if stale.is_empty() { Ok(()) } else { Err(stale.join("\n")) }
    })())
}

/// `write-elf` (`native/elf.rs`).
pub fn write_elf(args: &[String]) -> ExitCode {
    report(elf::write(args))
}

fn report(result: Result<(), String>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        // A diagnostic with its file's snippet (`check_file`) is headed already.
        Err(error) if error.starts_with("error: ") => {
            eprintln!("{error}");
            ExitCode::from(1)
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::from(1)
        }
    }
}

/// A closed bitvector in a generated certificate: its bits written out,
/// least significant first, which the elaborator packs into one kernel
/// vector literal (`Term::VecLit`, docs/kernel/bitvector-literal-entry-design.md
/// §3) — a word the kernel reads in one step, where `BitVec::ofNat(width, n)`
/// is a fold it runs a bit at a time.
fn word_literal(width: u32, n: u64) -> String {
    let bits: Vec<&str> = (0..width).map(|i| if i < 64 && n >> i & 1 == 1 { "True" } else { "False" }).collect();
    format!("@bitvec::BitVec::from_bits({width}, [{}])", bits.join(", "))
}

fn symbol_ok(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn compile(args: &[String], program_only: bool) -> Result<(), String> {
    let mut positional = Vec::new();
    let mut output = None;
    let mut cache = None;
    let mut timings = None;
    let mut kernel_workers = None;
    // The label, where it is not the one the function's name derives.
    let mut symbol = None;
    // Other functions of the program to export beside the function: each a
    // module and a function in it.
    let mut entries: Vec<(String, String)> = Vec::new();
    // Whether to print what the optimizer's replays did, in the rules'
    // words (`--explain-optimizer`), and the rules not applied where their
    // nodes fit (`--explain-optimizer=all`).
    let mut explain = verified::Explain::No;
    // `--stack <bytes>`: the stack a function that calls itself, or calls
    // one that does, may ask for below its return address. The compile
    // gives its recursions as many levels as fit
    // (docs/native/runtime-fn-recursion-design.md).
    let mut stack: Option<u64> = None;
    // `--accept-stale-images`: replay images another build of the compiler
    // wrote, as `heather check` and `write-elf` do under the flag (the
    // stale test lanes pass it, so the native tests replay what the library
    // gate replayed into the same store).
    let mut freshness = heather_cache::module_image::ImageFreshness::Exact;
    let mut search = vec![PathBuf::from("lib/std"), PathBuf::from("lib")];
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--accept-stale-images" => freshness = heather_cache::module_image::ImageFreshness::AcceptStale,
            "--entry" => {
                let value = args.next().ok_or("--entry needs a function, as `<module>::<function>`")?;
                match value.split_once("::") {
                    Some((module, function)) if symbol_ok(module) && symbol_ok(function) => entries.push((module.to_string(), function.to_string())),
                    _ => return Err(format!("--entry `{value}` is not `<module>::<function>`, the function an ASCII C/assembly identifier")),
                }
            }
            "--symbol" => {
                let value = args.next().ok_or("--symbol needs a name")?;
                if !symbol_ok(value) { return Err(format!("--symbol `{value}` is not an ASCII C/assembly identifier")); }
                symbol = Some(value.clone());
            }
            "-o" | "-L" | "--cache-dir" | "--item-timings" | "--timings" => {
                let value = PathBuf::from(args.next().ok_or_else(|| format!("{arg} needs a path"))?);
                match arg.as_str() {
                    "-o" => output = Some(value),
                    "-L" => { if !search.contains(&value) { search.push(value); } }
                    "--item-timings" | "--timings" => timings = Some(value),
                    _ => cache = Some(value),
                }
            }
            "--kernel-workers" => {
                let value = args.next().ok_or("--kernel-workers needs a count")?;
                let n: usize = value
                    .parse()
                    .map_err(|_| "--kernel-workers needs a positive integer".to_string())?;
                if n == 0 {
                    return Err("--kernel-workers needs a positive integer".into());
                }
                kernel_workers = Some(n);
            }
            "--stack" => {
                let value = args.next().ok_or("--stack needs a count of bytes")?;
                stack = Some(value.parse().map_err(|_| format!("--stack `{value}` is not a count of bytes"))?);
            }
            "--explain-optimizer" => explain = verified::Explain::Used,
            "--explain-optimizer=all" => explain = verified::Explain::All,
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`")),
            _ => positional.push(arg.as_str()),
        }
    }
    if positional.len() != 2 || output.is_none() {
        return Err(if program_only {
            "usage: heather reflect <file.hthr> <function> -o <output.hthr> [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--kernel-workers <n>]"
        } else {
            "usage: heather compile-x86 <file.hthr> <function> -o <output.s> [--symbol <name>] [--entry <module>::<function>]... [--stack <bytes>] [--explain-optimizer[=all]] [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--timings <file.tsv>] [--kernel-workers <n>]"
        }.into());
    }
    if program_only && (!entries.is_empty() || symbol.is_some()) {
        return Err("--entry and --symbol are compile-x86's: a reflected program is named whole".into());
    }
    if program_only && explain != verified::Explain::No { return Err("--explain-optimizer is compile-x86's: a reflected program is not optimized".into()); }
    let source = Path::new(positional[0]);
    // The function as its module names it: a name, or a method's path
    // (`List::raise_letters`). Its symbol is the label, and names the
    // certificate's declarations: the one `--symbol` gives, or the one the
    // path derives (`list_raise_letters`, `heather_cli::linked::symbol_of`).
    let function = positional[1];
    let derived = heather_cli::linked::symbol_of(function)
        .ok_or("function must be a name or a method's path (`Type::method`), each segment an ASCII C/assembly identifier")?;
    if program_only && function.contains("::") {
        return Err("reflect takes a function by its name: a method is compiled by compile-x86".into());
    }
    let symbol = symbol.unwrap_or(derived);
    let symbol = symbol.as_str();
    let output = output.unwrap();
    if program_only {
        if output.extension().and_then(|s| s.to_str()) != Some("hthr") || output.file_stem().and_then(|s| s.to_str()).is_none_or(|stem| !symbol_ok(stem)) {
            return Err("the program's module must be a .hthr file named by an identifier".into());
        }
    } else if output.extension().and_then(|s| s.to_str()) != Some("s") {
        return Err("assembly output must have the .s extension".into());
    }
    let certificate = output.with_extension("certificate.hthr");
    // What is checked is written first, under a name that is not the
    // published one: a refusal or a build killed mid-check points into a file
    // that exists. Replaced on every build, and removed once the certificate
    // is published.
    let unchecked = certificate.with_extension("unchecked.hthr");
    // Refuse replacement, including symlinks: failed builds cannot leave a
    // previous body looking like the newly checked result.
    for path in [&output, &certificate] {
        if path.symlink_metadata().is_ok() {
            return Err(format!("output already exists: {}", path.display()));
        }
    }
    // A program may import the bundled proof library by its bundled names,
    // which need not be files on the search path.
    let bundled: Vec<&str> = SUPPORT.iter().map(|(name, _, _)| *name).collect();
    let sources = loader::load_providing(source, &search, &bundled).map_err(|e| e.msg)?;
    let root_name = sources.last().ok_or("empty source closure")?.name.clone();
    let mut elab = Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?;
    // The deferred kernel gate (`docs/kernel/parallel-kernel-gate-design.md`). Set
    // after the prelude, which is milliseconds and is checked serially; every
    // module from here on joins before it is accepted, and the certificate —
    // thousands of independent generated theorems — is the point.
    elab.set_kernel_workers(
        kernel_workers.or_else(heather_elab::kernel_workers_from_env).unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
    );
    // Observation only: the collector changes no judgment, no fuel, and no
    // cache entry, and stays off unless `--item-timings` names a file. Turning
    // it on here rather than at the certificate separates a module actually
    // elaborated (a cache miss, or the root source) from the generated
    // certificate by the `module` column.
    if let Some(path) = &timings {
        elab.enable_item_timings();
        // Live from here: a build killed at the CPU rail leaves the rows of
        // every scope that closed and, beside them, the ones still open.
        heather_elab::stats::live_table(path).map_err(|e| format!("{}: {e}", path.display()))?;
        // The same opt-in also turns on the value-machine counters (the
        // TSV's last four columns) and, under the `value-metrics` feature,
        // the typing seam's conversion-miss sampler with its item column
        // (issues/conv-miss-sampler-item-attribution.md), written beside
        // the table. Without the feature the report is empty and no file
        // is written.
        //
        // Not with a worker pool, though: the collector is an `Rc` this
        // elaborator owns and the profiled checker entry points want, so
        // having one pins the kernel gate to this thread
        // (`docs/kernel/parallel-kernel-gate-design.md` §4). Asking for both used to
        // mean silently getting neither — the serial gate, wearing the
        // parallel flag — so the flag wins and the four value-machine columns
        // go empty, out loud.
        if elab.kernel_workers() == 1 {
            elab.enable_value_metrics();
        } else {
            eprintln!(
                "--kernel-workers {}: value-machine columns off (the collector is per-elaborator)",
                elab.kernel_workers(),
            );
        }
    }
    // The run row these commands never wrote: `heather check` has opened a
    // `Run` scope since the layer landed, so the two native commands reported
    // per-declaration and per-module rows with nothing to total them against
    // (`issues/perf-instrumentation-consolidation.md`, 2026-09-11).
    let run_scope = timings
        .as_ref()
        .map(|_| heather_elab::stats::scope(heather_elab::stats::ScopeKind::Run, "", ""));
    // `--cache-dir` names both halves of the cache `heather check --cache`
    // keeps under one directory: the semantic image store the session reads,
    // and the declaration-verdict store (docs/infrastructure/cache-v1-design.md §6) that
    // vouches for a replayed image's stored definitions. Until 2026-09-17
    // only the first half was wired here, so every build re-kernel-checked
    // all of the bundled proof library's bindings before it looked at the
    // user's function — ~25 s of a debug-profile build, and ~150 of the
    // suite's ~220 CPU-s across the four native integration binaries.
    //
    // Since 2026-09-23 the gate stays on for the user's sources and the
    // generated certificate too (it was sealed to `NoGate` before them). The
    // generator and the elaborator still run on every build — only the
    // kernel's re-check of a term it already accepted is skipped, and the
    // key is the elaborated term with its dependencies' interfaces
    // (docs/infrastructure/cache-v1-design.md §5), so any change to what the generator or
    // elaborator emits is a new key and a real check, and a changed kernel
    // discards the store.
    let verdicts = cache.as_ref().map(|dir| {
        let (store, rejected) = heather_cache::Cache::open(dir.clone());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            eprintln!("{msg}");
        }
        Arc::new(store)
    });
    // Without a directory, the verdicts of this process alone
    // (`Cache::in_process`): a module loaded into a second world is not
    // checked a second time.
    let gate = verdicts.clone().unwrap_or_else(|| Arc::new(heather_cache::Cache::in_process()));
    elab.set_gate(gate as Arc<dyn heather_elab::gate::KernelGate>);
    // What the reads answered on an earlier compile over this store, kept
    // beside its images (`answers.rs`): keyed by this build, the sources
    // below and the text of every module a read stands on.
    let answers = answers::Answers::new(cache.as_deref(),
        SUPPORT.iter().map(|&(name, _, src)| (name, src)).chain(sources.iter().map(|module| (module.name.as_str(), module.src.as_str()))));
    let mut session = SemanticSession::new(cache).with_freshness(freshness);
    for module in bundled_modules() {
        check_module(&mut elab, &mut session, &module)?;
    }
    for module in &sources {
        if let Some((_, _, bundled)) = SUPPORT.iter().find(|(name, _, _)| *name == module.name) {
            if module.src != *bundled {
                return Err(format!("source module `{}` differs from the compiler's bundled proof library", module.name));
            }
        } else {
            check_file(&mut elab, &mut session, module)?;
        }
    }
    let prefix = format!("{symbol}_native");
    let source_name = format!("{root_name}::{function}");
    if program_only {
        let program = verified::reflect(&elab, &source_name)?;
        // The program and its agreement, a module checked as any other
        // before it is written. Untrusted, as every generated text is: the
        // kernel checks that the program evaluates to the function.
        let module = output.file_stem().and_then(|s| s.to_str()).unwrap_or_default().to_string();
        let mut text = format!("// Generated by `heather reflect {} {symbol}`: `{root_name}::{symbol}` reflected into a\n\
            // FunctionIR program, `{prefix}_program()`, its function {} the source function\n\
            // (`{prefix}_agrees`). Regenerate rather than edit.\n", positional[0], program.root);
        for name in verified::PROGRAM_IMPORTS { text.push_str(&format!("import {name};\n")); }
        text.push_str(&verified::owner_imports(&program));
        text.push_str(&verified::program_text(&prefix, &program));
        text.push_str(&verified::agreement_text(&prefix, &program));
        // Laid out as `heather fmt` lays out the library it is checked into.
        let text = heather_syntax::fmt::format_source(&text);
        let unchecked = output.with_extension("unchecked.hthr");
        if unchecked.symlink_metadata().is_ok() {
            std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        }
        write_new(&unchecked, text.as_bytes())?;
        let checked = check_file(&mut elab, &mut session, &loader::Module { name: module, path: unchecked.clone(), src: text.clone() });
        drop(run_scope);
        if let Some(store) = verdicts && let Err(err) = store.save() {
            eprintln!("cache: could not write verdicts: {err}");
        }
        checked?;
        write_new(&output, text.as_bytes())?;
        std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        println!("{}: `{symbol}` as a FunctionIR program of {} functions, its agreement checked", output.display(), program.functions.len());
        return Ok(());
    }
    // A function runs only when it is marked: `runtime fn f` publishes its
    // program and the program's agreement (from its `Compile` instance and
    // its callees', docs/native/runtime-fn-setups-design.md §16.9), loops
    // included (§16.11). The Rust reflector stays only for what the default
    // setup does not compile yet, tests through `Bool` helpers; anything
    // else unmarked is refused, naming the marker.
    let published = |member: &str| elab.qualified_global(&format!("{source_name}::{member}")).is_some();
    let mut shape = if published("runs_over") {
        // A function that stores into its span publishes its run at every
        // file: the word it answers and the span as it leaves it
        // (docs/native/native-library-exports-design.md §7).
        verified::runtime_shape(&elab, &prefix, &root_name, &source_name, verified::Spans::Written, 0)?
    } else if published("compile") {
        // One that reads spans publishes its agreement at every file.
        let spans = if published("agrees_over") { verified::Spans::Read } else { verified::Spans::None };
        let shape = verified::runtime_shape(&elab, &prefix, &root_name, &source_name, spans, 0)?;
        match shape.leveled {
            false => shape,
            // A program with a function that calls itself: its recursions
            // are given as many levels as the stack it may ask for holds,
            // found from its rows at one level and at two.
            true => {
                let budget = stack.unwrap_or(verified::DEFAULT_STACK);
                let more = verified::levels_within(&elab, &answers, &prefix, &format!("{prefix}_certificate"), &shape, budget)
                    .map_err(|why| format!("verified lowering: {why}"))?;
                verified::runtime_shape(&elab, &prefix, &root_name, &source_name, spans, more)?
            }
        }
    } else {
        let program = verified::reflect(&elab, &source_name)?;
        if !program.functions.iter().any(|function| function.helped) {
            return Err(format!("`{function}` is not a runtime fn: mark it `runtime fn {function}`, and the functions it calls, with `import runtime;` \
                (docs/native/runtime-fn-setups-design.md §16.9)"));
        }
        verified::Shape::reflected(&prefix, &program)
    };
    // The program's other functions to export: one program, emitted once,
    // with a label and a `_returns` for each
    // (docs/native/native-library-exports-design.md §6.3).
    if !entries.is_empty() {
        if shape.marks.is_none() && !published("names") {
            return Err(format!("`{function}` publishes no program of named functions: an entry is another function of a `runtime fn`'s program"));
        }
        for (module, entry) in &entries {
            if entry == symbol { return Err(format!("--entry `{module}::{entry}` is the function compiled")); }
            // The file's own label for the start of the program.
            if *entry == format!("{symbol}_program") { return Err(format!("--entry `{module}::{entry}` has the name of the program's label")); }
            if elab.qualified_global(&format!("{module}::{entry}")).is_none() {
                return Err(format!("--entry `{module}::{entry}` is no function `{function}`'s module reaches"));
            }
        }
        verified::runtime_entries(&elab, &prefix, &root_name, &source_name, &mut shape, &entries)?;
    }
    // What the code takes, as the certificate's `_returns` states it: a span
    // is an address and a length, the spans first; and the stack its premise
    // asks for below the return address.
    // A span the program stores into is one its caller lends to write.
    // A record returned through memory takes the structure's address
    // first, which the signature states by its count of words (§16.20).
    let spans = if shape.sret.is_some() { 0 } else { shape.lent.as_ref().map_or(0, |counts| counts[shape.root] as usize) };
    let written = |span: usize| shape.marks.as_ref().is_some_and(|marks| marks.get(span) == Some(&true));
    let mut kinds: Vec<_> = (0..spans).map(|span| if written(span) { heather_cli::linked::Kind::SpanMut } else { heather_cli::linked::Kind::Span }).collect();
    kinds.resize(shape.arity - spans, heather_cli::linked::Kind::Word);
    // A program in the fragment that the lowering then refuses is a defect
    // of the lowering or its planner, never a reason to certify it another
    // way.
    let compiled = verified::compile(&elab, &answers, &prefix, &format!("{prefix}_certificate"), &shape, explain)
        .map_err(|why| format!("verified lowering: {why}"))?;
    let signature = heather_cli::linked::Signature { kinds, stack: compiled.room, results: match (&shape.sret, &shape.rest) {
        (Some((more, _)), _) => more + 1,
        (None, Some(_)) => 2,
        (None, None) => 1,
    } };
    let proof = compiled.text;
    eprintln!("checking the lowering, source agreement, bytes and return certificate in {}", unchecked.display());
    let certificate_module = format!("{prefix}_certificate");
    // The certificate is a module like any other, and goes through the
    // session like one: a repeated build at the same compiler and sources
    // replays its image instead of re-elaborating it, a build after an edit
    // replays the unchanged declarations from the previous image's slices,
    // and `check_module`
    // opens the module row that totals them. A miss elaborates on the
    // journalled delta path, which costs what `elab_module_source` does since
    // a clone stopped copying the journal
    // (issues/check-module-delta-certificate-cost.md).
    if unchecked.symlink_metadata().is_ok() {
        std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
    }
    write_new(&unchecked, proof.as_bytes())?;
    let checked = check_file(&mut elab, &mut session, &loader::Module {
        name: certificate_module.clone(),
        path: unchecked.clone(),
        src: proof.clone(),
    });
    drop(run_scope);
    // Written whether or not the certificate was accepted: every entry is a
    // declaration the kernel did accept.
    if let Some(store) = verdicts {
        if let Err(err) = store.save() {
            eprintln!("cache: could not write verdicts: {err}");
        }
    }
    // A refused certificate is the case worth attributing, so the table is
    // written before the failure is reported.
    if let Some(path) = &timings {
        heather_elab::stats::dump(
            &heather_elab::stats::Dest::File(path.clone()),
            &elab.take_item_timings(),
        )
        .map_err(|e| format!("{}: {e}", path.display()))?;
        if let Some(report) = elab.value_conv_miss_report().filter(|r| !r.is_empty()) {
            let beside = path.with_extension("conv-miss.txt");
            std::fs::write(&beside, report).map_err(|e| format!("{}: {e}", beside.display()))?;
            eprintln!("conversion-miss report in {}", beside.display());
        }
    }
    checked?;
    refuse_assumptions(&elab, &certificate_module, &unchecked)?;
    // The answers the certificate stands on, now that it has checked: a
    // read that went into a refused one is never remembered.
    let (remembered, evaluated) = answers.counts();
    eprintln!("reads: {remembered} answered from the store, {evaluated} evaluated");
    if let Err(err) = answers.save() {
        eprintln!("cache: could not write the reads' answers: {err}");
    }
    write_new(&certificate, proof.as_bytes())?;
    std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
    // The root, then the program's other entries: each a function of words.
    let mut exported = vec![(symbol.to_string(), signature, compiled.entry)];
    for ((entry, at), room) in shape.entries.iter().zip(&compiled.entries).zip(&compiled.rooms) {
        let signature = heather_cli::linked::Signature { kinds: vec![heather_cli::linked::Kind::Word; entry.arity], stack: *room, results: 1 };
        exported.push((entry.symbol.clone(), signature, *at));
    }
    write_new(&output, program_assembly(&exported, &compiled.bytes).as_bytes())?;
    println!("{}: {} certified program bytes, `{symbol}` at offset {}, its RET included", output.display(), compiled.bytes.len(), compiled.entry);
    for (entry, _, at) in &exported[1..] { println!("  `{entry}`, a function of the same program, at offset {at}"); }
    println!("certificate: {}", certificate.display());
    Ok(())
}

/// A certificate proves what it says only as far as the axioms it reaches
/// hold: an index bound or a specification the source assumed is a premise
/// of every theorem about the function, and the bytes carry no check for
/// it. So a certificate that reaches one is refused, by name, before
/// anything is published (issues/compile-x86-certifies-over-axioms.md).
pub(crate) fn refuse_assumptions(elab: &Elaborator, certificate_module: &str, unchecked: &Path) -> Result<(), String> {
    let own = format!("{certificate_module}::");
    let assumed: std::collections::BTreeSet<String> = elab
        .axiom_violations()
        .into_iter()
        .filter(|report| report.target.starts_with(&own))
        .flat_map(|report| report.axioms.into_iter().map(|used| used.axiom))
        .collect();
    if assumed.is_empty() {
        return Ok(());
    }
    let names = assumed.iter().map(|name| format!("`{name}`")).collect::<Vec<_>>().join(", ");
    Err(format!(
        "the certificate rests on the axiom{} {names}: the compiled bytes are certified only for a program proved without assumptions (the unpublished certificate is {})",
        if assumed.len() == 1 { "" } else { "s" },
        unchecked.display(),
    ))
}

/// The bundled proof library as the loader hands the same files over: each
/// module at its path in the repo, the common prelude among them (so every
/// module after it imports it implicitly, as `module_imports` does for a
/// loaded one). Checked so, its images have the keys the library gate's
/// have, and one store serves both.
fn bundled_modules() -> Vec<loader::Module> {
    SUPPORT.iter().map(|&(name, path, src)| loader::Module { name: name.into(), path: PathBuf::from(path), src: src.into() }).collect()
}

/// A bundled module's lints: the standard library's for a file under
/// `lib/std`, as [`loader::Module::lint_profile`] reads it from the working
/// directory, but from the bundled path, so a compiler run outside the repo
/// keys its library the same way.
fn bundled_profile(module: &loader::Module) -> LintProfile {
    if module.path.starts_with("lib/std") { LintProfile::Stdlib } else { LintProfile::Default }
}

fn check_module(elab: &mut Elaborator, session: &mut SemanticSession, module: &loader::Module) -> Result<(), String> {
    let outcome = session.check(elab, module, bundled_profile(module));
    for notice in outcome.notices { eprintln!("{notice}"); }
    if outcome.errors.is_empty() { Ok(()) } else {
        Err(outcome.errors.iter().map(|e| e.render(&module.src)).collect::<Vec<_>>().join("\n"))
    }
}

/// [`check_module`] for a module that is a file on disk: its diagnostics
/// name the file, with the offending line quoted.
pub(crate) fn check_file(elab: &mut Elaborator, session: &mut SemanticSession, module: &loader::Module) -> Result<(), String> {
    let outcome = session.check(elab, module, module.lint_profile());
    for notice in outcome.notices { eprintln!("{notice}"); }
    if outcome.errors.is_empty() { Ok(()) } else {
        let file = module.path.display().to_string();
        Err(outcome.errors.iter().map(|e| e.render_snippet(&module.src, &file)).collect::<Vec<_>>().join("\n"))
    }
}

fn write_new(path: &Path, contents: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new().write(true).create_new(true).open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    file.write_all(contents).map_err(|e| format!("{}: {e}", path.display()))
}

// A whole program from the verified lowering: every function's code, its
// own frames and RETs included, each exported symbol at its function's
// label: the program's root first in `exported`, then any other of its
// functions exported beside it. What each takes is stated first, for
// whoever declares it (`heather_cli::linked`).
fn program_assembly(exported: &[(String, heather_cli::linked::Signature, usize)], bytes: &[u8]) -> String {
    let root = &exported[0].0;
    let mut out = String::from("# Heather certified program (function_ir_compile); the platform ABI around it is outside the proof.\n");
    for (symbol, signature, _) in exported { out.push_str(&heather_cli::linked::header(symbol, signature)); }
    out.push_str(".text\n");
    for (symbol, _, _) in exported { writeln!(out, ".globl {symbol}\n.type {symbol}, @function").unwrap(); }
    writeln!(out, "{root}_program:").unwrap();
    // The code up to the first label, then each label and the code from it
    // to the next. A program whose first function is exported has nothing
    // before that label, and each label is written once: an assembler
    // refuses a second definition.
    let mut labels: Vec<(usize, &str)> = exported.iter().map(|(symbol, _, entry)| (*entry, symbol.as_str())).collect();
    labels.sort();
    let mut from = 0;
    for (at, label) in labels.iter().map(|(at, label)| (*at, Some(*label))).chain([(bytes.len(), None)]) {
        for line in bytes[from..at].chunks(12) {
            writeln!(out, "    .byte {}", line.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ")).unwrap();
        }
        if let Some(label) = label { writeln!(out, "{label}:").unwrap(); }
        from = at;
    }
    for (symbol, _, _) in exported { writeln!(out, ".size {symbol}, .-{symbol}").unwrap(); }
    out.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    out
}

// The bundled proof library, checked through the store the native tests
// share with the library gate (`target/cli-check-images`): checked as the
// loader checks the same files, it replays the gate's images. Every
// replayed declaration is still kernel-checked.
//
// The gate is a verdict store with no file behind it: every declaration
// still faces the kernel once in this process, and a module's image moved
// into another module's world (where two import chains meet, such as grind's
// and the x86 model's) is vouched for by the verdicts this process recorded,
// as `warm-native` and `compile-x86` are by theirs. Without it each such
// world rechecked the whole of the moved chain in the kernel
// (`issues/grind-closure-cost.md`).
#[cfg(test)]
mod tests {
    use super::*;

    // The exported label is defined exactly once, wherever the entry
    // function falls: at the start (a function that calls nothing; the
    // label was written twice there until `crates/linked` assembled one)
    // and after its callees.
    #[test]
    fn the_exported_label_is_defined_once() {
        let bytes: Vec<u8> = (0..30).collect();
        for entry in [0, 13, 24] {
            let signature = heather_cli::linked::Signature { kinds: vec![heather_cli::linked::Kind::Word], stack: 72, results: 1 };
            let text = program_assembly(&[("f".to_string(), signature.clone(), entry)], &bytes);
            assert_eq!(heather_cli::linked::Signature::read(&text, "f"), Ok(signature));
            let lines: Vec<&str> = text.lines().collect();
            assert_eq!(lines.iter().filter(|line| **line == "f:").count(), 1, "entry {entry}:\n{text}");
            let label = lines.iter().position(|line| *line == "f:").unwrap();
            let count = |lines: &[&str]| lines.iter().filter(|line| line.trim_start().starts_with(".byte"))
                .map(|line| line.split(',').count()).sum::<usize>();
            assert_eq!(count(&lines[..label]), entry, "bytes before the label, entry {entry}");
            assert_eq!(count(&lines[label..]), bytes.len() - entry, "bytes from the label, entry {entry}");
        }
    }

    // A program with several entries: each symbol is global, stated with
    // its own signature, and defined once at its own offset, whatever order
    // the entries are named in; the bytes are the program's, in order.
    #[test]
    fn every_entry_has_its_label() {
        use heather_cli::linked::{Kind, Signature};
        let bytes: Vec<u8> = (0..40).collect();
        let exported = [("root".to_string(), Signature { kinds: vec![Kind::Span, Kind::Word], stack: 216, results: 1 }, 25),
            ("late".to_string(), Signature { kinds: vec![Kind::Word], stack: 144, results: 1 }, 13),
            ("first".to_string(), Signature { kinds: vec![], stack: 72, results: 1 }, 0)];
        let text = program_assembly(&exported, &bytes);
        let lines: Vec<&str> = text.lines().collect();
        let count = |lines: &[&str]| lines.iter().filter(|line| line.trim_start().starts_with(".byte"))
            .map(|line| line.split(',').count()).sum::<usize>();
        for (symbol, signature, entry) in &exported {
            assert_eq!(Signature::read(&text, symbol).as_ref(), Ok(signature), "{symbol}");
            assert_eq!(lines.iter().filter(|line| **line == format!(".globl {symbol}")).count(), 1, "{symbol}:\n{text}");
            let label = format!("{symbol}:");
            assert_eq!(lines.iter().filter(|line| **line == label).count(), 1, "{symbol}:\n{text}");
            let at = lines.iter().position(|line| *line == label).unwrap();
            assert_eq!(count(&lines[..at]), *entry, "bytes before `{symbol}`");
        }
        assert_eq!(lines.iter().filter(|line| **line == "root_program:").count(), 1, "{text}");
        let stated: Vec<u8> = lines.iter().filter_map(|line| line.trim_start().strip_prefix(".byte "))
            .flat_map(|line| line.split(", ").map(|byte| u8::from_str_radix(byte.trim_start_matches("0x"), 16).unwrap())).collect();
        assert_eq!(stated, bytes);
    }

    #[test]
    fn the_bundled_library_checks() {
        let mut elab = Elaborator::with_prelude().unwrap();
        elab.set_kernel_workers(
            heather_elab::kernel_workers_from_env().unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
        );
        let cache_dir = heather_cli::showcase::native_test_images();
        let (verdicts, _) = heather_cache::Cache::open(cache_dir.clone());
        let verdicts = Arc::new(verdicts);
        elab.set_gate(Arc::clone(&verdicts) as Arc<dyn heather_elab::gate::KernelGate>);
        let freshness = if std::env::var("HEATHER_SEMANTIC_IMAGES").as_deref() == Ok("accept-stale") {
            heather_cache::module_image::ImageFreshness::AcceptStale
        } else {
            heather_cache::module_image::ImageFreshness::Exact
        };
        let mut session = SemanticSession::new(Some(cache_dir)).with_freshness(freshness);
        for module in bundled_modules() {
            check_module(&mut elab, &mut session, &module).unwrap_or_else(|error| panic!("{}: {error}", module.name));
        }
        let _ = verdicts.save();
    }
}
