//! `write-elf`: an effectful source (a nullary `Source`, native_source)
//! compiled by `native_compile` with its region at the I/O profile's page,
//! assembled, and written in the profile's ELF (`io_elf_file`,
//! linux_x86_64_image), executable.
//!
//! The program and its bytes are read off elaborator forks, which are
//! untrusted, and then stated as literals the kernel checks: that the source
//! compiles to the literal program (`<source>_elf_compiles`), and that the
//! file of any program it compiles to is the bytes written
//! (`<source>_elf_written`). The program's data segment is its layout's
//! size rounded up to a page (`<source>_elf_size`), up to the profile's
//! limit (issues/native-data-capacity.md); it is zero-filled, so it takes
//! nothing in the file. From those, the layout's fit to the segment
//! (`<source>_elf_fits`, by evaluation) and the code's length, every
//! certificate states the once-proved compiler's theorem of the file
//! (`<source>_elf_runs`, by `Source::elf_runs`, native_compile_elf): the
//! process Linux makes of it, started as the file's contract says
//! (`<source>_elf_contract`: where its stack is from and what it presumes of
//! the system, printed as the file is written), simulates the source, once it
//! has stored into each page of its stack's room when the stack is the
//! system's (`Contract::Runs`; linux_x86_64_stack_growth).
//! So a theorem about the source's tree (cat's `cat_implements`) is about
//! the file written. That Linux loads the file as the theorem's loader says
//! is outside the proof. Nothing is written unless the kernel accepts every
//! statement, and a source past the profile's data limit, or that the compiler
//! refuses, is refused with its reason (`Source::refusal`, untrusted).
//!
//! A compile is most of what one declaration's fuel buys, so no statement
//! repeats it, and nothing that grows with the program is one statement:
//! a builder's tool is lowered a part of its statement tree at a time
//! (`parts`); the emission, and the compile's check of the homes, are
//! checked against the literal a part of the statement tree at a time; the
//! entry's initial bytes a few dozen at a time (`emission::Inits`,
//! issues/native-tool-certificate-budget.md); the layout check `Source::compile` makes, and
//! the bytes, by a table of the program's labels (crates/cli/src/native/labels.rs):
//! `Prog::laid_out` and `assemble` look each label up by walking the
//! program, so stating them over the program itself, even a stretch at a
//! time, was quadratic in it (issues/native-compile-linear-layout.md).
//!
//! A source that calls functions (`Source.functions`, a builder's `program`)
//! has them compiled into the same file by the function compiler, after the
//! program's own code (`Prog::links`, native_compile,
//! docs/native/native-one-compiler-design.md §2.2): the literal spells each
//! function, the homes carry where their values go (`plan_program`'s
//! heuristic, run once here and checked by the lowering), and the functions'
//! lowering onto the program is one statement (`<source>_elf_deep`).
//!
//! The read-back evaluates the emission alone, not `Source::compile`: the
//! layout check is quadratic in the program, and a read keeps every value it
//! forces until it returns, so checking the layout there made the read's
//! peak memory grow as the square of the code
//! (issues/native-compile-capacity.md). The table's pass is that check, and
//! a program the compile would refuse for its layout is refused by the
//! kernel at the stretch that fails. The bytes are read on the same fork, a
//! read at a time over the parts' own programs (a long one in windows) and
//! the table (`emission::byte_reads`), so the program's literal, whose items are most
//! of what elaborating it costs, is elaborated once, in the certificate
//! (issues/write-elf-build-constants.md). The literal spells each address in the region as the compiler
//! does, `add_nat` from the segment's start, so the emission's check compares
//! the two by their arguments instead of evaluating each one's bits.
use std::path::{Path, PathBuf};
use std::sync::Arc;

use heather_elab::{function_ir_source, Elaborator, LintProfile};
use heather_cache::module_image::ImageFreshness;
use heather_cli::{loader, semantic::SemanticSession};

use super::{
    allocator, answers, check_file_to, emission, labels, load_prefix_and_modules, lowered, parts,
    refuse_assumptions, resolve_in, symbol_ok, verified, write_new, NativeDaemonCtx,
};

/// The I/O profile's file is at most this long (`io_elf_file`'s sixteen-bit
/// size), its header included.
const MAX_FILE: usize = 65535;
const HEADER: usize = 288;
/// Bytes a piece of the code is cut at, at least. A piece's statement costs
/// about its bytes' assembly, linear in them (its addresses are `add_nat`
/// from the page, which compare by their arguments), so the pieces together
/// cost about the same at any size; this one is the cheapest of a sweep over
/// cat, and a piece a long last item stretches well past it still fits a
/// declaration's fuel, which eight times this size does not.
const PIECE: usize = 96;
/// Where the data segment starts; an address in it is spelled from here.
pub(super) const LOW: &str = "io_data_low()";
const DATA: u64 = 0x410000;
/// The segment is a whole number of pages.
const PAGE: u64 = 4096;

/// The modules the probes and the certificate import besides the source's
/// own; `write-elf` loads them itself, so a program file imports only what
/// it uses. In the lib so the library gate can hold them to the world.
use heather_cli::world::WRITE_ELF_IMPORTS as IMPORTS;

/// Where a written program's stack comes from: the entry code in front of
/// the compiled program provides it (native_compile_elf,
/// docs/native/system-contract-design.md §4.2).
#[derive(Clone, Copy, PartialEq)]
enum StackFrom {
    /// The stack Linux made: it grows to the stack limit and has a guard
    /// page, and the theorem asks the system for the program's room on it.
    System,
    /// Room in the program's own data segment: nothing is asked of the
    /// system's stack but the command line, and the size is fixed here.
    Segment,
}

struct LazyWorld<'a> {
    loaded: Option<Elaborator>,
    daemon: Option<&'a NativeDaemonCtx<'a>>,
    cache: Option<&'a Path>,
    cache_scope: &'a Option<PathBuf>,
    freshness: ImageFreshness,
    kernel_workers: Option<usize>,
    gate: Arc<dyn heather_elab::gate::KernelGate>,
    to_load: &'a [(loader::Module, LintProfile, bool)],
    keys: &'a [(String, [u8; 32])],
    base_len: usize,
    cyclic: Option<&'a loader::CyclicGraph>,
    stdlib_dir: Option<&'a Path>,
    vouched_only: bool,
}

impl<'a> LazyWorld<'a> {
    fn ensure(
        &mut self,
        err: &mut dyn std::io::Write,
    ) -> Result<&mut Elaborator, String> {
        if self.loaded.is_none() {
            if self.vouched_only {
                return Err(super::FAST_LANE_MISS.into());
            }
            let elab = if let Some(graph) = self.cyclic {
                super::load_cyclic_modules(
                    self.daemon, self.cache, self.freshness, self.kernel_workers,
                    Arc::clone(&self.gate), graph, self.stdlib_dir, err,
                )?
            } else {
                load_prefix_and_modules(
                    self.daemon, self.cache, self.cache_scope, self.freshness,
                    self.kernel_workers, Arc::clone(&self.gate), self.to_load,
                    self.keys, self.base_len, err,
                )?.0
            };
            self.loaded = Some(elab);
        }
        Ok(self.loaded.as_mut().unwrap())
    }

    fn fork(&mut self, err: &mut dyn std::io::Write) -> Result<Elaborator, String> {
        Ok(self.ensure(err)?.fork())
    }
}

#[test]
fn a_cycle_in_elf_support_loads_lazily_and_checks_the_source() {
    let dir = std::env::temp_dir().join(format!("heather-elf-support-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("program.hthr");
    std::fs::write(&source, "import helper;\nfn result() → Nat { one() }\n").unwrap();
    std::fs::write(dir.join("helper.hthr"), "fn one() → Nat { 1 }\n").unwrap();
    let load = || super::load_with_support(None, &source, std::slice::from_ref(&dir), &["helper"]).unwrap();
    let (_, _, prefix, graph) = load();
    assert_eq!(prefix, 1);
    assert!(graph.is_none());

    std::fs::write(dir.join("helper.hthr"), "import peer;\nfn one() → Nat { next(0) }\n").unwrap();
    std::fs::write(dir.join("peer.hthr"), "import helper;\nfn next(n: Nat) → Nat { Succ(n) }\n").unwrap();
    let (modules, hashes, base_len, cyclic) = load();
    assert_eq!(base_len, 0);
    assert_eq!(modules.len(), 3);
    assert_eq!(hashes.len(), modules.len());
    assert!(cyclic.as_ref().unwrap().has_cycles());
    let mut world = LazyWorld {
        loaded: None, daemon: None, cache: None, cache_scope: &None,
        freshness: ImageFreshness::Exact, kernel_workers: Some(1),
        gate: Arc::new(heather_cache::Cache::in_process()),
        to_load: &[], keys: &[], base_len, cyclic: cyclic.as_ref(),
        stdlib_dir: None, vouched_only: true,
    };
    let mut err = Vec::new();
    assert_eq!(world.ensure(&mut err).err().unwrap(), super::FAST_LANE_MISS);
    assert!(world.loaded.is_none());
    world.vouched_only = false;
    world.fork(&mut err).unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&err)))
        .elab_module_source("probe", "import program;\ntheorem valid(): result() = 1 { refl }\n").unwrap();
    let _ = std::fs::remove_dir_all(&dir);
}

struct LazyElfFork<'a, 'b> {
    world: &'a mut LazyWorld<'b>,
    err: &'a mut dyn std::io::Write,
    fork: Option<Elaborator>,
    probes_loaded: bool,
    rooms_loaded: bool,
    parts_loaded: Option<String>,
    read_loaded: bool,
}

impl<'a, 'b> LazyElfFork<'a, 'b> {
    fn new(world: &'a mut LazyWorld<'b>, err: &'a mut dyn std::io::Write) -> Self {
        Self { world, err, fork: None, probes_loaded: false, rooms_loaded: false, parts_loaded: None, read_loaded: false }
    }

    fn fork_base(&mut self) -> Result<Elaborator, String> {
        self.world.fork(self.err)
    }

    fn ensure_probes(&mut self, probe: &str, probes: &str) -> Result<&mut Elaborator, String> {
        if self.fork.is_none() {
            self.fork = Some(self.world.fork(self.err)?);
        }
        let f = self.fork.as_mut().unwrap();
        if !self.probes_loaded {
            f.elab_module_source(probe, probes).map_err(|e| e.render(probes))?;
            self.probes_loaded = true;
        }
        Ok(f)
    }

    fn ensure_rooms(&mut self, probe: &str, probes: &str, reading: &str, text: &str) -> Result<&mut Elaborator, String> {
        self.ensure_probes(probe, probes)?;
        let f = self.fork.as_mut().unwrap();
        if !self.rooms_loaded {
            f.elab_module_source(reading, text).map_err(|e| e.render(text))?;
            self.rooms_loaded = true;
        }
        Ok(f)
    }

    fn ensure_parts(&mut self, probe: &str, probes: &str, parts: &str, text: &str) -> Result<&mut Elaborator, String> {
        self.ensure_probes(probe, probes)?;
        let f = self.fork.as_mut().unwrap();
        if self.parts_loaded.as_deref() != Some(parts) {
            f.elab_module_source(parts, text).map_err(|e| e.render(text))?;
            self.parts_loaded = Some(parts.to_string());
            self.read_loaded = false;
        }
        Ok(f)
    }

    fn ensure_read(&mut self, probe: &str, probes: &str, parts: &str, parts_text: &str, read: &str, reads: &str) -> Result<&mut Elaborator, String> {
        self.ensure_parts(probe, probes, parts, parts_text)?;
        let f = self.fork.as_mut().unwrap();
        if !self.read_loaded {
            f.elab_module_source(read, reads).map_err(|e| e.render(reads))?;
            self.read_loaded = true;
        }
        Ok(f)
    }
}

pub(super) fn write_in(
    cwd: &Path,
    args: &[String],
    daemon: Option<&NativeDaemonCtx<'_>>,
    vouched_only: bool,
    out: &mut dyn std::io::Write,
    err: &mut dyn std::io::Write,
) -> Result<(), String> {
    let mut positional = Vec::new();
    let mut output = None;
    let mut cache = None;
    let mut freshness = ImageFreshness::Exact;
    let mut timings = None;
    let mut kernel_workers = None;
    let mut world = None;
    let mut stack = StackFrom::System;
    // A workspace's `[paths] search` where there is one (`.heather/config.toml`).
    let mut search = heather_cli::config::workspace_search(cwd)
        .unwrap_or_else(|| vec![resolve_in(cwd, Path::new("lib/std")), resolve_in(cwd, Path::new("lib"))]);
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            // `check`'s flag: replay images an earlier build wrote, as the
            // suite's stale lanes do everywhere else.
            "--accept-stale-images" => freshness = ImageFreshness::AcceptStale,
            "--no-daemon" | "--daemon" => {}
            "--socket" => { let _ = args.next(); }
            _ if arg.starts_with("--socket=") => {}
            "-o" | "-L" | "--cache-dir" | "--timings" | "--world" => {
                let value = resolve_in(cwd, Path::new(args.next().ok_or_else(|| format!("{arg} needs a path"))?));
                match arg.as_str() {
                    "-o" => output = Some(value),
                    "-L" => { if !search.contains(&value) { search.push(value); } }
                    "--timings" => timings = Some(value),
                    "--world" => world = Some(value),
                    _ => cache = Some(value),
                }
            }
            "--stack" => {
                stack = match args.next().map(String::as_str) {
                    Some("system") => StackFrom::System,
                    Some("segment") => StackFrom::Segment,
                    _ => return Err("--stack needs `system` (the stack Linux made, the default) or `segment` (the program's own, in its data segment)".into()),
                };
            }
            "--kernel-workers" => {
                let n = args.next().and_then(|value| value.parse::<usize>().ok()).filter(|&n| n > 0)
                    .ok_or("--kernel-workers needs a positive integer")?;
                kernel_workers = Some(n);
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`")),
            _ => positional.push(arg.as_str()),
        }
    }
    if !(1..=2).contains(&positional.len()) || output.is_none() {
        return Err("usage: heather write-elf <file.hthr> [<source>] -o <output> [--stack system|segment] [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--world <dir>] [--timings <file.tsv>] [--kernel-workers <n>]".into());
    }
    // The source: a function of no arguments that builds a `Source` or a
    // `Tool` (`tr`), or the `Source` a `runtime fn` program publishes, by
    // its path (`tr_upper::source`); `main::source` when none is named
    // (docs/native/io-programs-design.md §5, D1).
    let (source, symbol, output) = (
        resolve_in(cwd, Path::new(positional[0])),
        positional.get(1).copied().unwrap_or("main::source"),
        output.unwrap(),
    );
    let path = symbol.contains("::");
    if !symbol.split("::").all(symbol_ok) {
        return Err("the source must be an identifier, or a path such as `main::source`".into());
    }
    let certificate = output.with_extension("certificate.hthr");
    for path in [&output, &certificate] {
        if path.symlink_metadata().is_ok() {
            return Err(format!("output already exists: {}", path.display()));
        }
    }
    // `--world` is accepted and ignored: every module is checked over its
    // own closure (`docs/infrastructure/module-dag-design.md`), so the closure is all this
    // loads and its images are the ones every other process wrote.
    let _ = &world;
    let (sources, source_hashes, base_len, cyclic_graph) =
        crate::native::load_with_support(daemon, &source, &search, IMPORTS)?;
    let canonical = source.canonicalize().map_err(|e| format!("{}: {e}", source.display()))?;
    let root = heather_elab::surface_module_name(
        &sources.iter().find(|m| m.path == canonical).ok_or("the source is not in its own closure")?.name,
    );

    let (cache_scope, verdicts): (Option<PathBuf>, Option<Arc<heather_cache::Cache>>) = match (&cache, daemon) {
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

    let stdlib_dir = cwd.join(loader::STDLIB_DIR).canonicalize().ok();
    let to_load: Vec<(loader::Module, LintProfile, bool)> = sources
        .iter()
        .map(|m| (m.clone(), m.lint_profile_with(stdlib_dir.as_deref()), false))
        .collect();
    let keys: Vec<(String, [u8; 32])> = sources
        .iter()
        .zip(source_hashes.iter())
        .map(|(m, &h)| (m.name.clone(), h))
        .collect();

    let both_allocators = std::env::var("HEATHER_ELF_ALLOCATOR").as_deref() == Ok("both");
    if vouched_only && (timings.is_some() || cache.is_none() || both_allocators) {
        return Err(super::FAST_LANE_MISS.into());
    }
    let (eager_loaded, run_scope) = if let Some(path) = &timings {
        let mut elab = Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?;
        elab.set_kernel_workers(
            kernel_workers.or_else(heather_elab::kernel_workers_from_env).unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
        );
        elab.enable_item_timings();
        heather_elab::stats::live_table(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if elab.kernel_workers() == 1 { elab.enable_value_metrics(); }
        let run_scope = Some(heather_elab::stats::scope(heather_elab::stats::ScopeKind::Run, "", ""));
        elab.set_gate(Arc::clone(&gate));
        if let Some(graph) = &cyclic_graph {
            elab = super::check_cyclic_modules(
                elab, daemon, cache.as_deref(), freshness, graph, stdlib_dir.as_deref(), err,
            )?;
        } else {
            let mut session = SemanticSession::new(cache.clone()).with_freshness(freshness);
            let mod_refs: Vec<&loader::Module> = to_load.iter().map(|(m, _, _)| m).collect();
            session.expect_modules(&mod_refs);
            for (module, profile, _) in &to_load {
                check_file_to(&mut elab, &mut session, module, *profile, err)?;
            }
        }
        (Some(elab), run_scope)
    } else {
        (None, None)
    };
    let mut world = LazyWorld {
        loaded: eager_loaded,
        daemon,
        cache: cache.as_deref(),
        cache_scope: &cache_scope,
        freshness,
        kernel_workers,
        gate: Arc::clone(&gate),
        to_load: &to_load,
        keys: &keys,
        base_len,
        cyclic: cyclic_graph.as_ref(),
        stdlib_dir: stdlib_dir.as_deref(),
        vouched_only,
    };

    let stack_key = match stack { StackFrom::System => "system", StackFrom::Segment => "segment" };
    let mut elf_answers = if both_allocators {
        answers::ElfAnswers::disabled()
    } else {
        answers::ElfAnswers::new(
            cache.as_deref(),
            sources.iter().map(|m| (m.name.as_str(), m.src.as_str())),
            symbol,
            stack_key,
        )
    };

    // The program and its bytes, read on forks: a misreading is not a
    // hazard, since the kernel checks every literal below; it is a refusal.
    let prefix = format!("{}_elf", symbol.replace("::", "_"));
    let p = &prefix;
    let imports = IMPORTS.iter().map(|module| format!("import {module};\n")).collect::<String>();
    let probe = format!("{p}_probe");
    // A builder's tool (`Tool`, native_build) is lowered a part at a time
    // (`parts`); any other source is read as a literal whole.
    let (is_tool, in_parts) = if let Some(&[t, ip]) = elf_answers.get("tool_flags") {
        (t != 0, ip != 0)
    } else {
        let tool_probe = format!("{p}_tool");
        let tool_text = format!("import {root};\n{imports}\nfn {p}_is_tool() → Tool {{ {symbol}() }}\n\
            fn {p}_whole() → Nat {{ {symbol}().opened(0).procedures.len() + {symbol}().opened(0).functions.len() }}\n");
        let mut tool_fork = world.fork(err)?;
        let is_tool = !path && tool_fork.elab_module_source(&tool_probe, &tool_text).is_ok();
        let in_parts = is_tool && function_ir_source::evaluate_number(&tool_fork, &format!("{tool_probe}::{p}_whole")).map_err(|e| format!("`{symbol}` (procedures): {e}"))? == 0;
        drop(tool_fork);
        elf_answers.record("tool_flags", vec![u64::from(is_tool), u64::from(in_parts)]);
        (is_tool, in_parts)
    };
    let source = if is_tool { format!("{symbol}().source()") } else if path { symbol.to_string() } else { format!("{symbol}()") };
    let (src, lowered, lowered_is, shapes) = if in_parts {
        let stated = tool_parts(&mut world, err, p, symbol, &root, &imports, &mut elf_answers)?;
        (format!("{p}_lowered"), stated.defs, stated.theorems, Some(stated.shapes))
    } else {
        let spelled = if let Some(cached) = elf_answers.get("spelled") {
            cached.to_vec()
        } else {
            let spelling = format!("{p}_spelling");
            let spelling_text = format!("import {root};\n{imports}\nfn {p}_spelled() → List<Nat> {{ {source}.spelled() }}\n");
            let mut fork = world.fork(err)?;
            fork.elab_module_source(&spelling, &spelling_text).map_err(|e| e.render(&spelling_text))?;
            let spelled = {
                let _row = heather_elab::stats::scope(heather_elab::stats::ScopeKind::Item, &spelling, &format!("{p}_spelled"));
                function_ir_source::evaluate_numbers(&fork, &format!("{spelling}::{p}_spelled")).map_err(|e| format!("`{symbol}` (spelled): {e}"))?
            };
            drop(fork);
            elf_answers.record("spelled", spelled.clone());
            spelled
        };
        match lowered::literal(p, &spelled).map_err(|e| format!("`{symbol}` did not read back: {e}"))? {
            Some((text, shapes)) => {
                let theorem = format!("theorem {p}_lowered_is(): {source} = {p}_lowered() {{ refl }}\n");
                (format!("{p}_lowered"), text, theorem, Some(shapes))
            }
            // A published `Source` is a value, not a function to call: it
            // is compiled through its literal.
            None if path => return Err(format!("`{symbol}` did not read back as a literal")),
            None => (symbol.to_string(), String::new(), String::new(), None),
        }
    };
    let finish = "then(then(c.prog, Block([MovRI(Rdi, BitVec::ofNat(0)), MovRI(Rax, BitVec::ofNat(60))])), Syscall)";
    let homes = format!("{p}_homes()");
    // Each procedure's own placement (`Source::bodies`), by name.
    let frames = format!("{p}_frames()");
    let layout = format!("{p}_layout()");
    let entry = format!("{src}().entry({LOW}, {homes}, {frames})");
    let probes = format!("import {root};\n{imports}{lowered}
fn {p}_room() → List<Nat> {{ [Layout::of({LOW}, {src}().words, {src}().capacities(), Homes([], [])).size(), io_data_limit()] }}
fn {p}_sizes() → List<Nat> {{ Cons({src}().words, {src}().capacities()) }}
fn {p}_shape() → List<Nat> {{ {src}().shape() }}
fn {p}_homes_spelled() → List<Nat> {{ {src}().homes().spelled() }}
fn {p}_frames_spelled() → List<Nat> {{ {src}().bodies().frames_spelled() }}
fn {p}_lowered_spelled() → List<Nat> {{ {src}().spelled() }}
fn {p}_first() → List<Nat> {{ [{src}().main_names(), {src}().procedures.len(), {src}().functions.len()] }}
fn {p}_bodies() → List<Nat> {{ {src}().procedures.procedures_shapes({src}().main_end_names()) }}
fn {p}_place_number(place: Place) → Nat {{ match place {{ Into(register) => register.index(), Folded => 16, Saving(count) => 17 + count, CallSlots(count) => 24 + count, Spilling(mask) => 33 + mask, Short(name) => 289 + 2 * name, Slot(index, register, load) => 290 + 2 * (32 * index + 2 * register.index() + match load {{ True => 1, False => 0 }}) }} }}
fn {p}_plan_row(plan: List<Place>) → List<Nat> {{ Cons(plan.len(), plan.map({p}_place_number)) }}
fn {p}_plans(functions: List<Function>) → List<Nat> {{ match functions {{ Nil => [], Cons(last, earlier) => {p}_plans(earlier) ++ {p}_plan_row(last.plan()) }} }}
fn {p}_places() → List<Nat> {{ {p}_plans({src}().functions) }}
");
    let mut lazy = LazyElfFork::new(&mut world, err);
    let numbers = |fork: &Elaborator, module: &str, name: &str| {
        let _row = heather_elab::stats::scope(heather_elab::stats::ScopeKind::Item, module, name);
        function_ir_source::evaluate_numbers(fork, &format!("{module}::{name}")).map_err(|e| format!("`{symbol}` ({name}): {e}"))
    };
    let read_probe = |lazy: &mut LazyElfFork<'_, '_>, elf_answers: &mut answers::ElfAnswers, tag: &str, name: &str| -> Result<Vec<u64>, String> {
        if let Some(cached) = elf_answers.get(tag) {
            return Ok(cached.to_vec());
        }
        let f = lazy.ensure_probes(&probe, &probes)?;
        let out = numbers(f, &probe, name)?;
        elf_answers.record(tag, out.clone());
        Ok(out)
    };
    let [laid, limit] = read_probe(&mut lazy, &mut elf_answers, "room", &format!("{p}_room"))?[..] else {
        return Err(format!("`{symbol}`'s layout did not read back"));
    };
    let sizes = read_probe(&mut lazy, &mut elf_answers, "sizes", &format!("{p}_sizes"))?;
    let in_rust = if lowered.is_empty() {
        None
    } else {
        allocator::homes_spelled(&read_probe(&mut lazy, &mut elf_answers, "lowered_spelled", &format!("{p}_lowered_spelled"))?)
    };
    if let Some(ours) = &in_rust && both_allocators {
        let f = lazy.ensure_probes(&probe, &probes)?;
        if numbers(f, &probe, &format!("{p}_homes_spelled"))? != *ours {
            return Err(format!("`{symbol}`'s homes from native_alloc and from write-elf's allocator differ"));
        }
    }
    let [first, procedures, functions] = read_probe(&mut lazy, &mut elf_answers, "first", &format!("{p}_first"))?[..] else {
        return Err(format!("`{symbol}`'s procedures did not read back"));
    };
    let bodies = if procedures > 0 { read_probe(&mut lazy, &mut elf_answers, "bodies", &format!("{p}_bodies"))? } else { Vec::new() };
    let frames_spelled = if procedures > 0 { read_probe(&mut lazy, &mut elf_answers, "frames_spelled", &format!("{p}_frames_spelled"))? } else { Vec::new() };
    let shape_nums = read_probe(&mut lazy, &mut elf_answers, "shape", &format!("{p}_shape"))?;
    let plan = emission::plan(p, &format!("{src}().main"), &entry, &layout, &shape_nums,
        first, (procedures > 0 || functions > 0).then_some(emission::CallsOf { src: &src, homes: &homes, shapes: &bodies, functions: usize::try_from(functions).map_err(|_| format!("`{symbol}`'s functions did not read back"))? }))?;
    let (places, rooms) = if functions == 0 { (None, None) } else {
        let rows = read_probe(&mut lazy, &mut elf_answers, "places", &format!("{p}_places"))?;
        let malformed = || format!("`{symbol}`'s functions' placement did not read back");
        let (mut places, mut slots, mut saves) = (Vec::new(), Vec::new(), Vec::new());
        let mut at = &rows[..];
        while let Some((&len, more)) = at.split_first() {
            let len = usize::try_from(len).ok().filter(|&l| l <= more.len()).ok_or_else(malformed)?;
            let plan = &more[..len];
            let saving = plan.first().filter(|&&n| (17..24).contains(&n)).map(|n| n - 17);
            let after = &plan[usize::from(saving.is_some())..];
            saves.push(saving.unwrap_or(0));
            slots.push(after.first().filter(|&&n| (24..33).contains(&n)).map_or(8, |n| n - 24));
            for &n in plan {
                places.push(match n {
                    16 => "Folded".to_string(),
                    n if n >= 289 => verified::high_place(n - 289),
                    n if n >= 33 => format!("Spilling({})", n - 33),
                    n if n >= 24 => format!("CallSlots({})", n - 24),
                    n if n >= 17 => format!("Saving({})", n - 17),
                    n => verified::GPRS.get(n as usize).map(|gpr| format!("Into({gpr})")).ok_or_else(malformed)?,
                });
            }
            at = &more[len..];
        }
        let list = |values: &[u64]| values.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
        let table = if let Some(cached) = elf_answers.get("rooms") {
            cached.to_vec()
        } else {
            let reading = format!("{p}_rooms_probe");
            let text = format!("import {root};\n{imports}import {probe};\nfn {p}_rooms() → List<Nat> {{ program_rooms_by({src}().functions, λ (f: Nat) => rooms_at([{}], f), λ (f: Nat) => rooms_at([{}], f)) }}\n",
                list(&slots), list(&saves));
            let f = lazy.ensure_rooms(&probe, &probes, &reading, &text)?;
            let table = numbers(f, &reading, &format!("{p}_rooms"))?;
            elf_answers.record("rooms", table.clone());
            table
        };
        (Some(format!("[{}]", places.join(", "))), Some(format!("[{}]", list(&table))))
    };
    let build_parts_state = |spelled: &[u64]| -> Result<(String, String), String> {
        let homes_def = format!("fn {homes} → Homes {{ {} }}\n{}fn {layout} → Layout {{ {} }}\n{}",
            homes_literal(spelled, places.as_deref(), rooms.as_deref()).ok_or_else(|| format!("`{symbol}`'s homes did not read back"))?,
            frames_literal(&frames, &homes, &frames_spelled).ok_or_else(|| format!("`{symbol}`'s procedures' placements did not read back"))?,
            layout_literal(&src, &homes, &frames, &sizes, spelled).ok_or_else(|| format!("`{symbol}`'s layout did not read back"))?,
            body_layouts(p, &src, &homes, &frames, &layout, &sizes, &frames_spelled).ok_or_else(|| format!("`{symbol}`'s procedures' layouts did not read back"))?);
        let text = format!("import {root};\n{imports}{lowered}\n{homes_def}{}fn {p}_refusal() → List<Nat> {{ {src}().refusal({LOW}, {homes}, {frames}) }}\n\
            fn {p}_allocation() → List<Nat> {{ match {src}().allocation_ok({homes}) {{ True => [], False => [0, 5, 12, 0, 0] }} }}\n\
            fn {p}_live_sets() → List<Nat> {{ {src}().checked_spelled({homes}) }}\n\
            fn {p}_need() → List<Nat> {{ [{src}().need({homes}, {frames})] }}\n\
            fn {p}_level_cost() → List<Nat> {{ [{src}().levels, {src}().room_top({homes}, {frames}, {src}().levels) - {src}().room_top({homes}, {frames}, {src}().levels - 1)] }}\n", plan.text);
        Ok((homes_def, text))
    };
    let mut parts = format!("{p}_parts");
    let first_homes = match &in_rust {
        Some(ours) => ours.clone(),
        None => read_probe(&mut lazy, &mut elf_answers, "homes_spelled", &format!("{p}_homes_spelled"))?,
    };
    let (mut homes_def, mut parts_text) = build_parts_state(&first_homes)?;
    let mut allocation = if let Some(cached) = elf_answers.get("allocation") {
        cached.to_vec()
    } else {
        let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
        let alloc = numbers(f, &parts, &format!("{p}_allocation"))?;
        elf_answers.record("allocation", alloc.clone());
        alloc
    };
    if !allocation.is_empty() && in_rust.is_some() {
        parts = format!("{p}_parts_slotted");
        let slotted = read_probe(&mut lazy, &mut elf_answers, "homes_spelled", &format!("{p}_homes_spelled"))?;
        (homes_def, parts_text) = build_parts_state(&slotted)?;
        allocation = if let Some(cached) = elf_answers.get("allocation_slotted") {
            cached.to_vec()
        } else {
            let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
            let alloc = numbers(f, &parts, &format!("{p}_allocation"))?;
            elf_answers.record("allocation_slotted", alloc.clone());
            alloc
        };
    }
    if !allocation.is_empty() {
        return Err(refused(symbol, &allocation));
    }
    let read_part = |lazy: &mut LazyElfFork<'_, '_>, elf_answers: &mut answers::ElfAnswers, tag: &str, name: &str| -> Result<Vec<u64>, String> {
        if let Some(cached) = elf_answers.get(tag) {
            return Ok(cached.to_vec());
        }
        let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
        let out = numbers(f, &parts, name)?;
        elf_answers.record(tag, out.clone());
        Ok(out)
    };
    let live_sets = read_part(&mut lazy, &mut elf_answers, "live_sets", &format!("{p}_live_sets"))?;
    let [room] = read_part(&mut lazy, &mut elf_answers, "need", &format!("{p}_need"))?[..] else {
        return Err(format!("`{symbol}`'s stack room did not read back"));
    };
    let owner = symbol.strip_suffix("::source").filter(|_| path);
    let budget = match owner {
        None => None,
        Some(owner) => {
            if let Some(cached) = elf_answers.get("budget") {
                match cached {
                    [1, b] => Some((owner, *b)),
                    _ => None,
                }
            } else {
                let reading = format!("{p}_budget_probe");
                let text = format!("import {root};\nfn {p}_budget() → List<Nat> {{ [{owner}::stack] }}\n");
                let mut probing = lazy.fork_base()?;
                let res = match probing.elab_module_source(&reading, &text) {
                    Err(_) => None,
                    Ok(_) => match numbers(&probing, &reading, &format!("{p}_budget"))?[..] {
                        [b] => Some((owner, b)),
                        _ => return Err(format!("`{owner}::stack` did not read back")),
                    },
                };
                elf_answers.record(
                    "budget",
                    match res { Some((_, b)) => vec![1, b], None => vec![0] },
                );
                res
            }
        }
    };
    if let Some((owner, b)) = budget
        && room > b
    {
        let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
        let [levels, level] = numbers(f, &parts, &format!("{p}_level_cost"))?[..] else {
            return Err(format!("`{symbol}`'s cost a level did not read back"));
        };
        return Err(format!("`{owner}` needs {room} bytes of stack under this placement, past its budget `stack := {b}`: \
            its calls nest {levels} levels, the last costing {level} bytes. Tighten the recursion's depth bound (`depth ν`), \
            make its frame smaller, or raise the budget"));
    }
    let budget_text = match budget {
        None => String::new(),
        Some((owner, _)) => format!("// Within the budget the program states (`runtime(stack := b)`).\n\
            theorem {p}_budget(): {src}().need({homes}, {frames}) <= {owner}::stack {{ Nat::leb_sound({src}().need({homes}, {frames}), {owner}::stack, trivial) }}\n"),
    };
    let needed = if stack == StackFrom::Segment { laid + room } else { laid };
    let size = needed.div_ceil(PAGE) * PAGE;
    if size > limit {
        return Err(format!("`{symbol}` needs a data segment of {size} bytes for its words, buffers, scratch range and saved RSP{}, \
            past the I/O profile's limit of {limit} (`io_data_limit`)", if stack == StackFrom::Segment { " and its stack" } else { "" }));
    }
    let region = DATA..DATA + size;
    let address = |width: u32, n: u64| {
        if width == 64 && region.contains(&n) { format!("{LOW}.add_nat({})", n - DATA) }
        else { format!("@bitvec::BitVec::ofNat({width}, {n})") }
    };
    let plain = read_part(&mut lazy, &mut elf_answers, "plain", &format!("{p}_plain"))?;
    let shared = |reads: &function_ir_source::Reads<'_, '_>, name: &str| {
        let _row = heather_elab::stats::scope(heather_elab::stats::ScopeKind::Item, &parts, name);
        reads.numbers(&format!("{parts}::{name}")).map_err(|e| format!("`{symbol}` ({name}): {e}"))
    };
    enum Got { Set(Vec<u64>), Items(emission::Reading) }
    let order = emission::reads(p, &plan);
    let all_order_cached = (0..order.len()).all(|i| elf_answers.get(&format!("ord:{i}")).is_some());
    let got: Vec<Got> = if all_order_cached {
        let mut out_got = Vec::with_capacity(order.len());
        for (i, item) in order.iter().enumerate() {
            let nums = elf_answers.get(&format!("ord:{i}")).unwrap().to_vec();
            match item {
                emission::Read::Live(_) => out_got.push(Got::Set(nums)),
                emission::Read::Items(r) => {
                    let (_, whole) = plan.reads.get(*r).zip(plan.whole.get(*r)).ok_or_else(|| format!("`{symbol}`'s parts did not read back in order"))?;
                    match emission::Reading::of(&nums, *whole, &address)? {
                        Some(reading) => out_got.push(Got::Items(reading)),
                        None => {
                            let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
                            return Err(refused(symbol, &numbers(f, &parts, &format!("{p}_refusal"))?));
                        }
                    }
                }
            }
        }
        out_got
    } else {
        let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
        let raw_order: Vec<Vec<u64>> = function_ir_source::read_sharing(f, order.len(), |reads, i| match &order[i] {
            emission::Read::Live(name) => shared(reads, name),
            emission::Read::Items(r) => {
                let (name, _) = plan.reads.get(*r).zip(plan.whole.get(*r)).ok_or_else(|| format!("`{symbol}`'s parts did not read back in order"))?;
                shared(reads, name)
            }
        })?;
        let mut out_got = Vec::with_capacity(order.len());
        for (i, (item, nums)) in order.iter().zip(raw_order).enumerate() {
            elf_answers.record(format!("ord:{i}"), nums.clone());
            match item {
                emission::Read::Live(_) => out_got.push(Got::Set(nums)),
                emission::Read::Items(r) => {
                    let (_, whole) = plan.reads.get(*r).zip(plan.whole.get(*r)).ok_or_else(|| format!("`{symbol}`'s parts did not read back in order"))?;
                    match emission::Reading::of(&nums, *whole, &address)? {
                        Some(reading) => out_got.push(Got::Items(reading)),
                        None => return Err(refused(symbol, &numbers(f, &parts, &format!("{p}_refusal"))?)),
                    }
                }
            }
        }
        out_got
    };
    let (mut sets, mut readings) = (Vec::new(), Vec::with_capacity(plan.reads.len()));
    for read in got {
        match read { Got::Set(set) => sets.push(set), Got::Items(reading) => readings.push(reading) }
    }
    let mut plan = plan;
    plan.text = emission::live_literals(p, &plan.text, &sets)?;
    let emission::Stated { theorems: statements, items, lens, mut cuts, spans, calls } = emission::state(p, &entry, &layout, plan, &plain, readings, shapes.as_deref().map(|shapes| emission::Inits { src: &src, homes: &homes, frames: &frames, shapes }),
        emission::Checks { src: &src, homes: &homes, frames: &frames, sets: &live_sets })?;
    let length = lens.iter().sum::<u64>() as usize;
    let from = match stack { StackFrom::System => "FromSystem", StackFrom::Segment => "FromSegment" };
    let enter_code = format!("{src}().entry_bytes({from}, {homes}, {frames})");
    let enter_len = match stack { StackFrom::System => 22 + 16 * room.div_ceil(PAGE) as usize, StackFrom::Segment => 13 };
    let total = enter_len + length;
    if HEADER + total > MAX_FILE {
        return Err(format!("`{symbol}` compiles to {total} bytes, past the profile's {MAX_FILE} with its header"));
    }
    if let Some(why) = layout_refusal(&items, &lens) {
        let f = lazy.ensure_parts(&probe, &probes, &parts, &parts_text)?;
        let reason = numbers(f, &parts, &format!("{p}_refusal"))?;
        if !reason.is_empty() { return Err(refused(symbol, &reason)); }
        return Err(format!("`{symbol}` is refused: the program's labels did not lay out ({why})"));
    }
    let pieces = verified::cut_pieces(&lens, PIECE);
    cuts.extend(labels::piece_cuts(&pieces, items.len()));
    let code = emission::code(p, &items, &cuts);
    let offsets = labels::offsets(&lens);
    let table = labels::table(p, &items, &offsets);
    let contract = format!("{src}().contract({from}, {size}, {homes}, {frames})");
    let header_of = |note_len: &str| format!("io_elf_header(BitVec::ofNat(288 + ({total} + {note_len})), BitVec::ofNat((288 + ({total} + {note_len})).shr(8)), {size}, 288 + {total}, {note_len})");
    let (byte_text, byte_reads) = emission::byte_reads(p, &spans);
    let reads = format!("import {root};\nimport {parts};\n{imports}\n{byte_text}\
        fn {p}_header_numbers() → List<Nat> {{ {}.map(λ (b: BitVec(8)) => b.toNat()) }}\n\
        fn {p}_note_numbers() → List<Nat> {{ {contract}.note().map(λ (b: BitVec(8)) => b.toNat()) }}\n\
        fn {p}_lines_numbers() → List<Nat> {{ {contract}.lines_text().map(λ (b: BitVec(8)) => b.toNat()) }}\n\
        fn {p}_enter_numbers() → List<Nat> {{ {enter_code}.map(λ (b: BitVec(8)) => b.toNat()) }}\n\
        fn {p}_contract_numbers() → List<Nat> {{ {contract}.spelled() }}\n", header_of(&format!("{contract}.note().len()")));
    let read = format!("{p}_read");
    let read_out = |lazy: &mut LazyElfFork<'_, '_>, elf_answers: &mut answers::ElfAnswers, tag: &str, name: &str| -> Result<Vec<u64>, String> {
        if let Some(cached) = elf_answers.get(tag) {
            return Ok(cached.to_vec());
        }
        let f = lazy.ensure_read(&probe, &probes, &parts, &parts_text, &read, &reads)?;
        let out = numbers(f, &read, name)?;
        elf_answers.record(tag, out.clone());
        Ok(out)
    };
    let byte = |n: u64| u8::try_from(n).map_err(|_| "a byte above 255".to_string());
    let mut bytes = vec![0u8; length];
    let mut place = |items: std::ops::Range<usize>, read: &[u8]| {
        let at = offsets[items.start] as usize..offsets[items.end] as usize;
        if read.len() != at.len() {
            return Err(format!("`{symbol}`'s bytes from item {} are not as long as its items", items.start));
        }
        bytes[at].copy_from_slice(read);
        Ok(())
    };
    for span in &spans {
        if let Some(read) = &span.bytes { place(span.start..span.start + span.count, read)?; }
    }
    for (name, items) in &byte_reads {
        let tag = format!("byte:{name}");
        place(items.clone(), &read_out(&mut lazy, &mut elf_answers, &tag, name)?.into_iter().map(byte).collect::<Result<Vec<u8>, String>>()?)?;
    }
    labels::link(&items, &offsets, &mut bytes).map_err(|why| format!("`{symbol}`'s bytes did not read back: {why}"))?;
    let head = read_out(&mut lazy, &mut elf_answers, "header", &format!("{p}_header_numbers"))?.into_iter().map(byte).collect::<Result<Vec<u8>, String>>()?;
    let enter = read_out(&mut lazy, &mut elf_answers, "enter", &format!("{p}_enter_numbers"))?.into_iter().map(byte).collect::<Result<Vec<u8>, String>>()?;
    let presumed = presumes(&read_out(&mut lazy, &mut elf_answers, "contract", &format!("{p}_contract_numbers"))?).ok_or_else(|| format!("`{symbol}`'s contract did not read back"))?;
    let printed = String::from_utf8(read_out(&mut lazy, &mut elf_answers, "lines", &format!("{p}_lines_numbers"))?.into_iter().map(byte).collect::<Result<Vec<u8>, String>>()?)
        .map_err(|_| format!("`{symbol}`'s contract did not read back as text"))?;
    let note = read_out(&mut lazy, &mut elf_answers, "note", &format!("{p}_note_numbers"))?.into_iter().map(byte).collect::<Result<Vec<u8>, String>>()?;
    drop(lazy);
    if enter.len() != enter_len {
        return Err("the entry code did not read back".into());
    }
    let enter_literal: Vec<String> = enter.iter().map(|b| format!("@bitvec::BitVec::ofNat(8, {b})")).collect();
    if head.len() != HEADER {
        return Err("the header did not read back".into());
    }
    let header_literal: Vec<String> = head.iter().map(|b| format!("@bitvec::BitVec::ofNat(8, {b})")).collect();
    let note_len = note.len();
    if HEADER + total + note_len > MAX_FILE {
        return Err(format!("`{symbol}` compiles to {total} bytes, past the profile's {MAX_FILE} with its header and its contract's note of {note_len}"));
    }
    let note_literal: Vec<String> = note.iter().map(|b| format!("@bitvec::BitVec::ofNat(8, {b})")).collect();
    let header = header_of(&note_len.to_string());

    // Of the literal, then of the source by its equation.
    let simulated = format!("{src}().elf_runs({p}_from(), {p}_size(), {p}_within(), {p}_code(), {homes}, {frames}, {p}_compiles(),
        top, args, {p}_fits(), {p}_short(), s,
        j(sym({p}_written({p}_code(), {p}_compiles())), λ f _ => {p}_contract().Start(f, top, args)(s), start))");
    let (lowered_is, simulates) = if lowered.is_empty() { (String::new(), simulated) } else {
        (format!("// `{symbol}` as `write-elf` read it, a literal; what follows compiles the literal.
{lowered}{lowered_is}"), format!("j(sym({p}_lowered_is()), λ src _ => {p}_contract().Runs(top, src.compiled_meaning({homes}, {frames}, args))(s),\n        {simulated})"))
    };
    // How the program is the compile: `main` and exit 0 (`Source::compile_of`),
    // or with procedures `main` past their labels, then exit 0, the
    // procedures, the shared exit and the functions
    // (`Source::compile_calls_of`; with functions and no procedure,
    // `Source::compile_functions_of`).
    let (emitted, compiles) = match &calls {
        None => (format!("theorem {p}_emitted(): {src}().main.emit({entry}, {layout}, [], 0).map(λ (c: Compiled) => {finish}) = Some({p}_code()) {{
    j(sym({p}_entry()), λ x _ => {src}().main.emit(x, {layout}, [], 0).map(λ (c: Compiled) => {finish}) = Some({p}_code()),
        cong_fn<Option<Compiled>, Option<Prog>>(λ o => o.map(λ (c: Compiled) => {finish}), {p}_e_0()))
}}
"), format!("{src}().compile_of({LOW}, {homes}, {frames}, {p}_code(), {p}_allocated(), refl, refl, {p}_emitted(), {p}_laid())")),
        Some(emission::CallsStated { main, names, procedures: procs, after }) => (format!("theorem {p}_emitted(): {src}().main.emit({entry}, {layout}, [], {layout}.deep_label()) = Some(Compiled({main}, {names})) {{
    j(sym({p}_entry()), λ x _ => {src}().main.emit(x, {layout}, [], {layout}.deep_label()) = Some(Compiled({main}, {names})), {p}_e_0())
}}
"), if procedures > 0 {
            format!("{src}().compile_calls_of({LOW}, {homes}, {frames}, {src}().procedures.head_or(Procedure([], [], Exit(0))), {src}().procedures.tail(), {p}_code(), {main}, {procs}, {names}, {after},
        {p}_allocated(), refl, refl, {p}_emitted(), {p}_procedures(), {p}_deep(), {p}_laid())")
        } else {
            format!("{src}().compile_functions_of({LOW}, {homes}, {frames}, {src}().functions.head_or(Function([], Call(0, [], 0, []), 0)), {src}().functions.tail(), {p}_code(), {main}, {procs}, {names}, {after},
        {p}_allocated(), refl, refl, refl, {p}_emitted(), {p}_procedures(), {p}_deep(), {p}_laid())")
        }),
    };
    // The program's theorem, over its contract.
    let theorems = format!("// The theorem of the file written. Of a process the system started as the
// file's contract says (`Contract::Start`, native_compile_elf: {start_note}),
// what the contract's `Runs` says: {runs_note}
// (`Source::elf_runs`, from `native_compile_correct`). `start` is all the
// theorem asks of the system at the start; `{p}_presumes` lists it, with
// what the model of the run itself takes for granted.
theorem {p}_runs(top: Nat, args: List<List<BitVec(8)>>, s: MachineState<X86Memory(X86Profile::io({p}_size()))>,
    start: {p}_contract().Start({p}_file(), top, args)(s)):
    {p}_contract().Runs(top, {source}.compiled_meaning({homes}, {frames}, args))(s) {{
    {simulates}
}}
", start_note = match stack {
        StackFrom::System => "here `SystemStart`: the file loaded as its\n// headers say, the process at its entry, RSP at `top` and the command line\n// there; nothing is asked of the stack below RSP",
        StackFrom::Segment => "here `SegmentStart`: the file loaded as its\n// headers say, the process at its entry and the command line at RSP; the\n// stack is in the file's own data segment, and `top` is not used",
    }, runs_note = match stack {
        StackFrom::System => format!("it stores into each page of its stack's room, where Linux\n// extends the stack or ends it (`StackTouched`), and the state it then reaches\n// simulates `{symbol}`'s tree run with its command line `args`"),
        StackFrom::Segment => format!("it simulates `{symbol}`'s tree run with its command line `args`"),
    });
    let mut text = format!("// `{symbol}` compiled into the I/O profile's ELF, as `heather write-elf` writes
// it: generated, and checked by the kernel.
import {root};
{imports}
{lowered_is}
// The words' homes and the loops' sets, as the greedy allocator gave them
// (and, for a source that calls functions, where the function compiler's
// heuristic puts their values).
{homes_def}theorem {p}_layout_is(): {p}_layout() = {src}().layout({LOW}, {homes}, {frames}) {{ refl }}
// The program: what `{src}().compile` computes.
{code}
// Its emission, and the compile's check of the homes (`{p}_ck_`), a part of
// the statement tree at a time.
{statements}
theorem {p}_allocated(): {src}().allocation_ok({homes}).IsTrue() {{ j(sym({p}_allocation_is()), λ b _ => b.IsTrue(), trivial) }}
{emitted}
// Its layout, by a table of its labels checked a stretch at a time.
{table}{layout}
theorem {p}_holes(): {p}_code().no_holes().IsTrue() {{ trivial }}

// Every block reads only flags it set itself (issues/x86-undefined-flags.md).
theorem {p}_reads(): {p}_code().blocks_read_own().IsTrue() {{ trivial }}

theorem {p}_laid(): {p}_code().laid_out().IsTrue() {{
    {p}_table().laid_out_of({p}_code(), {length}, {p}_checked_{count}(), {p}_holes(), {p}_reads())
}}

theorem {p}_compiles(): {src}().compile({LOW}, {homes}, {frames}) = Some({p}_code()) {{
    {compiles}
}}

// Its data segment, in whole pages, within the profile's limit; its words,
// buffers and scratch range fit it{fits_note}.
fn {p}_size() → Nat {{ {size} }}
theorem {p}_within(): {p}_size() <= io_data_limit() {{ Nat::leb_sound({p}_size(), io_data_limit(), trivial) }}

// What the file presumes of the system that runs it
// (docs/native/system-contract-design.md): where its stack is from, its
// segment and the stack room the program needs under this placement
// (`Source::need`), and every line of it by name (`Presumes`, each with its
// basis: a written standard, a test at startup, or trust).
fn {p}_from() → StackFrom {{ {from} }}
fn {p}_contract() → Contract {{ {src}().contract({p}_from(), {p}_size(), {homes}, {frames}) }}
theorem {p}_contract_is(): {p}_contract() = Contract({from}, {size}, {room}) {{ refl }}
theorem {p}_presumes(): {p}_contract().lines() = [{lines}] {{ refl }}
{budget_text}
theorem {p}_fits(): {fits_of} <= {p}_size() {{
    Nat::leb_sound({fits_of}, {p}_size(), trivial)
}}

// The bytes, a piece at a time from the last item.
", count = items.len(), layout = labels::layout(p, &offsets, &cuts), emitted = emitted, compiles = compiles,
        fits_note = if stack == StackFrom::Segment { ", and its stack after them" } else { "" },
        fits_of = format!("{src}().segment_use({p}_from(), {homes}, {frames})"), lines = presumed.names.join(", "));
    text.push_str(&labels::byte_pieces(p, &pieces, &bytes, items.len(), &offsets));
    text.push_str(&format!("
fn {p}_header() → List<BitVec(8)> {{ [{}] }}
theorem {p}_header_is(): {header} = {p}_header() {{ refl }}
{lengths}theorem {p}_length(): {p}_upto_0().len() = {length} {{ {p}_upto_0_len() }}

// The entry code in front of the program, which provides its stack
// (`Source::entry_bytes`, native_compile_elf), and its bytes.
fn {p}_stack() → List<BitVec(8)> {{ {src}().entry_bytes({p}_from(), {homes}, {frames}) }}
fn {p}_enter() → List<BitVec(8)> {{ [{enter_bytes}] }}
theorem {p}_enter_is(): {p}_stack() = {p}_enter() {{ refl }}
theorem {p}_total(): ({p}_enter() ++ {p}_upto_0()).len() = {total} {{
    trans({p}_enter().len_append({p}_upto_0()), cong_fn<Nat, Nat>(λ n => {p}_enter().len() + n, {p}_length()))
}}

// The file's note: its contract as text in an ELF note (`Contract::note`,
// native_contract), which the fourth program header names. A reader of the
// file alone cannot tell it from a false one; this certificate is what
// shows it is the contract of this file.
fn {p}_note() → List<BitVec(8)> {{ [{note_bytes}] }}
theorem {p}_note_is(): {p}_contract().note() = {p}_note() {{ refl }}
theorem {p}_note_length(): {p}_note().len() = {note_len} {{ refl }}

// The file written: its header, the entry code, the program, then the note.
fn {p}_file() → List<BitVec(8)> {{ {p}_header() ++ (({p}_enter() ++ {p}_upto_0()) ++ {p}_note()) }}

theorem {p}_file_is(): io_elf_file({p}_enter() ++ {p}_upto_0(), {p}_note(), {p}_size()) = {p}_file() {{
    trans(cong_fn<Nat, List<BitVec(8)>>(λ n => List::append(io_elf_header(BitVec::ofNat(288 + (n + {p}_note().len())), BitVec::ofNat((288 + (n + {p}_note().len())).shr(8)), {p}_size(), 288 + n, {p}_note().len()),
            ({p}_enter() ++ {p}_upto_0()) ++ {p}_note()), {p}_total()),
        trans(cong_fn<Nat, List<BitVec(8)>>(λ k => List::append(io_elf_header(BitVec::ofNat(288 + ({total} + k)), BitVec::ofNat((288 + ({total} + k)).shr(8)), {p}_size(), 288 + {total}, k),
                ({p}_enter() ++ {p}_upto_0()) ++ {p}_note()), {p}_note_length()),
            cong_fn<List<BitVec(8)>, List<BitVec(8)>>(λ h => List::append(h, ({p}_enter() ++ {p}_upto_0()) ++ {p}_note()), {p}_header_is())))
}}

// Whatever names the compile's program, its file with its contract's note
// is the one written.
theorem {p}_written(program: Prog, compiled: {src}().compile({LOW}, {homes}, {frames}) = Some(program)):
    io_elf_file({src}().code({p}_from(), {homes}, {frames}, program), {p}_contract().note(), {p}_size()) = {p}_file() {{
    let same: ({p}_code() = program) = Option::some_inj({p}_code(), program, trans(sym({p}_compiles()), compiled));
    j(same, λ q _ => io_elf_file({src}().code({p}_from(), {homes}, {frames}, q), {p}_contract().note(), {p}_size()) = {p}_file(),
        trans(cong_fn<List<BitVec(8)>, List<BitVec(8)>>(λ x => io_elf_file({p}_stack() ++ x, {p}_contract().note(), {p}_size()), {p}_bytes()),
            trans(cong_fn<List<BitVec(8)>, List<BitVec(8)>>(λ e => io_elf_file(e ++ {p}_upto_0(), {p}_contract().note(), {p}_size()), {p}_enter_is()),
                trans(cong_fn<List<BitVec(8)>, List<BitVec(8)>>(λ n => io_elf_file({p}_enter() ++ {p}_upto_0(), n, {p}_size()), {p}_note_is()), {p}_file_is()))))
}}

theorem {p}_short(): 288 + ({src}().code({p}_from(), {homes}, {frames}, {p}_code()).len() + {p}_contract().note().len()) <= 65535 {{
    j(sym({p}_note_is()), λ n _ => 288 + ({src}().code({p}_from(), {homes}, {frames}, {p}_code()).len() + n.len()) <= 65535,
        j(sym({p}_note_length()), λ k _ => 288 + ({src}().code({p}_from(), {homes}, {frames}, {p}_code()).len() + k) <= 65535,
            j(sym({p}_enter_is()), λ e _ => 288 + ((e ++ assemble(no_fills(), {p}_code(), Nil)).len() + {note_len}) <= 65535,
                j(sym({p}_bytes()), λ b _ => 288 + (({p}_enter() ++ b).len() + {note_len}) <= 65535,
                    j(sym({p}_total()), λ n _ => 288 + (n + {note_len}) <= 65535,
                        Nat::leb_sound(288 + ({total} + {note_len}), 65535, trivial))))))
}}

{theorems}", header_literal.join(", "), lengths = upto_lengths(p, &pieces, length), enter_bytes = enter_literal.join(", "), note_bytes = note_literal.join(", "), theorems = theorems));
    let mut file = head;
    file.extend_from_slice(&enter);
    file.extend_from_slice(&bytes);
    file.extend_from_slice(&note);

    let cert_module = format!("{p}_certificate");
    let vouchers = timings
        .is_none()
        .then(|| super::cert_voucher_keys(freshness, &keys, &cert_module, &text));
    if let Some(vouchers) = vouchers
        && super::admits_voucher(gate.as_ref(), vouchers)
    {
        drop(run_scope);
        let _ = writeln!(err, "certificate `{cert_module}` vouched from store");
    } else {
        if world.vouched_only {
            return Err(super::FAST_LANE_MISS.into());
        }
        let unchecked = certificate.with_extension("unchecked.hthr");
        if unchecked.symlink_metadata().is_ok() {
            std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        }
        write_new(&unchecked, text.as_bytes())?;
        let elab = world.ensure(err)?;
        let _ = writeln!(err, "checking `{symbol}`'s compile and its {} bytes in {}", file.len(), unchecked.display());
        let checked = super::check_certificate_direct(
            elab,
            &loader::Module {
                name: cert_module.clone(),
                path: unchecked.clone(),
                src: text.clone(),
            },
            LintProfile::Default,
        );
        drop(run_scope);
        let verified = checked.and_then(|()| refuse_assumptions(elab, &cert_module, &unchecked));
        if verified.is_ok()
            && let Some((voucher, _)) = vouchers
        {
            gate.replay_accepted(&voucher);
        }
        if let (Some(store), Some(dir)) = (&verdicts, &cache) {
            match (daemon, &cache_scope) {
                (Some(d), Some(scope)) => (d.save_cache)(dir, scope, store, err),
                _ => if let Err(e) = store.save() {
                    let _ = writeln!(err, "cache: could not write verdicts: {e}");
                },
            }
        }
        // Before the refusal, which is the build worth attributing.
        if let Some(path) = &timings {
            heather_elab::stats::dump(&heather_elab::stats::Dest::File(path.clone()), &elab.take_item_timings())
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
        verified?;
        std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
    }
    if let Err(e) = elf_answers.save() {
        let _ = writeln!(err, "cache: could not write the reads' answers: {e}");
    }
    write_new(&certificate, text.as_bytes())?;
    write_executable(&output, &file)?;
    let _ = writeln!(out, "{}: {} bytes and a {size}-byte data segment, `{symbol}` compiled into the I/O profile's ELF as the kernel checked it",
        output.display(), file.len());
    let _ = writeln!(out, "stack: {}", match stack {
        StackFrom::System => format!("the system's, {room} bytes of it below the entry stack pointer, touched a page at a time as the program starts"),
        StackFrom::Segment => format!("the program's own, {room} bytes of its data segment"),
    });
    let _ = writeln!(out, "`{symbol}` presumes of the system that runs it:");
    for line in printed.lines() {
        let _ = writeln!(out, "  {line}");
    }
    let _ = writeln!(out, "the file carries these lines as an ELF note (`readelf -n`, `strings`): the compiler's claim, which the certificate is what verifies");
    let _ = writeln!(out, "certificate: {}", certificate.display());
    Ok(())
}

/// A contract's lines as `Contract::spelled` gives them, three numbers a
/// line (which, its basis, its figure): each by its constructor's name, for
/// the certificate to state. Their words are the library's
/// (`Contract::lines_text`), read back and printed as they are.
struct Presumed { names: Vec<String> }
fn presumes(numbers: &[u64]) -> Option<Presumed> {
    if numbers.len() % 3 != 0 { return None; }
    let mut names = Vec::new();
    for line in numbers.chunks(3) {
        let &[which, _, figure] = line else { return None };
        names.push(match which {
            0 => "Processor".to_string(),
            1 => format!("FileLoaded({figure})"),
            2 => "EntryAddress".to_string(),
            3 => "CommandLine".to_string(),
            4 => format!("StackRoom({figure})"),
            5 => "CallsAnswered".to_string(),
            6 => "NoFatalSignal".to_string(),
            7 => format!("StackAbove({figure})"),
            8 => "StackGrowth".to_string(),
            _ => return None,
        });
    }
    Some(Presumed { names })
}

/// A tool's lowering, read and stated a part at a time (`parts`): the
/// definitions of `{p}_lowered()` and the theorems that the tool lowers to it.
fn tool_parts(
    world: &mut LazyWorld<'_>,
    err: &mut dyn std::io::Write,
    p: &str,
    symbol: &str,
    root: &str,
    imports: &str,
    elf_answers: &mut answers::ElfAnswers,
) -> Result<parts::Stated, String> {
    let numbers = |fork: &Elaborator, module: &str, name: &str| {
        let _row = heather_elab::stats::scope(heather_elab::stats::ScopeKind::Item, module, name);
        function_ir_source::evaluate_numbers(fork, &format!("{module}::{name}")).map_err(|e| format!("`{symbol}` ({name}): {e}"))
    };
    let tool = format!("{symbol}()");
    let shape = format!("{p}_shape");
    let mut fork: Option<Elaborator> = None;
    fn ensure_shape<'f>(
        fork: &'f mut Option<Elaborator>,
        world: &mut LazyWorld<'_>,
        err: &mut dyn std::io::Write,
        root: &str,
        imports: &str,
        p: &str,
        tool: &str,
        shape: &str,
    ) -> Result<&'f mut Elaborator, String> {
        if fork.is_none() {
            let shape_text = format!("import {root};\n{imports}\n{}", parts::shape_text(p, tool));
            let mut f = world.fork(err)?;
            f.elab_module_source(shape, &shape_text).map_err(|e| e.render(&shape_text))?;
            *fork = Some(f);
        }
        Ok(fork.as_mut().unwrap())
    }
    let shape_nums = if let Some(cached) = elf_answers.get("tp_shape") {
        cached.to_vec()
    } else {
        let f = ensure_shape(&mut fork, world, err, root, imports, p, &tool, &shape)?;
        let out = numbers(f, &shape, &format!("{p}_shape"))?;
        elf_answers.record("tp_shape", out.clone());
        out
    };
    let plan = parts::plan(p, &shape_nums)?;
    let buffers = if let Some(cached) = elf_answers.get("tp_buffers") {
        cached.to_vec()
    } else {
        let f = ensure_shape(&mut fork, world, err, root, imports, p, &tool, &shape)?;
        let out = numbers(f, &shape, &format!("{p}_buffers_spelled"))?;
        elf_answers.record("tp_buffers", out.clone());
        out
    };
    let traced = if let Some(cached) = elf_answers.get("tp_trace") {
        cached.to_vec()
    } else {
        let f = ensure_shape(&mut fork, world, err, root, imports, p, &tool, &shape)?;
        let trace = format!("{p}_trace");
        let trace_text = format!("import {root};\nimport {shape};\n{imports}\n{}", plan.text);
        f.elab_module_source(&trace, &trace_text).map_err(|e| e.render(&trace_text))?;
        let out = numbers(f, &trace, &format!("{p}_trace"))?;
        elf_answers.record("tp_trace", out.clone());
        out
    };
    parts::state(p, &tool, plan, &traced, &buffers).map_err(|e| format!("`{symbol}`'s lowering did not read back: {e}"))
}

/// Said of a leaf S4 does not take whole that cannot go a node at a time
/// either (`computes_refusal`, native_compile.hthr).
const NARROW: &str = "; it does not compile a node at a time because a node is not at width 64";

/// The message for a compile `Source::refusal` explains
/// (native_compile.hthr): the statement and the reason it was refused.
fn refused(symbol: &str, why: &[u64]) -> String {
    let [at, kind, reason, first, second] = *why else {
        return format!("`{symbol}` did not compile, and `Source::refusal` names no reason");
    };
    let kind = match kind { 0 => "a computation", 1 => "a call", 2 => "a branch", 3 => "a loop", 4 => "an exit", 6 => "an argument", 7 => "a procedure call", _ => "the program" };
    let reason = match reason {
        0 => format!("a {} region the compiler does not take: a node not at width 64 or reading a word not written before it, \
            a branch on a bit that may not be its word's low bit, a loop not in counted form, or a call over views, \
            which only a function makes (native_structured)",
            ["", "sequence", "compose", "conditional", "call", "loop", "call over views"].get(first as usize).unwrap_or(&"structured")),
        1 => format!("the leaf needs {first} registers, one per input and per node, and the pool holds {second}{NARROW}"),
        2 => format!("the leaf's nodes are not in evaluation order{NARROW}"),
        3 => format!("the leaf writes one of its own inputs{NARROW}"),
        4 => format!("word {first} is past the {second} word slots"),
        5 => format!("an input of width {first}: only words (64) and bits (1) load"),
        6 => format!("S4's lowering refused the leaf{NARROW}"),
        7 => format!("`{}` is not compiled yet (issues/native-compile-stat.md)",
            ["", "", "open", "close", "stat", "fstat"].get(first as usize).unwrap_or(&"the call")),
        8 => format!("buffer {first} does not exist: the source has {second}"),
        9 => "the program's labels did not lay out".into(),
        10 => format!("node {first} of the leaf is not at width 64, and a leaf S4 does not take whole compiles a node at a time only when every node is"),
        11 => format!("S4's lowering refused node {first} of the leaf alone"),
        12 => "the words' homes fail the allocation's check (`Source::allocation_ok`): the allocator's proposal is wrong, a bug in it".into(),
        13 => "a loop whose words live after it include one it moves or counts with, or whose leaves do not compile".into(),
        14 => format!("the call of procedure {first} does not fit: no such procedure, other counts of arguments or results than it takes, more than six, a word past the slots, more saved words than slots, or a result not apart from what is live after it"),
        15 => format!("procedure {first} does not compile (`Procedure::code`)"),
        16 => format!("the call of function {first} does not fit: no such function, another count of arguments than it takes after the homes of the buffers it is lent, more than six registers with them, a word past the slots, or more buffers lent than the source has"),
        17 => "the functions it calls do not link (`Prog::links`): they are not evaluable, they are not placeless (an answer could depend on where a lent buffer lies), no rows of marks hold of them (a function stores through a view it was lent to read, `program_rowed`), or the function compiler refused them with its own placement of their values".into(),
        18 => format!("the call of function {first} returns {second} words past its first, and a statement keeps only the first (docs/native/runtime-fn-setups-design.md §16.17)"),
        _ => format!("reason {reason} ({first}, {second})"),
    };
    if kind == "the program" { format!("`{symbol}` is refused: {reason}") }
    else { format!("`{symbol}` is refused at statement {at}, {kind}: {reason}") }
}

/// The homes `Homes::spelled` (native_alloc) reads back as, spelled: how
/// many words have one, each (0 its slot, which for `main` is the one of its
/// own number; `k + 1` register `k`), then each loop's set, its length first. With `rooms`, the functions' room table; with `places`, where the values of the
/// functions the source calls go.
fn homes_literal(numbers: &[u64], places: Option<&str>, rooms: Option<&str>) -> Option<String> {
    let (&count, rest) = numbers.split_first()?;
    let count = usize::try_from(count).ok().filter(|&c| c <= rest.len())?;
    let of: Vec<String> = rest[..count].iter().enumerate().map(|(id, &h)| if h == 0 { format!("InSlot({id})") } else { format!("InReg({})", h - 1) }).collect();
    let mut sets = Vec::new();
    let mut at = &rest[count..];
    while let Some((&len, more)) = at.split_first() {
        let len = usize::try_from(len).ok().filter(|&l| l <= more.len())?;
        sets.push(format!("[{}]", more[..len].iter().map(u64::to_string).collect::<Vec<_>>().join(", ")));
        at = &more[len..];
    }
    let places = places.map(|places| format!(", places := {places}")).unwrap_or_default();
    let rooms = rooms.map(|rooms| format!(", rooms := {rooms}")).unwrap_or_default();
    Some(format!("Homes([{}], [{}]{places}{rooms})", of.join(", "), sets.join(", ")))
}

/// One procedure's placement as `List::frames_spelled` (native_alloc) spells
/// it: its frame's words, its words' homes (their count first; `2 * k` slot
/// `k`, `2 * k + 1` register `k`: `List::homes_numbered`), and the registers
/// it pins (their count first; 0 none, `k + 1` register `k`).
struct FrameRead<'a> { words: u64, of: &'a [u64], pins: &'a [u64] }

fn frames_read(mut numbers: &[u64]) -> Option<Vec<FrameRead<'_>>> {
    let mut frames = Vec::new();
    while let [words, count, rest @ ..] = numbers {
        let count = usize::try_from(*count).ok().filter(|&c| c < rest.len())?;
        let (of, rest) = rest.split_at(count);
        let (&pinned, rest) = rest.split_first()?;
        let pinned = usize::try_from(pinned).ok().filter(|&c| c <= rest.len())?;
        let (pins, rest) = rest.split_at(pinned);
        frames.push(FrameRead { words: *words, of, pins });
        numbers = rest;
    }
    numbers.is_empty().then_some(frames)
}

/// A frame's homes, from their numbers.
fn homes_list(homes: &[u64]) -> String {
    homes.iter().map(|&h| if h % 2 == 0 { format!("InSlot({})", h / 2) } else { format!("InReg({})", h / 2) }).collect::<Vec<_>>().join(", ")
}

/// A frame's pins: a register, or no pin, which is written as a slot.
fn pins_list(pins: &[u64]) -> String {
    pins.iter().map(|&h| if h == 0 { "InSlot(0)".into() } else { format!("InReg({})", h - 1) }).collect::<Vec<_>>().join(", ")
}

/// A frame's homes as `Homes::spelled` has them (0 a slot, `k + 1` register
/// `k`), which is how the pools are worked out.
fn homes_as_spelled(of: &[u64]) -> Vec<u64> { of.iter().map(|&h| if h % 2 == 0 { 0 } else { h / 2 + 1 }).collect() }

/// The procedures' placements, by name: every frame's loop sets are the
/// source's (`homes`).
fn frames_literal(frames: &str, homes: &str, numbers: &[u64]) -> Option<String> {
    let list: Vec<String> = frames_read(numbers)?.iter()
        .map(|f| format!("Frame([{}], {homes}.loops, [{}], {})", homes_list(f.of), pins_list(f.pins), f.words)).collect();
    Some(format!("fn {frames} → List<Frame> {{ [{}] }}\n", list.join(", ")))
}

const REGISTER_POOL: [&str; 14] = ["Rax", "Rcx", "Rdx", "Rsi", "Rdi", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15", "Rbp"];
const HOME_POOL: [&str; 6] = ["R12", "R13", "R14", "R15", "Rbp", "R10"];

/// The registers a body keeps between statements (`Homes::uses`): those a
/// word lives in, and those it pins that no word lives in, R10 never one.
fn used_registers(of: &[u64], pins: &[u64]) -> Vec<&'static str> {
    // `home_register`: a home past the pool reads as the pool's first.
    let register = |h: &u64| HOME_POOL.get((*h - 1) as usize).copied().unwrap_or(HOME_POOL[0]);
    let mut used: Vec<&str> = of.iter().filter(|&&h| h != 0).map(register).collect();
    let pinned: Vec<&str> = pins.iter().filter(|&&h| h != 0).map(register).filter(|r| *r != "R10" && !used.contains(r)).collect();
    used.extend(pinned);
    used
}

/// The registers no word lives in (`Homes::leaf_pool`) and those one does
/// (`Homes::registers`), as two lists' contents.
fn pools(used: &[&str]) -> (String, String) {
    let list = |pool: &[&str], keep: bool| pool.iter().filter(|r| used.contains(r) == keep).copied().collect::<Vec<_>>().join(", ");
    (list(&REGISTER_POOL, false), list(&HOME_POOL, true))
}

/// The layout `Source::layout` computes over these homes, as a literal: the
/// word count and the capacities as read (`sizes`), the registers no word
/// lives in (`Homes::leaf_pool`) and those one does (`Homes::registers`),
/// each worked out here from the homes' spelling. The kernel checks it
/// against the computed one, once (`{p}_layout_is`).
fn layout_literal(src: &str, homes: &str, frames: &str, sizes: &[u64], spelled: &[u64]) -> Option<String> {
    let (words, capacities) = sizes.split_first()?;
    let (&count, rest) = spelled.split_first()?;
    let of = rest.get(..usize::try_from(count).ok()?)?;
    let (pool, taken) = pools(&used_registers(of, &[]));
    Some(format!("Layout({LOW}, {words}, {words}, [{}], {homes}, [{pool}], [{taken}], {src}().procedures, {src}().functions, {frames}, {src}().main.performed(), {src}().main.called(), \
        {src}().procedures.checks(), {src}().procedures.ranks({src}().procedures.checks()), {src}().procedures.len())",
        capacities.iter().map(u64::to_string).collect::<Vec<_>>().join(", ")))
}

/// Each procedure's layout (`Layout::body`), a literal as `main`'s is, and
/// the theorem that holds it to the computed one: a procedure's parts are
/// stated over it.
fn body_layouts(p: &str, src: &str, homes: &str, frames: &str, layout: &str, sizes: &[u64], numbers: &[u64]) -> Option<String> {
    let (reserved, capacities) = sizes.split_first()?;
    let capacities = capacities.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
    let mut text = String::new();
    for (i, f) in frames_read(numbers)?.iter().enumerate() {
        let (pool, taken) = pools(&used_registers(&homes_as_spelled(f.of), f.pins));
        let name = emission::body_layout(p, i);
        text.push_str(&format!("fn {name} → Layout {{ Layout({LOW}, {reserved}, {}, [{capacities}], Homes([{}], {homes}.loops, {homes}.places, [{}], {homes}.rooms), [{pool}], [{taken}], \
            {src}().procedures, {src}().functions, {frames}, {src}().procedures.performed_by({i}), {src}().procedures.called_by({i}), \
            {src}().procedures.checks(), {src}().procedures.ranks({src}().procedures.checks()), {src}().procedures.ranks({src}().procedures.checks()).deep_at({i})) }}\n\
            theorem {p}_layout_b{i}_is(): {name} = {layout}.body({i}) {{ refl }}\n", f.words, homes_list(f.of), pins_list(f.pins)));
    }
    Some(text)
}

/// `{p}_upto_c()`'s length for each piece `c`, from the program's start:
/// the code is the pieces appended one after another, so one `refl` over
/// its length walks every append for each of its bytes, quadratic in the
/// program; here each is its piece's length on the one before.
fn upto_lengths(p: &str, pieces: &[verified::Piece], length: usize) -> String {
    let m = pieces.len();
    let mut text = format!("theorem {p}_upto_{m}_len(): {p}_upto_{m}().len() = 0 {{ refl }}\n");
    let mut end = length;
    let mut upto = Vec::new();
    for piece in pieces { upto.push(end); end = piece.start; }
    for (c, n) in upto.iter().enumerate().rev() {
        let next = c + 1;
        text.push_str(&format!("theorem {p}_upto_{c}_len(): {p}_upto_{c}().len() = {n} {{
    trans(List::len_append({p}_upto_{next}(), {p}_piece_{c}()), cong_fn<Nat, Nat>(λ n => n + {p}_piece_{c}().len(), {p}_upto_{next}_len()))
}}
"));
    }
    text
}

/// What `Prog::laid_out` checks of the names, over the items read back: the
/// read evaluates the emission alone (see the module comment), so a program
/// the compile would refuse for its labels is refused here with a reason,
/// before the kernel refuses its layout's statements, which still decide.
fn layout_refusal(items: &[(u64, String)], lens: &[u64]) -> Option<String> {
    let mut named = std::collections::BTreeMap::new();
    let mut at = 0;
    for ((name, _), len) in items.iter().zip(lens) {
        if *name != 0 && named.insert(*name, at).is_some() { return Some(format!("label {name} is named twice")); }
        at += len;
    }
    let mut at = 0;
    for ((_, item), len) in items.iter().zip(lens) {
        let Some((jump, forward)) = labels::jump(item) else { at += len; continue; };
        match named.get(&jump) {
            None => return Some(format!("a jump to label {jump}, which no item names")),
            Some(&to) if forward && to < at + len => return Some(format!("a conditional jump back to label {jump}")),
            _ => {}
        }
        at += len;
    }
    None
}

fn write_executable(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;
    let mut file = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o755).open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    file.write_all(bytes).map_err(|e| format!("{}: {e}", path.display()))
}
