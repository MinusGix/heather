//! The whole-library gate (`docs/test-value-audit.md` §4.1,
//! `issues/library-whole-check-gate.md`).
//!
//! Before this file the suite checked a `lib/` module only while some Rust
//! test happened to `include_str!` it, so every library PR wrote a Rust test
//! whose first job was to get its module checked at all, and a module whose
//! last test went (`elf64_load`, at #156) was checked by nothing. Here the
//! library is checked as a whole, through the CLI, and two lints keep the
//! tree honest: every module is reached from somewhere, and nothing outside
//! `lib/_tests` imports a test module (§4.5). Refusals live in `lib/_tests`
//! too, as declarations under `// expect-error` directives (§4.3).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use heather_cli::showcase;

fn root() -> PathBuf {
    showcase::repo_root()
}

/// The `lib/` folder that holds theorems which are tests rather than library
/// code: probes at specific values, contract restatements, refusals. It
/// mirrors `lib/`, and its stems end in `_tests` (module names are stems and
/// the loader searches every folder below `-L`, so a mirror of `arith` cannot
/// also be called `arith`).
const TESTS_DIR: &str = "lib/_tests";

/// Modules nothing imports that are kept on purpose, each with its reason.
/// A module lands here only when someone decides it should stay without a
/// consumer; the lint's message says to delete it or list it.
const KEPT_ROOTS: &[(&str, &str)] = &[
    // docs/native/native-program-logic-design.md §3 keeps the ELF modules for the
    // native rebuild; nothing has consumed them since B2 (#156) burned the
    // per-function path.
    ("elf64_load", "kept for the native rebuild (native-program-logic-design §3)"),
    ("k0_5_elf_sound", "End-to-end K0.5 static ELF64 machine-code soundness (k0_5_{parse,arena,core,conv,check,check_env,elf}_sound + k0_alg)"),
    ("k0_5_start_sound", "Unconditional end-to-end Linux _start syscall-trace soundness for K0.5 ELF64 (scripts/k0-5-verify)"),
];

fn hthr_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("dir entry").path()).collect();
    paths.sort();
    for p in paths {
        let hidden = p.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.'));
        if p.is_dir() && !hidden {
            hthr_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "hthr") {
            out.push(p);
        }
    }
}

fn stem(p: &Path) -> String {
    p.file_stem().expect("stem").to_string_lossy().into_owned()
}

fn canonical_name(p: &Path) -> String {
    heather_cli::loader::module_name(p).unwrap_or_else(|_| stem(p))
}

/// The modules a Heather source imports, read off its `import`/`export` lines.
/// The loader parses for real; a lint over every file in the repository only
/// needs the names, and reading them textually also finds the imports inside
/// the Rust tests' source strings. When `current_mod` is given (a `.hthr`
/// file), relative `self::` / `super::` paths resolve against it.
fn imports_in(src: &str, current_mod: Option<&str>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for kw in ["import ", "export "] {
        let mut rest = src;
        while let Some(i) = rest.find(kw) {
            let before = rest[..i].chars().next_back();
            rest = &rest[i + kw.len()..];
            if before.is_some_and(|c| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let raw: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == ':').collect();
            let trimmed = raw.trim_end_matches(':');
            if !trimmed.is_empty() && trimmed != "import" {
                let is_rel = trimmed == "self"
                    || trimmed.starts_with("self::")
                    || trimmed == "super"
                    || trimmed.starts_with("super::");
                if is_rel {
                    if let Some(cur) = current_mod {
                        if let Ok(resolved) = heather_elab::resolve_relative_module_name(cur, trimmed) {
                            out.insert(resolved);
                        }
                    }
                } else {
                    out.insert(heather_elab::canonical_module_name(trimmed));
                }
            }
        }
    }
    out
}

fn imports(src: &str) -> BTreeSet<String> {
    imports_in(src, None)
}

/// Every file that may import a library module, with what it imports:
/// `lib/` itself, the showcases, and the test crates' fixtures and sources
/// (a Rust test's `MODULES` list names the file by path, so a path mention
/// counts as a use too).
fn importers() -> Vec<(PathBuf, String)> {
    let root = root();
    let mut files = Vec::new();
    hthr_files(&root.join("lib"), &mut files);
    hthr_files(&root.join("docs/showcase"), &mut files);
    for krate in std::fs::read_dir(root.join("crates")).expect("crates").map(|e| e.expect("entry").path()) {
        for sub in ["tests", "src", "benches"] {
            let mut stack = vec![krate.join(sub)];
            while let Some(dir) = stack.pop() {
                let Ok(entries) = std::fs::read_dir(&dir) else { continue };
                for p in entries.map(|e| e.expect("entry").path()) {
                    if p.is_dir() {
                        stack.push(p);
                    } else if p.extension().is_some_and(|x| x == "rs" || x == "hthr") {
                        files.push(p);
                    }
                }
            }
        }
    }
    files.into_iter().map(|p| {
        let src = std::fs::read_to_string(&p).unwrap_or_default();
        (p, src)
    }).collect()
}

/// Every module under `lib/` is reached: another file imports it, a test
/// names its file, it is a `lib/_tests` module (those are roots by design),
/// or it is listed in [`KEPT_ROOTS`] with a reason. `scripts/lib-closures`
/// runs the same lint, with the same reading, before the suite builds
/// (`issues/orphan-module-check-before-the-gate.md`); change both together.
#[test]
fn every_library_module_is_reached() {
    let root = root();
    let mut lib = Vec::new();
    hthr_files(&root.join("lib"), &mut lib);
    let files = importers();
    let parsed: Vec<BTreeSet<String>> = files
        .iter()
        .map(|(path, src)| {
            let cur = path.extension().is_some_and(|x| x == "hthr").then(|| canonical_name(path));
            imports_in(src, cur.as_deref())
        })
        .collect();
    let mut orphans = Vec::new();
    for module in &lib {
        if module.starts_with(root.join(TESTS_DIR)) {
            continue;
        }
        let name = canonical_name(module);
        if KEPT_ROOTS.iter().any(|(kept, _)| *kept == name) {
            continue;
        }
        let file_name = format!("/{name}.hthr");
        let reached = files.iter().zip(&parsed).any(|((path, src), imps)| {
            path != module && (imps.contains(&name) || (path.extension().is_some_and(|x| x == "rs") && src.contains(&file_name)))
        });
        if !reached {
            orphans.push(module.strip_prefix(&root).unwrap_or(module).display().to_string());
        }
    }
    assert!(
        orphans.is_empty(),
        "library modules nothing imports and no test names: {orphans:?}\n\
         Delete them, import them, or list them in KEPT_ROOTS with the reason they stay."
    );
    for (kept, why) in KEPT_ROOTS {
        assert!(
            lib.iter().any(|m| canonical_name(m) == *kept),
            "KEPT_ROOTS lists `{kept}` ({why}), which is no longer in lib/: drop the row"
        );
    }
}

/// `lib/_tests` is a leaf: nothing outside it imports one of its modules, and
/// its stems end in `_tests` so they cannot collide with the modules they
/// mirror.
#[test]
fn nothing_outside_lib_tests_imports_a_test_module() {
    let root = root();
    let tests_root = root.join(TESTS_DIR);
    let mut test_modules = Vec::new();
    hthr_files(&tests_root, &mut test_modules);
    let names: BTreeMap<String, PathBuf> = test_modules.iter().map(|p| (stem(p), p.clone())).collect();
    let misnamed: Vec<&String> = names.keys().filter(|n| !n.ends_with("_tests")).collect();
    assert!(misnamed.is_empty(), "lib/_tests modules must be named `<subject>_tests`: {misnamed:?}");
    let mut leaks = Vec::new();
    for (path, src) in importers() {
        if path.starts_with(&tests_root) {
            continue;
        }
        let cur = path.extension().is_some_and(|x| x == "hthr").then(|| canonical_name(&path));
        for name in imports_in(&src, cur.as_deref()) {
            if names.contains_key(&name) {
                leaks.push(format!("{} imports {name}", path.strip_prefix(&root).unwrap_or(&path).display()));
            }
        }
    }
    assert!(leaks.is_empty(), "only lib/_tests may import its own modules:\n  {}", leaks.join("\n  "));
}

/// The lint's reader, on the spellings the library uses.
#[test]
fn imports_are_read_by_name() {
    let src = "import nat;\nimport logic::{False};\n// reimport x;\nfn f() -> Nat { 0 }\n";
    let got: Vec<String> = imports(src).into_iter().collect();
    assert_eq!(got, ["logic", "nat"]);
    let rel = "export import self::whnf;\nimport super::core;\nimport super;\n";
    let got_root: Vec<String> = imports_in(rel, Some("kernel_model")).into_iter().collect();
    assert_eq!(got_root, ["kernel_model/whnf"]);
    let got_sub: Vec<String> = imports_in(rel, Some("pkg/sub")).into_iter().collect();
    assert_eq!(got_sub, ["pkg", "pkg/core", "pkg/sub/whnf"]);
}

/// The folders the gate checks, one `heather check` each: every folder of
/// `lib/std` and of its mirror `lib/_tests/std`, then every other folder of
/// `lib/` and of `lib/_tests`. One process for all of
/// `lib/` would be one elaboration of the whole library under a single CPU
/// rail, which a cold image store (a fresh box, a kernel edit) takes nearly
/// all of; a folder at a time keeps each child well inside it. Files directly in a
/// split directory (the std facade and its test) get their own check.
fn gate_folders() -> Vec<PathBuf> {
    let root = root();
    let dirs = |dir: &Path| -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = std::fs::read_dir(dir)
            .expect("read lib")
            .map(|e| e.expect("entry").path())
            .filter(|p| p.is_dir() && !p.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.')))
            .collect();
        out.sort();
        out
    };
    // `lib/_tests` mirrors `lib/`, and its closure is most of the library,
    // so it splits the same way: one cold process for all of it ran into the
    // rail on a fresh box (2026-10-25).
    let split = ["lib", "lib/std", TESTS_DIR, "lib/_tests/std"];
    let mut folders = Vec::new();
    for dir in split {
        folders.extend(dirs(&root.join(dir)).into_iter().filter(|p| !split.iter().any(|s| p.ends_with(s))));
        folders.extend(std::fs::read_dir(root.join(dir)).expect("read lib")
            .map(|e| e.expect("entry").path())
            .filter(|p| p.extension().is_some_and(|x| x == "hthr") && !p.with_extension("").is_dir()));
    }
    folders.sort();
    folders.into_iter().map(|p| p.strip_prefix(&root).expect("under the root").to_path_buf()).collect()
}

/// Package roots (`lib/std/parser.hthr`, `lib/kernel_model.hthr`) beside their
/// sibling package folders do not collapse container directories (`lib/`,
/// `lib/std/`) in either [`gate_folders`] or [`heather_cli::world::folders`].
#[test]
fn gate_folders_and_world_cover_package_roots() {
    let folders = gate_folders();
    assert!(folders.iter().any(|f| f == Path::new("lib/std/parser")));
    assert!(folders.contains(&PathBuf::from("lib/std/std.hthr")));
    assert!(folders.contains(&PathBuf::from("lib/_tests/std/facades_tests.hthr")));
    assert!(folders.iter().any(|f| f == Path::new("lib/kernel_model")));
    let root = root();
    let world_folders = heather_cli::world::folders(&root.join("lib")).unwrap_or_else(|e| panic!("world folders: {}", e.msg));
    assert!(world_folders.iter().any(|f| f == &root.join("lib/std/parser")));
    assert!(world_folders.contains(&root.join("lib/std/std.hthr")));
    assert!(world_folders.iter().any(|f| f == &root.join("lib/kernel_model")));
    assert!(!world_folders.iter().any(|f| f == &root.join("lib") || f == &root.join("lib/std")));
}

/// Every module under `lib/` checks, `lib/_tests` included, in two steps
/// over one semantic cache at width one as `scripts/test` runs every child.
/// First every module without an image is elaborated by one of four build
/// workers, longest chain first (`--build-jobs`,
/// `docs/infrastructure/module-dag-design.md` §12): a worker keeps what it has loaded from
/// one module to the next and is retired well inside its CPU and memory
/// rails, and the gate's length is the import graph's critical path. Then one `heather
/// check` per folder ([`gate_folders`]), four side by side, replays its
/// closure and reports what it holds: its warnings, its matched refusals, and
/// the errors of any module the first step could not build, which it
/// elaborates again to say why. Every module is checked over its own import
/// closure, so its image has one key in every process that loads it. The
/// store is the showcase gate's too ([`showcase::cli_check_images`]). Warm,
/// the first step finds nothing to build and every module replays.
/// The fast lane's trade (`HEATHER_SEMANTIC_IMAGES=accept-stale`) replays
/// images an earlier build wrote, as the showcase gate does.
///
/// The check reads `// expect-error` directives (`--expectations`,
/// `crates/cli/src/expect.rs`): a refusal in `lib/_tests` must be refused for
/// the reason its directive names, and anything a directive does not mark
/// must check. A module with no directives is checked exactly as without
/// the flag.
#[test]
fn every_library_module_checks() {
    let root = root();
    let stale = std::env::var("HEATHER_SEMANTIC_IMAGES").as_deref() == Ok("accept-stale");
    let images_flags = |cmd: &mut Command| {
        cmd.current_dir(&root);
        // The queue already parallelizes folders. Keep each child's module
        // scheduler serial too, including the cyclic part of the closure.
        cmd.args(["--kernel-workers", "1"]);
        cmd.env("HEATHER_KERNEL_WORKERS", "1");
        cmd.arg("--cache").arg("--cache-dir").arg(showcase::cli_check_images());
        cmd.arg("--expectations");
        if stale {
            cmd.arg("--accept-stale-images");
        }
    };
    // Build workers: keep at 4 by default so cold builds stay bounded in RAM
    // alongside the suite daemon and sibling test targets (overridable via
    // HEATHER_LIBRARY_BUILD_JOBS). Each build worker is retired at a quarter
    // of its address-space rail (`Retire` in crates/cli/src/main.rs).
    let build_jobs: usize = std::env::var("HEATHER_LIBRARY_BUILD_JOBS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(4);
    let mut build = Command::new(env!("CARGO_BIN_EXE_heather"));
    build.arg("check");
    images_flags(&mut build);
    // The native folders' closures go first: the test runner starts the
    // native gates once their images exist (`PREREQUISITES` in
    // `scripts/run-test-targets.mjs`, whose `built` this mirrors), and the
    // step is CPU-bound, so building them first moves that release forward
    // without lengthening the step (`docs/infrastructure/module-dag-design.md` §12).
    build.args([
        "--build-first", "lib/native",
        "--build-first", "lib/_tests/native",
        "--build-first", "lib/lang/lexer",
        "--build-first", "lib/lang/ownership",
    ]);
    let out = build.args(["--build-jobs", &build_jobs.to_string(), "--build-only", "lib"]).output().expect("run heather check");
    let built = String::from_utf8_lossy(&out.stderr).into_owned();
    // Printed with `--nocapture`: what the first step built, and what it
    // could not (the folder checks below report why).
    eprintln!("{}", built.lines().filter(|l| l.starts_with("build: ")).collect::<Vec<_>>().join("\n"));
    assert!(out.status.success(), "the build step did not run: {built}");
    // Small closures first, the order `World::folders` places them in. Every
    // module that can be built already is, so a child replays.
    let world = heather_cli::world::World::of(&root.join("lib"), &[root.join("lib/std"), root.join("lib")]).unwrap_or_else(|e| panic!("the library's world: {}", e.msg));
    let mut folders = gate_folders();
    folders.sort_by_key(|f| world.folders().iter().position(|w| w.starts_with(root.join(f))).unwrap_or(usize::MAX));
    let queue = std::sync::Mutex::new(std::collections::VecDeque::from(folders));
    let failures = std::sync::Mutex::new(Vec::new());
    let started = std::time::Instant::now();
    // Folder checks are thin daemon clients when the suite daemon is active, so
    // keep 4 concurrent folder checks even when cold `--build-jobs` is capped on
    // smaller hosts.
    let check_jobs = if std::env::var_os("HEATHER_DAEMON_SOCKET").is_some() {
        build_jobs.max(4)
    } else {
        build_jobs
    };
    std::thread::scope(|scope| {
        for _ in 0..check_jobs {
            scope.spawn(|| loop {
                let Some(folder) = queue.lock().expect("queue").pop_front() else { break };
                let begun = started.elapsed().as_secs_f64();
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
                cmd.arg("check");
                images_flags(&mut cmd);
                let pkg_root = folder.with_extension("hthr");
                let has_pkg_root = pkg_root != folder && root.join(&pkg_root).is_file();
                if has_pkg_root {
                    cmd.arg(&pkg_root);
                }
                cmd.arg(&folder);
                let out = cmd.output().expect("run heather check");
                let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
                text.push_str(&String::from_utf8_lossy(&out.stderr));
                // Printed with `--nocapture` and in a failure's log.
                eprintln!("gate folder\t{}\t{begun:.1}\t{:.1}", folder.display(), started.elapsed().as_secs_f64());
                let ok_line = format!("{}: ok", folder.display());
                let pkg_ok = !has_pkg_root || text.contains(&format!("{}: ok", pkg_root.display()));
                if !out.status.success() || !text.contains(&ok_line) || !pkg_ok {
                    failures.lock().expect("failures").push(format!("== {} ({})\n{text}", folder.display(), out.status));
                }
            });
        }
    });
    let failures = failures.into_inner().expect("failures");
    assert!(failures.is_empty(), "the library does not check:\n{}", failures.join("\n"));
}
