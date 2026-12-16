//! Drive the built `heather` binary over the fixture files: exit codes,
//! stream discipline (diagnostics on stderr, ok-lines on stdout), and the
//! diagnostic shapes the elab-side tests pin in detail.

use std::process::{Command, Output};

fn heather(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures"))
        .args(args)
        .output()
        .expect("run heather")
}

#[test]
fn good_file_is_ok_exit_zero() {
    let out = heather(&["check", "good.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "good.hthr: ok\n");
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
}

/// `HEATHER_KERNEL_SELF_CHECKS` names one of the kernel's three levels
/// (`heather_kernel::checks`); every level checks the same file, and
/// anything else is refused by name before a file is read.
#[test]
fn the_kernel_self_check_level_is_one_of_three() {
    let at = |level: &str| {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures"))
            .env("HEATHER_KERNEL_SELF_CHECKS", level)
            .args(["check", "good.hthr"])
            .output()
            .expect("run heather")
    };
    for level in ["off", "sampled", "full"] {
        let out = at(level);
        assert_eq!(out.status.code(), Some(0), "{level}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "good.hthr: ok\n");
    }
    let out = at("none");
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("HEATHER_KERNEL_SELF_CHECKS is `none`; it is `off`, `sampled` or `full`"), "{err}");
}

#[test]
fn bad_file_prints_all_diagnostics_exit_one() {
    let out = heather(&["check", "bad.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
    let err = String::from_utf8_lossy(&out.stderr);
    // A false `refl` keeps the kernel's verdict and is pointed at the `refl`,
    // with both sides (`issues/elab-refl-accepts-match-eta-kernel-rejects.md`) …
    assert!(err.contains("error[conv/mismatch]: the kernel rejected `broken` (NotConvertible)"), "{err}");
    assert!(
        err.contains("`refl` needs both sides to be definitionally equal"),
        "{err}"
    );
    assert!(err.contains("--> bad.hthr:6:5"), "{err}");
    // … while a refusal checking holds no note about stays at its declaration.
    assert!(err.contains("error[conv/mismatch]: the kernel rejected `unchecked` (NotConvertible)"), "{err}");
    assert!(err.contains("--> bad.hthr:12:1"), "{err}");
    assert!(err.contains("unsolved goals in `open_goal`"), "{err}");
    assert!(err.contains("bad.hthr: 3 errors"), "{err}");
}

fn heather_with(lexer: Option<&str>, args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_heather"));
    command.current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures")).args(args).env_remove("HEATHER_LEXER");
    command.env("HEATHER_LEXER_REPORT", "1");
    if let Some(lexer) = lexer {
        command.env("HEATHER_LEXER", lexer);
    }
    command.output().expect("run heather")
}

/// What `HEATHER_LEXER_REPORT` printed, and stderr without it.
/// The run's `lexer:` report, and the rest of its stderr without the note
/// that names the switch (`note: this run was under -Z lexer=linked (from
/// HEATHER_LEXER)`, docs/infrastructure/cli-design.md §5.2): a switch that
/// selects what a run means is said beside its verdict, which is the one
/// thing the switch is meant to change on stderr.
fn lexer_report(out: &Output) -> (String, String) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    let (report, rest): (Vec<&str>, Vec<&str>) =
        stderr.lines().filter(|line| !line.starts_with("note: this run was under -Z lexer=")).partition(|line| line.starts_with("lexer: "));
    assert_eq!(report.len(), 1, "{stderr}");
    (report[0].to_string(), rest.join("\n"))
}

/// `HEATHER_LEXER=linked` runs every source through Heather's own scanner,
/// compiled and linked into the binary, and nothing a user sees changes:
/// the same verdicts and the same diagnostics, a good file, a bad one and
/// an import closure alike (`issues/self-lexer-linked.md`). The report is
/// how the test knows the scanner ran at all.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn the_linked_lexer_changes_nothing_but_who_cuts_the_tokens() {
    for args in [&["check", "good.hthr"][..], &["check", "bad.hthr"], &["check", "root.hthr"], &["check", "good.hthr", "warning.hthr"]] {
        let rust = heather_with(None, args);
        let linked = heather_with(Some("linked"), args);
        assert_eq!(rust.status.code(), linked.status.code(), "{args:?}");
        assert_eq!(String::from_utf8_lossy(&rust.stdout), String::from_utf8_lossy(&linked.stdout), "{args:?}");
        let ((rust_report, rust_err), (linked_report, linked_err)) = (lexer_report(&rust), lexer_report(&linked));
        assert_eq!(rust_err, linked_err, "{args:?}");
        assert_eq!(rust_report, "lexer: the Rust lexer (no scanner installed)");
        let named = "note: this run was under -Z lexer=linked (from HEATHER_LEXER)";
        assert!(String::from_utf8_lossy(&linked.stderr).lines().any(|l| l == named), "{args:?}");
        assert!(!String::from_utf8_lossy(&rust.stderr).contains("note: this run was under"), "{args:?}");
        // Every source is the scanner's to answer for.
        let cut: u64 = linked_report
            .strip_prefix("lexer: the linked scanner answered for ")
            .and_then(|rest| rest.strip_suffix(" sources; 0 were left to the Rust lexer"))
            .unwrap_or_else(|| panic!("{args:?}: {linked_report}"))
            .parse()
            .expect("a count");
        assert!(cut >= 1, "{args:?}: {linked_report}");
    }
}

/// A source that does not lex is refused by the scanner, for a reason the
/// Rust lexer words, so the message and its place are the same with the
/// switch on and the source is not lexed a second time.
#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn the_linked_lexer_refuses_as_the_rust_lexer_does() {
    let dir = std::env::temp_dir().join(format!("heather-linked-lexer-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let file = dir.join("unlexable.hthr");
    std::fs::write(&file, "theorem t(): 1 = 1 { refl }\ntheorem u(): 2 = 2 { re`fl }\n").expect("write");
    let path = file.to_str().expect("a path");
    let rust = heather_with(None, &["check", path]);
    let linked = heather_with(Some("linked"), &["check", path]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(rust.status.code(), Some(1), "{}", String::from_utf8_lossy(&rust.stderr));
    assert_eq!(linked.status.code(), Some(1));
    let ((_, rust_err), (linked_report, linked_err)) = (lexer_report(&rust), lexer_report(&linked));
    assert!(rust_err.contains("unlexable.hthr:2:"), "{rust_err}");
    assert_eq!(rust_err, linked_err);
    assert!(linked_report.ends_with(" 0 were left to the Rust lexer"), "{linked_report}");
}

/// A value the switch does not know is said, and the Rust lexer runs.
#[test]
fn an_unknown_lexer_is_a_warning_and_the_rust_lexer() {
    let out = heather_with(Some("heather"), &["check", "good.hthr"]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "good.hthr: ok\n");
    let (report, rest) = lexer_report(&out);
    assert_eq!(rest, "warning: HEATHER_LEXER=heather: expected `linked` or `rust`; using the Rust lexer");
    assert_eq!(report, "lexer: the Rust lexer (no scanner installed)");
    let out = heather_with(Some("rust"), &["check", "good.hthr"]);
    assert_eq!(lexer_report(&out), ("lexer: the Rust lexer (no scanner installed)".to_string(), String::new()));
}

#[test]
fn several_files_check_independently() {
    // The bad file must not stop the good one from being checked, and the
    // good one must not mask the failing exit code.
    let out = heather(&["check", "bad.hthr", "good.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "good.hthr: ok\n");
}

#[test]
fn a_directory_checks_each_module_as_one_deduplicated_closure() {
    // Both roots import `base`. Loading them as independent files into one
    // elaborator would redeclare it; loading the directory as one closure
    // checks it exactly once and prints one result for the requested target.
    let out = heather(&["check", "stdset"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "stdset: ok\n");
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn a_directory_exposes_descendant_module_directories_to_its_closure() {
    // The roots remain the immediate files (`base` and the `facade`), while
    // the facade can keep its implementation below the public module set.
    // The nested implementation can in turn import a module from the target
    // directory without requiring either directory to be repeated as `-L`;
    // `shadow/base.hthr` proves a descendant cannot conflict with that public
    // module merely because it has the same flat name.
    let out = heather(&["check", "nestedset"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "nestedset: ok\n");
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn a_directory_checks_the_modules_kept_in_its_folders() {
    // `foldered` has no file of its own: its modules live in `a/` and `b/`.
    // Each nested module is a root, so `orphan`, which nothing imports, is
    // checked too, and its refusal fails the directory.
    let out = heather(&["check", "foldered"]);
    assert_eq!(out.status.code(), Some(1), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("orphan"), "{err}");
    assert!(!String::from_utf8_lossy(&out.stdout).contains("foldered: ok"));
}

#[test]
fn missing_file_is_a_run_failure() {
    let out = heather(&["check", "no-such.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot read"), "");
}

#[test]
fn usage_errors_exit_two() {
    for args in [&[][..], &["check"][..], &["frobnicate", "good.hthr"][..]] {
        let out = heather(args);
        assert_eq!(out.status.code(), Some(2), "args: {args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("usage:"), "args: {args:?}");
    }
}

// ---------------------------------------------------------------------------
// Modules (docs/language/modules-design.md §3): the loader — search paths, dedup,
// cycles — and multi-file diagnostics. The *name regime* is tested at the
// elaborator (crates/elab/tests/modules.rs); what only the CLI can test is
// the walk over the file system.

#[test]
fn a_root_checks_its_imports_and_reports_only_itself() {
    // `helper.hthr` sits beside `root.hthr`, which is the first place an
    // import is looked for. One ok-line: the closure is one check.
    let out = heather(&["check", "root.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "root.hthr: ok\n");
}

#[test]
fn a_file_import_cycle_without_declaration_cycle_checks_ok() {
    // `cyc_a.hthr` and `cyc_b.hthr` mutually import one another with no
    // declaration dependency cycle (`package-order-independence-design.md` §1).
    let out = heather(&["check", "cyc_a.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "cyc_a.hthr: ok\n");
}

#[test]
fn a_search_directory_resolves_an_import() {
    let out = heather(&["check", "-L", "ldir", "uses_shared.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "uses_shared.hthr: ok\n");
}

#[test]
fn an_unresolvable_import_is_a_run_failure() {
    // The negative control for the search path: without `-L` the same file
    // cannot find its module at all.
    let out = heather(&["check", "uses_shared.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot find module `shared`"));
}

#[test]
fn a_module_in_two_search_directories_is_an_error_not_a_precedence() {
    let out = heather(&["check", "-L", "ldir", "-L", "ldir2", "uses_shared.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("two search directories"), "{err}");
}

#[test]
fn a_search_directory_exposes_the_modules_below_it() {
    // A file target gets the directory-target rule for its `-L` dirs: the
    // facade's `child` lives in `nestedset/components`, and `child`'s own
    // `import base` still finds the public `nestedset/base.hthr` rather than
    // colliding with `nestedset/shadow/base.hthr`; and `nestedset/.copy`'s
    // `child` is not a second hit, since dot-directories are not searched.
    let out = heather(&["check", "-L", "nestedset", "nestedset/facade.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "nestedset/facade.hthr: ok\n");
    // The negative control: the importing file's own directory is not
    // searched below.
    let out = heather(&["check", "nestedset/facade.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot find module `child`"));
}

#[test]
fn a_provided_name_covers_a_missing_module_but_not_an_ambiguous_one() {
    // The native builder's bundled names (`loader::load_providing`): a name no
    // file answers is left to the caller, but a name two search directories
    // answer is refused, not silently replaced by the caller's copy.
    let fixtures = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures"));
    let root = fixtures.join("uses_shared.hthr");
    let modules = heather_cli::loader::load_providing(&root, &[], &["shared"])
        .unwrap_or_else(|e| panic!("{}", e.msg));
    assert_eq!(modules.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(), ["uses_shared"]);
    let search = [fixtures.join("ldir"), fixtures.join("ldir2")];
    let err = heather_cli::loader::load_providing(&root, &search, &["shared"]).err().expect("ambiguous");
    assert!(err.msg.contains("two search directories"), "{}", err.msg);
}

#[test]
fn an_error_in_an_imported_module_is_reported_against_that_file() {
    let out = heather(&["check", "uses_broken.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("broken_dep.hthr"), "the failing file must be named: {err}");
    assert!(!err.contains("uses_broken.hthr:"), "the importer did not fail: {err}");
    // …and the importer is not reported as ok either, since its closure did
    // not check.
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
}

// ---------------------------------------------------------------------------
// The declaration cache (docs/infrastructure/cache-v1-design.md). What is pinned here is the
// *surface*: the flag, and the shape of the line it prints. The cache's own
// behaviour is `crates/cache/tests`.

fn cache_dir(tag: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!("heather-cli-cache-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    d
}

/// Without the flag, nothing about the run changes — byte for byte. This is
/// the property that keeps the merge gate and `scripts/bench-frontend`
/// measuring what they always measured.
#[test]
fn without_the_flag_the_output_is_unchanged() {
    let out = heather(&["check", "good.hthr"]);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "good.hthr: ok\n");
    // No store: the fixtures' `.heather/` holds only their workspace file.
    assert!(!std::path::Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/.heather/cache"
    ))
    .exists());
}

/// With the flag, the result line says what it trusted — and is never the bare
/// `ok` a full check prints. The Coq `vos` scar, imported deliberately.
#[test]
fn a_cached_run_says_so_and_counts_what_it_trusted() {
    let dir = cache_dir("says-so");
    let arg = dir.display().to_string();

    let cold = heather(&["check", "--cache-dir", &arg, "good.hthr"]);
    assert_eq!(cold.status.code(), Some(0), "{}", String::from_utf8_lossy(&cold.stderr));
    let cold_out = String::from_utf8_lossy(&cold.stdout).to_string();
    assert!(cold_out.starts_with("good.hthr: ok (cache) — "), "{cold_out}");
    assert!(cold_out.contains("0 accepted from cache"), "a cold run trusts nothing: {cold_out}");
    assert_ne!(cold_out, "good.hthr: ok\n", "a cached run must not look like a full one");

    let warm = heather(&["check", "--cache", "--cache-dir", &arg, "good.hthr"]);
    assert_eq!(warm.status.code(), Some(0));
    let warm_out = String::from_utf8_lossy(&warm.stdout).to_string();
    assert!(warm_out.contains("0 declarations kernel-checked"), "{warm_out}");
    assert!(warm_out.contains("1 semantic module replayed"), "{warm_out}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_corrupt_semantic_module_is_reported_and_rebuilt() {
    let dir = cache_dir("module-corrupt");
    let arg = dir.display().to_string();
    assert_eq!(heather(&["check", "--cache-dir", &arg, "good.hthr"]).status.code(), Some(0));
    let modules = dir.join("modules-v1");
    let artifact = std::fs::read_dir(&modules)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        // The store also holds a `.latest` pointer per module (the
        // slice-replay commit); corrupting *that* leaves the image
        // valid and proves nothing. Take the image itself.
        .find(|path| path.extension().is_some_and(|ext| ext == "hmi"))
        .expect("one cached module");
    std::fs::write(artifact, b"not an image").unwrap();

    let warm = heather(&["check", "--cache-dir", &arg, "good.hthr"]);
    assert_eq!(warm.status.code(), Some(0), "{}", String::from_utf8_lossy(&warm.stderr));
    let err = String::from_utf8_lossy(&warm.stderr);
    assert!(err.contains("stored module `good` is unusable"), "{err}");
    assert!(err.contains("rebuilding"), "{err}");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn warning_producing_modules_replay_the_same_diagnostics() {
    let dir = cache_dir("module-warning");
    let arg = dir.display().to_string();
    let mut cold_diagnostics = None;
    for run in 0..2 {
        let out = heather(&["check", "--cache-dir", &arg, "warning.hthr"]);
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stderr).contains("warning[lint/"));
        if let Some(cold) = &cold_diagnostics {
            assert_eq!(&out.stderr, cold, "cached diagnostics must be byte-identical");
        } else {
            cold_diagnostics = Some(out.stderr.clone());
        }
        let expected = if run == 0 { 0 } else { 1 };
        assert!(String::from_utf8_lossy(&out.stdout).contains(&format!(
            "{expected} semantic module{} replayed",
            if expected == 1 { "" } else { "s" }
        )));
    }
    assert!(dir.join("modules-v1").exists());
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn opaque_proof_edits_do_not_invalidate_dependent_module_images() {
    let dir = cache_dir("module-interface");
    let sources = dir.join("sources");
    let cache = dir.join("cache");
    std::fs::create_dir_all(&sources).unwrap();
    let dependency = sources.join("dependency.hthr");
    let consumer = sources.join("consumer.hthr");
    std::fs::write(
        &dependency,
        "theorem stable(n: Nat): n = n { refl }\nfn visible() -> Nat { 0 }\n",
    )
    .unwrap();
    std::fs::write(
        &consumer,
        "import dependency;\ntheorem uses_stable(n: Nat): n = n { stable(n) }\n",
    )
    .unwrap();
    let cache_arg = cache.display().to_string();
    let consumer_arg = consumer.display().to_string();
    assert_eq!(
        heather(&["check", "--cache-dir", &cache_arg, &consumer_arg])
            .status
            .code(),
        Some(0)
    );

    std::fs::write(
        &dependency,
        "theorem stable(n: Nat): n = n { let p: (n = n) = refl; p }\nfn visible() -> Nat { 0 }\n",
    )
    .unwrap();
    let proof_edit = heather(&["check", "--cache-dir", &cache_arg, &consumer_arg]);
    assert_eq!(proof_edit.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&proof_edit.stdout)
            .contains("1 semantic module replayed"),
        "the changed dependency rebuilds, but its unchanged consumer should replay: {}",
        String::from_utf8_lossy(&proof_edit.stdout)
    );

    std::fs::write(
        &dependency,
        "theorem stable(n: Nat): n = n { let p: (n = n) = refl; p }\nfn visible() -> Nat { 1 }\n",
    )
    .unwrap();
    let definition_edit = heather(&["check", "--cache-dir", &cache_arg, &consumer_arg]);
    assert_eq!(definition_edit.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&definition_edit.stdout)
            .contains("0 semantic modules replayed"),
        "a transparent dependency edit invalidates its exact-prefix consumer: {}",
        String::from_utf8_lossy(&definition_edit.stdout)
    );
    let _ = std::fs::remove_dir_all(dir);
}

/// A cache written by a different kernel is discarded out loud, and the run
/// that follows is a full check that says it checked everything.
#[test]
fn a_stale_cache_is_discarded_out_loud() {
    let dir = cache_dir("stale");
    let arg = dir.display().to_string();
    assert_eq!(heather(&["check", "--cache-dir", &arg, "good.hthr"]).status.code(), Some(0));

    let path = dir.join("entries-v1.tsv");
    let text = std::fs::read_to_string(&path).expect("the cache was written");
    let doctored: String = text
        .lines()
        .map(|l| {
            // This kernel's section, re-labelled as another kernel's.
            if l.starts_with("kernel\t") {
                let mut f: Vec<&str> = l.split('\t').collect();
                let other = "0".repeat(64);
                f[1] = &other;
                format!("{}\n", f.join("\t"))
            } else {
                format!("{l}\n")
            }
        })
        .collect();
    std::fs::write(&path, doctored).unwrap();

    let out = heather(&["check", "--cache-dir", &arg, "good.hthr"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("kernel semantics changed"), "{err}");
    assert!(err.contains("full check"), "{err}");
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("0 accepted from cache"),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// -- `heather obligations` (docs/language/classes/obligation-records-design.md §6) ------------

#[test]
fn obligations_lists_state_provenance_and_statement() {
    let out = heather(&["obligations", "obligations.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("owner"), "{text}");
    // An omitted repr law is `defaulted` with no provenance…
    assert!(text.contains("datarepr ListTok"), "{text}");
    assert!(text.contains("defaulted"), "{text}");
    // …and a written `refines` is `supplied`, `inline`, with its statement.
    assert!(text.contains("impl length for ListTok"), "{text}");
    assert!(text.contains("supplied"), "{text}");
    assert!(text.contains("inline"), "{text}");
    // The statement is printed in the DESIGNED spelling, which is the point:
    // what the listing prints is what an author can write
    // (docs/native/repr-access-spellings-design.md §7).
    assert!(text.contains("Impl(length, ListTok)::body(l) = length("), "{text}");
    assert!(!text.contains("Impl_ListTok_length"), "{text}");
}

#[test]
fn obligations_json_is_one_object_per_row() {
    let out = heather(&["obligations", "--json", "obligations.hthr"]);
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.starts_with("[\n"), "{text}");
    assert!(text.trim_end().ends_with("]"), "{text}");
    assert!(text.contains("\"path\": \"Impl(length, ListTok)::refines\""), "{text}");
    assert!(text.contains("\"provenance\": \"inline\""), "{text}");
    assert!(text.contains("\"provenance\": null"), "{text}");
}

#[test]
fn obligations_can_replay_safe_semantic_module_images() {
    let dir = cache_dir("obligations-inspection");
    let arg = dir.display().to_string();
    let args = ["obligations", "--cache-dir", &arg, "obligations.hthr"];
    let cold = heather(&args);
    assert_eq!(cold.status.code(), Some(0), "{}", String::from_utf8_lossy(&cold.stderr));

    let warm = heather(&args);
    assert_eq!(warm.status.code(), Some(0), "{}", String::from_utf8_lossy(&warm.stderr));
    assert_eq!(warm.stdout, cold.stdout, "replay preserves the inspection result");

    let _ = std::fs::remove_dir_all(dir);
}

/// A `?` is a failure, so there is nothing to list: inline-first means a listed
/// file is a certified file (§6).
#[test]
fn obligations_of_an_unchecked_file_lists_nothing() {
    let out = heather(&["obligations", "obligations_hole.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("Impl(length, ListTok)::refines"), "{err}");
    assert!(err.contains("nothing to list"), "{err}");
}

// -- explicit axiom provenance ---------------------------------------------

#[test]
fn axioms_lists_a_deterministic_path() {
    let out = heather(&["axioms", "indirect", "axioms.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("axioms::seed (user)"), "{text}");
    assert!(
        text.contains("axioms::indirect -> axioms::direct -> axioms::seed"),
        "{text}"
    );
}

#[test]
fn axioms_json_exposes_direct_edges_and_paths() {
    let out = heather(&["axioms", "indirect", "--json", "axioms.hthr"]);
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("\"direct\": [\"axioms::direct\"]"), "{text}");
    assert!(text.contains("\"kind\": \"user\""), "{text}");
    assert!(text.contains("\"path\": [\"axioms::indirect\", \"axioms::direct\", \"axioms::seed\"]"), "{text}");
}

#[test]
fn axioms_loads_and_rebuilds_semantic_module_images() {
    let dir = cache_dir("axioms-inspection");
    let arg = dir.display().to_string();
    let args = ["axioms", "indirect", "--cache-dir", &arg, "axioms.hthr"];
    let cold = heather(&args);
    assert_eq!(cold.status.code(), Some(0), "{}", String::from_utf8_lossy(&cold.stderr));

    let modules = dir.join("modules-v1");
    let artifact = std::fs::read_dir(&modules)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        // The store also holds a `.latest` pointer per module (the
        // slice-replay commit); corrupting *that* leaves the image
        // valid and proves nothing. Take the image itself.
        .find(|path| path.extension().is_some_and(|ext| ext == "hmi"))
        .expect("one cached module");
    std::fs::write(artifact, b"not an image").unwrap();
    let rebuilt = heather(&args);
    assert_eq!(rebuilt.status.code(), Some(0));
    assert_eq!(rebuilt.stdout, cold.stdout, "rebuild preserves the axiom report");
    let err = String::from_utf8_lossy(&rebuilt.stderr);
    assert!(err.contains("stored module `axioms` is unusable"), "{err}");
    assert!(err.contains("rebuilding"), "{err}");

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn deny_axioms_is_a_check_policy() {
    let out = heather(&["check", "--deny-axioms", "axioms.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("axioms::direct"), "{err}");
    assert!(err.contains("axioms::indirect"), "{err}");
    assert!(!err.contains("axioms::clean"), "{err}");
}

/// An axiom a tactic reaches by resolving a name *string* is a dependency
/// like a written one: the edges are read off the checked proof term
/// (issues/axiom-provenance-misses-tactic-references.md). Before that,
/// `absurd`'s `1 = 0` here checked under `--deny-axioms`.
#[test]
fn deny_axioms_sees_an_axiom_a_tactic_names() {
    let std_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std");
    let out = heather(&["check", "--deny-axioms", "-L", std_dir, "axioms_by_name.hthr"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("`axioms_by_name::through_tactic` depends on forbidden axiom axioms_by_name::stuck_is_zero"), "{err}");
    assert!(err.contains("`axioms_by_name::absurd` depends on forbidden axiom axioms_by_name::stuck_is_zero"), "{err}");
    assert!(!err.contains("axioms_by_name::clean"), "{err}");
}

/// After an edit, the module's unchanged declarations are reproduced from
/// its previous image and the `(cache)` line says how many
/// (`docs/infrastructure/declaration-slice-replay-design.md`).
#[test]
fn an_edited_module_replays_its_unchanged_declarations_from_the_previous_image() {
    let dir = cache_dir("slice-replay");
    let arg = dir.display().to_string();
    // The edited copy lives outside the repository: a source written and
    // deleted under `crates/` races the corpus scans that list the tree
    // (issues/corpus-scan-vanishing-file.md).
    let sources = cache_dir("slice-replay-sources");
    std::fs::create_dir_all(&sources).unwrap();
    let edited = sources.join("slice_edit.hthr");
    let edited_arg = edited.display().to_string();
    let fixtures = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
    let original = std::fs::read_to_string(std::path::Path::new(fixtures).join("good.hthr")).unwrap();
    std::fs::write(&edited, &original).unwrap();

    let cold = heather(&["check", "--cache-dir", &arg, &edited_arg]);
    assert_eq!(cold.status.code(), Some(0), "{}", String::from_utf8_lossy(&cold.stderr));
    let cold_out = String::from_utf8_lossy(&cold.stdout).to_string();
    assert!(cold_out.contains("0 declarations replayed after an edit"), "{cold_out}");

    std::fs::write(&edited, format!("{original}\nfn one_more() -> Nat {{ double(1) }}\n")).unwrap();
    let edit = heather(&["check", "--cache-dir", &arg, &edited_arg]);
    assert_eq!(edit.status.code(), Some(0), "{}", String::from_utf8_lossy(&edit.stderr));
    let edit_out = String::from_utf8_lossy(&edit.stdout).to_string();
    let items = original.matches("\nfn ").count() + original.matches("\ntheorem ").count();
    assert!(
        edit_out.contains(&format!("{items} declarations replayed after an edit")),
        "{items} unchanged declarations replay: {edit_out}"
    );
    assert!(edit_out.contains("1 declaration kernel-checked"), "the appended one faces the kernel: {edit_out}");

    let _ = std::fs::remove_dir_all(sources);
    let _ = std::fs::remove_dir_all(dir);
}

/// Check `source` as `name.hthr` in a scratch directory with the cache at
/// `cache`, `-L` the library's `std` (for a module that imports it).
fn check_cached(sources: &std::path::Path, cache: &std::path::Path, name: &str, source: &str) -> Output {
    std::fs::create_dir_all(sources).unwrap();
    let file = sources.join(format!("{name}.hthr"));
    std::fs::write(&file, source).unwrap();
    let std_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std");
    heather(&["check", "-L", std_dir, "--cache-dir", &cache.display().to_string(), &file.display().to_string()])
}

/// A function with two `&mut` parameters returns a generated record
/// (`f#ret`, `return_tuples`), an item of its own before the function. Its
/// slice is keyed by its function's text and name, not by the tuple's (a
/// flat tuple's text is the bare answer type, `Nat`, the same for any such
/// function): renamed, the function's record is elaborated again rather
/// than replayed under the old name
/// (issues/decl-replay-prefix-generator-stale.md).
#[test]
fn an_edited_module_elaborates_a_renamed_functions_return_record_again() {
    let cache = cache_dir("slice-return-record");
    let sources = cache_dir("slice-return-record-sources");
    let module = |f: &str| {
        format!(
            "fn swap_add(a: &mut Nat, b: &mut Nat) → Nat {{\n    let t = a;\n    a := b;\n    b := t;\n    a + b\n}}\n\n\
             fn {f}(a: &mut Nat, b: &mut Nat) → Nat {{ a + b }}\n\n\
             theorem {f}_value(): {f}(1, 2).value = 3 {{}}\n"
        )
    };
    let first = check_cached(&sources, &cache, "return_record", &module("first"));
    assert_eq!(first.status.code(), Some(0), "{}", String::from_utf8_lossy(&first.stderr));
    // Before: "unknown type `second#ret`", `first#ret`'s slice replayed.
    let renamed = check_cached(&sources, &cache, "return_record", &module("second"));
    assert_eq!(renamed.status.code(), Some(0), "{}", String::from_utf8_lossy(&renamed.stderr));
    let out = String::from_utf8_lossy(&renamed.stdout).to_string();
    assert!(out.contains("(cache)") && !out.contains(" 0 declarations replayed after an edit"), "the unchanged `swap_add` and its record replay: {out}");
    let _ = std::fs::remove_dir_all(sources);
    let _ = std::fs::remove_dir_all(cache);
}

/// A prefix generator that reads a sibling declaration (`lookup` and its
/// value) is run again when that sibling changes: an edit to the sibling
/// breaks the replayed prefix, so neither the generator's declarations nor
/// a theorem about them replay from the previous image
/// (issues/decl-replay-prefix-generator-stale.md).
#[test]
fn a_prefix_generator_sees_an_edited_sibling_it_reads() {
    let cache = cache_dir("slice-generator-sibling");
    let sources = cache_dir("slice-generator-sibling-sources");
    let module = |v: u32| {
        format!(
            "import logic;\nimport nat;\nimport list;\nimport option;\nimport string;\nimport tactic;\n\n\
             fn reads_base(name: String) → Tac<List<Decl>> {{\n\
             \x20   lookup(\"base\").bind(λ c => match c {{\n\
             \x20       Refused(why) => fail(why, []),\n\
             \x20       Accepted(b) => as_type(Equation(Expr::App(Global(b), NatLit(0)), Expr::App(Global(b), NatLit(0)))).bind(λ t => match t {{\n\
             \x20           Refused(why) => fail(why, []),\n\
             \x20           Accepted(eq) => view(eq).bind(λ v => match v {{\n\
             \x20               HEq(lhs, _) => whnf(lhs).bind(λ w => match w {{\n\
             \x20                   Refused(why) => fail(why, []),\n\
             \x20                   Accepted(h) => infer(NatLit(0)).bind(λ n => match n {{\n\
             \x20                       Refused(why) => fail(why, []),\n\
             \x20                       Accepted(nat) => pure([Decl(AsValue, name ++ \"::base\", [], Hd(nat), Hd(h))]),\n\
             \x20                   }}),\n\
             \x20               }}),\n\
             \x20               _ => fail(\"not an equation\", []),\n\
             \x20           }}),\n\
             \x20       }}),\n\
             \x20   }})\n\
             }}\n\n\
             fn base(u: Nat) → Nat {{ {v} }}\n\n\
             reads_base fn user(n: Nat) → Nat {{ n }}\n\n\
             fn user_base_value() → Nat {{ user::base }}\n\n\
             theorem user_base(): user_base_value() = {v} {{}}\n"
        )
    };
    let first = check_cached(&sources, &cache, "generator_sibling", &module(1));
    assert_eq!(first.status.code(), Some(0), "{}", String::from_utf8_lossy(&first.stderr));
    // Only `base` and the theorem's statement change in the text: `user`'s
    // own text is the same, and its generator must still run again.
    let edited = check_cached(&sources, &cache, "generator_sibling", &module(2));
    assert_eq!(edited.status.code(), Some(0), "{}", String::from_utf8_lossy(&edited.stderr));
    let out = String::from_utf8_lossy(&edited.stdout).to_string();
    assert!(out.contains("(cache)") && !out.contains(" 0 declarations replayed after an edit"), "the imports and the generator replay: {out}");
    let _ = std::fs::remove_dir_all(sources);
    let _ = std::fs::remove_dir_all(cache);
}

/// `heather check --only` (`docs/infrastructure/check-only-design.md`): needs `--cache` and a
/// previous image; elaborates the named declarations over a replayed
/// prefix, prints the reserved `(only)` line, labels the timings run row,
/// leaves the verdict store's counts alone, and names an unknown item.
#[test]
fn only_elaborates_the_named_declarations_over_a_replayed_prefix() {
    let out = heather(&["check", "--only", "double", "good.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("`--only` replays the rest"), "{}", String::from_utf8_lossy(&out.stderr));

    let dir = cache_dir("only");
    let arg = dir.display().to_string();
    let out = heather(&["check", "--cache-dir", &arg, "--only", "double", "good.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("no stored image of module `good`"), "{err}");
    // Both ways to get here are named. A module whose image the store refused
    // as over budget is re-elaborated on every warm run, so the `--cache`
    // advice alone is unfollowable for it and a reader loops
    // (`issues/check-only-no-stored-image.md`).
    assert!(err.contains("run `heather check --cache` on the file once first"), "{err}");
    assert!(err.contains("refused as too large to store"), "{err}");

    // Populate, then probe. The `(only)` line is reserved, like `(cache)`.
    // The second run replays and records the whole-replay verdict, so the
    // baseline is the third: one that already finds it (`docs/infrastructure/module-dag-design.md` §13).
    assert_eq!(heather(&["check", "--cache-dir", &arg, "good.hthr"]).status.code(), Some(0));
    assert_eq!(heather(&["check", "--cache-dir", &arg, "good.hthr"]).status.code(), Some(0));
    let cold = heather(&["check", "--cache-dir", &arg, "good.hthr"]);
    let baseline = String::from_utf8_lossy(&cold.stdout).to_string();
    let tsv = dir.join("only.tsv");
    let tsv_arg = tsv.display().to_string();
    let out = heather(&["check", "--cache-dir", &arg, "--only", "double", "--timings", &tsv_arg, "good.hthr"]);
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let line = String::from_utf8_lossy(&out.stdout);
    assert!(line.contains("good.hthr: ok (only) — 1 declaration elaborated for --only, "), "{line}");
    assert!(!line.contains("(cache)"), "{line}");
    let table = std::fs::read_to_string(&tsv).unwrap();
    let run_row = table.lines().find(|l| l.starts_with("run\t")).expect("a run row");
    assert!(run_row.split('\t').nth(2) == Some("only=double"), "{run_row}");
    // The store is as it was: a `--only` run vouches for nothing, and the
    // next cached run reports exactly what it reported before.
    let again = heather(&["check", "--cache-dir", &arg, "good.hthr"]);
    assert_eq!(String::from_utf8_lossy(&again.stdout), baseline);

    let out = heather(&["check", "--cache-dir", &arg, "--only", "double,nope", "good.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("--only named `good::nope` that no module of the closure declares"), "{err}");
    let _ = std::fs::remove_dir_all(dir);
}

/// An `--only` name may carry `::` itself: a member's owner is not a module.
/// The module is the first segment, and only when the closure has one by
/// that name; otherwise the whole name is the root's.
#[test]
fn only_reads_owner_qualified_names() {
    let dir = cache_dir("only-owned");
    let arg = dir.display().to_string();
    assert_eq!(heather(&["check", "--cache-dir", &arg, "owned.hthr"]).status.code(), Some(0));
    for name in ["Nat::twice_zero", "owned::Nat::twice_zero"] {
        let out = heather(&["check", "--cache-dir", &arg, "--only", name, "owned.hthr"]);
        assert_eq!(out.status.code(), Some(0), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        let line = String::from_utf8_lossy(&out.stdout);
        assert!(line.contains("owned.hthr: ok (only) — 1 declaration elaborated for --only, "), "{name}: {line}");
    }
    let out = heather(&["check", "--cache-dir", &arg, "--only", "Nat::nope", "owned.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("--only named `owned::Nat::nope` that no module of the closure declares"), "{err}");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn expectations_turn_named_refusals_into_a_green_check() {
    let out = heather(&["check", "--expectations", "expect/met.hthr"]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    // The green line counts what it leaned on, so it never reads like a file
    // where every declaration checked.
    assert_eq!(String::from_utf8_lossy(&out.stdout), "expect/met.hthr: ok — 4 expected refusals matched\n");
}

#[test]
fn without_expectations_a_refusal_file_fails_and_says_why() {
    let out = heather(&["check", "expect/met.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty(), "{}", String::from_utf8_lossy(&out.stdout));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("expect/met.hthr: 4 errors"), "{err}");
    assert!(
        err.contains("5 `// expect-error` directives here; `heather check --expectations` reads them"),
        "{err}"
    );
}

#[test]
fn every_unmet_expectation_is_an_error_where_it_is() {
    let out = heather(&["check", "--expectations", "expect/unmet.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    for (said, at) in [
        ("this declaration checks, but `expect-error(kernel)` says it is refused", "unmet.hthr:3:1"),
        ("not as `expect-error: something else entirely` says; the refusal was:", "unmet.hthr:6:45"),
        ("(an incidental slip satisfies a directive only when a fragment names it)", "unmet.hthr:9:22"),
        ("an expectation names its reason", "unmet.hthr:11:1"),
        ("`typo` is not a refusal kind", "unmet.hthr:14:1"),
        ("the kernel rejected `unmarked`", "unmet.hthr:17:41"),
        ("not inside it", "unmet.hthr:20:5"),
        ("no declaration follows this expectation", "unmet.hthr:24:1"),
    ] {
        let found = err.find(said).unwrap_or_else(|| panic!("missing `{said}`:\n{err}"));
        // The first location after a message is its own.
        let loc = err[found..].split("--> ").nth(1).unwrap_or("");
        assert!(loc.starts_with(&format!("expect/{at}\n")), "`{said}` not at {at}:\n{err}");
    }
    assert!(err.contains("expect/unmet.hthr: 8 errors"), "{err}");
}

/// `HEATHER_CACHE_DIR` moves `heather check --cache`'s default store out of
/// the working directory, so the checkouts of one repository (an agent's
/// worktrees) can share it; unset, the store stays in `.heather/cache`.
#[test]
fn the_cache_dir_variable_moves_the_default_store() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("heather-cache-dir-{}-{nonce}", std::process::id()));
    let work = root.join("work");
    let shared = root.join("shared");
    std::fs::create_dir_all(&work).unwrap();
    std::fs::copy(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/good.hthr"), work.join("good.hthr")).unwrap();
    let run = |shared: Option<&std::path::Path>| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
        cmd.current_dir(&work).args(["check", "--cache", "good.hthr"]).env_remove("HEATHER_CACHE_DIR");
        if let Some(dir) = shared { cmd.env("HEATHER_CACHE_DIR", dir); }
        let out = cmd.output().expect("run heather");
        assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    };

    run(Some(&shared));
    assert!(shared.join("check").is_dir(), "no store under {}", shared.display());
    assert!(!work.join(".heather").exists(), "the working directory got a store too");

    run(None);
    assert!(work.join(".heather/cache").is_dir());
    std::fs::remove_dir_all(&root).ok();
}

#[test]
fn check_fix_rewrites_target_only_and_rechecks() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("heather-check-fix-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let dep_src = "fn dep_add(a: Nat, b: Nat) → Nat { a }\nfn dep_nested() → Nat { dep_add(0)(1) }\n";
    let main_src = "\
import dep;
inductive Pair { Mk(Nat, Nat) }
fn first(p: Pair) → Nat { match p { Mk(x, unused) => x } }
fn call_nested() → Nat { dep_add(0)(1) }
theorem nested_rw(a: Nat, b: Nat, c: Nat, p: a = b, q: b = c): a = c {
    rewrite(p, rewrite(q, refl))
}
theorem via_j(a: Nat, b: Nat, h: a = b): Succ(a) = Succ(b) {
    j(sym(h), λ x _ => Succ(x) = Succ(b), refl)
}
";
    let dep_path = root.join("dep.hthr");
    let main_path = root.join("main.hthr");
    std::fs::write(&dep_path, dep_src).unwrap();
    std::fs::write(&main_path, main_src).unwrap();

    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args(["check", "--no-daemon", "--review", "--fix", "main.hthr"])
        .output()
        .expect("run heather check --fix");
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("fix: applied 4 fixes in 1 file (re-checked ok)"), "{stdout}");

    // Imported dependency must NEVER be rewritten by `--fix`.
    assert_eq!(std::fs::read_to_string(&dep_path).unwrap(), dep_src);
    let fixed = std::fs::read_to_string(&main_path).unwrap();
    assert!(fixed.contains("Mk(x, _) => x"), "{fixed}");
    assert!(fixed.contains("dep_add(0, 1)"), "{fixed}");
    assert!(fixed.contains("rewrite(p, q, refl)"), "{fixed}");
    assert!(fixed.contains("rewrite(h, refl)"), "{fixed}");

    // A second `--review` check on the rewritten target must be completely clean.
    let recheck = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args(["check", "--no-daemon", "--review", "main.hthr"])
        .output()
        .expect("re-check main.hthr");
    assert_eq!(recheck.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&recheck.stderr);
    assert!(!stderr.contains("main.hthr:"), "unexpected warnings after --fix:\n{stderr}");

    std::fs::remove_dir_all(&root).ok();
}

#[test]
fn check_fix_multipass_and_review_over_warm_cache() {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let root = std::env::temp_dir().join(format!("heather-check-fix-multi-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let cache_dir = root.join("cache");
    let src = "\
inductive Bit { B0, B1 }
theorem nested(b: Bit, x: Nat, y: Nat, z: Nat, p: x = y, q: y = z): x = z {
    (match b as λ _ => x = y → x = z {
        B0 => λ h => rewrite(h, j(sym(q), λ w _ => w = z, refl)),
        B1 => λ h => rewrite(h, j(sym(q), λ w _ => w = z, refl)),
    })(p)
}
";
    let file_path = root.join("nested.hthr");
    std::fs::write(&file_path, src).unwrap();

    // First warm the cache WITHOUT `--review`.
    let warm = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args(["check", "--no-daemon", "--cache", "--cache-dir", cache_dir.to_str().unwrap(), "nested.hthr"])
        .output()
        .expect("warm cache");
    assert_eq!(warm.status.code(), Some(0), "{}", String::from_utf8_lossy(&warm.stderr));

    // Now run `--cache --review --fix`: must bypass cached non-review replay on the target
    // and converge across multiple passes (convoy -> j-rewrite -> nested-rewrite).
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args([
            "check",
            "--no-daemon",
            "--cache",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            "--review",
            "--fix",
            "nested.hthr",
        ])
        .output()
        .expect("run --cache --review --fix");
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("across 3 passes (re-checked ok)"), "{stdout}");
    let fixed = std::fs::read_to_string(&file_path).unwrap();
    assert!(fixed.contains("match b {"), "{fixed}");
    assert!(fixed.contains("B0 => rewrite(p, q, refl),"), "{fixed}");
    assert!(fixed.contains("B1 => rewrite(p, q, refl),"), "{fixed}");

    std::fs::remove_dir_all(&root).ok();
}

// ---------------------------------------------------------------------------
// The formats (`docs/infrastructure/cli-design.md` §6.4, `src/report.rs`): the
// same run, printed three ways, with the same verdict and exit code.

/// Every line of a JSON-format run is one event of the `heather-events`
/// schema, on stdout.
fn events(out: &Output) -> Vec<String> {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<String> = stdout.lines().map(String::from).collect();
    for line in &lines {
        assert!(
            line.starts_with("{\"v\":1,\"event\":\"") && line.ends_with('}'),
            "not an event: {line}"
        );
    }
    lines
}

#[test]
fn a_json_run_is_a_stream_of_events_ending_in_its_exit_code() {
    // Served by this process, whatever daemon the suite runs: the end
    // event names which.
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures"))
        .args(["check", "--format", "json", "bad.hthr"])
        .env_remove("HEATHER_DAEMON_SOCKET")
        .env("HEATHER_NO_DAEMON", "1")
        .output()
        .expect("run heather");
    assert_eq!(out.status.code(), Some(1), "the format never changes the exit code");
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
    let events = events(&out);
    let diagnostics: Vec<&String> = events.iter().filter(|e| e.contains("\"event\":\"diagnostic\"")).collect();
    assert_eq!(diagnostics.len(), 3, "{events:#?}");
    for (d, code) in diagnostics.iter().zip(["conv/mismatch", "conv/mismatch", "elab/unsolved-goals"]) {
        assert!(d.contains(&format!("\"code\":\"{code}\"")), "{d}");
        assert!(d.contains("\"file\":\"bad.hthr\""), "{d}");
    }
    assert!(diagnostics[0].contains("\"line\":6,\"col\":5"), "{}", diagnostics[0]);
    // An unsolved goal comes with its goals as data.
    assert!(
        diagnostics[2].contains("\"goals\":[{\"decl\":\"open_goal\",\"name\":"),
        "{}",
        diagnostics[2]
    );
    let verdict = &events[events.len() - 2];
    assert!(verdict.contains("\"event\":\"verdict\",\"path\":\"bad.hthr\",\"status\":\"failed\""), "{verdict}");
    assert!(verdict.contains("\"errors\":3"), "{verdict}");
    assert_eq!(
        events.last().unwrap(),
        "{\"v\":1,\"event\":\"end\",\"status\":\"failed\",\"exit\":1,\"errors\":3,\"warnings\":0,\"hidden_warnings\":0,\"served_by\":\"process\",\"run\":null}",
        "the fixtures' workspace keeps no record (`[runs] keep = 0`), so the end names no run"
    );
    // Each diagnostic is numbered, says itself on one line, and names the
    // declaration it is inside: what `@failed` and `show run:…#d2` read.
    assert!(diagnostics[1].contains("\"id\":\"d2\""), "{}", diagnostics[1]);
    assert!(diagnostics[1].contains("\"summary\":\"the kernel rejected `unchecked`: a term's type does not convert to the type expected where it stands\""), "{}", diagnostics[1]);
    assert!(diagnostics[1].contains("\"module\":\"bad\",\"decl\":\"unchecked\""), "{}", diagnostics[1]);
}

#[test]
fn json_is_the_same_as_format_json() {
    let a = heather(&["check", "--json", "good.hthr"]);
    let b = heather(&["check", "--format=json", "good.hthr"]);
    assert_eq!(a.status.code(), Some(0));
    assert_eq!(a.stdout, b.stdout);
    let events = events(&a);
    assert!(
        events[0].contains("\"status\":\"ok\",\"headline\":\"ok\",\"line\":\"good.hthr: ok\""),
        "the record carries the ok line's words: {}",
        events[0]
    );
}

/// Short: one line per diagnostic and one per target, all on stdout, with
/// the position the human header gives.
#[test]
fn a_short_run_is_one_line_per_diagnostic_and_target() {
    let out = heather(&["check", "--format", "short", "bad.hthr"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 4, "{stdout}");
    assert!(lines[0].starts_with("bad.hthr:6:5: error[conv/mismatch]: the kernel rejected `broken`"), "{stdout}");
    // Each error line ends with its number, which `heather show run:last#d3`
    // prints in full.
    assert!(lines[0].ends_with(" (d1)"), "{stdout}");
    assert_eq!(
        lines[2],
        "bad.hthr:21:5: error[elab/unsolved-goals]: unsolved goals in `open_goal`: ?later : id_nat(n) = id_nat(n) (d3)"
    );
    assert_eq!(lines[3], "bad.hthr: FAILED — 3 errors");
    let warned = heather(&["check", "--format", "short", "warning.hthr"]);
    assert_eq!(warned.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&warned.stdout);
    assert!(stdout.contains(": warning[lint/"), "{stdout}");
    assert!(stdout.ends_with("warning.hthr: ok\n"), "{stdout}");
}

#[test]
fn a_load_failure_is_a_coded_diagnostic_in_every_format() {
    let out = heather(&["check", "--format", "json", "uses_shared.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    let events = events(&out);
    assert!(events[0].contains("\"code\":\"load/module-not-found\""), "{}", events[0]);
    assert!(events.last().unwrap().contains("\"exit\":2"));
    let human = heather(&["check", "uses_shared.hthr"]);
    let err = String::from_utf8_lossy(&human.stderr);
    assert!(err.starts_with("error[load/module-not-found]: cannot find module `shared`"), "{err}");
}

#[test]
fn an_unknown_format_is_refused() {
    let out = heather(&["check", "--format", "xml", "good.hthr"]);
    assert_eq!(out.status.code(), Some(2));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("`--format` takes `human`, `short` or `json`, not `xml`"), "{err}");
}

#[test]
fn package_roots_resolve_submodules_avoid_squatting_and_cache_cleanly() {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("heather-pkg-paths-{}-{nonce}", std::process::id()));
    let lib = root.join("lib");
    let group = lib.join("group");
    let pkg_dir = group.join("pkg");
    let deep_dir = pkg_dir.join("inner");
    let other_dir = lib.join("other");
    let cache_dir = root.join("cache");
    std::fs::create_dir_all(&deep_dir).unwrap();
    std::fs::create_dir_all(&other_dir).unwrap();

    // Package root `lib/group/pkg.hthr` beside `lib/group/pkg/`:
    // - `lib/group/pkg/sub.hthr` -> canonical `"pkg/sub"` (does NOT squat `"sub"`)
    // - `lib/group/pkg/inner/deep.hthr` -> canonical `"pkg/inner/deep"`
    // - `lib/other/sub.hthr` -> canonical `"sub"` (coexists cleanly with `pkg/sub`!)
    std::fs::write(
        group.join("pkg.hthr"),
        "export import pkg::sub;\nexport import pkg::inner::deep;\nfn root_val() -> Nat { 1 }\n",
    )
    .unwrap();
    std::fs::write(
        pkg_dir.join("sub.hthr"),
        "fn sub_val() -> Nat { 2 }\n",
    )
    .unwrap();
    std::fs::write(
        deep_dir.join("deep.hthr"),
        "import pkg::sub;\nfn deep_val() -> Nat { Succ(sub::sub_val()) }\n",
    )
    .unwrap();
    std::fs::write(
        other_dir.join("sub.hthr"),
        "fn top_sub() -> Nat { 9 }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import pkg;\nimport sub;\nimport pkg::sub as psub;\n\
         theorem t1(): root_val() = 1 { refl }\n\
         theorem t2(): psub::sub_val() = 2 { refl }\n\
         theorem t3(): deep_val() = 3 { refl }\n\
         theorem t4(): sub::top_sub() = 9 { refl }\n\
         theorem t5(): pkg::inner::deep::deep_val() = 3 { refl }\n",
    )
    .unwrap();

    // Cold check with cache + warm replay.
    for pass in ["cold", "warm"] {
        let out = Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args([
                "check",
                "--no-daemon",
                "-L",
                lib.to_str().unwrap(),
                "--cache",
                "--cache-dir",
                cache_dir.to_str().unwrap(),
                "client.hthr",
            ])
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(0),
            "{pass} failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // Checking a submodule directly uses the same canonical module name and
    // checks cleanly (and hits the warm cache from above).
    let direct = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args([
            "check",
            "--no-daemon",
            "-L",
            lib.to_str().unwrap(),
            "--cache",
            "--cache-dir",
            cache_dir.to_str().unwrap(),
            deep_dir.join("deep.hthr").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(
        direct.status.code(),
        Some(0),
        "direct submodule check failed:\n{}",
        String::from_utf8_lossy(&direct.stderr),
    );

    // `heather check <pkg_dir>` when `<pkg_dir>` holds a submodule sharing a
    // leaf stem with a top-level module must not shadow the top-level module.
    std::fs::write(
        pkg_dir.join("uses_both.hthr"),
        "import sub;\nimport super::sub as psub;\n\
         theorem both_top(): sub::top_sub() = 9 { refl }\n\
         theorem both_sib(): psub::sub_val() = 2 { refl }\n",
    )
    .unwrap();
    let check_pkg_dir = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args([
            "check",
            "--no-daemon",
            "-L",
            lib.to_str().unwrap(),
            pkg_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(
        check_pkg_dir.status.code(),
        Some(0),
        "check <pkg_dir> failed:\n{}",
        String::from_utf8_lossy(&check_pkg_dir.stderr),
    );

    // Writing a bare sibling import inside `pkg/` that has no top-level module
    // gets the helpful submodule diagnostic.
    std::fs::write(pkg_dir.join("bad.hthr"), "import deep;\nfn f() -> Nat { 0 }\n").unwrap();
    std::fs::write(pkg_dir.join("sib.hthr"), "fn s() -> Nat { 0 }\n").unwrap();
    std::fs::write(pkg_dir.join("bad_sib.hthr"), "import sib;\nfn f() -> Nat { 0 }\n").unwrap();
    let bad = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args([
            "check",
            "--no-daemon",
            "-L",
            lib.to_str().unwrap(),
            pkg_dir.join("bad_sib.hthr").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_ne!(bad.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("is a submodule of package `pkg`") && stderr.contains("import pkg::sib;"),
        "{stderr}"
    );

    // Written-path auto-loading of a submodule without any `import`.
    std::fs::write(
        root.join("written.hthr"),
        "theorem w(): pkg::inner::deep::deep_val() = 3 { refl }\n",
    )
    .unwrap();
    let written = Command::new(env!("CARGO_BIN_EXE_heather"))
        .current_dir(&root)
        .args(["check", "--no-daemon", "-L", lib.to_str().unwrap(), "written.hthr"])
        .output()
        .unwrap();
    assert_eq!(
        written.status.code(),
        Some(0),
        "written-path check failed:\n{}",
        String::from_utf8_lossy(&written.stderr),
    );

    std::fs::remove_dir_all(&root).ok();
}

/// `heather check --cache` skips tactic-only modules via a 192-byte header peek
/// on warm hits (including `--deny-axioms` and when only a downstream client is
/// edited), and materializes them on demand when the tactic importer itself
/// misses the cache (`issues/lazy-closure-module-loading.md`).
#[test]
fn check_skips_tactic_only_modules_on_warm_cache_and_materializes_on_edit() {
    let root = std::env::temp_dir().join(format!("heather-lazy-tactics-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let cache = root.join("cache");
    std::fs::create_dir_all(&root).unwrap();

    std::fs::write(root.join("t_dep.hthr"), "fn dep_val() -> Nat { 5 }\n").unwrap();
    std::fs::write(root.join("t_mid.hthr"), "import t_dep;\nfn mid_val() -> Nat { dep_val() }\n").unwrap();
    std::fs::write(
        root.join("user.hthr"),
        "import t_mid for tactics;\ntheorem one(): 1 = 1 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import user;\ntheorem use_one(): one() = one() { refl }\n",
    )
    .unwrap();

    let run = |extra: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
        cmd.current_dir(&root).args([
            "check",
            "--no-daemon",
            "--cache",
            "--cache-dir",
            cache.to_str().unwrap(),
        ]);
        cmd.args(extra).arg("client.hthr");
        cmd.output().expect("run heather")
    };

    // 1. Cold run checks all 4 modules.
    let cold = run(&[]);
    assert_eq!(cold.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&cold.stderr));
    let cold_out = String::from_utf8_lossy(&cold.stdout);
    assert!(!cold_out.contains("tactic-only skipped"), "{cold_out}");

    // 2. Warm run skips both `t_dep` and `t_mid`.
    let warm = run(&[]);
    assert_eq!(warm.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&warm.stderr));
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("2 semantic modules replayed") && warm_out.contains("(2 tactic-only skipped)"),
        "{warm_out}"
    );

    // 3. Warm `--deny-axioms` run also skips both tactic-only modules.
    let deny = run(&["--deny-axioms"]);
    assert_eq!(deny.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&deny.stderr));
    let deny_out = String::from_utf8_lossy(&deny.stdout);
    assert!(deny_out.contains("(2 tactic-only skipped)"), "{deny_out}");

    // 4. Editing `client.hthr` alone still hits `user.hthr` and keeps both
    //    tactic-only modules skipped.
    std::fs::write(
        root.join("client.hthr"),
        "import user;\ntheorem use_one(): one() = one() { refl }\ntheorem use_two(): 2 = 2 { refl }\n",
    )
    .unwrap();
    let client_edit = run(&[]);
    assert_eq!(
        client_edit.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&client_edit.stderr)
    );
    let client_edit_out = String::from_utf8_lossy(&client_edit.stdout);
    assert!(client_edit_out.contains("(2 tactic-only skipped)"), "{client_edit_out}");

    // 5. Editing `user.hthr` forces demand materialization of `t_dep` and `t_mid`.
    std::fs::write(
        root.join("user.hthr"),
        "import t_mid for tactics;\ntheorem one(): 1 = 1 { refl }\ntheorem extra(): 3 = 3 { refl }\n",
    )
    .unwrap();
    let user_edit = run(&[]);
    assert_eq!(
        user_edit.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&user_edit.stderr)
    );
    let user_edit_out = String::from_utf8_lossy(&user_edit.stdout);
    assert!(
        !user_edit_out.contains("tactic-only skipped")
            && user_edit_out.contains("1 declaration kernel-checked")
            && user_edit_out.contains("2 declarations replayed after an edit"),
        "{user_edit_out}"
    );

    // 5b. `--only user::extra` replays the import + `one` and elaborates only `extra`.
    let only = run(&["--only", "user::extra"]);
    assert_eq!(only.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&only.stderr));
    let only_out = String::from_utf8_lossy(&only.stdout);
    assert!(
        only_out.contains("1 declaration elaborated for --only, 2 replayed"),
        "{only_out}"
    );

    // 6. Warm again after `user.hthr` is cached: both tactic-only modules skipped again.
    let warm2 = run(&[]);
    assert_eq!(warm2.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&warm2.stderr));
    let warm2_out = String::from_utf8_lossy(&warm2.stdout);
    assert!(warm2_out.contains("(2 tactic-only skipped)"), "{warm2_out}");

    let _ = std::fs::remove_dir_all(&root);
}

/// CLI end-to-end check of `pkg module;`, `pkg`, and `priv` visibility across
/// `<pkg>.hthr` + `<pkg>/` with `--cache` warm replay (`issues/package-internal-visibility.md`).
#[test]
fn check_enforces_pkg_and_priv_visibility_across_package_boundary() {
    let root = std::env::temp_dir().join(format!("heather-pkg-vis-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lib = root.join("lib");
    let pkg_dir = lib.join("my_pkg");
    let cache = root.join("cache");
    std::fs::create_dir_all(&pkg_dir).unwrap();

    std::fs::write(
        pkg_dir.join("internal.hthr"),
        "pkg module;\npriv fn secret() -> Nat { 2 }\npkg fn step(n: Nat) -> Nat { Succ(n) }\nfn api(n: Nat) -> Nat { step(n) }\nfn use_secret() -> Nat { secret() }\n",
    )
    .unwrap();
    std::fs::write(
        lib.join("my_pkg.hthr"),
        "export import my_pkg::internal;\ntheorem root_ok(): step(3) = 4 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import my_pkg;\ntheorem ok(): api(3) = 4 { refl }\ntheorem ok2(): use_secret() = 2 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("bad_client.hthr"),
        "import my_pkg::internal;\nfn f() -> Nat { api(1) }\n",
    )
    .unwrap();

    let run = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args([
                "check",
                "--no-daemon",
                "--cache",
                "--cache-dir",
                cache.to_str().unwrap(),
                "-L",
                lib.to_str().unwrap(),
                file,
            ])
            .output()
            .expect("run heather")
    };

    // Cold and warm check of valid client succeed.
    let c1 = run("client.hthr");
    assert_eq!(c1.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&c1.stderr));
    let c2 = run("client.hthr");
    assert_eq!(c2.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&c2.stderr));

    // External client trying to import `pkg module;` submodule is refused even on warm cache.
    let bad = run("bad_client.hthr");
    assert_ne!(bad.status.code(), Some(0));
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(stderr.contains("`pkg`-private to package `my_pkg`"), "{stderr}");

    let _ = std::fs::remove_dir_all(&root);
}

/// CLI end-to-end check of `self::` / `super::` relative imports (including
/// multi-level `super::super::`, `import super;`, `export import self::…`,
/// `import super::… for tactics;`, and relative written paths) with `--cache`
/// cold→warm replay (`issues/package-relative-imports.md`).
#[test]
fn check_resolves_self_and_super_relative_imports_in_package_trees() {
    let root = std::env::temp_dir().join(format!("heather-rel-imp-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let lib = root.join("lib");
    let sub_dir = lib.join("my_pkg").join("k0");
    let deep_dir = sub_dir.join("conv");
    let cache = root.join("cache");
    std::fs::create_dir_all(&deep_dir).unwrap();

    // Package tree:
    //   lib/my_pkg.hthr                      -> "my_pkg"
    //   lib/my_pkg/tac.hthr                  -> "my_pkg/tac" (tactic-only dep)
    //   lib/my_pkg/k0.hthr                   -> "my_pkg/k0"
    //   lib/my_pkg/k0/shared.hthr            -> "my_pkg/k0/shared"
    //   lib/my_pkg/k0/conv.hthr              -> "my_pkg/k0/conv"
    //   lib/my_pkg/k0/conv/helpers.hthr      -> "my_pkg/k0/conv/helpers"
    //   lib/my_pkg/k0/conv/sound.hthr        -> "my_pkg/k0/conv/sound"
    std::fs::write(lib.join("my_pkg").join("tac.hthr"), "fn tac_val() -> Nat { 9 }\n").unwrap();
    std::fs::write(sub_dir.join("shared.hthr"), "fn shared_val() -> Nat { 2 }\n").unwrap();
    std::fs::write(deep_dir.join("helpers.hthr"), "pkg module;\nfn help_val() -> Nat { 5 }\n").unwrap();
    std::fs::write(
        deep_dir.join("sound.hthr"),
        "import super::helpers;\n\
         import super::super::shared;\n\
         import super::super::super::tac for tactics;\n\
         fn sound_val() -> Nat { help_val() }\n\
         theorem t_rel(): shared::shared_val() = 2 { refl }\n\
         theorem t_written(): super::helpers::help_val() = 5 { refl }\n\
         theorem t_self(): self::sound_val() = 5 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        sub_dir.join("conv.hthr"),
        "export import self::sound;\nfn conv_top() -> Nat { 7 }\n",
    )
    .unwrap();
    std::fs::write(
        deep_dir.join("child.hthr"),
        "import super;\ntheorem t_parent(): conv::conv_top() = 7 { refl }\n\
         theorem t_super_written(): super::conv_top() = 7 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        lib.join("my_pkg").join("k0.hthr"),
        "export import self::conv;\nexport import self::conv::child;\n",
    )
    .unwrap();
    std::fs::write(
        lib.join("my_pkg.hthr"),
        "export import self::k0;\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import my_pkg;\ntheorem ok(): sound_val() = 5 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("bad_super.hthr"),
        "import super;\nfn f() -> Nat { 0 }\n",
    )
    .unwrap();

    let run = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args([
                "check",
                "--no-daemon",
                "--cache",
                "--cache-dir",
                cache.to_str().unwrap(),
                "-L",
                lib.to_str().unwrap(),
                file,
            ])
            .output()
            .expect("run heather")
    };

    // Cold and warm check succeed, and warm skips `my_pkg/tac` (relative tactic-only import!).
    let c1 = run("client.hthr");
    assert_eq!(c1.status.code(), Some(0), "cold stderr: {}", String::from_utf8_lossy(&c1.stderr));
    let c2 = run("client.hthr");
    assert_eq!(c2.status.code(), Some(0), "warm stderr: {}", String::from_utf8_lossy(&c2.stderr));
    let warm_out = String::from_utf8_lossy(&c2.stdout);
    assert!(warm_out.contains("(1 tactic-only skipped)"), "{warm_out}");

    // `import super;` from a top-level file fails cleanly with `load/bad-module-name`.
    let bad = run("bad_super.hthr");
    assert_eq!(bad.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(stderr.contains("load/bad-module-name") && stderr.contains("cannot use `super`"), "{stderr}");

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn cyclic_modules_and_upside_down_files_check_and_declaration_cycles_fail() {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!("heather-stage1c-{nonce}"));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();

    // 1. Single acyclic file with upside-down forward references.
    std::fs::write(
        root.join("upside_down.hthr"),
        "theorem t(): use_box(MkBox(3)) = 3 { refl }\n\
         fn use_box(b: Box) -> Nat { b.get() }\n\
         fn Box::get(self b: Box) -> Nat { match b { MkBox(v) => v } }\n\
         inductive Box { MkBox(v: Nat) }\n",
    )
    .unwrap();

    // 2. Working 3-module cyclic SCC + downstream client.
    std::fs::write(
        root.join("m_nat.hthr"),
        "import m_list;\nimport m_algebra;\n\
         inductive MNat { MZero, MSucc(MNat) }\n\
         fn mnat_is_zero(n: MNat) -> Nat { match n { MZero => 1, MSucc(_) => 0 } }\n\
         instance MCmp<MNat> { is_base := mnat_is_zero }\n\
         theorem empty_is_zero(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("m_list.hthr"),
        "import m_nat;\nimport m_algebra;\n\
         inductive MList { MNil, MCons(MNat, MList) }\n\
         fn mlist_len(xs: MList) -> MNat { match xs { MNil => MZero, MCons(_, t) => MSucc(mlist_len(t)) } }\n\
         theorem check_from_list(): check_base<MNat>(MZero) = 1 { refl }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("m_algebra.hthr"),
        "import m_nat;\n\
         class MCmp<A> { is_base: A -> Nat }\n\
         fn check_base<A>(x: A, c: MCmp<A> := infer) -> Nat { c.is_base(x) }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("client.hthr"),
        "import m_nat;\nimport m_list;\n\
         theorem ok(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }\n",
    )
    .unwrap();

    // 3. True cross-file declaration cycle (`bad_a::f -> bad_b::g -> bad_a::f`).
    std::fs::write(
        root.join("bad_a.hthr"),
        "import bad_b;\nfn f(n: Nat) -> Nat { g(n) }\n",
    )
    .unwrap();
    std::fs::write(
        root.join("bad_b.hthr"),
        "import bad_a;\nfn g(n: Nat) -> Nat { f(n) }\n",
    )
    .unwrap();

    let run = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args(["check", "--no-daemon", file])
            .output()
            .expect("run heather")
    };

    let up = run("upside_down.hthr");
    assert_eq!(up.status.code(), Some(0), "upside_down stderr: {}", String::from_utf8_lossy(&up.stderr));
    assert_eq!(String::from_utf8_lossy(&up.stdout), "upside_down.hthr: ok\n");

    let cyc = run("client.hthr");
    assert_eq!(cyc.status.code(), Some(0), "client stderr: {}", String::from_utf8_lossy(&cyc.stderr));
    assert_eq!(String::from_utf8_lossy(&cyc.stdout), "client.hthr: ok\n");

    let bad = run("bad_a.hthr");
    assert_eq!(bad.status.code(), Some(1), "bad_a stdout: {}", String::from_utf8_lossy(&bad.stdout));
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(
        stderr.contains("cyclic dependency between declarations")
            && stderr.contains("`bad_a::f`")
            && stderr.contains("`bad_b::g`"),
        "expected cross-file declaration cycle diagnostic, got:\n{stderr}"
    );

    // 4. Persistent DeclRecord caching (`--cache`): cold -> warm exact SCC replay -> incremental single-theorem edit.
    let cache_dir = root.join("cache");
    let run_cached = |file: &str| {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root)
            .args([
                "check",
                "--no-daemon",
                "--cache",
                "--cache-dir",
                cache_dir.to_str().unwrap(),
                file,
            ])
            .output()
            .expect("run heather --cache")
    };
    let cold = run_cached("client.hthr");
    assert_eq!(cold.status.code(), Some(0), "cold stderr: {}", String::from_utf8_lossy(&cold.stderr));
    let warm = run_cached("client.hthr");
    assert_eq!(warm.status.code(), Some(0), "warm stderr: {}", String::from_utf8_lossy(&warm.stderr));
    let warm_out = String::from_utf8_lossy(&warm.stdout);
    assert!(
        warm_out.contains("0 declarations kernel-checked")
            && warm_out.contains("4 semantic modules replayed"),
        "expected all 4 modules (3 cyclic + client) to replay from DeclRecordCache, got: {warm_out}"
    );

    // Edit one theorem inside `m_nat.hthr`: unchanged declarations replay incrementally from DeclRecords.
    std::fs::write(
        root.join("m_nat.hthr"),
        "import m_list;\nimport m_algebra;\n\
         inductive MNat { MZero, MSucc(MNat) }\n\
         fn mnat_is_zero(n: MNat) -> Nat { match n { MZero => 1, MSucc(_) => 0 } }\n\
         instance MCmp<MNat> { is_base := mnat_is_zero }\n\
         theorem empty_is_zero(): mnat_is_zero(mlist_len(MNil)) = 1 { sym(refl) }\n",
    )
    .unwrap();
    let inc = run_cached("client.hthr");
    assert_eq!(inc.status.code(), Some(0), "inc stderr: {}", String::from_utf8_lossy(&inc.stderr));
    let inc_out = String::from_utf8_lossy(&inc.stdout);
    assert!(
        inc_out.contains("declarations replayed after an edit"),
        "expected incremental DeclRecord replay after editing 1 theorem, got: {inc_out}"
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn umbrella_miss_replays_transitive_bindings_and_publishes_in_canonical_order() {
    let root = cache_dir("ordinary-umbrella");
    std::fs::create_dir_all(&root).unwrap();
    let write = |name: &str, source: &str| std::fs::write(root.join(name), source).unwrap();
    let run = |workers: &str, extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root).env("HEATHER_MODULE_WORKERS", workers)
            .args(["check", "--no-daemon", "--cache-dir", "cache"]).args(extra)
            .arg("client.hthr").output().unwrap()
    };
    let ok = |out: Output| {
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    write("helpers.hthr", "fn unused() -> Nat { 11 } fn seed() -> Nat { 2 }");
    write("used.hthr", "import helpers; fn skip() -> Nat { 9 } fn get() -> Nat { Succ(seed()) }");
    write("other.hthr", "fn spare() -> Nat { 7 }");
    write("umbrella.hthr", "export import used; export other::{spare};");
    write("client.hthr", "import umbrella; fn old() -> Nat { 0 }");
    ok(run("1", &[]));
    for workers in ["1", "3"] {
        write("client.hthr", &format!("import umbrella; theorem test{workers}(): get() = 3 {{ refl }}"));
        let edited = ok(run(workers, &[]));
        assert!(edited.contains("(3 import bindings skipped)"), "{edited}");
        let warm = ok(run(workers, &[]));
        assert!(warm.contains("5 semantic modules replayed"), "{warm}");
        // A complete process world replays the image published from the compact one.
        ok(run(workers, &["--deny-axioms"]));
    }
    write("client.hthr", "import umbrella; theorem changed(): spare() = 7 { refl }");
    let switched = ok(run("1", &[]));
    assert!(switched.contains("(4 import bindings skipped)"), "{switched}");
    write("client.hthr", "import umbrella; theorem invalid(): get() = 7 { refl }");
    assert!(!run("3", &[]).status.success());
    write("helpers.hthr", "fn unused() -> Nat { 11 } fn seed() -> Nat { 6 }");
    ok(run("3", &[]));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn umbrella_miss_discovers_default_arguments_and_preserves_ambiguity() {
    let root = cache_dir("umbrella-default");
    std::fs::create_dir_all(&root).unwrap();
    let write = |name: &str, source: &str| std::fs::write(root.join(name), source).unwrap();
    write("left.hthr", "fn fallback() -> Nat { 5 } fn pick(n: Nat := fallback()) -> Nat { n } fn extra() -> Nat { 0 }");
    write("right.hthr", "fn fallback() -> Nat { 6 } fn other() -> Nat { 0 }");
    write("facade.hthr", "export import left; export import right;");
    let run = |source: &str| {
        write("client.hthr", source);
        Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root).args(["check", "--no-daemon", "--cache-dir", "cache", "client.hthr"])
            .output().unwrap()
    };
    assert!(run("import facade; fn x() -> Nat { 0 }").status.success());
    // The default expression is stored as syntax in left's declaration.
    // The importer never spells its name, and must use left's scope.
    let edited = run("import facade; theorem ok(): pick() = 5 { refl }");
    assert!(edited.status.success(), "{}", String::from_utf8_lossy(&edited.stderr));
    let line = String::from_utf8_lossy(&edited.stdout);
    assert!(line.contains("import bindings skipped"), "{line}");
    let ambiguous = run("import facade; fn wrong() -> Nat { fallback() }");
    assert!(!ambiguous.status.success());
    let err = String::from_utf8_lossy(&ambiguous.stderr);
    assert!(err.contains("unbound name `fallback`"), "{err}");
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn umbrella_replay_keeps_an_unnamed_instance_from_an_unlisted_import() {
    let root = cache_dir("umbrella-instance");
    std::fs::create_dir_all(&root).unwrap();
    let write = |name: &str, source: &str| std::fs::write(root.join(name), source).unwrap();
    write("mag.hthr", "class Mag<A> { op: A -> A -> A }
        fn combine<A> requires m: Mag<A> (x: A, y: A) -> A { m.op(x, y) }");
    write("mag_nat.hthr", "import mag; fn spare() -> Nat { 0 }
        instance Mag<Nat> { fn op(x: Nat, y: Nat) -> Nat { y } }");
    write("facade.hthr", "export import mag; import mag_nat;");
    let check = |source: &str| {
        write("client.hthr", source);
        let output = Command::new(env!("CARGO_BIN_EXE_heather"))
            .current_dir(&root).args(["check", "--no-daemon", "--cache-dir", "cache", "client.hthr"])
            .output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8(output.stdout).unwrap()
    };
    check("import facade; fn x() -> Nat { 0 }");
    let edited = check("import facade; theorem ok(): combine(2, 3) = 3 { refl }");
    assert!(edited.contains("(1 import binding skipped)"), "{edited}");
    std::fs::remove_dir_all(root).unwrap();
}
