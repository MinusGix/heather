//! End-to-end tests for standalone projects (`heather.toml`, `heather-toolchain`,
//! `heather new`, `heather init`, `heather verify`, project-aware `check`,
//! `build`, `run`, `env`, unified cache, and axiom surfacing).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn heather_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_heather"))
}

fn repo_lib_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib")
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("heather-proj-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_heather(cwd: &Path, xdg: &Path, args: &[&str]) -> Output {
    Command::new(heather_bin())
        .current_dir(cwd)
        .env("HEATHER_LIB_DIR", repo_lib_dir())
        .env("HEATHER_NO_DAEMON", "1")
        .env("XDG_CACHE_HOME", xdg)
        .env_remove("HEATHER_CACHE_DIR")
        .args(args)
        .output()
        .expect("run heather")
}

fn text(out: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn new_init_and_env_outside_repo() {
    let base = temp_dir("new-init-env");
    let xdg = base.join("xdg");

    // 1. Default hybrid project creation.
    let out = run_heather(&base, &xdg, &["new", "hello"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("hello");
    assert!(proj.join("heather.toml").is_file());
    assert!(proj.join("src/main.hthr").is_file());
    assert!(proj.join(".gitignore").is_file());

    // 2. `heather env` shows project, matching toolchain pin, HEATHER_LIB_DIR, and XDG cache.
    let env_out = run_heather(&proj, &xdg, &["env"]);
    assert!(env_out.status.success(), "{}", text(&env_out));
    let stdout = String::from_utf8_lossy(&env_out.stdout);
    assert!(stdout.contains("project") && stdout.contains("hello"), "{stdout}");
    assert!(stdout.contains("toolchain-pin") && stdout.contains("ok (running"), "{stdout}");
    assert!(stdout.contains("lib-root") && stdout.contains("HEATHER_LIB_DIR"), "{stdout}");
    assert!(stdout.contains("cache-dir") && stdout.contains("XDG_CACHE_HOME"), "{stdout}");

    // 3. `heather new` refuses non-empty directory; `heather init` refuses existing heather.toml.
    let dup_new = run_heather(&base, &xdg, &["new", "hello"]);
    assert_eq!(dup_new.status.code(), Some(2), "{}", text(&dup_new));
    let dup_init = run_heather(&proj, &xdg, &["init"]);
    assert_eq!(dup_init.status.code(), Some(2), "{}", text(&dup_init));

    // 4. `heather init --math` initializes an empty directory.
    let math_dir = base.join("my-math");
    std::fs::create_dir_all(&math_dir).unwrap();
    let init_out = run_heather(&math_dir, &xdg, &["init", "--math"]);
    assert!(init_out.status.success(), "{}", text(&init_out));
    assert!(math_dir.join("heather.toml").is_file());
    assert!(math_dir.join("src/my_math.hthr").is_file());

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn toolchain_pin_checks_and_override() {
    let base = temp_dir("toolchain-pin");
    let xdg = base.join("xdg");
    let out = run_heather(&base, &xdg, &["new", "pinned"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("pinned");

    // Conflicting `heather-toolchain` fails loudly.
    std::fs::write(proj.join("heather-toolchain"), "9.9.9\n").unwrap();
    let conflict = run_heather(&proj, &xdg, &["check", "--limits", "dev"]);
    assert_eq!(conflict.status.code(), Some(2), "{}", text(&conflict));
    assert!(String::from_utf8_lossy(&conflict.stderr).contains("cli/toolchain-mismatch"), "{}", text(&conflict));

    // Matching `heather-toolchain` clears the conflict.
    let cur = env!("CARGO_PKG_VERSION");
    std::fs::write(proj.join("heather-toolchain"), format!("{cur}\n")).unwrap();
    let env_ok = run_heather(&proj, &xdg, &["env"]);
    assert!(env_ok.status.success(), "{}", text(&env_ok));
    assert!(String::from_utf8_lossy(&env_ok.stdout).contains("ok (running"), "{}", text(&env_ok));

    // Mismatched range fails unless `--ignore-toolchain` is passed.
    std::fs::remove_file(proj.join("heather-toolchain")).unwrap();
    std::fs::write(
        proj.join("heather.toml"),
        "[package]\nname = \"pinned\"\nversion = \"0.1.0\"\nheather = \"^9.0.0\"\n",
    )
    .unwrap();
    // Write a small pure-math file first so this pin test doesn't cold-check
    // all of `lib/lang/ownership/owned.hthr`.
    std::fs::write(
        proj.join("src/main.hthr"),
        "import nat;\ntheorem t(): 1 + 1 = 2 { refl }\n",
    )
    .unwrap();
    let mismatch = run_heather(&proj, &xdg, &["check", "--limits", "dev"]);
    assert_eq!(mismatch.status.code(), Some(2), "{}", text(&mismatch));
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("cli/toolchain-mismatch"), "{}", text(&mismatch));

    let ignored = run_heather(&proj, &xdg, &["--ignore-toolchain", "check", "--limits", "dev"]);
    assert!(ignored.status.success(), "{}", text(&ignored));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn hybrid_project_checks_verifies_and_survives_deleting_main() {
    let base = temp_dir("hybrid-workflow");
    let xdg = base.join("xdg");
    let out = run_heather(&base, &xdg, &["new", "app"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("app");

    // Verify `heather.toml` declares the optional `main` target and starter source exists.
    let manifest = std::fs::read_to_string(proj.join("heather.toml")).unwrap();
    assert!(manifest.contains("[targets.main]"), "{manifest}");
    assert!(manifest.contains("optional = true"), "{manifest}");
    assert!(std::fs::read_to_string(proj.join("src/main.hthr")).unwrap().contains("owned fn main"));

    // Deleting `owned fn main` keeps `heather check`, `heather verify`, and
    // default `heather build` green because `[targets.main]` has `optional = true`.
    std::fs::write(
        proj.join("src/main.hthr"),
        "import nat;\ntheorem add_zero(n: Nat): n + 0 = n { refl }\n",
    )
    .unwrap();
    let chk_after = run_heather(&proj, &xdg, &["check", "--limits", "dev"]);
    assert!(chk_after.status.success(), "{}", text(&chk_after));
    let ver_after = run_heather(&proj, &xdg, &["verify", "--limits", "dev"]);
    assert!(ver_after.status.success(), "{}", text(&ver_after));
    let bld_after = run_heather(&proj, &xdg, &["build", "--limits", "dev"]);
    assert!(bld_after.status.success(), "{}", text(&bld_after));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn math_template_checks_outside_repo() {
    let base = temp_dir("math-workflow");
    let xdg = base.join("xdg");
    let out = run_heather(&base, &xdg, &["new", "proofs", "--math"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("proofs");

    let chk = run_heather(&proj, &xdg, &["check", "--limits", "dev"]);
    assert!(chk.status.success(), "{}", text(&chk));
    let ver = run_heather(&proj, &xdg, &["verify", "--limits", "dev"]);
    assert!(ver.status.success(), "{}", text(&ver));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn project_check_caches_by_default_while_verify_is_uncached_and_both_show_axioms() {
    let base = temp_dir("cache-and-axioms");
    let xdg = base.join("xdg");
    let out = run_heather(&base, &xdg, &["new", "axproj"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("axproj");

    std::fs::write(
        proj.join("src/main.hthr"),
        "import nat;\naxiom seed(): Nat;\ntheorem uses_seed(): Nat { seed() }\n",
    )
    .unwrap();

    // `heather check` defaults to unified cache (`ok (cache)`) and prints axioms
    // on both cold and warm runs.
    let chk = run_heather(&proj, &xdg, &["check", "--limits", "dev"]);
    assert!(chk.status.success(), "{}", text(&chk));
    let chk_out = String::from_utf8_lossy(&chk.stdout);
    assert!(chk_out.contains("ok (cache)"), "{chk_out}");
    assert!(chk_out.contains("uses axiom"), "{chk_out}");
    assert!(chk_out.contains("main::seed"), "{chk_out}");
    assert!(xdg.join("heather").is_dir(), "expected unified cache under {}", xdg.display());

    let chk_warm = run_heather(&proj, &xdg, &["check", "--limits", "dev"]);
    assert!(chk_warm.status.success(), "{}", text(&chk_warm));
    let chk_warm_out = String::from_utf8_lossy(&chk_warm.stdout);
    assert!(chk_warm_out.contains("ok (cache)"), "{chk_warm_out}");
    assert!(chk_warm_out.contains("uses axiom"), "{chk_warm_out}");
    assert!(chk_warm_out.contains("main::seed"), "{chk_warm_out}");

    // `heather verify` is always uncached (no `(cache)` qualifier) and still prints axioms.
    let ver = run_heather(&proj, &xdg, &["verify", "--limits", "dev"]);
    assert!(ver.status.success(), "{}", text(&ver));
    let ver_out = String::from_utf8_lossy(&ver.stdout);
    assert!(!ver_out.contains("(cache)"), "{ver_out}");
    assert!(ver_out.contains("uses axiom"), "{ver_out}");
    assert!(ver_out.contains("main::seed"), "{ver_out}");

    // JSON output includes `"axioms":["main::seed"]`.
    let ver_json = run_heather(&proj, &xdg, &["verify", "--limits", "dev", "--format", "json"]);
    assert!(ver_json.status.success(), "{}", text(&ver_json));
    let json_out = String::from_utf8_lossy(&ver_json.stdout);
    assert!(json_out.contains("\"axioms\":[\"main::seed\"]"), "{json_out}");

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn cache_status_prune_and_project_test_command() {
    let base = temp_dir("cache-and-test");
    let xdg = base.join("xdg");
    let out = run_heather(&base, &xdg, &["new", "tproj"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("tproj");

    // `heather test` without `tests/` exits cleanly with a message.
    let no_tests = run_heather(&proj, &xdg, &["test", "--limits", "dev"]);
    assert!(no_tests.status.success(), "{}", text(&no_tests));
    assert!(String::from_utf8_lossy(&no_tests.stdout).contains("no `tests/` directory"), "{}", text(&no_tests));

    // Create `tests/basic.hthr` and run `heather test`.
    std::fs::create_dir_all(proj.join("tests")).unwrap();
    std::fs::write(
        proj.join("tests/basic.hthr"),
        "import nat;\ntheorem ok_t(): 1 + 1 = 2 { refl }\n",
    )
    .unwrap();
    let t_out = run_heather(&proj, &xdg, &["test", "--limits", "dev"]);
    assert!(t_out.status.success(), "{}", text(&t_out));

    // `heather cache status` (default, subcommand, JSON) and `prune --dry-run`.
    let st = run_heather(&proj, &xdg, &["cache"]);
    assert!(st.status.success(), "{}", text(&st));
    assert!(String::from_utf8_lossy(&st.stdout).contains("cache-dir"), "{}", text(&st));

    let st_json = run_heather(&proj, &xdg, &["cache", "status", "--json"]);
    assert!(st_json.status.success(), "{}", text(&st_json));
    assert!(String::from_utf8_lossy(&st_json.stdout).contains("\"writable_dir\""), "{}", text(&st_json));

    let pr = run_heather(&proj, &xdg, &["cache", "prune", "--dry-run"]);
    assert!(pr.status.success(), "{}", text(&pr));
    assert!(String::from_utf8_lossy(&pr.stdout).contains("cache prune"), "{}", text(&pr));

    let _ = std::fs::remove_dir_all(&base);
}
