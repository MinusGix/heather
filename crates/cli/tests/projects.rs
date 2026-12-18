//! End-to-end tests for standalone projects (`heather.toml`, `heather-toolchain`,
//! `heather new`, `heather init`, `heather verify`, project-aware `check`,
//! `build`, `run`, `env`).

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

fn run_heather(cwd: &Path, args: &[&str]) -> Output {
    Command::new(heather_bin())
        .current_dir(cwd)
        .env("HEATHER_LIB_DIR", repo_lib_dir())
        .env("HEATHER_NO_DAEMON", "1")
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

    // 1. Default hybrid project creation.
    let out = run_heather(&base, &["new", "hello"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("hello");
    assert!(proj.join("heather.toml").is_file());
    assert!(proj.join("src/main.hthr").is_file());
    assert!(proj.join(".gitignore").is_file());

    // 2. `heather env` shows project, matching toolchain pin, and HEATHER_LIB_DIR.
    let env_out = run_heather(&proj, &["env"]);
    assert!(env_out.status.success(), "{}", text(&env_out));
    let stdout = String::from_utf8_lossy(&env_out.stdout);
    assert!(stdout.contains("project") && stdout.contains("hello"), "{stdout}");
    assert!(stdout.contains("toolchain-pin") && stdout.contains("ok (running"), "{stdout}");
    assert!(stdout.contains("lib-root") && stdout.contains("HEATHER_LIB_DIR"), "{stdout}");

    // 3. `heather new` refuses non-empty directory; `heather init` refuses existing heather.toml.
    let dup_new = run_heather(&base, &["new", "hello"]);
    assert_eq!(dup_new.status.code(), Some(2), "{}", text(&dup_new));
    let dup_init = run_heather(&proj, &["init"]);
    assert_eq!(dup_init.status.code(), Some(2), "{}", text(&dup_init));

    // 4. `heather init --math` initializes an empty directory.
    let math_dir = base.join("my-math");
    std::fs::create_dir_all(&math_dir).unwrap();
    let init_out = run_heather(&math_dir, &["init", "--math"]);
    assert!(init_out.status.success(), "{}", text(&init_out));
    assert!(math_dir.join("heather.toml").is_file());
    assert!(math_dir.join("src/my_math.hthr").is_file());

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn toolchain_pin_checks_and_override() {
    let base = temp_dir("toolchain-pin");
    let out = run_heather(&base, &["new", "pinned"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("pinned");

    // Conflicting `heather-toolchain` fails loudly.
    std::fs::write(proj.join("heather-toolchain"), "9.9.9\n").unwrap();
    let conflict = run_heather(&proj, &["check", "--limits", "dev"]);
    assert_eq!(conflict.status.code(), Some(2), "{}", text(&conflict));
    assert!(String::from_utf8_lossy(&conflict.stderr).contains("cli/toolchain-mismatch"), "{}", text(&conflict));

    // Matching `heather-toolchain` clears the conflict.
    let cur = env!("CARGO_PKG_VERSION");
    std::fs::write(proj.join("heather-toolchain"), format!("{cur}\n")).unwrap();
    let env_ok = run_heather(&proj, &["env"]);
    assert!(env_ok.status.success(), "{}", text(&env_ok));
    assert!(String::from_utf8_lossy(&env_ok.stdout).contains("ok (running"), "{}", text(&env_ok));

    // Mismatched range fails unless `--ignore-toolchain` is passed.
    std::fs::remove_file(proj.join("heather-toolchain")).unwrap();
    std::fs::write(
        proj.join("heather.toml"),
        "[package]\nname = \"pinned\"\nversion = \"0.1.0\"\nheather = \"^9.0.0\"\n",
    )
    .unwrap();
    let mismatch = run_heather(&proj, &["check", "--limits", "dev"]);
    assert_eq!(mismatch.status.code(), Some(2), "{}", text(&mismatch));
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("cli/toolchain-mismatch"), "{}", text(&mismatch));

    // Write a small pure-math file first so this pin test doesn't cold-check
    // all of `lib/lang/ownership/owned.hthr`.
    std::fs::write(
        proj.join("src/main.hthr"),
        "import nat;\ntheorem t(): 1 + 1 = 2 { refl }\n",
    )
    .unwrap();
    let mismatch2 = run_heather(&proj, &["check", "--limits", "dev"]);
    assert_eq!(mismatch2.status.code(), Some(2), "{}", text(&mismatch2));
    let ignored2 = run_heather(&proj, &["--ignore-toolchain", "check", "--limits", "dev"]);
    assert!(ignored2.status.success(), "{}", text(&ignored2));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn hybrid_project_checks_verifies_and_survives_deleting_main() {
    let base = temp_dir("hybrid-workflow");
    let out = run_heather(&base, &["new", "app"]);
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
    let chk_after = run_heather(&proj, &["check", "--limits", "dev"]);
    assert!(chk_after.status.success(), "{}", text(&chk_after));
    let ver_after = run_heather(&proj, &["verify", "--limits", "dev"]);
    assert!(ver_after.status.success(), "{}", text(&ver_after));
    let bld_after = run_heather(&proj, &["build", "--limits", "dev"]);
    assert!(bld_after.status.success(), "{}", text(&bld_after));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn math_template_checks_outside_repo() {
    let base = temp_dir("math-workflow");
    let out = run_heather(&base, &["new", "proofs", "--math"]);
    assert!(out.status.success(), "{}", text(&out));
    let proj = base.join("proofs");

    let chk = run_heather(&proj, &["check", "--limits", "dev"]);
    assert!(chk.status.success(), "{}", text(&chk));
    let ver = run_heather(&proj, &["verify", "--limits", "dev"]);
    assert!(ver.status.success(), "{}", text(&ver));

    let _ = std::fs::remove_dir_all(&base);
}
