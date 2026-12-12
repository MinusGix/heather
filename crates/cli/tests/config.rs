//! `.heather/config.toml`, `-P`, `-Z`, `--trace` and `heather env`
//! (docs/infrastructure/cli-design.md §4.3, §5): a workspace's settings
//! reach a run and say where they came from, a profile is its flags, and a
//! switch that selects what a run means is named beside its verdict.
//!
//! Every workspace here is a temporary directory outside the checkout, so
//! the checkout's own `.heather/config.toml` is not above it.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A fresh directory under the system's temporary one.
fn scratch(tag: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = std::env::temp_dir().join(format!("heather-config-{tag}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, text: &str) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

/// `heather <args>` in `dir`, with none of the variables these tests are
/// about inherited from the runner (which sets `HEATHER_LIMITS=off`).
fn heather_in(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(dir).args(args);
    for var in [
        "HEATHER_LIMITS", "HEATHER_LIMITS_INHERITED", "HEATHER_KERNEL_WORKERS", "HEATHER_LEXER", "HEATHER_READS",
        "HEATHER_TRACE", "HEATHER_READ_TRACE", "HEATHER_DAEMON_SOCKET", "HEATHER_SUITE_DAEMON_SOCKET",
    ] {
        cmd.env_remove(var);
    }
    // No resident daemon: these runs are about this process's settings.
    cmd.env("HEATHER_NO_DAEMON", "1");
    // A home of the test's own, so a user's `~/.heather/config.toml` is not read.
    cmd.env("HOME", dir.join(".home"));
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run heather")
}

fn text(out: &Output) -> (String, String) {
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// The `value` and `source` of `heather env --json`'s row `name`.
fn env_row(json: &str, name: &str) -> Option<(String, String)> {
    let key = format!("{{\"name\":\"{name}\",\"value\":\"");
    let at = json.find(&key)? + key.len();
    let rest = &json[at..];
    let value_end = rest.find('"')?;
    let value = rest[..value_end].to_string();
    let source_key = "\"source\":\"";
    let s = rest.find(source_key)? + source_key.len();
    let source_end = rest[s..].find('"')?;
    Some((value, rest[s..s + source_end].to_string()))
}

const GOOD: &str = "fn double(n: Nat) -> Nat {\n    match n {\n        Zero => Zero,\n        Succ(m) => Succ(Succ(double(m))),\n    }\n}\n";

#[test]
fn a_workspace_gives_its_search_path_from_any_directory_below_it() {
    let ws = scratch("search");
    write(&ws.join(".heather/config.toml"), "[paths]\nsearch = [\"mods\"]\n");
    write(&ws.join("mods/helper.hthr"), GOOD);
    write(&ws.join("app/deep/main.hthr"), &format!("import helper;\n{}", GOOD.replace("double", "twice")));
    let out = heather_in(&ws.join("app/deep"), &["check", "main.hthr"], &[]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "stdout: {stdout}\nstderr: {stderr}");
    assert!(stdout.contains("main.hthr: ok"), "{stdout}");

    // Outside the workspace the same file finds no `helper`.
    let outside = scratch("search-outside");
    write(&outside.join("main.hthr"), &format!("import helper;\n{}", GOOD.replace("double", "twice")));
    let out = heather_in(&outside, &["check", "main.hthr"], &[]);
    assert_ne!(out.status.code(), Some(0), "{:?}", text(&out));

    let out = heather_in(&ws.join("app/deep"), &["env", "--json"], &[]);
    let (stdout, _) = text(&out);
    let (value, source) = env_row(&stdout, "search-path").expect("a search-path row");
    assert_eq!(value, ws.join("mods").display().to_string());
    assert!(source.ends_with(".heather/config.toml [paths]"), "{source}");
    assert_eq!(env_row(&stdout, "workspace").unwrap().0, ws.display().to_string());
}

#[test]
fn the_workspace_limits_are_a_default_that_the_flag_and_the_variable_beat() {
    let ws = scratch("limits");
    write(&ws.join(".heather/config.toml"), "[defaults]\nlimits = \"memory=7G,cpu=600\"\nkernel-workers = 3\n");
    let row = |env: &[(&str, &str)]| {
        let out = heather_in(&ws, &["env", "--json"], env);
        assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
        env_row(&text(&out).0, "limits").expect("a limits row")
    };
    let (value, source) = row(&[]);
    assert_eq!(value, "memory=7G,cpu=600");
    assert!(source.contains(".heather/config.toml [defaults]"), "{source}");
    assert_eq!(row(&[("HEATHER_LIMITS", "off")]), ("off".to_string(), "HEATHER_LIMITS".to_string()));
    // A process a railed `heather` started takes its parent's limits, not
    // the default again; the marker names the parent, so this process
    // (another pid) reads it as inherited.
    assert_eq!(row(&[("HEATHER_LIMITS_INHERITED", "1")]).1, "inherited from the heather that started this one (HEATHER_LIMITS_INHERITED)");

    let out = heather_in(&ws, &["env", "--json"], &[]);
    assert_eq!(env_row(&text(&out).0, "kernel-workers").unwrap().0, "3");
    let out = heather_in(&ws, &["env", "--json"], &[("HEATHER_KERNEL_WORKERS", "5")]);
    assert_eq!(env_row(&text(&out).0, "kernel-workers").unwrap(), ("5".into(), "HEATHER_KERNEL_WORKERS".into()));
}

#[test]
fn a_bad_file_refuses_every_command_with_its_line() {
    let ws = scratch("bad");
    write(&ws.join(".heather/config.toml"), "[defaults]\nlimits = \"dev\"\ncache = true\n");
    for args in [&["env"][..], &["check", "x.hthr"], &["fmt", "--check", "x.hthr"]] {
        let out = heather_in(&ws, args, &[]);
        let (_, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stderr}");
        assert!(stderr.contains("error[cli/bad-config]"), "{args:?}: {stderr}");
        assert!(stderr.contains(".heather/config.toml:3: `cache` changes what a verdict means"), "{args:?}: {stderr}");
        assert!(stderr.contains("`--cache` (or `-P cached`)"), "{stderr}");
    }
    write(&ws.join(".heather/config.toml"), "[defaults]\nkernel-worker = 2\n");
    let (_, stderr) = text(&heather_in(&ws, &["env"], &[]));
    assert!(stderr.contains("did you mean `kernel-workers`?"), "{stderr}");
}

#[test]
fn profiles_are_their_flags() {
    let ws = scratch("profiles");
    write(&ws.join(".heather/config.toml"), "[profile.agent]\nformat = \"json\"\n");
    write(&ws.join("good.hthr"), GOOD);
    let cache = ws.join("store");
    let cache = cache.to_str().unwrap();

    // `-P cached` is `--cache`: the verdict says so.
    let out = heather_in(&ws, &["check", "-P", "cached", "good.hthr"], &[("HEATHER_CACHE_DIR", cache)]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stdout.contains("good.hthr: ok (cache)"), "{stdout}");

    // A workspace profile, before the command or after it; a flag after it wins.
    for args in [&["-P", "agent", "check", "good.hthr"][..], &["check", "-Pagent", "good.hthr"]] {
        let (stdout, _) = text(&heather_in(&ws, args, &[]));
        assert!(stdout.starts_with("{\"v\":1,"), "{args:?}: {stdout}");
    }
    let (stdout, _) = text(&heather_in(&ws, &["check", "-P", "agent", "--format", "human", "good.hthr"], &[]));
    assert_eq!(stdout.trim(), "good.hthr: ok");

    let out = heather_in(&ws, &["check", "-P", "agnet", "good.hthr"], &[]);
    let (_, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr.contains("error[cli/unknown-profile]: no profile `agnet`"), "{stderr}");
    assert!(stderr.contains("did you mean `-P agent`?"), "{stderr}");
    let (_, stderr) = text(&heather_in(&ws, &["fmt", "-P", "inner", "--check", "good.hthr"], &[]));
    assert!(stderr.contains("profile `inner` sets `--cache`, which `heather fmt` does not take"), "{stderr}");
}

#[test]
fn a_switch_is_named_beside_the_verdict_with_its_source() {
    let ws = scratch("z");
    write(&ws.join("good.hthr"), GOOD);
    let out = heather_in(&ws, &["check", "-Z", "reads=kernel", "good.hthr"], &[]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert_eq!(stdout.trim(), "good.hthr: ok", "stdout keeps its shape");
    assert!(stderr.contains("note: this run was under -Z reads=kernel"), "{stderr}");

    let out = heather_in(&ws, &["check", "--json", "good.hthr"], &[("HEATHER_READS", "kernel")]);
    let (stdout, _) = text(&out);
    assert!(stdout.contains("\"z\":[{\"name\":\"reads\",\"value\":\"kernel\",\"from\":\"HEATHER_READS\"}]"), "{stdout}");

    let (stdout, _) = text(&heather_in(&ws, &["check", "--json", "good.hthr"], &[]));
    assert!(stdout.contains("\"z\":[]"), "{stdout}");

    for (args, want) in [
        (&["check", "-Z", "reads=fast", "good.hthr"][..], "`-Z reads` is `reads=kernel`, `reads=check`"),
        (&["check", "-Z", "lexr=linked", "good.hthr"], "did you mean `-Z lexer`?"),
        (&["check", "--trace", "red", "good.hthr"], "did you mean `--trace read`?"),
    ] {
        let out = heather_in(&ws, args, &[]);
        let (_, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(stderr.contains("error[cli/unknown-switch]") && stderr.contains(want), "{args:?}: {stderr}");
    }
    let out = heather_in(&ws, &["env"], &[("HEATHER_TRACE", "nope")]);
    assert!(text(&out).1.contains("HEATHER_TRACE: no trace `nope`"), "{:?}", text(&out));

    // `heather env` lists both, with their sources.
    let out = heather_in(&ws, &["-Z", "lexer=rust", "--trace", "read", "env", "--json"], &[]);
    let (stdout, _) = text(&out);
    assert_eq!(env_row(&stdout, "-Z lexer"), Some(("rust".into(), "-Z".into())));
    assert_eq!(env_row(&stdout, "trace read"), Some(("1".into(), "HEATHER_READ_TRACE".into())));
}

#[test]
fn the_user_file_sets_presentation_only() {
    let dir = scratch("user");
    write(&dir.join(".home/.heather/config.toml"), "[defaults]\nformat = \"short\"\n");
    let project = dir.join(".home/project");
    std::fs::create_dir_all(&project).unwrap();
    let out = heather_in(&project, &["env", "--json"], &[("HOME", dir.join(".home").to_str().unwrap())]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    let (value, source) = env_row(&stdout, "format").unwrap();
    assert_eq!(value, "short");
    assert!(source.ends_with(".home/.heather/config.toml [defaults]"), "{source}");
    // It is not a workspace for directories under the home.
    assert_eq!(env_row(&stdout, "workspace").unwrap().0, "none");

    write(&dir.join(".home/.heather/config.toml"), "[defaults]\nlimits = \"off\"\n");
    let (_, stderr) = text(&heather_in(&dir, &["env"], &[]));
    assert!(stderr.contains("error[cli/bad-config]") && stderr.contains("presentation only"), "{stderr}");
}
