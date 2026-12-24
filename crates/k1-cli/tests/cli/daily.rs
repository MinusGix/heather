use super::{DATA, Project, binary, run};
use std::{fs, process::Command};

#[test]
fn cached_opaque_cutoff() {
    let p = Project::new("cutoff");
    let base = p.put(
        "base.hthr",
        "fn step(x: Nat) -> Nat { x } theorem witness(): 1 == 1 = Refl(1);",
    );
    let app = p.put("src/app.hthr", "import base; fn one -> Nat { step(1) }");
    let root = p.0.to_str().unwrap();
    let cache = p.0.join("cache");
    let check = |hits, misses| {
        let json = run(
            &[
                "check",
                "--json",
                &app,
                "--root",
                root,
                "--cache",
                cache.to_str().unwrap(),
            ],
            true,
        );
        assert_eq!(json.lines().count(), 1);
        assert!(json.starts_with(&format!(r#"{{"checked_decls":3,"files":2,"cache_hits":{hits},"cache_misses":{misses},"axioms":0,"elapsed_ms":"#)),"{json}");
        assert!(json.trim().ends_with('}'));
    };
    check(0, 2);
    check(2, 0);
    fs::write(
        base,
        "fn step(x: Nat) -> Nat { x } theorem witness(): 1 == 1 = Refl(step(1));",
    )
    .unwrap();
    check(1, 1);
    check(2, 0);
}

/// The kernel checks what `generate` makes, so it assumes nothing.
#[test]
fn a_generated_proof_is_no_axiom() {
    let p = Project::new("generated");
    let source = "inductive Color { Red, Blue } namespace N { struct P { x: Nat } generate ext(P); } generate decidable_eq(Color);";
    let file = p.put("color.hthr", source);
    let (root, cache) = (p.0.to_str().unwrap().to_owned(), p.0.join("cache"));
    for _ in 0..2 {
        let said = run(&["check", "--deny-axioms", "--root", &root, "--cache", cache.to_str().unwrap(), &file], true);
        assert!(said.contains("checked 4 declarations") && !said.contains("axioms"), "{said}");
    }
    let file = p.put("both.hthr", &format!("{source} axiom trusted: Nat;"));
    let said = run(&["check", "--deny-axioms", &file], false);
    assert!(said.contains("forbidden axioms: trusted\n"), "{said}");
}

#[test]
fn imported_axioms_and_wire_json() {
    let p = Project::new("denied");
    let base = p.put("base.hthr", "namespace N { axiom trusted: Nat; }");
    let app = p.put("app.hthr", "import base; fn x -> Nat { N::trusted }");
    let out = p.put("out.k1", "old");
    let root = p.0.to_str().unwrap();
    assert!(run(&["check", "--deny-axioms", &base], false).contains("trusted"));
    let json = run(&["check", &base, &app, "--json"], true);
    assert!(json.contains(r#""files":2"#) && json.contains(r#""axioms":1"#));
    for _ in 0..2 {
        assert!(
            run(
                &[
                    "check",
                    "--wire-out",
                    &out,
                    &app,
                    "--deny-axioms",
                    "--cache",
                    root
                ],
                false
            )
            .contains("trusted")
        );
        assert_eq!(fs::read_to_string(&out).unwrap(), "old");
    }
    let json = run(
        &["check", "--wire-out", &out, &app, "--cache", root, "--json"],
        true,
    );
    assert_eq!(json.lines().count(), 1);
    assert!(json.contains(r#""cache_hits":2"#));
    for mode in ["arena", "ref"] {
        let mut args = vec!["replay", "--fuel", "100000", "--json", &out];
        if mode == "arena" {
            args.push("--arena")
        }
        let json = run(&args, true);
        assert!(json.starts_with(r#"{"entries":2,"axioms":1,"elapsed_ms":"#));
        assert!(json.trim().ends_with(&format!(r#""mode":"{mode}"}}"#)));
    }
    assert_eq!(
        run(&["replay", &out, "--fuel", "oops"], false),
        "invalid fuel: oops (expected a nonnegative integer)\n"
    );
}
#[test]
fn offline_gc() {
    let p = Project::new("gc");
    let root = p.0.to_str().unwrap();
    let app = p.put("app.hthr", "axiom x: Nat; register simp x;");
    run(&["check", "--cache", root, &app], true);
    let dir = p.0.join("segments");
    let before = fs::read_dir(&dir).unwrap().count();
    assert!(before >= 2);
    let orphan = p.put(
        &format!("segments/{}.{}.k1r", "0".repeat(64), "1".repeat(64)),
        "stale",
    );
    assert!(run(&["gc", "--dry-run", root], true).contains("1 files, 5 bytes"));
    assert_eq!(fs::read_to_string(&orphan).unwrap(), "stale");
    assert!(run(&["gc", root], true).contains("1 files, 5 bytes"));
    assert!(!std::path::Path::new(&orphan).exists());
    assert_eq!(fs::read_dir(dir).unwrap().count(), before);
    assert!(run(&["gc", root], true).contains("0 files, 0 bytes"));
}
#[test]
fn recursive_format_and_check() {
    let p = Project::new("recursive");
    let a = p.put("a.hthr", "// first\nfn   a -> Nat {1} // one");
    let b = p.put("sub/b.hthr", "fn  b -> Nat {2}");
    let other = p.put("skip.txt", "bad syntax");
    let root = p.0.to_str().unwrap();
    let expected = "// first\nfn a → Nat { 1 } // one\nfn b → Nat { 2 }\n";
    assert_eq!(run(&["fmt", root], true), expected);
    assert_eq!(run(&["fmt", root, "--quiet"], true), "");
    let errors = run(&["fmt", "--check", root], false);
    assert!(errors.contains(&a) && errors.contains(&b));
    assert_eq!(run(&["fmt", &a, "--quiet", "--check", &b], false), "");
    run(&["fmt", root, "--write"], true);
    run(&["fmt", "--check", root], true);
    assert_eq!(fs::read_to_string(&a).unwrap() + &fs::read_to_string(&b).unwrap(), expected);
    assert_eq!(fs::read_to_string(other).unwrap(), "bad syntax");
    assert!(run(&["check", root], true).contains("2 declarations in 2 files"));
    assert!(run(&["check", &a, "--wire-out", &a, &b], false).contains("one input"));
}
#[test]
fn invalid_options() {
    for (args, msg) in [
        (vec!["check", DATA, "--oops"], "unknown option --oops"),
        (
            vec!["check", DATA, "--root", "--json"],
            "missing value for --root",
        ),
        (
            vec!["check", "--root", ".", DATA, "--root", "."],
            "duplicate option --root",
        ),
        (
            vec!["replay", "--arena", DATA, "--arena"],
            "duplicate option --arena",
        ),
        (vec!["fmt", "--check", DATA, "--write"], "conflict"),
        (
            vec!["build", DATA, "--obj", "x", "--opt", "4"],
            "invalid --opt",
        ),
        (
            vec!["build", DATA, "--export", "x", "--export", "x"],
            "duplicate export",
        ),
    ] {
        assert!(run(&args, false).contains(msg))
    }
}
#[test]
fn multiple_exports() {
    let p = Project::new("exports");
    let source = p.put(
        "both.hthr",
        "fn first(n: Nat) -> Nat { n } fn second(n: Nat) -> Nat { Succ(n) }",
    );
    let obj = p.put("both.o", "");
    let header = p.put("both.h", "");
    let c = p.put("both.c", "");
    let mut args = vec![
        "build", "--export", "first", &source, "--obj", &obj, "--opt", "s", "--export", "second",
        "--header", &header, "--emit-c", &c,
    ];
    run(&args, true);
    let nm = Command::new("nm").args(["-g", &obj]).output().unwrap();
    let symbols = String::from_utf8(nm.stdout).unwrap();
    for name in ["first", "second"] {
        assert!(symbols.contains(&format!(" T {name}")));
        for file in [&header, &c] {
            assert!(fs::read_to_string(file).unwrap().contains(name))
        }
    }
    let before = fs::read(&obj).unwrap();
    args.extend(["--target", "invalid-unknown-none"]);
    assert!(run(&args, false).contains("--target=invalid-unknown-none"));
    assert_eq!(fs::read(obj).unwrap(), before);
}

#[cfg(unix)]
#[test]
fn compiler_flags() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("cc-flags");
    let cc = p.put("cc", "#!/bin/sh\nprintf '%s\\n' \"$@\" >&2\nexit 1\n");
    fs::set_permissions(cc, fs::Permissions::from_mode(0o755)).unwrap();
    let input = p.put("id.hthr", "fn identity(n: Nat) -> Nat { n }");
    let obj = p.put("id.o", "saved");
    for level in ["", "0", "1", "2", "3", "s"] {
        let mut cmd = Command::new(binary());
        cmd.env("PATH", &p.0)
            .args(["build", &input, "--export", "identity", "--obj", &obj]);
        if !level.is_empty() {
            cmd.args(["--opt", level, "--target", "sample-triple"]);
        }
        let result = cmd.output().unwrap();
        let error = String::from_utf8(result.stderr).unwrap();
        let opt = if level.is_empty() { "2" } else { level };
        assert!(
            error
                .split_whitespace()
                .any(|line| line == format!("-O{opt}")),
            "{error}"
        );
        assert_eq!(error.contains("--target=sample-triple"), !level.is_empty());
        assert_eq!(fs::read_to_string(&obj).unwrap(), "saved");
    }
}
