//! External C function axiom imports (`extern C fn`), covering surface syntax, formatting,
//! `Decl::Axiom` elaboration, `heather check` / `wire` / `replay` axiom gating, and (in later
//! steps) `heather build` C linking, post-call runtime checks, and assumption surfacing.
mod place;
use place::Place;
use std::process::Command;

#[test]
fn extern_c_syntax_formats_checks_and_gates_axioms() {
    let at = Place::new("extern_c_syntax");
    let src = "\
import std::word;

extern C fn c_add(x, y: u64) → u64;

extern C fn renamed as \"my_c_mul\"(x: u64, y: u64) → u64;

priv extern C fn helper(xs: List<u8>) → u64;

extern C fn fill(xs: &mut List<u8>, v: u8);

fn use_all(x: u64, xs: List<u8>) → u64 {
    let mut ys := xs;
    fill(&mut ys, 7);
    c_add(renamed(x, 2), helper(ys))
}
";
    at.write("ext.hthr", src);

    // 1. `heather fmt --check` accepts canonical `extern C fn` syntax, and ASCII `->` formats to `→`.
    assert_eq!(
        heather_syntax_v2::format_source("extern C fn f as \"c_f\"(x: u64) -> u64;\n").unwrap(),
        "extern C fn f as \"c_f\"(x: u64) → u64;\n",
    );
    let fmt_out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["fmt", "--check", "ext.hthr"])
        .current_dir(&at.0)
        .output()
        .unwrap();
    assert!(
        fmt_out.status.success(),
        "fmt --check failed:\n{}{}",
        String::from_utf8_lossy(&fmt_out.stdout),
        String::from_utf8_lossy(&fmt_out.stderr),
    );

    // AST round-trip via `syntax-v2` preserves `extern C fn` and `as "sym"`.
    let ast = heather_syntax_v2::parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let printed = heather_syntax_v2::format_ast(&ast);
    assert!(printed.contains("extern C fn c_add"), "{printed}");
    assert!(printed.contains("extern C fn renamed as \"my_c_mul\""), "{printed}");
    assert!(printed.contains("priv extern C fn helper"), "{printed}");
    assert!(printed.contains("extern C fn fill"), "{printed}");
    let reparsed = heather_syntax_v2::parse_file(&printed);
    assert!(reparsed.errors.is_empty(), "{:?}\n{printed}", reparsed.errors);

    // 2. `heather check` refuses `extern C fn` by default because C functions are axioms.
    let (ok, said) = at.heather(&["check", "ext.hthr"]);
    assert!(!ok, "expected default check to refuse extern C fn:\n{said}");
    assert!(said.contains("forbidden axioms:") && said.contains("c_add") && said.contains("renamed"), "{said}");

    // 3. `heather check --allow-axioms` succeeds and lists all declared `extern C fn` axioms.
    let said = at.ok(&["check", "--allow-axioms", "ext.hthr"]);
    assert!(said.contains("axioms: c_add, renamed, helper, fill"), "{said}");
    // Second run exercises the `.k1t` receipt cache round-trip with `Declared::extern_fns`.
    let cached = at.ok(&["check", "--allow-axioms", "ext.hthr"]);
    assert!(cached.contains("axioms: c_add, renamed, helper, fill"), "{cached}");

    // 4. `heather wire` + `heather replay` (both small reference kernel `k1` and `k1-arena`):
    //    default wire and replay refuse the 4 kernel `Decl::Axiom`s; `--allow-axioms` succeeds.
    let lib_root = format!("{}/lib", place::ROOT);
    let wire_deny = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["wire", "ext.hthr", "-o", "ext.k1", "--root", &lib_root])
        .current_dir(&at.0)
        .output()
        .unwrap();
    let wire_deny_said = String::from_utf8([wire_deny.stdout, wire_deny.stderr].concat()).unwrap();
    assert!(!wire_deny.status.success() && wire_deny_said.contains("forbidden axioms:"), "{wire_deny_said}");

    let wire_ok = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(["wire", "--allow-axioms", "ext.hthr", "-o", "ext.k1", "--root", &lib_root])
        .current_dir(&at.0)
        .output()
        .unwrap();
    assert!(
        wire_ok.status.success(),
        "wire failed:\n{}{}",
        String::from_utf8_lossy(&wire_ok.stdout),
        String::from_utf8_lossy(&wire_ok.stderr),
    );
    for extra in [&[][..], &["--arena"][..]] {
        let mut deny_args = vec!["replay", "ext.k1"];
        deny_args.extend_from_slice(extra);
        let deny = Command::new(env!("CARGO_BIN_EXE_heather"))
            .args(&deny_args)
            .current_dir(&at.0)
            .output()
            .unwrap();
        let deny_said = String::from_utf8([deny.stdout, deny.stderr].concat()).unwrap();
        assert!(!deny.status.success() && deny_said.contains("replay found 4 axioms"), "{deny_args:?}:\n{deny_said}");

        let mut allow_args = vec!["replay", "--allow-axioms", "ext.k1"];
        allow_args.extend_from_slice(extra);
        let allow = Command::new(env!("CARGO_BIN_EXE_heather"))
            .args(&allow_args)
            .current_dir(&at.0)
            .output()
            .unwrap();
        let allow_said = String::from_utf8([allow.stdout, allow.stderr].concat()).unwrap();
        assert!(allow.status.success() && allow_said.contains("axioms: 4"), "{allow_args:?}:\n{allow_said}");
    }

    // 5. Contextual `extern`: using `extern` as a regular variable/parameter name still works.
    at.write("ident.hthr", "import std::word;\nfn id(extern: u64) → u64 { extern }\n");
    at.ok(&["check", "ident.hthr"]);
}

#[test]
fn extern_c_refuses_bad_abi_and_bad_symbols() {
    let at = Place::new("extern_c_errors");
    for (file, src, expected) in [
        ("str_abi.hthr", "import std::word;\nextern \"C\" fn bad(x: u64) → u64;\n", "write `extern C fn`"),
        ("bad_abi.hthr", "import std::word;\nextern Rust fn bad(x: u64) → u64;\n", "unsupported extern ABI `Rust`: only `extern C fn` is supported"),
        ("empty_sym.hthr", "import std::word;\nextern C fn bad as \"\"(x: u64) → u64;\n", "symbol name cannot be empty"),
        ("bytes_sym.hthr", "import std::word;\nextern C fn bad as b\"bad\"(x: u64) → u64;\n", "double-quoted string literal"),
        ("space_sym.hthr", "import std::word;\nextern C fn bad as \"a b\"(x: u64) → u64;\n", "printable ASCII characters without spaces"),
        ("non_str_sym.hthr", "import std::word;\nextern C fn bad as foo(x: u64) → u64;\n", "string literal symbol name after `as`"),
    ] {
        at.write(file, src);
        let (ok, said) = at.heather(&["check", "--allow-axioms", file]);
        assert!(!ok, "{file} should be refused:\n{said}");
        assert!(said.contains(expected), "{file}: expected `{expected}` in:\n{said}");
    }
}
