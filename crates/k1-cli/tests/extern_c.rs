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

fn heather_beside(at: &Place, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_heather"))
        .args(args)
        .args(["--root", ".", "--cache", &format!("{}/target/k1-cache", place::ROOT)])
        .env("HEATHER_LIB_DIR", format!("{}/lib", place::ROOT))
        .current_dir(&at.0)
        .output()
        .unwrap();
    (out.status.success(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
}

fn run_cmd(at: &Place, program: &str, args: &[&str]) -> String {
    let out = Command::new(program).env("LC_ALL", "C").args(args).current_dir(&at.0).output().unwrap();
    assert!(
        out.status.success(),
        "{program} {args:?}: {}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).unwrap()
}

fn has_undef_global(symtab: &str, sym: &str) -> bool {
    symtab.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 8 && cols[4] == "GLOBAL" && cols[6] == "UND" && cols[7] == sym
    })
}

fn has_plt32_reloc(relocs: &str, sym: &str) -> bool {
    relocs.lines().any(|line| {
        let cols: Vec<&str> = line.split_whitespace().collect();
        cols.len() >= 7 && cols[2] == "R_X86_64_PLT32" && cols[4] == sym && cols[5] == "-" && cols[6] == "4"
    })
}

#[test]
fn extern_c_links_and_runs_pure_and_readonly_abi_types() {
    let at = Place::new("extern_c_link_run");
    at.write(
        "ext_math.hthr",
        r#"import std::std;

extern C fn c_add(x, y: u64) → u64;

extern C fn c_mix(a: u8, b: u16, c: u32, d: u64) → u64;

extern C fn c_is_even(x: u64) → Bool;

extern C fn c_from_unit(u: Unit) → u64;

extern C fn c_const() → u64;

extern C fn c_sum_bytes(xs: List<u8>) → u64;

extern C fn c_sum_words(xs: List<u32>) → u64;

extern C fn c_pair(x, y: u64) → Pair<u64, u64>;

extern C fn c_opt(x: u64) → Option<u64>;

extern C fn mul_renamed as "my_custom_c_mul"(x, y: u64) → u64;

priv extern C fn c_secret as "my_secret_c_fn"(x: u64) → u64;

fn helper_chain(x: u64) → u64 { c_secret(mul_renamed(x, 3)) }

fn rec_sum(n: u64) → u64 decreases n {
    if n == 0 { 0 } else { c_add(n, rec_sum(n - 1)) }
}

fn wrap_const() → u64 { c_const() + 2 }

fn calc(a: u8, b: u16, c: u32, d: u64) → u64 {
    let base := c_from_unit(()) + wrap_const() + c_add(1, 2);
    if c_is_even(d) {
        c_add(c_mix(a, b, c, d), helper_chain(d)) + base
    } else {
        helper_chain(d) + base
    }
}

fn sum_all(bs: List<u8>, ws: List<u32>) → u64 { c_sum_bytes(bs) + c_sum_words(ws) }

fn use_pair_opt(x, y: u64) → u64 {
    let p := c_pair(x, y);
    match c_opt(p.fst) {
        None => p.snd,
        Some(v) => v + p.snd,
    }
}

fn run_rec(n: u64) → u64 { rec_sum(n) }

fn pure_peer(x: u64) → u64 { x + 42 }
"#,
    );

    let (ok, said) = heather_beside(
        &at,
        &[
            "build", "ext_math.hthr",
            "--export", "calc",
            "--export", "sum_all",
            "--export", "use_pair_opt",
            "--export", "run_rec",
            "--export", "pure_peer",
            "--obj", "ext_math.o",
            "--header", "ext_math.h",
            "--proof", "ext_math_proof.hthr",
        ],
    );
    assert!(ok, "heather build failed:\n{said}");

    // 1. Inspect ELF symbol table & relocations.
    let symtab = run_cmd(&at, "readelf", &["-sW", "ext_math.o"]);
    let relocs = run_cmd(&at, "readelf", &["-rW", "ext_math.o"]);
    for sym in [
        "c_add", "c_mix", "c_is_even", "c_from_unit", "c_const", "c_sum_bytes", "c_sum_words",
        "c_pair", "c_opt", "my_custom_c_mul", "my_secret_c_fn",
    ] {
        assert!(has_undef_global(&symtab, sym), "missing UND GLOBAL `{sym}`:\n{symtab}");
        assert!(has_plt32_reloc(&relocs, sym), "missing R_X86_64_PLT32 `{sym}`:\n{relocs}");
    }
    assert!(!has_undef_global(&symtab, "mul_renamed"), "renamed Heather name should not appear in symtab:\n{symtab}");
    assert!(!has_undef_global(&symtab, "c_secret"), "renamed priv Heather name should not appear in symtab:\n{symtab}");

    // 2. Generated proof must require `--allow-axioms`, pass with it, and never spell `priv extern C fn c_secret`.
    let proof_text = std::fs::read_to_string(at.0.join("ext_math_proof.hthr")).unwrap();
    assert!(proof_text.contains("Elf::ExportedWithExternsOn"), "expected ExportedWithExternsOn in proof");
    assert!(!proof_text.contains("c_secret"), "priv extern C fn name must not be spelled in proof.hthr");
    let (deny_ok, deny_said) = heather_beside(&at, &["check", "ext_math_proof.hthr"]);
    assert!(!deny_ok && deny_said.contains("forbidden axioms:"), "default check should refuse proof:\n{deny_said}");
    let (allow_ok, allow_said) = heather_beside(&at, &["check", "--allow-axioms", "ext_math_proof.hthr"]);
    assert!(allow_ok, "check --allow-axioms failed on proof:\n{allow_said}");

    // 3. Compile real C implementations + test driver, link with `ext_math.o`, and execute.
    at.write(
        "c_impl.c",
        r#"#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct { uint64_t a; uint64_t b; } u64_pair;
typedef struct { uint64_t tag; uint64_t val; } u64_opt;

uint64_t c_add(uint64_t x, uint64_t y) { return x + y; }
uint64_t c_mix(uint8_t a, uint16_t b, uint32_t c, uint64_t d) {
    return (uint64_t)a + ((uint64_t)b * 10) + ((uint64_t)c * 100) + d;
}
bool c_is_even(uint64_t x) { return (x & 1u) == 0; }
uint64_t c_from_unit(void) { return 1000; }
uint64_t c_const(void) { return 5; }
uint64_t c_sum_bytes(const uint8_t *xs, uint64_t len) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < len; i++) s += xs[i];
    return s;
}
uint64_t c_sum_words(const uint32_t *xs, uint64_t len) {
    uint64_t s = 0;
    for (uint64_t i = 0; i < len; i++) s += xs[i];
    return s;
}
u64_pair c_pair(uint64_t x, uint64_t y) { u64_pair p = { x + 1, y + 2 }; return p; }
u64_opt c_opt(uint64_t x) {
    if (x == 0) { u64_opt r = { 0, 0 }; return r; }
    u64_opt r = { 1, x * 10 };
    return r;
}
uint64_t my_custom_c_mul(uint64_t x, uint64_t y) { return x * y; }
uint64_t my_secret_c_fn(uint64_t x) { return x + 7; }
"#,
    );
    at.write(
        "driver.c",
        r#"#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "ext_math.h"

int main(void) {
    // base = 1000 + (5 + 2) + (1 + 2) = 1010
    // calc(2, 3, 4, 10): even -> c_mix(2,3,4,10)=2+30+400+10=442; helper(10)=10*3+7=37 -> 479 + 1010 = 1489
    assert(calc(2, 3, 4, 10) == 1489);
    // calc(2, 3, 4, 5): odd -> helper(5)=5*3+7=22 -> 22 + 1010 = 1032
    assert(calc(2, 3, 4, 5) == 1032);

    uint8_t bs[4] = { 1, 2, 3, 4 };
    uint32_t ws[3] = { 100, 200, 300 };
    assert(sum_all(bs, 4, ws, 3) == 610);
    assert(sum_all(NULL, 0, NULL, 0) == 0);

    // use_pair_opt(5, 9): pair=(6, 11), opt(6)=Some(60) -> 71
    assert(use_pair_opt(5, 9) == 71);
    // use_pair_opt(UINT64_MAX, 9): pair=(0, 11), opt(0)=None -> 11
    assert(use_pair_opt(UINT64_MAX, 9) == 11);

    // run_rec(10) = 55
    assert(run_rec(10) == 55);
    assert(run_rec(0) == 0);

    // pure_peer(8) = 50
    assert(pure_peer(8) == 50);

    printf("ALL_OK\n");
    return 0;
}
"#,
    );
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-c", "c_impl.c", "-o", "c_impl.o"]);
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "driver.c", "ext_math.o", "c_impl.o", "-o", "driver"]);
    let out = run_cmd(&at, "./driver", &[]);
    assert_eq!(out.trim(), "ALL_OK");
}

#[test]
fn extern_c_mixed_with_heather_extern_links_and_runs() {
    let at = Place::new("extern_c_mixed_heather");
    at.write("callee.hthr", "import std::std;\nfn triple(x: u64) → u64 { x * 3 }\n");
    at.write(
        "mixed.hthr",
        r#"import std::std;
import callee;

extern C fn c_bump(x: u64) → u64;

fn combined(x: u64) → u64 { c_bump(triple(x)) }
"#,
    );

    let (ok1, s1) = heather_beside(&at, &["build", "callee.hthr", "--export", "triple", "--obj", "callee.o", "--header", "callee.h"]);
    assert!(ok1, "callee build failed:\n{s1}");
    let (ok2, s2) = heather_beside(
        &at,
        &[
            "build", "mixed.hthr",
            "--export", "combined",
            "--extern", "triple",
            "--obj", "mixed.o",
            "--header", "mixed.h",
            "--proof", "mixed_proof.hthr",
        ],
    );
    assert!(ok2, "mixed build failed:\n{s2}");
    let (ok3, s3) = heather_beside(&at, &["check", "--allow-axioms", "mixed_proof.hthr"]);
    assert!(ok3, "mixed proof failed:\n{s3}");

    at.write("c_bump.c", "#include <stdint.h>\nuint64_t c_bump(uint64_t x) { return x + 1; }\n");
    at.write(
        "driver.c",
        "#include <assert.h>\n#include <stdio.h>\n#include \"mixed.h\"\nint main(void) { assert(combined(10) == 31); printf(\"MIXED_OK\\n\"); return 0; }\n",
    );
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-c", "c_bump.c", "-o", "c_bump.o"]);
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "driver.c", "mixed.o", "callee.o", "c_bump.o", "-o", "driver"]);
    assert_eq!(run_cmd(&at, "./driver", &[]).trim(), "MIXED_OK");
}

#[test]
fn extern_c_refuses_ordinary_axiom_standalone_run_and_bad_abi() {
    let at = Place::new("extern_c_gating");

    // 1. Ordinary `axiom` is STILL refused even when `extern C fn` is present.
    at.write(
        "sneaky.hthr",
        "import std::word;\nextern C fn c_add(x, y: u64) → u64;\naxiom bogus: 0 = 1;\nfn f(x: u64) → u64 { c_add(x, 1) }\n",
    );
    let (ok, said) = heather_beside(&at, &["build", "sneaky.hthr", "--export", "f", "--obj", "sneaky.o"]);
    assert!(!ok && said.contains("has the axiom `bogus`"), "expected ordinary axiom refusal:\n{said}");

    // 2. Standalone executable refuses `extern C fn`.
    at.write(
        "prog.hthr",
        "import std::word;\nextern C fn c_add(x, y: u64) → u64;\nfn main() → u8 { let _ := c_add(1, 2); 0 }\n",
    );
    let (ok, said) = heather_beside(&at, &["build", "prog.hthr", "--out", "prog"]);
    assert!(!ok && said.contains("object file"), "expected standalone refusal:\n{said}");

    // 3. `heather run` refuses `extern C fn`.
    at.write(
        "runnable.hthr",
        "import std::word;\nextern C fn c_add(x, y: u64) → u64;\nfn f(x: u64) → u64 { c_add(x, 1) }\n",
    );
    let (ok, said) = heather_beside(&at, &["run", "runnable.hthr::f", "5"]);
    assert!(!ok && said.contains("object file"), "expected heather run refusal:\n{said}");

    // 4. Returning `List<u8>` from an `extern C fn` is refused.
    at.write(
        "bad_ret.hthr",
        "import std::std;\nextern C fn c_buf(x: u64) → List<u8>;\nfn f(x: u64) → List<u8> { c_buf(x) }\n",
    );
    let (ok, said) = heather_beside(&at, &["build", "bad_ret.hthr", "--export", "f", "--obj", "bad_ret.o"]);
    assert!(!ok && said.contains("return type"), "expected bad return ABI refusal:\n{said}");
}

