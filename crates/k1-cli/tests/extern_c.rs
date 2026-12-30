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
fn extern_c_keeps_the_callers_stack_aligned() {
    let at = Place::new("extern_c_rsp");
    at.write(
        "caller.hthr",
        r#"import std::word;

extern C fn residue() → u64;

extern C fn aligned() → Bool;

extern C fn stacked(a, b, c, d, e, f, g, h: u64) → u64;

fn straight() → u64 { residue() }

fn through_guard() → Bool { aligned() }

fn reverse(a, b, c, d, e, f, g, h: u64) → u64 { stacked(h, g, f, e, d, c, b, a) }

fn forward(a, b, c, d, e, f, g, h: u64) → u64 { stacked(a, b, c, d, e, f, g, h) }
"#,
    );
    let (ok, said) = heather_beside(
        &at,
        &[
            "build", "caller.hthr",
            "--export", "straight",
            "--export", "through_guard",
            "--export", "forward",
            "--export", "reverse",
            "--obj", "caller.o",
            "--header", "caller.h",
            "--proof", "caller_proof.hthr",
        ],
    );
    assert!(ok, "heather build failed:\n{said}");
    let (ok, said) = heather_beside(&at, &["check", "--allow-axioms", "caller_proof.hthr"]);
    assert!(ok, "proof failed:\n{said}");

    // Observe RSP before any C prologue. A valid entry has RSP + 8 divisible by 16.
    // The Bool result takes an extra call through a return check. For the eight-argument
    // calls, also encode the first, seventh and eighth arguments in the low digits.
    at.write(
        "receive.S",
        r#".text
.globl residue
residue:
    lea 8(%rsp), %rax
    and $15, %eax
    ret

.globl aligned
aligned:
    lea 8(%rsp), %rax
    and $15, %eax
    sete %al
    ret

.globl stacked
stacked:
    lea 8(%rsp), %rax
    and $15, %eax
    shl $32, %rax
    add %rdi, %rax
    imul $10, 8(%rsp), %rdx
    add %rdx, %rax
    imul $100, 16(%rsp), %rdx
    add %rdx, %rax
    ret
.section .note.GNU-stack,"",@progbits
"#,
    );
    at.write(
        "main.c",
        r#"#include <stdio.h>
#include <inttypes.h>
#include "caller.h"

int main(void) {
    printf("%" PRIu64 " %d %" PRIu64 " %" PRIu64 "\n",
           straight(), (int)through_guard(),
           forward(1, 2, 3, 4, 5, 6, 7, 8),
           reverse(1, 2, 3, 4, 5, 6, 7, 8));
    return 0;
}
"#,
    );
    run_cmd(&at, "cc", &["-std=c17", "-O2", "-Wall", "-Wextra", "-Werror", "main.c", "caller.o", "receive.S", "-o", "driver"]);
    assert_eq!(run_cmd(&at, "./driver", &[]).trim(), "0 1 871 128");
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

#[test]
fn extern_c_post_call_return_checks_trap_lying_c() {
    use std::os::unix::process::ExitStatusExt;

    let at = Place::new("extern_c_lying");
    at.write(
        "guarded.hthr",
        r#"import std::std;

inductive Color { Red, Green, Blue }

struct Digit {
    value: u64,
    small: value < 10,
}

struct Range {
    lo: u64,
    hi: u64,
    ordered: lo <= hi,
}

extern C fn c_flag(mode: u64) → Bool;

extern C fn c_color(mode: u64) → Color;

extern C fn c_opt_bool(mode: u64) → Option<Bool>;

extern C fn c_digit(mode: u64) → Digit;

extern C fn c_opt_digit(mode: u64) → Option<Digit>;

extern C fn c_range(mode: u64) → Range;

fn use_flag(mode: u64) → u64 { if c_flag(mode) { 11 } else { 22 } }

fn use_color(mode: u64) → u64 {
    match c_color(mode) {
        Red => 1,
        Green => 2,
        Blue => 3,
    }
}

fn use_opt_bool(mode: u64) → u64 {
    match c_opt_bool(mode) {
        None => 100,
        Some(b) => if b { 201 } else { 200 },
    }
}

fn use_digit(mode: u64) → u64 { c_digit(mode).value }

fn use_opt_digit(mode: u64) → u64 {
    match c_opt_digit(mode) {
        None => 999,
        Some(d) => d.value,
    }
}

fn use_range(mode: u64) → u64 {
    let r := c_range(mode);
    r.hi - r.lo
}
"#,
    );

    let (ok, said) = heather_beside(
        &at,
        &[
            "build", "guarded.hthr",
            "--export", "use_flag",
            "--export", "use_color",
            "--export", "use_opt_bool",
            "--export", "use_digit",
            "--export", "use_opt_digit",
            "--export", "use_range",
            "--obj", "guarded.o",
            "--header", "guarded.h",
            "--proof", "guarded_proof.hthr",
        ],
    );
    assert!(ok, "heather build failed:\n{said}");

    // Proof must establish `ExportedWithExternsOnW` with `wraps` and pass `--allow-axioms`.
    let proof_text = std::fs::read_to_string(at.0.join("guarded_proof.hthr")).unwrap();
    assert!(proof_text.contains("Elf::ExportedWithExternsOnW"), "expected ExportedWithExternsOnW in proof");
    assert!(proof_text.contains("fn wraps → List<Native::ForeignWrap>"), "expected wraps def in proof");
    let (allow_ok, allow_said) = heather_beside(&at, &["check", "--allow-axioms", "guarded_proof.hthr"]);
    assert!(allow_ok, "check --allow-axioms failed on guarded proof:\n{allow_said}");

    // Adversarial C implementations that deliberately violate return invariants on selected modes
    // (including returning dirty upper 56 bits in `rax`/`rdx` for `Bool`!).
    at.write(
        "lying.c",
        r#"#include <stdint.h>

typedef struct { uint64_t a; uint64_t b; } words2;

uint64_t c_flag(uint64_t mode) {
    switch (mode) {
        case 0: return 0xdeadbeef00000000ULL; // valid false with dirty upper bits
        case 1: return 0xdeadbeef00000001ULL; // valid true with dirty upper bits
        case 2: return 2ULL;                 // lying bool: al = 2
        default: return 0x12345678000000ffULL; // lying bool: al = 255
    }
}

uint64_t c_color(uint64_t mode) {
    return mode; // 0, 1, 2 valid; 3, 99 out of range
}

words2 c_opt_bool(uint64_t mode) {
    switch (mode) {
        case 0: { words2 r = { 0, 0xdeadbeefcafeULL }; return r; } // None with garbage rdx
        case 1: { words2 r = { 1, 0xdeadbeef00000000ULL }; return r; } // Some(false) dirty upper bits
        case 2: { words2 r = { 1, 0xdeadbeef00000001ULL }; return r; } // Some(true) dirty upper bits
        case 3: { words2 r = { 1, 2ULL }; return r; } // lying Some(2)
        default: { words2 r = { 2, 0ULL }; return r; } // lying tag 2
    }
}

uint64_t c_digit(uint64_t mode) {
    return mode; // 0..9 valid; 10, 42 violate value < 10
}

words2 c_opt_digit(uint64_t mode) {
    switch (mode) {
        case 0: { words2 r = { 0, 999 }; return r; } // None with garbage rdx
        case 1: { words2 r = { 1, 7 }; return r; }   // Some(Digit(7))
        case 2: { words2 r = { 1, 10 }; return r; }  // lying Some(10)
        default: { words2 r = { 2, 0 }; return r; }  // lying tag 2
    }
}

words2 c_range(uint64_t mode) {
    if (mode == 0) { words2 r = { 3, 7 }; return r; } // valid: 3 <= 7
    words2 r = { 9, 2 }; // lying: 9 > 2
    return r;
}
"#,
    );
    at.write(
        "driver.c",
        r#"#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "guarded.h"

int main(int argc, char **argv) {
    if (argc < 2) {
        // All valid cases (including dirty upper bits on Bool and garbage rdx on None).
        assert(use_flag(0) == 22);
        assert(use_flag(1) == 11);
        assert(use_color(0) == 1);
        assert(use_color(1) == 2);
        assert(use_color(2) == 3);
        assert(use_opt_bool(0) == 100);
        assert(use_opt_bool(1) == 200);
        assert(use_opt_bool(2) == 201);
        assert(use_digit(0) == 0);
        assert(use_digit(9) == 9);
        assert(use_opt_digit(0) == 999);
        assert(use_opt_digit(1) == 7);
        assert(use_range(0) == 4);
        printf("VALID_OK\n");
        return 0;
    }
    const char *which = argv[1];
    uint64_t mode = (uint64_t)strtoull(argv[2], NULL, 10);
    if (strcmp(which, "flag") == 0) return (int)use_flag(mode);
    if (strcmp(which, "color") == 0) return (int)use_color(mode);
    if (strcmp(which, "opt_bool") == 0) return (int)use_opt_bool(mode);
    if (strcmp(which, "digit") == 0) return (int)use_digit(mode);
    if (strcmp(which, "opt_digit") == 0) return (int)use_opt_digit(mode);
    if (strcmp(which, "range") == 0) return (int)use_range(mode);
    return 99;
}
"#,
    );

    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-c", "lying.c", "-o", "lying.o"]);
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "driver.c", "guarded.o", "lying.o", "-o", "driver"]);
    assert_eq!(run_cmd(&at, "./driver", &[]).trim(), "VALID_OK");

    // Every lying C return MUST trap immediately with SIGILL (ud2, signal 4).
    for (which, mode) in [
        ("flag", "2"),
        ("flag", "3"),
        ("color", "3"),
        ("color", "99"),
        ("opt_bool", "3"),
        ("opt_bool", "4"),
        ("digit", "10"),
        ("digit", "42"),
        ("opt_digit", "2"),
        ("opt_digit", "3"),
        ("range", "1"),
    ] {
        let out = Command::new("./driver").args([which, mode]).current_dir(&at.0).output().unwrap();
        assert_eq!(
            out.status.signal(),
            Some(4),
            "expected SIGILL (4) for lying C case ({which}, {mode}), got {:?}",
            out.status,
        );
    }
}

#[test]
fn extern_c_surfaces_assumptions_across_all_artifacts() {
    let at = Place::new("extern_c_surface");
    at.write(
        "surf.hthr",
        r#"import std::std;

struct Digit {
    value: u64,
    small: value < 10,
}

extern C fn c_add(x, y: u64) → u64;

extern C fn c_digit(x: u64) → Digit;

priv extern C fn hidden_fn as "my_hidden_c_sym"(x: u64) → u64;

fn compute(x, y: u64) → u64 {
    c_add(c_digit(x).value, hidden_fn(y))
}

fn pure_peer(x: u64) → u64 { x + 1 }
"#,
    );

    let args = [
        "build", "surf.hthr",
        "--export", "compute",
        "--export", "pure_peer",
        "--obj", "surf.o",
        "--header", "surf.h",
        "--rust", "surf.rs",
        "--contract", "surf.contract",
        "--note",
        "--proof", "surf_proof.hthr",
    ];
    let (ok, said) = heather_beside(&at, &args);
    assert!(ok, "heather build failed:\n{said}");

    // 1. CLI stdout surfaces external C axioms and post-call return checks explicitly.
    for needle in [
        "Proved (assuming the external C axioms below):",
        "Checked after each external C call, trapping with SIGILL if it doesn't hold:",
        "c_digit",
        "return invariant of `Digit` checked at runtime",
        "Assumed about imported external C functions (axioms, not proved by Heather):",
        "c_add",
        "my_hidden_c_sym",
        "System V AMD64 ABI",
    ] {
        assert!(said.contains(needle), "CLI stdout missing `{needle}`:\n{said}");
    }
    assert!(!said.contains("hidden_fn"), "priv extern C fn Heather name must not leak into CLI stdout:\n{said}");

    // Second run hits cache and still prints the exact foreign assumptions on stdout.
    let (ok_cached, said_cached) = heather_beside(&at, &args);
    assert!(ok_cached, "cached build failed:\n{said_cached}");
    assert_eq!(said_cached, said, "cached CLI stdout diverged from fresh build");

    // 2. C header (.h) documents external C assumptions in comments and emits NO conflicting `extern` prototypes.
    let header = std::fs::read_to_string(at.0.join("surf.h")).unwrap();
    for needle in [
        "External C assumptions (`extern C fn` axioms imported by this object):",
        "symbol `c_add`",
        "symbol `c_digit`",
        "symbol `my_hidden_c_sym`",
        "checked after call (ud2 on violation): return invariant of `Digit` checked at runtime",
        "uint64_t compute(uint64_t x, uint64_t y);",
        "uint64_t pure_peer(uint64_t x);",
    ] {
        assert!(header.contains(needle), "header missing `{needle}`:\n{header}");
    }
    assert!(!header.contains("hidden_fn"), "priv extern C fn name must not leak into .h:\n{header}");
    assert!(!header.contains("c_add(") || header.contains("extern C fn c_add("), "header should not emit a C prototype for c_add:\n{header}");
    assert!(!header.contains("uint64_t c_add("), "header must not emit conflicting C prototype for c_add:\n{header}");

    // 3. Rust bindings (.rs) force EVERY wrapper to `pub unsafe fn` with `# Safety` listing foreign C symbols,
    //    and actually compile & run with `rustc --edition=2024` linked against C + `surf.o`!
    let rust = std::fs::read_to_string(at.0.join("surf.rs")).unwrap();
    for needle in [
        "imports external C axioms (`extern C fn`), so every wrapper is `unsafe`",
        "/// # Safety",
        "pub unsafe fn compute(",
        "pub unsafe fn pure_peer(",
        "`c_add` (`surf::c_add`)",
        "`c_digit` (`surf::c_digit`)",
        "`my_hidden_c_sym` (`surf::<private>`)",
    ] {
        assert!(rust.contains(needle), "rust bindings missing `{needle}`:\n{rust}");
    }
    assert!(!rust.contains("\npub fn compute("), "compute wrapper must be unsafe:\n{rust}");
    assert!(!rust.contains("\npub fn pure_peer("), "pure_peer wrapper must be unsafe in foreign-C object:\n{rust}");
    assert!(!rust.contains("hidden_fn"), "priv extern C fn name must not leak into .rs:\n{rust}");

    // 4. System contract (--contract) accurately separates PC32 and PLT32 counts, includes wrapper stubs in .text bytes,
    //    and lists `[checked] foreign-check` and `[presumed] foreign-c` clauses.
    let contract = std::fs::read_to_string(at.0.join("surf.contract")).unwrap();
    let relocs = run_cmd(&at, "readelf", &["-rW", "surf.o"]);
    let actual_pc32 = relocs.lines().filter(|l| l.contains("R_X86_64_PC32")).count();
    let actual_plt32 = relocs.lines().filter(|l| l.contains("R_X86_64_PLT32")).count();
    assert_eq!(actual_plt32, 3, "expected 3 PLT32 relocs (c_add, c_digit stub, my_hidden_c_sym):\n{relocs}");
    let sh = run_cmd(&at, "readelf", &["-SW", "surf.o"]);
    let text_hex = sh
        .lines()
        .find(|l| l.contains(" .text "))
        .and_then(|l| l.split_once(']')?.1.split_whitespace().nth(4))
        .expect("missing .text section");
    let actual_text_bytes = usize::from_str_radix(text_hex, 16).unwrap();
    for needle in [
        ".rela.text (R_X86_64_PC32, R_X86_64_PLT32)",
        &format!(".text {actual_text_bytes} bytes"),
        &format!("{actual_pc32} R_X86_64_PC32, {actual_plt32} R_X86_64_PLT32 reloc(s)"),
        "outside Heather's syscall check",
        "[checked] foreign-check c_digit:",
        "[presumed] foreign-c c_add:",
        "[presumed] foreign-c c_digit:",
        "[presumed] foreign-c my_hidden_c_sym:",
        "applies R_X86_64_PC32 and R_X86_64_PLT32 relocations",
    ] {
        assert!(contract.contains(needle), "contract missing `{needle}`:\n{contract}");
    }
    assert!(!contract.contains("hidden_fn"), "priv extern C fn name must not leak into contract:\n{contract}");

    // 5. Embedded `.note.heather` section carries accurate `rela_pc32`, `rela_plt32`, `text_bytes`, and `extern_c_axioms`.
    let note_hex = run_cmd(&at, "readelf", &["-p", ".note.heather", "surf.o"]);
    for needle in [
        &format!("text_bytes={actual_text_bytes}"),
        &format!("rela_pc32={actual_pc32}"),
        &format!("rela_plt32={actual_plt32}"),
        "syscalls=heather-none,foreign-c-unverified",
        "extern_c_axioms=c_add,c_digit,my_hidden_c_sym",
        "foreign_c_abi=assumed",
        "foreign_c_checks=1",
    ] {
        assert!(note_hex.contains(needle), ".note.heather missing `{needle}`:\n{note_hex}");
    }

    // 6. Generated proof lists assumptions, proves all artifacts, hides `hidden_fn`, and checks with `--allow-axioms`.
    let proof = std::fs::read_to_string(at.0.join("surf_proof.hthr")).unwrap();
    for needle in [
        "Elf::ExportedWithExternsOnW(",
        "Native::Header::emit_header_with_foreigns(",
        "Native::Rust::emit_rust_with_foreigns(",
        "Native::Contract::render_object_contract_ext(",
        "Native::Contract::object_note_payload_ext(",
        "my_hidden_c_sym",
    ] {
        assert!(proof.contains(needle), "proof missing `{needle}`");
    }
    assert!(!proof.contains("hidden_fn"), "priv extern C fn name must not leak into proof.hthr");
    let (allow_ok, allow_said) = heather_beside(&at, &["check", "--allow-axioms", "surf_proof.hthr"]);
    assert!(allow_ok, "check --allow-axioms failed:\n{allow_said}");

    // 7. Compile and link real C + Rust Edition 2024 drivers using `surf.h` and `surf.rs`.
    at.write(
        "c_impl.c",
        r#"#include <stdint.h>
uint64_t c_add(uint64_t x, uint64_t y) { return x + y; }
uint64_t c_digit(uint64_t x) { return x % 10; }
uint64_t my_hidden_c_sym(uint64_t x) { return x * 2; }
"#,
    );
    at.write(
        "c_driver.c",
        r#"#include <assert.h>
#include <stdio.h>
// Deliberately declare our own prototypes before including surf.h to prove surf.h does not collide.
#include <stdint.h>
extern uint64_t c_add(uint64_t, uint64_t);
extern uint64_t c_digit(uint64_t);
extern uint64_t my_hidden_c_sym(uint64_t);
#include "surf.h"

int main(void) {
    assert(compute(17, 20) == 47);
    assert(pure_peer(9) == 10);
    printf("C_SURF_OK\n");
    return 0;
}
"#,
    );
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-c", "c_impl.c", "-o", "c_impl.o"]);
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "c_driver.c", "surf.o", "c_impl.o", "-o", "c_driver"]);
    assert_eq!(run_cmd(&at, "./c_driver", &[]).trim(), "C_SURF_OK");

    at.write(
        "rs_driver.rs",
        r#"mod surf;

fn main() {
    unsafe {
        assert_eq!(surf::compute(17, 20), 47);
        assert_eq!(surf::pure_peer(9), 10);
    }
    println!("RS_SURF_OK");
}
"#,
    );
    run_cmd(
        &at,
        "rustc",
        &[
            "--edition=2024", "-D", "warnings", "rs_driver.rs",
            "-C", "link-arg=surf.o",
            "-C", "link-arg=c_impl.o",
            "-o", "rs_driver",
        ],
    );
    assert_eq!(run_cmd(&at, "./rs_driver", &[]).trim(), "RS_SURF_OK");
}

#[test]
fn extern_c_mut_list_in_place_buffers_and_aliasing_guards() {
    let at = Place::new("extern_c_mut_bufs");

    // 1. Non-`List<uN>` `&mut` parameters on `extern C fn` are refused cleanly at elaboration time.
    at.write(
        "bad_mut.hthr",
        "\
import std::word;

extern C fn bad_mut(x: &mut u64);
",
    );
    let (bad_ok, bad_said) = heather_beside(&at, &["check", "--allow-axioms", "bad_mut.hthr"]);
    assert!(!bad_ok, "expected `&mut u64` on extern C fn to be refused:\n{bad_said}");
    assert!(
        bad_said.contains("&mut List<u8>"),
        "expected clear `&mut List<uN>` diagnostic:\n{bad_said}",
    );

    // 2. Real module exercising 1 `&mut` (`void` + scalar + `Bool` return check), 2 `&mut`s,
    //    struct + read-only buffer preceding `&mut List<u16>`, and synthesized `_len` theorems.
    at.write(
        "mut_mod.hthr",
        "\
import std::word;

struct Pair64 {
    a: u64,
    b: u64,
}

extern C fn c_xor_buf(xs: &mut List<u8>, key: u8);

extern C fn c_fill_sum(xs: &mut List<u8>, v: u8) → u64;

extern C fn c_mut_check(xs: &mut List<u8>, v: u8) → Bool;

extern C fn c_swap_two(a: &mut List<u8>, b: &mut List<u8>);

extern C fn c_prefix_mut(p: Pair64, ro: List<u8>, xs: &mut List<u16>, add: u16) → u64;

// Synthesized length-preservation theorems are first-class Heather theorems usable in proofs.
theorem keep_len_one(xs: List<u8>, k: u8): c_xor_buf(xs, k).len() = xs.len() {
    c_xor_buf_len(xs, k)
}

theorem keep_len_two(a, b: List<u8>): c_swap_two(a, b).fst.len() = a.len() {
    c_swap_two_len(a, b).fst
}

fn byte_sum(xs: List<u8>) → u64 {
    let mut acc: u64 := 0;
    for x in xs {
        acc := acc + x.resize(64);
    }
    acc
}

fn xor_in_place(xs: &mut List<u8>, key: u8) {
    c_xor_buf(&mut xs, key);
}

fn xor_and_read(mut mut_xs: List<u8>, ro_ys: List<u8>, key: u8) → u64 {
    c_xor_buf(&mut mut_xs, key);
    byte_sum(mut_xs) + byte_sum(ro_ys)
}

fn fill_and_check(mut xs: List<u8>, v: u8) → u64 {
    let s := c_fill_sum(&mut xs, v);
    if c_mut_check(&mut xs, v) { s + 1 } else { s }
}

fn swap_and_xor(mut a: List<u8>, mut b: List<u8>, k: u8) → u64 {
    c_swap_two(&mut a, &mut b);
    c_xor_buf(&mut a, k);
    byte_sum(a) * 1000 + byte_sum(b)
}

fn run_prefix_mut(a, b: u64, ro: List<u8>, mut xs: List<u16>, add: u16) → u64 {
    let r := c_prefix_mut(Pair64::mk(a, b), ro, &mut xs, add);
    match xs {
        [] => r,
        [x, .._] => r + x.resize(64),
    }
}
",
    );

    let (ok, said) = heather_beside(
        &at,
        &[
            "build", "mut_mod.hthr",
            "--export", "xor_in_place",
            "--export", "xor_and_read",
            "--export", "fill_and_check",
            "--export", "swap_and_xor",
            "--export", "run_prefix_mut",
            "--obj", "mut_mod.o",
            "--header", "mut_mod.h",
            "--rust", "mut_mod.rs",
            "--contract", "mut_mod.contract",
            "--proof", "mut_proof.hthr",
        ],
    );
    assert!(ok, "heather build failed:\n{said}");
    assert!(said.contains("mutates `&mut` buffer(s) in place preserving length"), "CLI stdout should note in-place mutation assumption:\n{said}");
    assert!(said.contains("c_mut_check"), "CLI stdout should report c_mut_check Bool check:\n{said}");

    // 3. C header gives non-`const` pointers for mutated buffers and `const` pointers for read-only ones.
    let header = std::fs::read_to_string(at.0.join("mut_mod.h")).unwrap();
    assert!(header.contains("uint8_t *mut_xs"), "expected non-const `uint8_t *mut_xs` in header:\n{header}");
    assert!(header.contains("const uint8_t *ro_ys"), "expected `const uint8_t *ro_ys` in header:\n{header}");
    assert!(header.contains("uint16_t *xs"), "expected non-const `uint16_t *xs` in header:\n{header}");
    assert!(header.contains("const uint8_t *ro"), "expected `const uint8_t *ro` in header:\n{header}");

    // 4. Rust bindings give `&mut [u8]` / `&mut [u16]` for mutated slices and `&[u8]` for read-only slices,
    //    and mark every wrapper `pub unsafe fn` because foreign C axioms are imported.
    let rust = std::fs::read_to_string(at.0.join("mut_mod.rs")).unwrap();
    assert!(rust.contains("mut_xs: &mut [u8]"), "expected `mut_xs: &mut [u8]` in Rust bindings:\n{rust}");
    assert!(rust.contains("ro_ys: &[u8]"), "expected `ro_ys: &[u8]` in Rust bindings:\n{rust}");
    assert!(rust.contains("xs: &mut [u16]"), "expected `xs: &mut [u16]` in Rust bindings:\n{rust}");
    assert!(rust.contains("pub unsafe fn xor_and_read("), "expected unsafe wrapper in Rust bindings:\n{rust}");

    // 5. Contract notes in-place mutation assumption.
    let contract = std::fs::read_to_string(at.0.join("mut_mod.contract")).unwrap();
    assert!(contract.contains("in place preserving length"), "expected in-place mutation assumption in contract:\n{contract}");

    // 6. Generated proof verifies cleanly with `heather check --allow-axioms`.
    let proof = std::fs::read_to_string(at.0.join("mut_proof.hthr")).unwrap();
    assert!(proof.contains("Elf::ExportedWithExternsOnW("), "expected ExportedWithExternsOnW in proof");
    let (proof_ok, proof_said) = heather_beside(&at, &["check", "--allow-axioms", "mut_proof.hthr"]);
    assert!(proof_ok, "check --allow-axioms mut_proof.hthr failed:\n{proof_said}");

    // 7. Link against real C implementations and verify:
    //    - in-place mutation updates caller memory & returns right values,
    //    - 2-buffer swap + chained xor works,
    //    - struct + ro-buf + &mut u16 buffer works,
    //    - overlapping `mut_xs` and `ro_ys` in `xor_and_read` traps with SIGILL (separate alias guard),
    //    - lying C returning invalid Bool (2) from `c_mut_check` traps with SIGILL.
    at.write(
        "c_impl.c",
        r#"#include <stdint.h>
#include <stddef.h>

static uint8_t g_bad_bool = 0;
void set_bad_bool(uint8_t v) { g_bad_bool = v; }

void c_xor_buf(uint8_t *xs, size_t n, uint8_t key) {
    for (size_t i = 0; i < n; i++) xs[i] ^= key;
}

uint64_t c_fill_sum(uint8_t *xs, size_t n, uint8_t v) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) {
        xs[i] = v;
        s += v;
    }
    return s;
}

uint64_t c_mut_check(uint8_t *xs, size_t n, uint8_t v) {
    if (g_bad_bool) return g_bad_bool;
    if (n > 0) xs[0] = (uint8_t)(xs[0] + 1);
    return (n > 0 && v != 0) ? 1 : 0;
}

void c_swap_two(uint8_t *a, size_t na, uint8_t *b, size_t nb) {
    size_t m = na < nb ? na : nb;
    for (size_t i = 0; i < m; i++) {
        uint8_t tmp = a[i];
        a[i] = b[i];
        b[i] = tmp;
    }
}

uint64_t c_prefix_mut(uint64_t a, uint64_t b, const uint8_t *ro, size_t nro, uint16_t *xs, size_t nxs, uint16_t add) {
    uint64_t s = a + b;
    for (size_t i = 0; i < nro; i++) s += ro[i];
    for (size_t i = 0; i < nxs; i++) xs[i] = (uint16_t)(xs[i] + add);
    return s;
}
"#,
    );
    at.write(
        "c_driver.c",
        r#"#include <assert.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>
#include "mut_mod.h"

extern void set_bad_bool(uint8_t v);

static int expect_sigill(void (*fn)(void)) {
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        fn();
        _exit(0);
    }
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGILL;
}

static void call_overlapping_alias(void) {
    uint8_t shared[4] = {1, 2, 3, 4};
    (void)xor_and_read(shared, 4, shared + 1, 2, 0x0f);
}

static void call_lying_mut_bool(void) {
    uint8_t buf[3] = {1, 2, 3};
    set_bad_bool(2);
    (void)fill_and_check(buf, 3, 5);
}

int main(void) {
    // Direct `void` `&mut` export (`xor_in_place`)
    uint8_t ip[3] = {1, 2, 3};
    xor_in_place(ip, 3, 0xff);
    assert(ip[0] == 0xfe && ip[1] == 0xfd && ip[2] == 0xfc);

    // Normal `xor_and_read`
    uint8_t xs[3] = {10, 20, 30};
    const uint8_t ys[2] = {5, 7};
    uint64_t r1 = xor_and_read(xs, 3, ys, 2, 0x03);
    assert(xs[0] == (10 ^ 3) && xs[1] == (20 ^ 3) && xs[2] == (30 ^ 3));
    assert(r1 == (uint64_t)(xs[0] + xs[1] + xs[2] + 5 + 7));

    // Normal `fill_and_check` (scalar + Bool return + in-place write)
    uint8_t fbuf[4] = {0, 0, 0, 0};
    set_bad_bool(0);
    uint64_t r2 = fill_and_check(fbuf, 4, 9);
    assert(r2 == 37); // 4*9 + 1 (since c_mut_check returns true)
    assert(fbuf[0] == 10 && fbuf[1] == 9 && fbuf[2] == 9 && fbuf[3] == 9);

    // Two `&mut` buffers (`swap_and_xor`)
    uint8_t a[2] = {1, 2};
    uint8_t b[2] = {10, 20};
    uint64_t r3 = swap_and_xor(a, 2, b, 2, 1);
    assert(a[0] == (10 ^ 1) && a[1] == (20 ^ 1));
    assert(b[0] == 1 && b[1] == 2);
    assert(r3 == (uint64_t)(a[0] + a[1]) * 1000 + 3);

    // Struct + read-only buffer + `&mut List<u16>` + stack arg (`run_prefix_mut`)
    const uint8_t ro[2] = {3, 4};
    uint16_t u16s[2] = {100, 200};
    uint64_t r4 = run_prefix_mut(10, 20, ro, 2, u16s, 2, 50);
    assert(u16s[0] == 150 && u16s[1] == 250);
    assert(r4 == (10 + 20 + 3 + 4) + 150);

    // Overlapping `mut_xs` and `ro_ys` triggers Heather's `separate` anti-aliasing guard (`SIGILL`).
    assert(expect_sigill(call_overlapping_alias));
    // Lying C returning invalid Bool (`2`) from `c_mut_check` traps with `SIGILL`.
    assert(expect_sigill(call_lying_mut_bool));

    printf("C_MUT_OK\n");
    return 0;
}
"#,
    );
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "-c", "c_impl.c", "-o", "c_impl.o"]);
    run_cmd(&at, "cc", &["-std=c99", "-Wall", "-Wextra", "-Werror", "c_driver.c", "mut_mod.o", "c_impl.o", "-o", "c_driver"]);
    assert_eq!(run_cmd(&at, "./c_driver", &[]).trim(), "C_MUT_OK");

    // 8. Compile and execute Rust Edition 2024 driver against `mut_mod.rs`!
    at.write(
        "rs_driver.rs",
        r#"mod mut_mod;

fn main() {
    let mut ip = [1u8, 2, 3];
    unsafe { mut_mod::xor_in_place(&mut ip, 0xff) };
    assert_eq!(ip, [0xfe, 0xfd, 0xfc]);

    let mut xs = [10u8, 20, 30];
    let ys = [5u8, 7];
    let r1 = unsafe { mut_mod::xor_and_read(&mut xs, &ys, 0x03) };
    assert_eq!(xs, [10 ^ 3, 20 ^ 3, 30 ^ 3]);
    assert_eq!(r1, (xs[0] as u64) + (xs[1] as u64) + (xs[2] as u64) + 12);

    let mut a = [1u8, 2];
    let mut b = [10u8, 20];
    let r3 = unsafe { mut_mod::swap_and_xor(&mut a, &mut b, 1) };
    assert_eq!(a, [11, 21]);
    assert_eq!(b, [1, 2]);
    assert_eq!(r3, 32 * 1000 + 3);

    let mut u16s = [100u16, 200];
    let r4 = unsafe { mut_mod::run_prefix_mut(10, 20, &[3, 4], &mut u16s, 50) };
    assert_eq!(u16s, [150, 250]);
    assert_eq!(r4, 37 + 150);
    println!("RS_MUT_OK");
}
"#,
    );
    run_cmd(
        &at,
        "rustc",
        &[
            "--edition=2024", "-D", "warnings", "rs_driver.rs",
            "-C", "link-arg=mut_mod.o",
            "-C", "link-arg=c_impl.o",
            "-o", "rs_driver",
        ],
    );
    assert_eq!(run_cmd(&at, "./rs_driver", &[]).trim(), "RS_MUT_OK");
}




