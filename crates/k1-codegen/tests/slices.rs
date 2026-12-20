#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{fs, process::Command};
#[path = "../../k1-corpus/tests/support/arena.rs"]
pub mod arena;
use heather_k1::Node::Const;
use heather_k1_codegen::{AbiType::*, ExportSpec, emit_c99_module};

#[test]
fn slices() {
    let mut m = arena::Module::default();
    m.extend(&heather_syntax_v2::parse_file(r#"
        inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
        fn add(a, b: Nat) -> Nat { match a { Zero => b, Succ(_, ih) => Succ(ih) } }
        fn length(xs: List<Nat>) -> Nat {
            match xs { Nil => 0, Cons(_, tail) => Succ(length(tail)) }
        }
        fn sum(xs: List<Nat>) -> Nat {
            match xs { Nil => 0, Cons(x, tail) => add(x, sum(tail)) }
        }
        fn copy(xs: List<Nat>) -> List<Nat> { xs }
    "#)).unwrap();
    let root = |name| Const(m.lookup(name).unwrap(), vec![]).expr();
    let (len, sum, copy) = (root("length"), root("sum"), root("copy"));
    let spec = |name, root, param, result, arena| ExportSpec {
        name, root, params: param, result, arena,
    };
    let module = emit_c99_module(m.env(), &[
        spec("length", &len, &[U64Slice], U64, false),
        spec("boxed", &len, &[Value], U64, true),
        spec("wrap", &copy, &[U64Slice], Value, true),
        spec("copy", &copy, &[U64Slice], U64Slice, true),
        spec("sum", &sum, &[U64Slice], U64, true),
        spec("plus", &root("add"), &[U64, U64], U64, true),
    ]).unwrap();
    let dir = std::env::temp_dir().join(format!("k1-slice-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("module.h"), module.header).unwrap();
    fs::write(dir.join("module.c"), module.implementation).unwrap();
    fs::write(dir.join("caller.c"), r#"
#include "module.h"
static Slot slots[8192];
static uint64_t xs[1000];
#define CHECK(test) do { if (!(test)) return __LINE__; } while (0)
int run(void) {
    Arena a = {0}; /* Direct operations need no slots. */
    CHECK(length(NULL, 0) == 0 && length(xs, 1000) == 1000);
    CHECK(sum(&a, NULL, 0) == 0 && !a.fault);
    for (size_t i = 0; i < 1000; ++i) xs[i] = i;
    CHECK(sum(&a, xs, 1000) == 499500 && !a.fault);
    CHECK(plus(&a, UINT64_MAX, 0) == UINT64_MAX && !a.fault);
    CHECK(plus(&a, 1, UINT64_MAX) == 0 && a.fault == OVERFLOW);
    a.fault = OK;
    uint64_t edge[] = {UINT64_MAX, 1};
    CHECK(sum(&a, edge, 1) == UINT64_MAX && !a.fault);
    CHECK(sum(&a, edge, 2) == 0 && a.fault == OVERFLOW);
    a.fault = OK;
    CHECK(sum(&a, NULL, 1) == 0 && a.fault == BAD_VALUE);
    a.fault = OK;
    CHECK(sum(&a, xs, SIZE_MAX) == 0 && a.fault == BAD_VALUE);
    a = (Arena){slots, 8192, OK};
    uint64_t out[2] = {0};
    CHECK(copy(&a, edge, 2, out, 2) == 2 && !a.fault);
    CHECK(out[0] == UINT64_MAX && out[1] == 1);
    CHECK(copy(&a, NULL, 0, NULL, 0) == 0 && !a.fault);
    CHECK(copy(&a, edge, 2, out, 1) == 0 && a.fault == NO_SPACE);
    a.fault = OK;
    CHECK(copy(&a, edge, 2, NULL, 1) == 0 && a.fault == BAD_VALUE);
    a = (Arena){slots, 8192, OK};
    Value list = wrap(&a, xs, 1000);
    CHECK(boxed(&a, list) == 1000 && !a.fault);
    return 0;
}
#ifdef STANDALONE
__asm__(".text\n.globl _start\n_start:\ncall run\nmov %eax,%edi\nmov $60,%eax\nsyscall\n");
#else
#include <time.h>
#include <stdio.h>
int main(void) {
    int status = run();
    if (status) return status;
    Arena a = {slots, 8192, OK};
    Value list = wrap(&a, xs, 1000);
    Arena saved = a;
    volatile uint64_t total = 0;
    clock_t start = clock();
    for (int i = 0; i < 1000000; i++) total += length(xs, 1000);
    clock_t mid = clock();
    for (int i = 0; i < 1000; i++) {
        a = saved;
        total += boxed(&a, list);
    }
    clock_t end = clock();
    CHECK(total == 1001000000 && !a.fault);
    printf("length ns/call: direct %.2f boxed %.2f\n",
        (mid-start)*1e3/CLOCKS_PER_SEC, (end-mid)*1e6/CLOCKS_PER_SEC);
    return 0;
}
#endif
"#).unwrap();
    let run = |cmd: &str, args: &[&str]| {
        let output = Command::new(cmd).current_dir(&dir).args(args).output().unwrap();
        assert!(output.status.success() && output.stderr.is_empty(), "{cmd} {args:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let gcc = |args: &[&str]| {
        let mut flags = vec!["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"];
        flags.extend_from_slice(args);
        run("gcc", &flags);
    };
    gcc(&["-ffreestanding", "-fno-builtin", "-c", "module.c"]);
    let nm = run("nm", &["-g", "module.o"]);
    let mut names: Vec<_> = nm.lines().map(|line| line.split_once(" T ").unwrap().1).collect();
    names.sort_unstable();
    assert_eq!(names, ["boxed", "copy", "length", "plus", "sum", "wrap"]);
    gcc(&["-ffreestanding", "-nostdlib", "-static", "-DSTANDALONE", "caller.c", "module.o", "-o", "elf"]);
    assert_eq!(run("nm", &["-u", "elf"]), "");
    run("./elf", &[]);
    gcc(&["caller.c", "module.o", "-o", "caller"]);
    eprint!("{}", run("./caller", &[]));
    if std::env::var_os("K1_SANITIZE").is_some() {
        gcc(&["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-no-pie",
            "caller.c", "module.c", "-o", "sanitized"]);
        run("./sanitized", &[]);
    }
    // The lazy backend must also work on ordinary folds. This sum forces
    // every recursive result, including across copying collections.
    let lazy = heather_k1_codegen::emit_lazy_bytes(m.env(), &sum).unwrap();
    fs::write(dir.join("lazy.h"), lazy.header).unwrap();
    fs::write(dir.join("lazy.c"), lazy.implementation).unwrap();
    fs::write(dir.join("bytes.c"), r#"
#include "lazy.h"
static K1Cell cells[1 << 20];
static uint8_t input[32768];
int main(void) {
    K1Stats s;
    size_t cap = sizeof cells / sizeof *cells;
    if (k1_bytes(NULL, 1, cells, cap, &s) != 3) return 1;
    if (k1_bytes(input, sizeof input, cells, 32, &s) != 1) return 2;
    for (size_t i = 0; i < sizeof input; ++i) input[i] = (uint8_t)i;
    if (k1_bytes(input, sizeof input, cells, cap, &s)) return 3;
    if (!s.collections || s.result != 128 * 255 * 256 / 2) return 4;
    if (k1_bytes(NULL, 0, cells, cap, &s) || s.result) return 5;
    return 0;
}
"#).unwrap();
    gcc(&["lazy.c", "bytes.c", "-o", "bytes"]);
    run("./bytes", &[]);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn rejects_other_element_types_and_layouts() {
    let mut m = arena::Module::default();
    m.extend(&heather_syntax_v2::parse_file(r#"
        inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
        inductive Bool { False, True }
        inductive Option<A> { None, Some(value: A) }
        fn flags(xs: List<Bool>) -> Nat { 0 }
        fn maybe(xs: Option<Nat>) -> Nat { 0 }
    "#)).unwrap();
    for name in ["flags", "maybe"] {
        let root = Const(m.lookup(name).unwrap(), vec![]).expr();
        assert!(heather_k1_codegen::emit_lazy_bytes(m.env(), &root).is_err());
        assert!(heather_k1_codegen::infer_c_abi(m.env(), &root).is_err());
        assert!(emit_c99_module(m.env(), &[ExportSpec {
            name, root: &root, params: &[U64Slice], result: U64, arena: true,
        }]).is_err());
    }
}
