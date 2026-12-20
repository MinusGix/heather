//! Linux x86-64. Set K1_KEEP_ELF=1 to retain the generated artifacts.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

use heather_elab_v2::Module;
use heather_k1::{Decl, LevelExpr, Node::*, wire};
use heather_k1_codegen::{AbiType::*, ExportSpec, emit_c99_module};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path, process::Command};

fn load() -> Module {
    let mut m = Module::default();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../k1-corpus/selfcheck");
    for name in ["level", "expr", "check", "decoder", "examples"] {
        let src = fs::read_to_string(dir.join(format!("{name}.hthr"))).unwrap();
        let mut ast = parse_file(&src);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        ast.roots
            .drain(..src.lines().take_while(|l| l.starts_with("import ")).count());
        m.extend(&ast).unwrap();
    }
    m
}

#[test]
fn selfcheck_elf() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(exercise)
        .unwrap()
        .join()
        .unwrap();
}
fn exercise() {
    let m = load();
    let root = Const(m.lookup("check_numeral").unwrap(), vec![]).expr();
    let module = emit_c99_module(
        m.env(),
        &[ExportSpec {
            name: "check_numeral",
            root: &root,
            params: &[Value],
            result: U64,
            arena: true,
        }],
    )
    .unwrap();
    let dir = std::env::temp_dir().join(format!("k1-selfcheck-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("checker.c"), module.implementation).unwrap();
    fs::write(dir.join("checker.h"), module.header).unwrap();
    fs::write(dir.join("caller.c"), CALLER).unwrap();
    build(&dir);
    let n = Nat.expr();
    let mut kernel_time = std::time::Duration::ZERO;
    for (name, body, ok) in [
        ("zero", Zero.expr(), true),
        ("nat", n.clone(), false),
        ("one", Succ(Zero.expr()).expr(), true),
        ("bad-succ", Succ(n.clone()).expr(), false),
    ] {
        let bytes = wire::encode(&[Decl::Def {
            univ_params: 0,
            ty: n.clone(),
            body,
            reducible: true,
        }])
        .unwrap();
        let expected = u64::from(wire::replay(&bytes, wire::Limits::default()).is_ok());
        assert_eq!(expected, u64::from(ok), "{name}");
        let ctor = |name| {
            Const(m.lookup(name).unwrap(), vec![LevelExpr::zero()])
                .expr()
                .app(n.clone())
        };
        let list = bytes.iter().rev().fold(ctor("Nil"), |xs, &b| {
            ctor("Cons").app(NatLit(b.into()).expr()).app(xs)
        });
        let call = root.clone().app(list);
        let start = std::time::Instant::now();
        let verdict = m.env().whnf(0, &call, 10_000_000).unwrap();
        kernel_time += start.elapsed();
        assert!(
            m.env()
                .def_eq(0, &verdict, &NatLit(expected).expr(), 10000)
                .unwrap()
        );
        let p = heather_k1_codegen::erase(m.env(), &call).unwrap();
        assert!(
            matches!(p.run(50_000_000).unwrap(), heather_k1_codegen::Value::Nat(v) if v == expected)
        );
        let input = dir.join(format!("{name}.k1w"));
        fs::write(&input, bytes).unwrap();
        for exe in ["caller", "standalone"] {
            let out = Command::new(dir.join(exe))
                .stdin(fs::File::open(&input).unwrap())
                .output()
                .unwrap();
            assert_eq!(
                out.status.code(),
                Some(1 - expected as i32),
                "{exe} {out:?}"
            );
            assert!(
                out.stderr.is_empty(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            eprint!("{}", String::from_utf8_lossy(&out.stdout));
        }
    }
    eprintln!("debug K1 WHNF total for four files: {kernel_time:?}");
    if std::env::var_os("K1_KEEP_ELF").is_some() {
        eprintln!("checker artifacts in {}", dir.display());
    } else {
        fs::remove_dir_all(dir).unwrap();
    }
}

fn build(dir: &Path) {
    let run = |program: &str, args: &[&str]| {
        let out = Command::new(program)
            .current_dir(dir)
            .args(args)
            .output()
            .unwrap();
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "{program} {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    let flags = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-O1"];
    let gcc = |args: &[&str]| run("gcc", &[&flags[..], args].concat());
    gcc(&["-ffreestanding", "-fno-builtin", "-c", "checker.c"]);
    let symbols = run("nm", &["-g", "checker.o"]);
    let fields: Vec<_> = symbols.split_whitespace().collect();
    assert_eq!(&fields[1..], &["T", "check_numeral"], "{symbols}");
    gcc(&[
        "-DSTANDALONE",
        "-ffreestanding",
        "-nostdlib",
        "-static",
        "-Wl,-e,_start",
        "caller.c",
        "checker.o",
        "-o",
        "standalone",
    ]);
    assert!(run("nm", &["-u", "standalone"]).is_empty());
    assert!(
        fs::read(dir.join("standalone"))
            .unwrap()
            .starts_with(b"\x7fELF")
    );

    // Run separately without a virtual memory cap for ASan's shadow mapping.
    if std::env::var_os("K1_SANITIZE").is_some() {
        gcc(&[
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "-no-pie",
            "caller.c",
            "checker.c",
            "-o",
            "caller",
        ]);
    } else {
        gcc(&["-c", "caller.c"]);
        gcc(&["caller.o", "checker.o", "-o", "caller"]);
    }
}

// The adapter only marshals bytes into List<Nat>. The exported K1 function
// consumes the entire stream. Exit 0 accepts, 1 rejects, 2 reports a fault.
const CALLER: &str = r#"
#include "checker.h"
static unsigned char bytes[65];
static Slot cells[64][2], storage[262144];

static int check(size_t n) {
    if (n > 64) return 2;
    Value xs = {.kind=DATA, .number=2}; /* Nil, after parameter and motive */
    while (n) {
        Slot *pair = cells[--n];
        pair[0].value = (Value){.kind=NAT, .number=bytes[n]};
        pair[1] = (Slot){.value=xs, .recursive=1};
        xs = (Value){.kind=DATA, .number=3, .items=pair, .length=2};
    }
    Arena arena = {storage, sizeof storage / sizeof *storage, OK};
    uint64_t verdict = check_numeral(&arena, xs);
    if (arena.fault || verdict > 1) return 2;
    return verdict ? 0 : 1;
}

#ifdef STANDALONE
int run(void) {
    size_t n = 0;
    while (n < sizeof bytes) {
        long got;
        __asm__ volatile("syscall" : "=a"(got)
            : "a"(0), "D"(0), "S"(bytes+n), "d"(sizeof bytes-n)
            : "rcx", "r11", "memory");
        if (got < 0) return 2;
        if (!got) break;
        n += (size_t)got;
    }
    return check(n);
}
__asm__(".text\n.globl _start\n_start:\n"
        "call run\nmov %eax,%edi\nmov $60,%eax\nsyscall\n");
#else
#include <stdio.h>
#include <time.h>
int main(void) {
    size_t n = fread(bytes, 1, sizeof bytes, stdin);
    if (ferror(stdin)) return 2;
    int result = check(n);
    clock_t start = clock();
    for (int i=0; i<100; ++i) if (check(n) != result) return 2;
    printf("C CPU us/file: %.2f\n", (clock() - start) * 10000.0 / CLOCKS_PER_SEC);
    return result;
}
#endif
"#;
