//! Linux x86-64. Set K1_KEEP_ELF=1 to retain the generated artifacts.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

#[path = "../../k1-corpus/tests/support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{CtorDecl, Decl, IndBlock, IndDecl, LevelExpr, Node::*, wire};
use heather_k1_codegen::{AbiType::*, ExportSpec, emit_c99_module};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path, process::Command};

fn load() -> (Module, Vec<Decl>) {
    let mut decls = Vec::new();
    let mut m = Module::default();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../k1-corpus/selfcheck");
    for name in ["level", "expr", "check", "decoder", "examples"] {
        let src = fs::read_to_string(dir.join(format!("{name}.hthr"))).unwrap();
        let mut ast = parse_file(&src);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        ast.roots
            .drain(..src.lines().take_while(|l| l.starts_with("import ")).count());
        m.extend_with(&ast, |d| decls.push(d)).unwrap();
    }
    (m, decls)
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
    let (m, _) = load();
    let root = Const(m.lookup("decode_and_check").unwrap(), vec![]).expr();
    let module = emit_c99_module(
        m.env(),
        &[ExportSpec {
            name: "decode_and_check",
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
    build(&dir, "decode_and_check");
    let def = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: true };
    let c = |i| Const(i, vec![]).expr();
    let n = Nat.expr();
    let z = Zero.expr();
    let sort = Sort(LevelExpr::zero()).expr();
    let inc = def(
        Pi(n.clone(), n.clone()).expr(),
        Lam(n.clone(), Succ(Var(0).expr()).expr()).expr(),
    );
    let one = def(n.clone(), c(0).app(z.clone()));
    let proof = def(
        Id(n.clone(), c(1), c(1)).expr(),
        Refl(n.clone(), c(1)).expr(),
    );
    // Conversion must contract the application to accept Refl at this type.
    let redex = Lam(n.clone(), Var(0).expr()).expr().app(z.clone());
    let beta = def(
        Id(n.clone(), redex, z.clone()).expr(),
        Refl(n.clone(), z.clone()).expr(),
    );
    let color = Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: LevelExpr::zero(),
            ctors: vec![CtorDecl { fields: vec![], result_indices: vec![] }; 2],
        }],
    });
    // A constant reflexivity proof cannot identify an arbitrary loop with refl.
    let loops = Id(n.clone(), z.clone(), z.clone()).expr();
    let refl = Refl(n.clone(), z.clone()).expr();
    let conclusion = Id(loops.clone(), Var(0).expr(), refl).expr();
    let k = Pi(loops.clone(), conclusion).expr();
    let fake = Lam(loops.clone(), Refl(loops, Var(0).expr()).expr()).expr();
    let mut kernel_time = std::time::Duration::ZERO;
    let mut compiled_us = 0.0;
    let cases = [
        ("zero", vec![def(n.clone(), z.clone())], true),
        ("one", vec![def(n.clone(), Succ(z).expr())], true),
        ("bad-body", vec![def(n.clone(), n.clone())], false),
        ("bad-succ", vec![def(n.clone(), Succ(n.clone()).expr())], false),
        ("beta", vec![beta], true),
        ("increment", vec![inc.clone(), one, proof], true),
        ("enum", vec![color.clone(), def(c(0), c(2)), def(c(0), c(4))], true),
        ("bad-ctor", vec![color, def(c(0), c(3))], false),
        ("sort-in-sort", vec![def(sort.clone(), sort)], false),
        ("bad-argument", vec![inc, def(n.clone(), c(0).app(n.clone()))], false),
        ("unknown", vec![def(n.clone(), c(1))], false),
        ("fake-k", vec![def(k, fake)], false),
    ];
    let mut files: Vec<_> = cases.into_iter()
        .map(|(name, decls, ok)| (name, wire::encode(&decls).unwrap(), ok))
        .collect();
    // Change the Succ child from the preceding Zero to a self-reference.
    let mut cycle = wire::encode(&[def(n.clone(), Succ(Zero.expr()).expr())]).unwrap();
    assert_eq!(&cycle[8..15], &[25, 26, 27, 1, 0, 0, 0]);
    cycle[11] = 2;
    files.push(("cycle", cycle, false));
    for (name, bytes, ok) in files {
        eprint!("{name} ({} bytes) ", bytes.len());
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
            if exe == "caller" {
                let us: f64 = std::str::from_utf8(&out.stdout).unwrap().trim().parse().unwrap();
                compiled_us += us;
                eprintln!("verdict {expected}, C {us} us");
            }
        }
    }
    eprintln!("debug K1 WHNF {kernel_time:?}, C {compiled_us} us, {:.1}x",
        kernel_time.as_secs_f64() * 1e6 / compiled_us);
    if std::env::var_os("K1_KEEP_ELF").is_some() {
        eprintln!("checker artifacts in {}", dir.display());
    } else {
        fs::remove_dir_all(dir).unwrap();
    }
}

fn build(dir: &Path, symbol: &str) {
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
    assert!(run("nm", &["-u", "checker.o"]).is_empty());
    let symbols = run("nm", &["-g", "checker.o"]);
    let fields: Vec<_> = symbols.split_whitespace().collect();
    assert_eq!(&fields[1..], &["T", symbol], "{symbols}");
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
    let elf = fs::read(dir.join("standalone")).unwrap();
    assert!(elf.starts_with(b"\x7fELF\x02\x01")); // ELF64, little endian
    assert_eq!(&elf[16..20], &[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    let headers = run("readelf", &["-l", "standalone"]);
    assert!(!headers.contains("INTERP") && !headers.contains("DYNAMIC"));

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
#define _POSIX_C_SOURCE 200809L
#include "checker.h"
enum { CAPACITY = 256 };
static unsigned char bytes[CAPACITY + 1];
static Slot cells[CAPACITY][2], storage[1048576];

static int check(size_t n) {
    if (n > CAPACITY) return 2;
    Value xs = {.kind=DATA, .number=2}; /* Nil, after parameter and motive */
    while (n) {
        Slot *pair = cells[--n];
        pair[0].value = (Value){.kind=NAT, .number=bytes[n]};
        pair[1] = (Slot){.value=xs, .recursive=1};
        xs = (Value){.kind=DATA, .number=3, .items=pair, .length=2};
    }
    Arena arena = {storage, sizeof storage / sizeof *storage, OK};
    uint64_t verdict = decode_and_check(&arena, xs);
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
    struct timespec start, end;
    if (clock_gettime(CLOCK_MONOTONIC, &start)) return 2;
    for (int i=0; i<100; ++i) if (check(n) != result) return 2;
    if (clock_gettime(CLOCK_MONOTONIC, &end)) return 2;
    double us = (end.tv_sec - start.tv_sec) * 1e6 + (end.tv_nsec - start.tv_nsec) / 1e3;
    printf("%.2f\n", us / 100);
    return result;
}
#endif
"#;

#[test]
fn full_replay() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(replay)
        .unwrap()
        .join()
        .unwrap();
}

fn replay() {
    let (m, mut decls) = load();
    let root = Const(m.lookup("decode_and_check").unwrap(), vec![]).expr();
    let module = heather_k1_codegen::emit_lazy_bytes(m.env(), &root).unwrap();
    let dir = std::env::temp_dir().join(format!("k1-full-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    eprintln!("replay artifacts in {}", dir.display());
    fs::write(dir.join("checker.c"), module.implementation).unwrap();
    fs::write(dir.join("checker.h"), module.header).unwrap();
    fs::write(dir.join("caller.c"), include_str!("full_replay.c")).unwrap();
    let ff = include_bytes!("../../k1-corpus/selfcheck/ff.k1w");
    // FM had 11,750 nodes; GB pinned 11,932; GE bumped to 11,950 (208 decls).
    // HB added J, Squash, and CoIndDecl checking (222 decls, 14,378 nodes).
    // HJ adds the v2 struct decoder and shares structurally equal nodes.
    let current = wire::encode(&decls).unwrap();
    // Keep the wire well formed and change only the final proof.
    let Some(Decl::Def { body, .. }) = decls.last_mut() else { unreachable!() };
    *body = NatLit(0).expr();
    let bad = wire::encode(&decls).unwrap();
    let files = [
        ("ff", &ff[..], 196, 10_471, true),
        ("current", &current[..], 226, 8_883, true),
        ("bad", &bad[..], 226, 8_882, false),
    ];
    for (name, bytes, count, nodes, ok) in files {
        assert_eq!(wire::decode(bytes).unwrap().len(), count);
        assert_eq!(u32::from_le_bytes(bytes[4..8].try_into().unwrap()), nodes);
        assert_eq!(wire::replay(bytes, wire::Limits::default()).is_ok(), ok);
        fs::write(dir.join(format!("{name}.k1w")), bytes).unwrap();
    }
    build(&dir, "k1_bytes");
    if std::env::var_os("K1_SANITIZE").is_some() {
        let out = Command::new(dir.join("caller"))
            .stdin(fs::File::open(dir.join("current.k1w")).unwrap())
            .output()
            .unwrap();
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    }
    for (name, bytes, count, nodes, ok) in files {
        let start = std::time::Instant::now();
        let out = Command::new(dir.join("standalone"))
            .stdin(fs::File::open(dir.join(format!("{name}.k1w"))).unwrap())
            .output().unwrap();
        eprintln!("{name} {count} declarations, {nodes} nodes, {} bytes in {:?}",
            bytes.len(), start.elapsed());
        assert_eq!(out.status.code(), Some(i32::from(!ok)), "{out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(out.stdout.len(), 48);
        let stats: Vec<_> = out.stdout.as_chunks::<8>().0.iter()
            .map(|&b| u64::from_le_bytes(b)).collect();
        eprintln!("result, allocations, peak, live, collections, RSS KiB: {stats:?}");
        assert!(stats[4] > 0);
        assert_eq!(stats[0], u64::from(ok));
    }
    if std::env::var_os("K1_KEEP_ELF").is_none() {
        fs::remove_dir_all(dir).unwrap();
    }
}
