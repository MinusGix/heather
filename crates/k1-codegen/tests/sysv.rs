#![forbid(unsafe_code)]

#[path = "../../k1-corpus/tests/support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Expr, Node::Const};
use heather_k1_codegen::{AbiType::*, ExportSpec, emit_c99_module};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path, process::Command};

fn root(m: &Module, name: &str) -> Expr {
    Const(m.lookup(name).unwrap(), vec![]).expr()
}

fn run(dir: &Path, command: &str, args: &[&str]) -> String {
    let out = Command::new(command)
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "{command} {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn reject_mismatches() {
    let mut m = Module::default();
    m.extend(&parse_file("fn identity(x: Nat) -> Nat { x }"))
        .unwrap();
    let id = root(&m, "identity");
    let spec = |name| ExportSpec {
        name,
        root: &id,
        params: &[U64],
        result: U64,
        arena: false,
    };
    for bad in [
        "",
        "1x",
        "a-b",
        "static",
        "apply",
        "fn_v3",
        "bool",
        "a\n#error",
    ] {
        assert!(emit_c99_module(m.env(), &[spec(bad)]).is_err());
    }
    assert!(emit_c99_module(m.env(), &[spec("f"), spec("f")]).is_err());
    for params in [&[][..], &[U64, U64], &[Bool], &[Value]] {
        assert!(
            emit_c99_module(
                m.env(),
                &[ExportSpec {
                    params,
                    ..spec("f")
                }]
            )
            .is_err()
        );
    }
    assert!(
        emit_c99_module(
            m.env(),
            &[ExportSpec {
                result: Bool,
                ..spec("f")
            }]
        )
        .is_err()
    );
}

#[test]
fn separate_c_caller() {
    let mut m = Module::default();
    for source in [
        include_str!("../../k1-corpus/corpus/nat_arith.hthr"),
        include_str!("../../k1-corpus/wave1/certified_lookup.hthr"),
        r#"
        fn factorial(n: Nat) -> Nat {
            match n { Zero => 1, Succ(k, ih) => mul(ih, Succ(k)) }
        }
        fn flip(b: Bool) -> Bool { match b { False => True, True => False } }
        fn two(a, b: Nat) -> List<Nat> { Cons(a, Cons(b, Nil)) }
        fn length(xs: List<Nat>) -> Nat {
            match xs { Nil => 0, Cons(_, tail) => Succ(length(tail)) }
        }
        fn valid(k: Unit, v: Nat) -> Sort { v == v }
        fn equal(x, y: Unit) -> Or::<x == y, x == y → Empty> { Inl::<x == y, x == y → Empty>(Refl()) }
        fn row(v: Nat) -> CertifiedEntry<Unit, Nat>(valid) { CertifiedEntry::mk(Triv, v, Refl(v)) }
        fn certified(v: Nat, fallback: Nat, present: Bool) -> Nat {
            lookup_option_payload(fallback, lookup(valid, equal, Triv,
                match present { True => Cons(row(v), Nil), False => Nil }))
        }
        "#,
    ] {
        m.extend(&parse_file(source)).unwrap();
    }
    let add = root(&m, "add");
    let fact = root(&m, "factorial");
    let flip = root(&m, "flip");
    let two = root(&m, "two");
    let length = root(&m, "length");
    let certified = root(&m, "certified");
    use heather_k1::Node::{Lam, Nat, Sigma, Snd, Var};
    let second = Lam(
        Sigma(Nat.expr(), Nat.expr()).expr(),
        Snd(Var(0).expr()).expr(),
    )
    .expr();
    let successor = Lam(Nat.expr(), heather_k1::Node::Succ(Var(0).expr()).expr()).expr();
    let specs = [
        ExportSpec {
            name: "successor",
            root: &successor,
            params: &[U64],
            result: U64,
            arena: true,
        },
        ExportSpec {
            name: "second",
            root: &second,
            params: &[Value],
            result: U64,
            arena: true,
        },
        ExportSpec {
            name: "add",
            root: &add,
            params: &[U64, U64],
            result: U64,
            arena: false,
        },
        ExportSpec {
            name: "factorial",
            root: &fact,
            params: &[U64],
            result: U64,
            arena: false,
        },
        ExportSpec {
            name: "flip",
            root: &flip,
            params: &[Bool],
            result: Bool,
            arena: false,
        },
        ExportSpec {
            name: "two",
            root: &two,
            params: &[U64, U64],
            result: Value,
            arena: true,
        },
        ExportSpec {
            name: "list_len",
            root: &length,
            params: &[Value],
            result: U64,
            arena: true,
        },
        ExportSpec {
            name: "certified_lookup",
            root: &certified,
            params: &[U64, U64, Bool],
            result: U64,
            arena: false,
        },
    ];
    let module = emit_c99_module(m.env(), &specs).unwrap();
    let dir = std::env::temp_dir().join(format!("k1-sysv-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("k1_mod.c"), module.implementation).unwrap();
    fs::write(dir.join("k1_mod.h"), module.header).unwrap();
    fs::write(
        dir.join("caller.c"),
        r#"
#include "k1_mod.h"
#include "k1_mod.h"
#include <assert.h>
int main(void) {
    assert(add(2, 40) == 42 && add(0, UINT64_MAX) == UINT64_MAX);
    assert(factorial(0) == 1 && factorial(5) == 120);
    assert(flip(false) && !flip(true));
    assert(certified_lookup(77, 8, true) == 77);
    assert(certified_lookup(77, 8, false) == 8);
    Slot slots[128];
    Arena a = {slots, 128, OK};
    assert(successor(&a, UINT64_MAX - 1) == UINT64_MAX && a.fault == OK);
    assert(successor(&a, UINT64_MAX) == 0 && a.fault == OVERFLOW);
    a = (Arena){slots, 128, OK};
    Value xs = two(&a, 17, 18);
    assert(!a.fault && xs.kind == DATA && xs.items[0].value.number == 17);
    assert(list_len(&a, xs) == 2 && !a.fault);
    /* Simulate a layout mismatch. Never read past a one-slot record. */
    Slot fields[1] = {0};
    Value short_pair = {.kind=PAIR, .items=fields, .length=1};
    assert(second(&a, short_pair) == 0 && a.fault == BAD_VALUE);
    a = (Arena){slots, 128, OK};
    assert(second(&a, (Value){.kind=CLOSURE}) == 0 && a.fault == BAD_VALUE);
    a = (Arena){slots, 128, OK};
    assert(second(&a, (Value){.kind=PAIR, .length=2}) == 0 && a.fault == BAD_VALUE);
    a = (Arena){slots, 0, OK};
    assert(list_len(&a, xs) == 0 && a.fault == NO_SPACE);
    return 0;
}
"#,
    )
    .unwrap();
    let mut flags = vec!["-std=c99", "-Wall", "-Wextra", "-Werror"];
    let mut object = flags.clone();
    object.extend([
        "-ffreestanding",
        "-fno-builtin",
        "-nostdlib",
        "-c",
        "k1_mod.c",
    ]);
    run(&dir, "gcc", &object);
    let nm = run(&dir, "nm", &["-g", "k1_mod.o"]);
    let mut symbols = nm
        .lines()
        .map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            assert_eq!(fields[1], "T", "{nm}");
            fields[2]
        })
        .collect::<Vec<_>>();
    symbols.sort_unstable();
    assert_eq!(
        symbols,
        [
            "add",
            "certified_lookup",
            "factorial",
            "flip",
            "list_len",
            "second",
            "successor",
            "two"
        ]
    );
    if std::env::var_os("K1_SANITIZE").is_some() {
        flags.extend([
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "-no-pie",
        ]);
        let mut instrumented = flags.clone();
        instrumented.extend(["-c", "k1_mod.c"]);
        run(&dir, "gcc", &instrumented);
    }
    let mut caller = flags.clone();
    caller.extend(["-c", "caller.c"]);
    run(&dir, "gcc", &caller);
    flags.extend(["caller.o", "k1_mod.o", "-o", "caller"]);
    run(&dir, "gcc", &flags);
    run(&dir, "./caller", &[]);
    fs::remove_dir_all(dir).unwrap();
}
