use heather_k1::{Env, Expr, Kind, Node::*};
use heather_k1_codegen::{Value, erase};
use std::{
    fs,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

pub const FUEL: u64 = 50_000_000;
// Observe only after WHNF at each demanded node. Fixtures use Nat fields,
// direct recursive children and evidence. Infer closed field arguments
// independently of the lowering pass, including instantiated parameters.
pub fn kernel(env: &Env, e: &Expr) -> String {
    let w = env.whnf(0, e, FUEL).unwrap();
    match &*w {
        NatLit(i) => i.to_string(),
        Zero => "0".into(),
        Succ(x) => (kernel(env, x).parse::<u64>().unwrap() + 1).to_string(),
        Triv(_) => "()".into(),
        Pair(_, x, y) => format!("({},{})", kernel(env, x), kernel(env, y)),
        _ => {
            let (h, args) = w.spine();
            let Const(i, _) = **h else { panic!("{w:?}") };
            let Kind::Ctor {
                minor, ref fields, ..
            } = env.decl(i).unwrap().kind
            else {
                panic!()
            };
            let xs = fields
                .iter()
                .zip(&args[args.len() - fields.len()..])
                .filter(|(_, x)| {
                    let ty = env.infer(0, x, FUEL).unwrap();
                    !matches!(
                        *env.whnf(0, &ty, FUEL).unwrap(),
                        Id(..) | SEq(..) | Squash(_)
                    )
                })
                .map(|(_, x)| kernel(env, x))
                .collect::<Vec<_>>();
            format!("{minor}[{}]", xs.join(","))
        }
    }
}

fn observe(x: &Value<'_>) -> String {
    match x {
        Value::Unit => "()".into(),
        Value::Pair(xs) => format!("({},{})", observe(&xs[0]), observe(&xs[1])),
        Value::Nat(i) => i.to_string(),
        Value::Data(tag, xs, _) => format!(
            "{tag}[{}]",
            xs.iter().map(observe).collect::<Vec<_>>().join(",")
        ),
        _ => panic!("{x:?}"),
    }
}

const DRIVER: &str = r#"
#include "runtime.h"
Value k1_run(Arena *);
#include <stdio.h>
#include <inttypes.h>
static void show(Value x) {
    if (x.kind == UNIT) printf("()");
    else if (x.kind == NAT) printf("%" PRIu64, x.number);
    else if (x.kind == PAIR) {
        putchar('('); show(x.items[0].value); putchar(','); show(x.items[1].value); putchar(')');
    } else if (x.kind == DATA) {
        printf("%" PRIu64 "[", x.number);
        for (size_t i = 0; i < x.length; ++i) {
            if (i) putchar(',');
            show(x.items[i].value);
        }
        putchar(']');
    } else printf("unexpected");
}
int main(void) {
    static Slot slots[CAPACITY ? CAPACITY : 1];
    Arena arena = {slots, CAPACITY, OK};
    Value result = k1_run(&arena);
    if (arena.fault) printf("fault %d", arena.fault);
    else show(result);
    return 0;
}
"#;

pub fn compiled(src: String, capacity: usize, expected: &str) {
    let Some(cc) = ["cc", "gcc", "clang"]
        .into_iter()
        .find(|cc| Command::new(cc).arg("--version").output().is_ok())
    else {
        eprintln!("no C compiler, skipping C oracle");
        return;
    };
    compiled_with(cc, src, capacity, expected);
}

pub fn compiled_with(cc: &str, src: String, capacity: usize, expected: &str) {
    check_c(cc, src, capacity, Some(expected));
}

// None expects GCC's x86-64 trap instruction (SIGILL).
pub fn check_c(cc: &str, src: String, capacity: usize, expected: Option<&str>) {
    static ID: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "k1-{}-{}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("test.c"), DRIVER).unwrap();
    fs::write(dir.join("runtime.h"), include_str!("../../src/runtime.h")).unwrap();
    fs::write(dir.join("program.c"), src).unwrap();
    assert!(
        Command::new(cc)
            .current_dir(&dir)
            .args([
                "-std=c99",
                "-ffreestanding",
                "-fno-builtin",
                "-nostdlib",
                "-c",
                "-Wall",
                "-Wextra",
                "-Werror",
                "program.c"
            ])
            .status()
            .unwrap()
            .success()
    );
    match Command::new("nm")
        .current_dir(&dir)
        .args(["-g", "program.o"])
        .output()
    {
        Ok(out) => {
            assert!(out.status.success());
            let symbols = String::from_utf8(out.stdout).unwrap();
            assert_eq!(
                symbols.split_whitespace().skip(1).collect::<Vec<_>>(),
                ["T", "k1_run"],
                "{symbols}"
            );
            eprintln!("nm -g program.o: {}", symbols.trim());
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => eprintln!("nm unavailable"),
        Err(e) => panic!("{e}"),
    }
    #[cfg(all(
        target_os = "linux",
        target_arch = "x86_64",
        target_pointer_width = "64"
    ))]
    if let Some(n) = expected.and_then(|s| s.parse::<u64>().ok()) {
        standalone(cc, &dir, n, capacity);
    }
    let mut hosted = Command::new(cc);
    hosted
        .current_dir(&dir)
        .args(["-std=c99", "-Wall", "-Wextra", "-Werror", "test.c"]);
    let sanitize = std::env::var_os("K1_SANITIZE").is_some();
    if sanitize {
        // Instrument both translation units. Keep the freestanding object check above.
        hosted.args([
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "-no-pie",
            "program.c",
        ]);
    } else {
        hosted.arg("program.o");
    }
    assert!(
        hosted
            .args(["-o", "test"])
            .arg(format!("-DCAPACITY={capacity}"))
            .status()
            .unwrap()
            .success()
    );
    let out = Command::new(dir.join("test")).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    let Some(expected) = expected else {
        #[cfg(unix)]
        assert_eq!(std::os::unix::process::ExitStatusExt::signal(&out.status), Some(4));
        assert!(out.stdout.is_empty() && out.stderr.is_empty(), "{out:?}");
        return;
    };
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    if sanitize {
        assert!(
            out.stderr.is_empty(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
}

pub fn oracle(env: &Env, e: Expr, expected: &str) {
    assert_eq!(kernel(env, &e), expected);
    let p = erase(env, &e).unwrap();
    assert_eq!(observe(&p.run(FUEL).unwrap()), expected);
    compiled(p.c99(), 8192, expected);
}

// The kernel supplies a 16-byte aligned stack at ELF entry. A real call
// supplies the return address expected by the SysV C ABI.
#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    target_pointer_width = "64"
))]
fn standalone(cc: &str, dir: &std::path::Path, expected: u64, capacity: usize) {
    fs::write(
        dir.join("start.c"),
        r#"
#include "runtime.h"
Value k1_run(Arena *);
int check(void) {
    static Slot slots[CAPACITY ? CAPACITY : 1];
    Arena arena = {slots, CAPACITY, OK};
    Value result = k1_run(&arena);
    return arena.fault || result.kind != NAT || result.number != EXPECTED;
}
__asm__(".text\n.globl _start\n_start:\n"
        "call check\nmov %eax, %edi\nmov $60, %eax\nsyscall\n");
"#,
    )
    .unwrap();
    let link = Command::new(cc)
        .current_dir(dir)
        .args([
            "-std=c99",
            "-ffreestanding",
            "-fno-builtin",
            "-nostdlib",
            "-static",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wl,-e,_start",
            "start.c",
            "program.o",
            "-o",
            "standalone",
        ])
        .arg(format!("-DCAPACITY={capacity}"))
        .arg(format!("-DEXPECTED=UINT64_C({expected})"))
        .output()
        .unwrap();
    eprintln!("{cc} -nostdlib -static: {link:?}");
    assert!(link.status.success());
    let undefined = Command::new("nm")
        .current_dir(dir)
        .args(["-u", "standalone"])
        .output()
        .unwrap();
    assert!(
        undefined.status.success() && undefined.stdout.is_empty(),
        "{undefined:?}"
    );
    assert!(
        Command::new(dir.join("standalone"))
            .status()
            .unwrap()
            .success()
    );
}
