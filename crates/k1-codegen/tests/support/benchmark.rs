//! cargo test --release -p heather-k1-codegen --test wave2_codegen -- --ignored --nocapture
use super::{CASES, Case, load, root, transparent, timing::{median, runtime}};
use heather_k1_codegen::erase;
use std::{fs, path::Path, time::Instant};

const LOOKUP: Case = Case {
    name: "certified_lookup",
    calls: "fn valid(k: Unit, v: Nat) -> Sort { v == v }
            fn equal(x, y: Unit) -> Or::<x == y, x == y → Empty> { Inl(Refl(x)) }
            fn row -> CertifiedEntry<Unit, Nat>(valid) { MkCertifiedEntry(Triv, 5, Refl(5)) }
            fn hit -> Option<Nat> { lookup(valid, equal, Triv, Cons(row, Cons(row, Nil))) }
            fn answer -> Nat { lookup_option_payload(9, hit) }",
    expected: "5",
};

fn measure(case: &Case, dir: &Path) {
    let compile = || {
        let start = Instant::now();
        let (m, decls) = load(case);
        let e = root(&m, "answer");
        let replay = (case.name == "parser_combinators").then(|| transparent(decls, &m));
        let p = erase(replay.as_ref().unwrap_or(m.env()), &e).unwrap();
        let src = p.c99();
        (start.elapsed().as_secs_f64() * 1000.0, m, e, p, src)
    };
    let (ms, m, e, p, src) = compile();
    let times = std::array::from_fn(|i| if i == 0 { ms } else { compile().0 });
    let expected = case.expected.parse().unwrap();
    let (text, bytes, k, ir, c) = runtime(dir, m.env(), &e, &p, &src, expected);
    println!(
        "{} {:.3} {} {text} {bytes} {k:.6} {ir:.6} {c:.6} {:.2} {:.2} {:.2}",
        case.name,
        median(times),
        src.len(),
        k / ir,
        k / c,
        ir / c
    );
}

#[test]
#[ignore = "release timing requires gcc and GNU size"]
fn release() {
    if cfg!(debug_assertions) {
        panic!("use --release");
    }
    let dir = std::env::temp_dir().join(format!("k1-wave2-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    println!("module compile_ms C_bytes text_bytes object_bytes k1_us IR_us C_us k1/IR k1/C IR/C");
    measure(&LOOKUP, &dir);
    for name in ["list", "tree", "parser_combinators", "nat"] {
        measure(CASES.iter().find(|c| c.name == name).unwrap(), &dir);
    }
    fs::remove_dir_all(dir).unwrap();
}
