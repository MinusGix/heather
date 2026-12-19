#![forbid(unsafe_code)]
use heather_elab_v2::Module as Old;
use heather_elab_v2_arena::Module as New;
use std::{fmt::Write, hint::black_box, time::Instant};

fn main() {
    let mut args = std::env::args().skip(1);
    let engine = args.next().unwrap();
    let mode = args.next().unwrap();
    let n: usize = args.next().unwrap().parse().unwrap();
    let setup = match mode.as_str() {
        "coind" | "observe" => "coinductive Stream { head: Nat, tail: Stream }
            axiom P(i: Nat): Sort;",
        "match" | "nested" | "mutual" => "",
        _ => panic!("unknown workload"),
    };
    let mut src = String::new();
    for i in 0..n {
        match mode.as_str() {
            "match" => writeln!(src, "fn f{i}(n: Nat) -> n == n {{
                match n : |k: Nat| k == k {{
                    Zero => Refl(), Succ(Zero) => Refl(), Succ(Succ(j)) => Refl()
                }} }}"),
            "nested" => writeln!(src, "fn f{i}(n: Nat) -> Nat {{
                match n {{ Zero => 0, Succ(Zero) => 1, Succ(Succ(j)) => j }} }}"),
            "mutual" => writeln!(src, "mutual {{
                inductive T{i} {{ Leaf{i}, Node{i}(f: F{i}) }}
                inductive F{i} {{ More{i}(t: T{i}) }} }}"),
            _ if i % 2 == 0 => writeln!(src, "fn from{i}(n: Nat) -> Stream {{
                corec Stream n {{ head => |k: Nat| k, tail => |k: Nat| Succ(k) }} }}"),
            "observe" => writeln!(src, "fn read{i}(n: Nat) -> Nat {{ from{}(n).tail.head }}", i-1),
            _ => writeln!(src, "fn cast{i}(n: Nat, x: P(from{}(n).tail.head)) -> P(Succ(n)) {{ x }}", i-1),
        }.unwrap();
    }
    let setup = heather_syntax_v2::parse_file(setup);
    let ast = heather_syntax_v2::parse_file(&src);
    macro_rules! measure {
        ($module:ty) => {{
            let mut module = <$module>::default();
            module.extend_with(&setup, drop).unwrap();
            let start = Instant::now();
            let mut decls = Vec::with_capacity(n);
            module.extend_with(&ast, |d| decls.push(d)).unwrap();
            let seconds = start.elapsed().as_secs_f64();
            assert_eq!(decls.len(), n);
            println!("{mode} {n} {:.3} {:.0}", seconds * 1000., n as f64 / seconds);
            black_box((&module, &decls));
        }};
    }
    match engine.as_str() {
        "old" => measure!(Old),
        "new" => measure!(New),
        _ => panic!("use old or new"),
    }
}
