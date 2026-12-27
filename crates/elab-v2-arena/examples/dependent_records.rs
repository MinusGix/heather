#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_syntax_v2::parse_file;
use heather_k1::wire;
use std::time::Instant;

// One warm-up followed by five independent elaborations and replays.
// Parsing, reference export and encoding are outside the timed regions.
fn main() {
    let eta = std::env::args().any(|arg| arg == "--eta");
    println!("k (arena nodes, wire bytes) [elab ns, replay ns]");
    for k in [4,8,12] {
        let mut src = String::from("fn Dep(n: Nat) -> Sort { Nat } struct D { f1: Nat");
        for i in 1..k {
            let ty = if i+1 == k { format!("f{i} == f{i}") } else { format!("Dep(f{i})") };
            src.push_str(&format!(", f{}: {ty}", i+1));
        }
        src.push_str(" }\n");
        let prev = k-1;
        src.push_str(&format!("fn step(s: D, p: s.f{prev} == s.f{prev}) -> D {{ s }}\n"));
        let mut t = "s".to_string();
        for _ in 0..2 {
            t = format!("step({t}, {t}.f{k})");
        }
        src.push_str(&format!("fn chain(s: D) -> s.f{prev} == s.f{prev} {{ {t}.f{k} }}"));
        if eta {
            let fields = (1..=k).map(|i| format!("s.f{i}")).collect::<Vec<_>>().join(",");
            src.push_str(&format!(" theorem eta(s: D): s == D::mk({fields}) {{ Refl() }}"));
        }
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty());
        let mut times = [vec![],vec![]];
        let mut sizes = (0,0);
        for n in 0..6 {
            let mut m = Module::default();
            let mut batch = vec![];
            let start = Instant::now();
            m.extend_with(&ast, |d| batch.push(d)).unwrap();
            let elab = start.elapsed();
            let bytes = wire::encode(&m.reference_batch(0,&batch).unwrap()).unwrap();
            sizes = (m.arena().nodes().len(),bytes.len());
            let start = Instant::now();
            let env = wire::replay(&bytes,Default::default()).unwrap();
            let replay = start.elapsed();
            assert_eq!(env.len(),m.len());
            if n > 0 {
                for (v,d) in times.iter_mut().zip([elab,replay]) {
                    v.push(d.as_nanos());
                }
            }
        }
        println!("{k} {sizes:?} {:?}",times.map(|mut v| {v.sort(); v[2]}));
    }
}
