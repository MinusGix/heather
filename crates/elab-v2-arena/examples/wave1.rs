//! Run each engine in a fresh process. Exclude parsing and destruction,
//! retain all checked declarations through the peak RSS measurement.
#![forbid(unsafe_code)]
use heather_elab_v2::Module as Old;
use heather_elab_v2_arena::Module as New;
use std::{hint::black_box, time::Instant};

fn main() {
    let mut args = std::env::args().skip(1);
    let engine = args.next().unwrap();
    let name = args.next().unwrap();
    let runs: usize = args.next().unwrap().parse().unwrap();
    let path = format!("{}/../k1-corpus/wave1/{name}.hthr", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(path).unwrap();
    let ast = heather_syntax_v2::parse_file(&src);
    assert!(ast.errors.is_empty());
    macro_rules! measure {
        ($module:ty) => {{
            let mut times = Vec::with_capacity(runs);
            for _ in 0..runs {
                let start = Instant::now();
                let mut module = <$module>::default();
                let mut decls = Vec::with_capacity(ast.roots.len());
                module.extend_with(&ast, |d| decls.push(d)).unwrap();
                times.push(start.elapsed());
                assert_eq!(decls.len(), ast.roots.len());
                black_box((&module, &decls));
            }
            times.sort_unstable();
            let seconds = times[runs / 2].as_secs_f64();
            let status = std::fs::read_to_string("/proc/self/status").unwrap();
            let rss = status.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap();
            let n = ast.roots.len();
            println!(
                "{name} {n} {:.6} {:.0} {}",
                seconds * 1000.,
                n as f64 / seconds,
                rss.split_whitespace().next().unwrap()
            );
        }};
    }
    match engine.as_str() {
        "old" => measure!(Old),
        "new" => measure!(New),
        _ => panic!("use old or new"),
    }
}
