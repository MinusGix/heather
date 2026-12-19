//! cargo run --release -p heather-elab-v2 --example waves [-- waves12|synthetic]
use heather_elab_v2::Module;
use heather_syntax_v2::parse_file;
use std::time::Instant;

fn main() {
    let mode = std::env::args().nth(1);
    let (count, extra) = match mode.as_deref() {
        None => (427, 114),
        Some("waves12") => (263, 57),
        Some("synthetic") => (10000, 0),
        _ => panic!("expected waves12, synthetic or no argument"),
    };
    let mut files = Vec::new();
    if mode.as_deref() == Some("synthetic") {
        files.push((true, (0..10000).map(|i| format!("fn f{i} -> Nat {{ {i} }}\n")).collect()));
    } else {
        for (wave, names) in [
            (1, "pair erased location logic option_result relation_function certified_lookup"),
            (2, "bool nat option list result set_ops tree galois nucleus parser_core parser_combinators parser_primitives bit_tree"),
            // Dependency postorder from k1-corpus/tests/wave3.rs.
            (3, "bool logic nat option list store store_graph certified_lookup result option_result tree pair parser_core parser_combinators parser_primitives entry"),
        ] {
            if wave == 3 && mode.is_some() { break }
            for name in names.split_whitespace() {
                let path = format!("{}/../k1-corpus/wave{wave}/{name}.hthr", env!("CARGO_MANIFEST_DIR"));
                files.push((wave == 1 || name == "bool", std::fs::read_to_string(path).unwrap()));
            }
        }
    }
    let mut samples = Vec::new();
    for iteration in 0..31 {
        let start = Instant::now();
        let mut module = Module::default();
        let mut accepted = 0;
        for (fresh, src) in &files {
            if *fresh { module = Module::default(); }
            let mut ast = parse_file(src);
            // Imports are already scheduled above, once per module.
            let imports = ast.roots.iter().take_while(|&&id|
                matches!(ast[id].kind.item, heather_syntax_v2::Item::Import(_))).count();
            ast.roots.drain(..imports);
            module.extend_with(&ast, |_| accepted += 1).unwrap();
        }
        drop(module);
        let elapsed = start.elapsed().as_secs_f64();
        assert_eq!(accepted, count + extra);
        if iteration > 0 { samples.push(elapsed); }
    }
    samples.sort_by(f64::total_cmp);
    let median = (samples[14] + samples[15]) / 2.0;
    println!("{count} declarations, {:.3} ms, {:.0} decls/s", median * 1000., count as f64 / median);
    for line in std::fs::read_to_string("/proc/self/status").unwrap_or_default().lines() {
        if line.starts_with("VmHWM:") { println!("{line}"); }
    }
}
