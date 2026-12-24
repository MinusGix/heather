#![forbid(unsafe_code)]
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::parse_file;
use std::time::Instant;

fn sources(n: usize) -> (String, String) {
    let mut typed = String::new();
    let mut source = String::new();
    for i in 0..n {
        if i % 2 == 1 {
            let target = format!("inductive E{i} {{ A{i}, B{i} }}\n");
            typed.push_str(&target);
            source.push_str(&target);
            typed.push_str(&format!("generate decidable_eq(E{i});\n"));
            let decision = |x: &str, y: &str| format!(
                "(R: Sort(0)) -> (({x} == {y}) -> R) -> ((({x} == {y}) -> Empty) -> R) -> R");
            let goal = |x: &str| format!("(y: E{i}) -> {}", decision(x, "y"));
            source.push_str(&format!("fn eq{i}(x: E{i}) -> {} {{ match x as |r: E{i}| {} {{",
                goal("x"), goal("r")));
            let ctors = [format!("A{i}"), format!("B{i}")];
            for a in &ctors {
                source.push_str(&format!("{a} => |y: E{i}| match y as |s: E{i}| {} {{",
                    decision(a, "s")));
                for b in &ctors {
                    source.push_str(&format!(
                        "{b} => |R: Sort(0), yes: ({a} == {b}) -> R, no: (({a} == {b}) -> Empty) -> R| "));
                    if a == b {
                        source.push_str("yes(Refl()),");
                    } else {
                        source.push_str(&format!(
                            "no(|p: {a} == {b}| J(|z: E{i}, h: {a} == z| match z as |w: E{i}| Sort(0) {{ {a} => Unit, {b} => Empty }}, Triv, p)),"));
                    }
                }
                source.push_str("},");
            }
            source.push_str("}}\n");
            continue
        }
        let target = format!("struct P{i} {{ x: Nat, y: Nat }}\n");
        typed.push_str(&target);
        source.push_str(&target);
        typed.push_str(&format!("generate ext(P{i});\n"));
        source.push_str(&format!(r#"
        theorem ext{i}(a: P{i}): (b: P{i}) -> (a.x == b.x) -> (a.y == b.y) -> a == b {{
            match a as |r: P{i}| (s: P{i}) -> (r.x == s.x) -> (r.y == s.y) -> r == s {{
                P::mk{i}(x, y) => |b: P{i}|
                    match b as |s: P{i}| (x == s.x) -> (y == s.y) -> P::mk{i}(x,y) == s {{
                        P::mk{i}(u, v) => |p: x == u, q: y == v|
                            J(|z: Nat, h: y == z| P::mk{i}(x,y) == P::mk{i}(u,z),
                              J(|w: Nat, g: x == w| P::mk{i}(x,y) == P::mk{i}(w,y), Refl(), p), q)
                    }}
            }}
        }}
        "#));
    }
    (typed, source)
}

fn direct(n: usize) -> Vec<Decl> {
    use heather_k1::{CtorDecl, FieldDecl, IndBlock, IndDecl, LevelExpr, Node};
    use heather_k1_derive::{ArenaTarget, derive_decidable_eq_arena, derive_ext_arena};
    use k1_arena::{Arena, check};
    let mut db = Arena::new(false);
    let mut ds = Vec::with_capacity(2 * n);
    for i in 0..n {
        let record = i % 2 == 0;
        let ctor = CtorDecl {
            fields: if record { vec![FieldDecl::Plain(Node::Nat.expr()); 2] } else { vec![] },
            result_indices: vec![],
        };
        let d = Decl::IndBlock(IndBlock {
            eta: record,
            univ_params: 0, params: vec![],
            members: vec![IndDecl {
                indices: vec![], sort: LevelExpr::zero(),
                ctors: vec![ctor; if record { 1 } else { 2 }],
            }],
        });
        let Decl::IndBlock(block) = &d else { unreachable!() };
        let member = &block.members[0];
        let ctors = member.ctors.iter().map(|c| check::CtorDecl {
            fields: c.fields.iter().map(|f| {
                let FieldDecl::Plain(e) = f else { unreachable!() };
                check::FieldDecl::Plain(db.import(e).unwrap())
            }).collect(),
            result_indices: vec![],
        }).collect();
        let input = check::IndBlock {
            eta: record,
            univ_params: block.univ_params, params: vec![],
            members: vec![check::IndDecl {
                indices: vec![], sort: member.sort.clone(), ctors,
            }],
        };
        let id = db.add_ind(&input, 100_000_000).unwrap().start;
        let target = ArenaTarget { id, block, prefix: None };
        let derive = if record { derive_ext_arena } else { derive_decidable_eq_arena };
        let (_, decl) = derive(&mut db, target, 100_000_000).unwrap();
        let (ty, body, reducible) = match decl {
            check::Decl::Def(t, b) => (t, b, true),
            check::Decl::Theorem(t, b) => (t, b, false),
            check::Decl::Axiom(_) => panic!("unexpected axiom"),
        };
        ds.push(d);
        ds.push(Decl::Def {
            univ_params: 0, ty: db.export(ty).unwrap(), body: db.export(body).unwrap(), reducible,
        });
    }
    ds
}

fn elaborate(src: &str) -> Vec<Decl> {
    let ast = parse_file(src);
    let mut m = Module::default();
    let mut batch = vec![];
    m.extend_with(&ast, |d| batch.push(d)).unwrap();
    m.reference_batch(0, &batch).unwrap()
}

fn run(src: Option<&str>, n: usize) -> (Vec<Decl>, usize, f64, f64) {
    let start = Instant::now();
    let ds = src.map_or_else(|| direct(n), elaborate);
    let bytes = wire::encode(&ds).unwrap();
    let build = start.elapsed().as_secs_f64();
    let replay = Instant::now();
    let env = wire::replay(&bytes, Default::default()).unwrap();
    let check = replay.elapsed().as_secs_f64();
    assert_eq!(env.len(), n * 4 + n / 2);
    (ds, bytes.len(), build, check)
}

#[test]
#[ignore = "release benchmark"]
fn bench() {
    for n in [100, 1000] {
        let (typed, source) = sources(n);
        let mut samples = [vec![], vec![], vec![]];
        for i in 0..6 {
            let mut previous = None;
            let mut targets = None;
            for j in [i % 3, (i + 1) % 3, (i + 2) % 3] {
                let (ds, bytes, build, check) = run([None, Some(typed.as_str()), Some(source.as_str())][j], n);
                let blocks: Vec<_> = ds.iter().step_by(2).cloned().collect();
                assert_eq!(blocks.len(), n);
                if let Some(other) = targets { assert!(blocks == other); }
                targets = Some(blocks);
                let types: Vec<_> = ds.iter().filter_map(|d| match d {
                    Decl::Def { ty, reducible, .. } => Some((ty.clone(), *reducible)),
                    _ => None,
                }).collect();
                assert_eq!(types.len(), n);
                if let Some(other) = previous { assert!(types == other); }
                previous = Some(types);
                if i != 0 { samples[j].push((build + check, build, check, bytes)); }
            }
        }
        for (label, mut rows) in ["direct", "generate", "source"].into_iter().zip(samples) {
            rows.sort_by(|a,b| a.0.total_cmp(&b.0));
            let (total, build, check, bytes) = rows[2];
            println!("{n} {label} {:.3} {:.3} {:.3} {:.1} {bytes}",
                build * 1e3, check * 1e3, total * 1e3, n as f64 / total);
        }
    }
    if let Ok(status) = std::fs::read_to_string("/proc/self/status")
        && let Some(peak) = status.lines().find(|line| line.starts_with("VmHWM:"))
    {
        println!("Whole benchmark process {peak}");
    }
}
