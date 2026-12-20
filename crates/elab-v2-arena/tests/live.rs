#![forbid(unsafe_code)]

use heather_elab_v2_arena::{Checked, Module, TacticProducer, tac_host::TacHost};
use heather_k1::{Decl, Expr, Node::*, wire};
use heather_k1_tactics::live::{Procedure::*, TacRunner};
use heather_syntax_v2::parse_file;
use std::time::Instant;

macro_rules! corpus {
    ($name:literal) => {
        include_str!(concat!("../../k1-corpus/full/tactic/", $name, ".hthr"))
    };
}

const SUPPORT: &str = corpus!("support");
const KIT: &str = corpus!("reflect_kit");
const BOOL: &[&str] = &[SUPPORT, KIT, corpus!("bool_taut")];
const LRAT: &[&str] = &[
    SUPPORT,
    corpus!("lrat"),
    "
    fn clauses -> List<List<Nat>> { Cons(Cons(0, Nil), Cons(Cons(1, Nil), Nil)) }
    fn broken -> List<Step> { Cons(MkStep(3, Nil, Cons(1, Nil)), Nil) }
    fn trace -> List<Step> { Cons(MkStep(3, Nil, Cons(1, Cons(2, Nil))), Nil) }
",
];
const SEARCH: &[&str] = &[
    SUPPORT,
    KIT,
    corpus!("requests"),
    corpus!("proof_context"),
    "
    fn attempt(i: Nat) -> Tac<Bool> {
        Ask<Bool>(MatchConclusion(i, 0), |o: Option<TypedSlots>| match o {
            None => Pure(False), Some(_) => Pure(True),
        })
    }
    fn candidates -> Tac<Bool> { any_matches(Cons(0, Cons(1, Nil)), attempt) }
",
];
const RING: &[&str] = &[include_str!("../src/ring.hthr")];

const DIST: &str =
    "(a,b,c: Bool): both(a,either(b,c)) == either(both(a,b),both(a,c)) = by bool_taut(a,b,c);";
const XOR: &str =
    "(a,b,c,d: Bool): xor(xor(xor(a,b),c),d) == xor(a,xor(b,xor(c,d))) = by bool_taut(a,b,c,d);";
const UNSAT: &str = "(v: Nat -> Bool): all_true(clauses,v) == False = by lrat(clauses,trace,v);";
const POLY: &str = "(x,y,z: Nat): mul(x,add(y,z)) == add(mul(x,z),mul(x,y)) = by live_ring;";
const BACKTRACK: &str =
    "(x,y: Nat, wrong: x == x, right: x == y): x == y = by search(wrong,right);";

fn install(m: &mut Module, steps: usize, fuel: u64) {
    for (name, procedure) in [
        ("bool_taut", BoolTaut),
        ("lrat", Lrat),
        ("live_ring", Ring),
        ("search", Search("candidates")),
        ("reflect_close", Apply("copyProof")),
    ] {
        m.register_producer(TacRunner {
            name,
            procedure,
            steps,
            fuel,
        });
    }
}

fn extend(m: &mut Module, batch: &mut Vec<Checked>, src: &str) {
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    m.extend_with(&ast, |d| batch.push(d))
        .unwrap_or_else(|e| panic!("{e:?} at {}", &src[e.span]));
}

fn setup(files: &[&str]) -> (Module, Vec<Checked>) {
    let mut m = Module::default();
    let mut batch = vec![];
    for file in files {
        // Flatten this linear import chain. Keep the producer name free.
        let src = file
            .lines()
            .filter(|s| !s.starts_with("import "))
            .collect::<Vec<_>>()
            .join("\n")
            .replace("fn bool_taut(", "fn imported_bool_taut(");
        extend(&mut m, &mut batch, &src);
    }
    install(&mut m, 256, 10_000_000);
    (m, batch)
}

fn replay(m: &Module, batch: &[Checked]) {
    let decls = m.reference_batch(0, batch).unwrap();
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    assert_eq!(
        wire::replay(&bytes, wire::Limits::default()).unwrap().len(),
        m.len()
    );
}

fn reject(m: &mut Module, src: &str, message: &str) {
    let before = (m.len(), m.arena().nodes().len());
    let ast = parse_file(src);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    let err = m.extend_with(&ast, |_| panic!("published")).unwrap_err();
    assert!(err.message.contains(message), "{err:?}");
    assert_eq!((m.len(), m.arena().nodes().len()), before);
    assert_eq!(m.lookup("bad"), None);
}

#[test]
fn truth_tables() {
    let (mut m, mut batch) = setup(BOOL);
    reject(
        &mut m,
        "theorem bad(a,b: Bool): both(a,b) == either(a,b) = by bool_taut(a,b);",
        "returned false",
    );
    extend(
        &mut m,
        &mut batch,
        &format!("theorem dist{DIST} theorem assoc{XOR}"),
    );
    replay(&m, &batch);
}

#[test]
fn refutation() {
    let (mut m, mut batch) = setup(LRAT);
    reject(
        &mut m,
        &format!("theorem bad{UNSAT}").replace("trace", "broken"),
        "returned false",
    );
    extend(&mut m, &mut batch, &format!("theorem unsat{UNSAT}"));
    replay(&m, &batch);
}

#[test]
fn polynomial() {
    let (mut m, mut batch) = setup(RING);
    extend(&mut m, &mut batch, &format!("theorem poly{POLY}"));
    replay(&m, &batch);
}

#[test]
fn proof_context() {
    let (mut m, mut batch) = setup(SEARCH);
    extend(&mut m, &mut batch, &format!("theorem backtrack{BACKTRACK}"));
    replay(&m, &batch);
}

#[test]
fn quotation() {
    let (mut m, mut batch) = setup(&["theorem copyProof(x,y: Nat, p: x == y): x == y = p;"]);
    reject(
        &mut m,
        "theorem bad(x,y: Nat,p: x == y): y == x = by reflect_close(x,y,p);",
        "live tactic",
    );
    reject(
        &mut m,
        "theorem bad(x,y: Nat): x == y = by reflect_close(x,y,x);",
        "live tactic",
    );
    extend(
        &mut m,
        &mut batch,
        "theorem copied(x,y: Nat,p: x == y): x == y = by reflect_close(x,y,p);",
    );
    replay(&m, &batch);
}

struct Bug(&'static str);
impl TacticProducer for Bug {
    fn name(&self) -> &str {
        "bug"
    }
    fn run(&self, host: &mut TacHost<'_>, args: &[Expr]) -> Result<Expr, String> {
        if host.get(0).is_some() {
            return Err("hole leaked".into());
        }
        let p = args[0].clone();
        match self.0 {
            "wrong" => Ok(Zero.expr()),
            "scope" => Ok(Var(u32::MAX).expr()),
            "different" => Ok(Refl(Nat.expr(), Zero.expr()).expr()),
            "axiom" => Ok(Const(host.global("assume").unwrap(), vec![]).expr()),
            "panic" => {
                assert!(host.assign(0, p));
                panic!("producer failure")
            }
            "mutation" => {
                host.quote(p).unwrap();
                assert!(host.assign(0, Zero.expr()));
                Ok(host.get(0).unwrap().clone())
            }
            "exhaust" => {
                for _ in 0..65 {
                    let mark = host.mark();
                    let _ = host.snapshot(1, 1);
                    host.restore(mark);
                }
                Ok(p)
            }
            _ => Ok(p),
        }
    }
}

#[test]
fn hostile_producers() {
    let (mut m, mut batch) = setup(&[]);
    let src = "theorem bad(x,y: Nat,p: x == y): x == y = by bug(p);";
    for (attack, error) in [
        ("wrong", "K1 rejected"),
        ("different", "K1 rejected"),
        ("scope", "K1 rejected"),
        ("mutation", "K1 rejected"),
        ("panic", "panicked"),
        ("exhaust", "exhausted"),
    ] {
        m.register_producer(Bug(attack));
        reject(&mut m, src, error);
    }
    m.register_producer(Bug("ok"));
    extend(&mut m, &mut batch, src);
    replay(&m, &batch);

    let (mut m, _) = setup(&["axiom assume: 1 == 2;"]);
    m.register_producer(Bug("axiom"));
    reject(
        &mut m,
        "theorem bad(p: 1 == 1): 1 == 2 = by bug(p);",
        "axiom-free",
    );
}

#[test]
fn bounded_evaluation() {
    let (mut m, mut batch) = setup(SEARCH);
    let src = format!("theorem bad{BACKTRACK}");
    install(&mut m, 7, 10_000_000);
    reject(&mut m, &src, "steps exhausted");
    install(&mut m, 256, 0);
    reject(&mut m, &src, "Fuel");
    install(&mut m, 256, 10_000_000);
    reject(
        &mut m,
        &src.replace("wrong,right", "wrong,wrong"),
        "search failed",
    );
    extend(&mut m, &mut batch, &src);
    replay(&m, &batch);
}

/// cargo test --release -p heather-elab-v2-arena --test live latency -- --ignored --nocapture
#[test]
#[ignore = "release latency benchmark"]
fn latency() {
    for (name, files, goal) in [
        ("bool_taut", BOOL, DIST),
        ("lrat", LRAT, UNSAT),
        ("ring", RING, POLY),
        ("search", SEARCH, BACKTRACK),
    ] {
        let mut samples = Vec::new();
        for i in 0..31 {
            let (mut m, mut batch) = setup(files);
            let src = format!("theorem measured{goal}");
            let ast = parse_file(&src);
            let start = Instant::now();
            m.extend_with(&ast, |d| batch.push(d)).unwrap();
            let ns = start.elapsed().as_nanos();
            if i == 0 {
                replay(&m, &batch);
            } else {
                samples.push(ns);
            }
        }
        samples.sort_unstable();
        println!(
            "{name}: n=30 median={} ns p95={} ns",
            (samples[14] + samples[15]) / 2,
            samples[28]
        );
    }
}
