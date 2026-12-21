//! Real checked programs and bridge conventions from elab-v2-arena/tests/live.rs.
use super::{Point, cases::join, median, timed};
use heather_elab_v2_arena::{
    Module, TacticProducer,
    tac_host::{Id, TacHost},
};
use heather_k1::Expr;
use heather_k1_tactics::live::{CUTSAT_CONSTANT_EQ, Procedure::*, TacRunner};
use heather_syntax_v2::parse_file;
use std::fmt::Write;

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
struct Snapshot(Arc<AtomicUsize>);
impl TacticProducer for Snapshot {
    fn name(&self) -> &str {
        "inspect"
    }
    fn run(&self, host: &mut TacHost<'_>, args: &[Expr]) -> Result<Expr, String> {
        let snap = host.snapshot(64, 4096).unwrap();
        assert!(snap.locals.iter().all(|&id| id != Id::Cut));
        let nodes = (0..4096)
            .take_while(|&i| snap.view(Id::Node(i)).is_some())
            .count();
        assert!(nodes >= snap.locals.len());
        self.0.store(nodes, Ordering::Relaxed);
        let mut trail = vec![];
        for i in 0..snap.locals.len() {
            trail.push(host.mark());
            assert!(host.assign(i as u32, args[0].clone()));
        }
        for mark in trail.into_iter().rev() {
            host.restore(mark);
        }
        assert!(host.get(0).is_none());
        host.quote(args[0].clone()).map_err(|e| format!("{e:?}"))
    }
}
fn add(m: &mut Module, s: &str) {
    let ast = parse_file(s);
    assert!(ast.errors.is_empty(), "{:?}", ast.errors);
    m.extend(&ast)
        .unwrap_or_else(|e| panic!("{e:?} at {}", &s[e.span]));
}
pub(super) fn run(name: &str, n: usize) -> Point {
    let mut m = Module::default();
    let nodes = Arc::new(AtomicUsize::new(0));
    let noise = join(n, |i| format!("z{i}: Nat"));
    let files: &[&str] = match name {
        "live.bool" | "live.prefix" => &["support", "reflect_kit", "bool_taut"],
        "live.lrat" => &["support", "lrat"],
        "live.cdcl" => &[
            "support",
            "lrat",
            "cdcl_watch",
            "cdcl_uip",
            "cdcl",
            "cdcl_bool",
        ],
        "live.cutsat" => &["support", "arithmetic", "ring", "cutsat_cert", "cutsat_solver"],
        "live.search" => &["support", "reflect_kit", "requests", "proof_context"],
        "live.snapshot" => &[],
        _ => unreachable!(),
    };
    let root = if name == "live.cutsat" {
        "tactic_engines"
    } else {
        "tactic"
    };
    for f in files {
        let path = format!(
            "{}/../k1-corpus/full/{root}/{f}.hthr",
            env!("CARGO_MANIFEST_DIR")
        );
        let src = std::fs::read_to_string(path).unwrap();
        add(
            &mut m,
            &src.lines()
                .filter(|s| !s.starts_with("import "))
                .collect::<Vec<_>>()
                .join("\n")
                .replace("fn bool_taut(", "fn imported_bool_taut("),
        );
    }
    let mut setup = String::new();
    let (procedure, goal) = match name {
        "live.snapshot" => {
            m.register_producer(Snapshot(nodes.clone()));
            let locals = join(n, |i| format!("p{i}: {i} == {i}"));
            (None, format!("({locals}): 0 == 0 = by inspect(p0);"))
        }
        "live.bool" | "live.prefix" => {
            let atoms = if name == "live.prefix" {
                for i in 0..n {
                    write!(setup, "fn pad{i} -> Nat {{ {i} }} ").unwrap();
                }
                2
            } else {
                n
            };
            let vars = join(atoms, |i| format!("x{i}"));
            let expr = (0..atoms).fold("True".to_owned(), |acc, i| format!("both(x{i},{acc})"));
            (
                Some(BoolTaut),
                format!("({vars}: Bool): {expr} == both(True,{expr}) = by solveLive({vars});"),
            )
        }
        "live.cdcl" | "live.lrat" => {
            let rest = ",[0]".repeat(n);
            write!(
                setup,
                "fn clauses -> List<List<Nat>> {{ [[0],[1]{rest}] }}
 fn trace -> List<Step> {{ [MkStep({},Nil,[1,2])] }}",
                n + 3
            )
            .unwrap();
            let (proc, args) = if name == "live.cdcl" {
                (Cdcl, "1,3")
            } else {
                (Lrat, "trace")
            };
            (
                Some(proc),
                format!(
                    "({noise},v: Nat -> Bool): all_true(clauses,v) == False = by solveLive(clauses,{args},v);"
                ),
            )
        }
        "live.cutsat" => {
            setup.push_str(CUTSAT_CONSTANT_EQ);
            setup.push_str(
                " fn database -> NatMap<CAtom> {
 let x := IAtom(0);
 db_of_list([CLe(to_poly(x)), CLe(to_poly(ISub(IConst(OfNat(1)), x)))], 0, vacant())
 }
 fn cert(k: Nat) -> CProof { PStep(SCombLe(2, 1, 0, k, 1), PFalseLe(2)) }",
            );
            (
                Some(CutSat),
                format!(
                    "({noise}): check_proof(database,cert(1)) == True = by solveLive(database,cert(1));"
                ),
            )
        }
        "live.search" => {
            let ids = join(n + 1, |i| i.to_string());
            write!(setup,"fn attempt(i: Nat) -> Tac<Bool> {{
 Ask<Bool>(MatchConclusion(i,0), |o: Option<TypedSlots>| match o {{ None => Pure(False),Some(_) => Pure(True) }}) }}
 fn candidates -> Tac<Bool> {{ any_matches([{ids}],attempt) }}").unwrap();
            let args = "wrong,".repeat(n);
            (
                Some(Search("candidates")),
                format!(
                    "(x,y: Nat,wrong: x == x,right: x == y): x == y = by solveLive({args}right);"
                ),
            )
        }
        _ => unreachable!(),
    };
    if !setup.is_empty() {
        add(&mut m, &setup);
    }
    if let Some(procedure) = procedure {
        m.register_producer(TacRunner {
            name: "solveLive",
            procedure,
            steps: 4096,
            fuel: 100_000_000,
        });
    }
    let mut i = 0;
    median(|| {
        i += 1;
        let src = format!("theorem result{i}{goal}");
        let ast = parse_file(&src);
        assert!(ast.errors.is_empty(), "{:?}", ast.errors);
        let (ns, result) = timed(|| m.extend(&ast));
        result.unwrap_or_else(|e| panic!("{e:?} at {}", &src.as_str()[e.span]));
        Point {
            ns,
            snapshot_nodes: nodes.load(Ordering::Relaxed),
            ..Point::default()
        }
    })
}
