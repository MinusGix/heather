//! Each row runs in a fresh process. Keep the prebuilt inputs alive
//! through the RSS sample and include them in teardown on both sides.
use super::*;
use k1::Node::*;
use k1_arena::check::Decl as Flat;

pub const CASES: [&str; 4] = ["defs-10000", "defs-100000", "nat-100000", "dag-14"];
const GAS: u64 = 1_000_000_000;

fn inputs(case: &str, n: u64) -> Vec<Decl> {
    let nat = Nat.expr();
    let def = |ty, body| Decl::Def {
        univ_params: 0,
        ty,
        body,
        reducible: true,
    };
    if case.starts_with("defs") {
        return (0..n).map(|i| def(nat.clone(), NatLit(i).expr())).collect();
    }
    let mut ds = vec![];
    let (x, y) = if case.starts_with("nat") {
        // Returning the induction hypothesis forces every step to reach WHNF.
        let m = Lam(nat.clone(), nat.clone()).expr();
        let step = Lam(nat.clone(), Lam(nat.clone(), Var(0).expr()).expr()).expr();
        (
            ElimNat(m, Zero.expr(), step, NatLit(n).expr()).expr(),
            NatLit(0).expr(),
        )
    } else {
        ds.push(Decl::Axiom {
            univ_params: 0,
            ty: Pi(nat.clone(), Pi(nat.clone(), nat.clone()).expr()).expr(),
        });
        let f = Const(0, vec![]).expr();
        let diamond = |leaf| (0..n).fold(leaf, |e: Expr, _| f.app(e.clone()).app(e));
        // Distinct leaves force conversion even with structural interning.
        (diamond(Zero.expr()), diamond(NatLit(0).expr()))
    };
    ds.push(def(
        Id(nat.clone(), x, y.clone()).expr(),
        Refl(nat, y).expr(),
    ));
    ds
}
fn timed<T>(mut state: T, check: impl FnOnce(&mut T)) {
    let start = Instant::now();
    check(black_box(&mut state));
    let elapsed = start.elapsed();
    let mem = rss();
    let start = Instant::now();
    drop(state);
    let teardown = start.elapsed();
    println!("check {elapsed:?}, RSS KiB {mem:?}, drop {teardown:?}");
}
pub fn run(mode: &str, case: &str) {
    print!("{mode} {case} ");
    let n = case.split_once('-').unwrap().1.parse::<u64>().unwrap();
    if mode == "k1" {
        timed((k1::Env::default(), inputs(case, n)), |(env, ds)| {
            for d in ds {
                env.add(d, GAS).unwrap();
            }
        });
    } else {
        let mut db = Arena::default();
        let flat: Vec<_> = if case.starts_with("defs") {
            let t = db.make(Tag::Nat, &[]).unwrap();
            (0..n)
                .map(|i| Flat::Def(t, db.literal(i).unwrap()))
                .collect()
        } else {
            inputs(case, n)
                .into_iter()
                .map(|d| match d {
                    Decl::Axiom { ty, .. } => Flat::Axiom(db.import(&ty).unwrap()),
                    Decl::Def { ty, body, .. } => {
                        Flat::Def(db.import(&ty).unwrap(), db.import(&body).unwrap())
                    }
                    _ => unreachable!(),
                })
                .collect()
        };
        timed((db, flat), |(db, ds)| {
            for &d in ds.iter() {
                db.add(0, d, GAS).unwrap();
            }
        });
    }
}

// Each group publishes a recursive datatype and a stream over it, then
// 49 functions and their laws. A neutral Nat eliminator stops unfolding
// at the current step while its branches reference two earlier functions.
fn linked(n: u32, steps: u32) -> Vec<Decl> {
    use k1::{CoIndDecl, CtorDecl, FieldDecl, IndBlock, IndDecl, LevelExpr};
    let mut ds = Vec::new();
    let mut next = 0;
    let mut prev = None;
    let global = |i| Const(i, vec![]).expr();
    let rec = FieldDecl::Rec {
        member: 0,
        tele: vec![],
        indices: vec![],
    };
    for _ in 0..n / (2 + 2 * steps) {
        ds.push(Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![IndDecl {
                indices: vec![],
                sort: LevelExpr::zero(),
                ctors: vec![CtorDecl {
                    fields: vec![FieldDecl::Plain(Nat.expr()), rec.clone()],
                    result_indices: vec![],
                }],
            }],
        }));
        ds.push(Decl::CoInd(CoIndDecl {
            univ_params: 0,
            params: vec![],
            indices: vec![],
            sort: LevelExpr::zero(),
            fields: vec![FieldDecl::Plain(global(next)), rec.clone()],
        }));
        next += 7;
        let first = next;
        for j in 0..steps {
            let x = Var(0).expr();
            let lam = |body| Lam(Nat.expr(), body).expr();
            let k = Var(1).expr();
            let call = |i| global(i).app(k.clone());
            let branch = match prev {
                None => k.clone(),
                Some(i) => global(if j == 0 { i } else { first + 2 * (j / 2) }).app(call(i)),
            };
            let body = ElimNat(lam(Nat.expr()), Zero.expr(), lam(lam(branch)), x.clone()).expr();
            ds.push(Decl::Def {
                univ_params: 0,
                ty: Pi(Nat.expr(), Nat.expr()).expr(),
                body: lam(body),
                reducible: true,
            });
            let lhs = lam(Var(0).expr()).app(global(next).app(x.clone()));
            let rhs = global(next).app(x.clone());
            ds.push(Decl::Def {
                univ_params: 0,
                ty: Pi(Nat.expr(), Id(Nat.expr(), lhs, rhs.clone()).expr()).expr(),
                body: lam(Refl(Nat.expr(), rhs).expr()),
                reducible: false,
            });
            prev = Some(next);
            next += 2;
        }
    }
    ds
}

// Isolate allocator retention from input generation and from the other mode.
pub fn sample(intern: bool) {
    use std::io::Read;
    let mut bytes = vec![];
    std::io::stdin().read_to_end(&mut bytes).unwrap();
    let limits = wire::Limits {
        fuel: GAS,
        nodes: 4_000_000,
        elements: 8_000_000,
        ..Default::default()
    };
    let start = Instant::now();
    let result = k1_arena::replay_with_interning(black_box(&bytes), limits, intern).unwrap();
    let ns = start.elapsed().as_nanos();
    println!(
        "{ns} {} {} {}",
        rss().unwrap_or_default(),
        result.0,
        result.1
    );
    black_box(bytes);
}

pub fn replay(case: &str) {
    use std::{io::Write, process::Stdio};
    let n = case.split_once('-').unwrap().1.parse().unwrap();
    let ds = match case {
        "linked-100000" => linked(n as u32, 49),
        "nominal-10000" => linked(n as u32, 0),
        _ => inputs(case, n),
    };
    let count = ds.len();
    let bytes = wire::encode(&ds).unwrap();
    drop(ds);
    let mut expected = match case {
        "linked-100000" => Some((105_000, 0)),
        "nominal-10000" => Some((35_000, 0)),
        _ => None,
    };
    let mut samples = [vec![], vec![]];
    for i in 0..9 {
        for j in [i % 2, 1 - i % 2] {
            let mut child = Command::new(env::current_exe().unwrap())
                .args(["sample", ["flat", "intern"][j]])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(&bytes).unwrap();
            let out = child.wait_with_output().unwrap();
            assert!(out.status.success());
            let row = String::from_utf8(out.stdout).unwrap();
            let mut fields = row.split_whitespace().map(|s| s.parse::<u64>().unwrap());
            let ns = fields.next().unwrap();
            let mem = fields.next().unwrap();
            let result = (fields.next().unwrap(), fields.next().unwrap());
            assert_eq!(*expected.get_or_insert(result), result);
            samples[j].push((ns, mem));
        }
    }
    for (mode, mut rows) in ["flat", "intern"].into_iter().zip(samples) {
        rows.sort_unstable();
        let ns = rows[4].0;
        rows.sort_unstable_by_key(|r| r.1);
        println!(
            "wire replay {case} {mode} ({} bytes, median of 9) {ns} ns, {:.0} decls/s, retained RSS {} KiB",
            bytes.len(),
            count as f64 * 1e9 / ns as f64,
            rows[4].1
        );
    }
}
