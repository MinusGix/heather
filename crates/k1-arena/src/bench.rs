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

pub fn replay(case: &str) {
    let n = case.split_once('-').unwrap().1.parse().unwrap();
    let bytes = wire::encode(&inputs(case, n)).unwrap();
    let limits = wire::Limits {
        fuel: GAS,
        ..Default::default()
    };
    let run = |intern| k1_arena::replay_with_interning(black_box(&bytes), limits, intern).unwrap();
    let expected = run(false);
    assert_eq!(run(true), expected);
    let mut samples = [Vec::with_capacity(11), Vec::with_capacity(11)];
    for i in 0..11 {
        for intern in [i % 2 == 0, i % 2 != 0] {
            let start = Instant::now();
            let result = run(intern);
            samples[intern as usize].push(start.elapsed());
            assert_eq!(result, expected);
        }
    }
    let [flat, interned] = samples.map(|mut times| {
        times.sort_unstable();
        times[5]
    });
    println!(
        "wire replay {case} ({} bytes, median of 11) flat {flat:?}, interned {interned:?}",
        bytes.len()
    );
}
