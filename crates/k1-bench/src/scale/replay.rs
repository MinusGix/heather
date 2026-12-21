use super::{Point, median, timed};
use crate::{mathlib, modules};
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, Error, Node::*, wire};
use std::{fs, path::Path};

pub(super) fn prepare(family: &str, count: usize, dir: &Path) -> usize {
    // Keep generator allocations out of replay workers' peak RSS.
    if matches!(family, "dag" | "literal") {
        for n in [count / 8, count / 4, count / 2, count] {
            fs::write(
                dir.join(format!("{family}-{n}")),
                wire::encode(&generated(n, family == "dag")).unwrap(),
            )
            .unwrap();
        }
        return count;
    }
    let lib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let (root, entry) = if family == "c0" {
        let root = lib.join("c0");
        let entry = root.join("entry.hthr");
        (root, entry)
    } else {
        let entry = match family {
            "core" => lib.join("std/core/when.hthr"),
            "tactic" => lib.join("std/tactic/base.hthr"),
            _ => lib.join("std").join(format!("{family}.hthr")),
        };
        (lib, entry)
    };
    let files =
        modules::files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = Module::with_interning(true);
    let mut decls = vec![];
    for file in files {
        let mut ast = heather_syntax_v2::parse_file(&file.text);
        assert!(ast.errors.is_empty());
        ast.roots.drain(..file.imports.len());
        let start = module.len();
        let mut batch = vec![];
        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| panic!("{}: {e:?}", file.name));
        decls.extend(module.reference_batch(start, &batch).unwrap());
    }
    for n in [
        decls.len() / 8,
        decls.len() / 8 * 2,
        decls.len() / 8 * 4,
        decls.len(),
    ] {
        fs::write(
            dir.join(format!("{family}-{n}")),
            wire::encode(&decls[..n]).unwrap(),
        )
        .unwrap();
    }
    decls.len()
}
fn generated(n: usize, dag: bool) -> Vec<Decl> {
    (0..n)
        .map(|i| {
            let mut x = NatLit(u64::MAX - i as u64).expr();
            if dag && i > 0 {
                x = Const(i as u32 - 1, vec![]).expr();
            }
            let (ty, body) = if dag {
                // Link opaque dependent functions through equality proofs at a shared argument.
                let v = Var(0).expr();
                let mut proof = if i == 0 {
                    Refl(Nat.expr(), v.clone()).expr()
                } else {
                    x.app(v.clone())
                };
                for _ in 0..12 {
                    proof = Lam(Id(Nat.expr(), v.clone(), v.clone()).expr(), Var(0).expr())
                        .expr()
                        .app(proof);
                }
                (
                    Pi(Nat.expr(), Id(Nat.expr(), v.clone(), v).expr()).expr(),
                    Lam(Nat.expr(), proof).expr(),
                )
            } else {
                (
                    Id(Nat.expr(), x.clone(), x.clone()).expr(),
                    Refl(Nat.expr(), x).expr(),
                )
            };
            Decl::Def {
                univ_params: 0,
                ty,
                body,
                reducible: false,
            }
        })
        .collect()
}
// Replay has a single total fuel budget and returns no counter. Only Fuel
// failures can bound the search. Any other rejection is a broken benchmark.
fn spent(hint: Option<u64>, limit: u64, mut check: impl FnMut(u64) -> heather_k1::Result<()>) -> u64 {
    // For costly stable inputs, verify BOTH sides of the old boundary.
    // A stale hint never determines the answer. Recalibrate on any change.
    if let Some(f) = hint
        && check(f).is_ok()
        && matches!(check(f - 1), Err(Error::Fuel))
    {
        return f;
    }
    let (mut lo, mut hi) = (0, limit);
    check(hi).unwrap();
    while lo < hi {
        let mid = (lo + hi) / 2;
        match check(mid) {
            Ok(()) => hi = mid,
            Err(Error::Fuel) => lo = mid + 1,
            Err(e) => panic!("{e:?}"),
        }
    }
    hi
}
pub(super) fn run(name: &str, n: usize, dir: &Path) -> Point {
    let calibration = name.starts_with("fuel.");
    let (family, op) = name.trim_start_matches("fuel.").split_once('/').unwrap();
    let bytes = fs::read(dir.join(format!("{family}-{n}"))).unwrap();
    let mut limits = wire::Limits::default();
    if family == "c0" {
        limits.fuel = 400_000_000;
    }
    let mut point = Point {
        n,
        decls: n,
        bytes: bytes.len(),
        ..Point::default()
    };
    if op == "encode" || op == "store" {
        let ds = wire::decode(&bytes).unwrap();
        if op == "store" {
            let packed = mathlib::pack(&ds);
            point.bytes = packed.len();
            return median(|| {
                let (ns, ()) = timed(|| {
                    let seg = heather_k1_store::Segment::open(&packed).unwrap();
                    assert_eq!(seg.len(), n);
                    for i in 0..n {
                        std::hint::black_box(seg.get(i).unwrap().body().unwrap());
                    }
                });
                Point { ns, ..point }
            });
        }
        return median(|| {
            let (ns, out) = timed(|| wire::encode(&ds).unwrap());
            assert_eq!(out, bytes);
            Point { ns, ..point }
        });
    }
    let check = |fuel| {
        let l = wire::Limits { fuel, ..limits };
        match op {
            "k1" => wire::replay(&bytes, l).map(|env| assert!(env.len() >= n)),
            "arena" => k1_arena::replay(&bytes, l).map(|(count, _)| assert!(count >= n)),
            "retain" => k1_arena::Arena::from_wire(&bytes, l, true).map(drop),
            _ => unreachable!(),
        }
    };
    if !calibration {
        point.ns = median(|| Point {
            ns: timed(|| check(limits.fuel).unwrap()).0,
            ..point
        })
        .ns;
        return point;
    }
    point.fuel = spent(fuel_hint(family, op, n), limits.fuel, check);
    point
}
#[test]
fn replay_budget() {
    let dir = super::scratch();
    prepare("dag", 32, &dir.0);
    for op in ["k1", "arena", "retain"] {
        assert!(run(&format!("fuel.dag/{op}"), 4, &dir.0).fuel > 0);
    }
}

#[test]
fn stale_hints_are_recalibrated() {
    for guess in [None, Some(50), Some(51), Some(52)] {
        assert_eq!(
            spent(guess, wire::Limits::default().fuel, |x| if x >= 51 { Ok(()) } else { Err(Error::Fuel) }),
            51
        );
    }
}

// Initial guesses from the unseeded search on 32d2b1270.
// Only expensive corpus points need a shortcut.
fn fuel_hint(family: &str, op: &str, n: usize) -> Option<u64> {
    match (family, op, n) {
        ("c0", "k1", 232) => Some(12890447),
        ("c0", "k1", 464) => Some(18455752),
        ("c0", "k1", 933) => Some(22978029),
        ("c0", "arena", 232) => Some(9360549),
        ("c0", "arena", 464) => Some(12504470),
        ("c0", "arena", 933) => Some(15014301),
        ("c0", "retain", 232) => Some(3203338),
        ("c0", "retain", 464) => Some(3871950),
        ("c0", "retain", 933) => Some(5108082),
        ("num", "k1", 632) => Some(12456774),
        ("num", "k1", 1268) => Some(30189445),
        ("num", "arena", 632) => Some(10177681),
        ("num", "arena", 1268) => Some(23895022),
        ("num", "retain", 632) => Some(2043385),
        ("num", "retain", 1268) => Some(3769854),
        ("data", "k1", 376) => Some(3243849),
        ("data", "k1", 755) => Some(6056564),
        ("data", "arena", 376) => Some(2131057),
        ("data", "arena", 755) => Some(4184658),
        ("data", "retain", 376) => Some(774462),
        ("data", "retain", 755) => Some(1422547),
        ("core", "k1", 518) => Some(4247366),
        ("core", "arena", 518) => Some(3010140),
        _ => None,
    }
}
