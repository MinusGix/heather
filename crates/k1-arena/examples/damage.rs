//! Temporary: `damage FILE.k1 COUNT SEED` breaks proofs at random and
//! compares the verdicts of the two evaluators.
use k1::{Error, wire::Limits};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let bytes = std::fs::read(&args[0]).unwrap();
    let (count, seed) = (args[1].parse().unwrap(), args[2].parse().unwrap());
    let limits = Limits { nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX, ..Limits::default() };
    let limit = |e: &Option<Error>| matches!(e, Some(Error::Fuel | Error::Depth | Error::Overflow));
    let (mut both_ok, mut both_no, mut limits_hit) = (0, 0, [0; 2]);
    let (mut lazy_only, mut old_only) = (vec![], vec![]);
    let end = k1_arena::compare_damaged(&bytes, limits, 2_000_000, count, seed, |entry, k, old, lazy| {
        limits_hit[0] += u32::from(limit(&old));
        limits_hit[1] += u32::from(limit(&lazy));
        if limit(&old) || limit(&lazy) { return; }
        match (old.is_none(), lazy.is_none()) {
            (true, true) => both_ok += 1,
            (false, false) => both_no += 1,
            (false, true) => lazy_only.push((entry, k, old)),
            (true, false) => old_only.push((entry, k, lazy)),
        }
    });
    println!("{} seed {seed}: both accept {both_ok}, both refuse {both_no}, limits old/lazy {limits_hit:?}, end {end:?}", args[0]);
    println!("  ONLY LAZY ACCEPTS: {} {:?}", lazy_only.len(), &lazy_only[..lazy_only.len().min(12)]);
    println!("  only old accepts: {} {:?}", old_only.len(), &old_only[..old_only.len().min(12)]);
}
