use super::*;
use check::Decl;
use k1::LevelExpr as L;

const GAS: u64 = 100_000;

fn commit(db: &mut Arena, i: u32) -> ExprId {
    let ty = db.make(Nat, &[]).unwrap();
    let value = db.literal(i.into()).unwrap();
    assert_eq!(db.add(0, Decl::Def(ty, value), GAS), Ok(i));
    ty
}

fn invalid(db: &mut Arena, i: u32) -> Decl {
    let l = db.intern_level(&L::param(0).add(i.into()).unwrap()).unwrap();
    db.constant(0, &[l, l]).unwrap();
    let unit = db.at_level(Unit, l).unwrap();
    let zero = db.make(Zero, &[]).unwrap();
    let succ = db.make(Succ, &[zero]).unwrap();
    Decl::Def(unit, succ)
}

fn same(db: &Arena, clean: &Arena, root: ExprId) {
    assert_eq!(db.encode(root), clean.encode(root));
    assert_eq!(db.hashes, clean.hashes);
    assert_eq!(db.level_ids, clean.level_ids);
    assert_eq!(db.intern, clean.intern);
    assert_eq!(db.prefix.len(), clean.prefix.len());
    assert!(db.context.is_empty());
    assert!(db.undo.is_none() && db.checkpoint.is_none());
    for i in 0..db.prefix.len() as u32 {
        assert_eq!(db.decl_type(i), clean.decl_type(i));
    }
}

#[test]
fn failed_inputs_leave_no_trace() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let mut clean = Arena::new(intern);
        let ty = commit(&mut db, 0);
        assert_eq!(ty, commit(&mut clean, 0));
        let cp = db.checkpoint();
        let bad = invalid(&mut db, 7);
        let l = db.intern_level(&L::param(0)).unwrap();
        let x = db.constant(0, &[]).unwrap();
        let y = db.literal(0).unwrap();
        assert_eq!(db.def_eq(0, x, y, GAS), Ok(true));
        assert_eq!(db.add(1, bad, GAS), Err(Error::Mismatch));
        db.rewind(cp).unwrap();
        assert!(db.view(x).is_none());
        assert_eq!(db.at_level(Sort, l), Err(Error::Level));
        same(&db, &clean, ty);
        for arena in [&mut db, &mut clean] {
            let cp = arena.checkpoint();
            let l = arena.intern_level(&L::param(1)).unwrap();
            let t = arena.at_level(Sort, l).unwrap();
            assert_eq!(arena.add_checked(cp, 2, Decl::Axiom(t), GAS), Ok(1));
            let l = arena.intern_level(&L::zero()).unwrap();
            let t = arena.constant(1, &[l, l]).unwrap();
            assert_eq!(arena.add(0, Decl::Axiom(t), GAS), Ok(2));
        }
        same(&db, &clean, ty);
    }
}

#[test]
fn invalid_marks_preserve_state_and_active_log() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let old = db.checkpoint();
        let ty = commit(&mut db, 0);
        assert_eq!(db.rewind(old), Err(Error::InvalidBlock));
        let stale = db.checkpoint();
        let cp = db.checkpoint();
        let x = db.literal(42).unwrap();
        let foreign = Arena::new(intern).checkpoint();
        assert_eq!(db.add_checked(foreign, 0, Decl::Axiom(ty), GAS), Err(Error::InvalidBlock));
        assert_eq!(db.rewind(stale), Err(Error::InvalidBlock));
        assert_eq!(db.view(x).unwrap().tag, NatLit);
        db.rewind(cp).unwrap();
        assert_eq!(commit(&mut db, 1), db.decl_type(1).unwrap());
        let future = db.checkpoint();
        db = Arena::new(intern);
        let cp = db.checkpoint();
        assert_eq!(db.rewind(future), Err(Error::InvalidBlock));
        db.rewind(cp).unwrap();
        commit(&mut db, 0);
    }
}

#[test]
fn rewind_removes_displaced_probes() {
    let mut db = Arena::new(true);
    let x = db.var(0).unwrap();
    let mut other = Arena::default();
    let y = other.var(1).unwrap();
    let hash = other.structural_hash(y).unwrap();
    db.intern.as_mut().unwrap().insert(hash, x);
    let before = db.intern.clone();
    let cp = db.checkpoint();
    let y = db.var(1).unwrap();
    assert_ne!(x, y);
    db.rewind(cp).unwrap();
    assert_eq!(db.intern, before);
    assert_eq!(db.var(1), Ok(y));
}

#[test]
fn repeated_failures_keep_ids_and_storage_tight() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let mut clean = Arena::new(intern);
        for i in 0..1000 {
            let cp = db.checkpoint();
            let bad = invalid(&mut db, i);
            assert_eq!(db.add_checked(cp, 1, bad, GAS), Err(Error::Mismatch));
            assert_eq!(db.nodes.len(), clean.nodes.len());
            assert!(db.args.is_empty());
            assert_eq!(db.levels.len(), clean.levels.len());
            assert_eq!(db.level_ids.len(), clean.level_ids.len());
            assert_eq!(commit(&mut db, i), commit(&mut clean, i));
        }
        same(&db, &clean, ExprId(0));

        // With a fixed prefix even backing buffers should stop growing.
        let capacities = |db: &Arena| {
            (db.nodes.capacity(), db.hashes.capacity(), db.args.capacity(), db.levels.capacity())
        };
        let warm = capacities(&db);
        for i in 0..1000 {
            let cp = db.checkpoint();
            let bad = invalid(&mut db, i);
            assert_eq!(db.add_checked(cp, 1, bad, GAS), Err(Error::Mismatch));
            assert_eq!(capacities(&db), warm);
        }
        same(&db, &clean, ExprId(0));
    }
}

#[test]
fn check_only_leaves_no_trace_on_pass_and_fail() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let mut clean = Arena::new(intern);
        let ty = commit(&mut db, 0);
        assert_eq!(ty, commit(&mut clean, 0));

        // Passing theorem: type and body are checked, then everything is rewound.
        let cp = db.checkpoint();
        let l = db.intern_level(&L::param(0)).unwrap();
        let nat = db.make(Nat, &[]).unwrap();
        let val = db.literal(42).unwrap();
        let refl = db.make(Refl, &[nat, val]).unwrap();
        let eq_ty = db.make(Id, &[nat, val, val]).unwrap();
        let _extra_sort = db.at_level(Sort, l).unwrap();
        assert_eq!(db.check_only(cp, 1, Decl::Theorem(eq_ty, refl), GAS), Ok(()));
        assert!(db.view(refl).is_none());
        assert_eq!(db.at_level(Sort, l), Err(Error::Level));
        same(&db, &clean, ty);

        // Failing theorem: mismatch reported, everything is rewound.
        let cp = db.checkpoint();
        let bad = invalid(&mut db, 9);
        assert_eq!(db.check_only(cp, 1, bad, GAS), Err(Error::Mismatch));
        same(&db, &clean, ty);

        // Invalid checkpoint returns InvalidBlock without modifying arena or active mark.
        let active = db.checkpoint();
        let x = db.literal(7).unwrap();
        let foreign = Arena::new(intern).checkpoint();
        assert_eq!(db.check_only(foreign, 0, Decl::Theorem(ty, x), GAS), Err(Error::InvalidBlock));
        assert_eq!(db.view(x).unwrap().tag, NatLit);
        db.rewind(active).unwrap();
        same(&db, &clean, ty);

        // Subsequent publication gets the exact next slot ID.
        assert_eq!(commit(&mut db, 1), commit(&mut clean, 1));
        same(&db, &clean, ty);
    }
}

#[test]
#[ignore = "release microbenchmark, run with --nocapture --test-threads=1"]
fn rewind_bench() {
    use std::time::{Duration, Instant};
    const REPS: u32 = 10_000;
    for intern in [false, true] {
        for n in [10_000, 100_000] {
            let mut db = Arena::new(intern);
            for i in 0..n {
                commit(&mut db, i);
            }
            let mut elapsed = Duration::ZERO;
            let start = Instant::now();
            for i in 0..REPS {
                let cp = db.checkpoint();
                let bad = invalid(&mut db, i);
                assert_eq!(db.add(1, bad, GAS), Err(Error::Mismatch));
                let rewind = Instant::now();
                db.rewind(cp).unwrap();
                elapsed += rewind.elapsed();
            }
            let total = start.elapsed();
            let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
            let rss = status.lines().find(|s| s.starts_with("VmRSS:")).unwrap_or("RSS unavailable");
            println!("intern={intern} prefix={n} mean rewind={:.9} ms mean full attempt={:.9} ms {rss}",
                elapsed.as_secs_f64() * 1000.0 / f64::from(REPS),
                total.as_secs_f64() * 1000.0 / f64::from(REPS));
        }
    }
}
