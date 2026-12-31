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
    let x = db.var(100).unwrap();
    let hash_y = intern_hash(Var, [101, 0, 0, 0], &[]);
    {
        let t = db.intern.as_mut().unwrap();
        let mask = t.slots.len() - 1;
        let home = (hash_y as usize) & mask;
        assert_eq!(t.slots[home], INTERN_EMPTY);
        t.slots[home] = (hash_y & !0xFFFF_FFFF) | (x.0 as u64);
        t.len += 1;
    }
    let before = db.intern.clone();
    let cp = db.checkpoint();
    let y = db.var(101).unwrap();
    assert_ne!(x, y);
    db.rewind(cp).unwrap();
    assert_eq!(db.intern, before);
    assert_eq!(db.var(101), Ok(y));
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
            (db.nodes.capacity(), db.args.capacity(), db.levels.capacity())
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
fn add_batch_and_check_batch_are_atomic_across_terms_and_blocks() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let mut clean = Arena::new(intern);
        let ty = commit(&mut db, 0);
        assert_eq!(ty, commit(&mut clean, 0));

        // Build an inductive block followed by a failing term in add_batch:
        // everything (including promoted IndBlock types, kinds, and nodes) rolls back.
        let cp = db.checkpoint();
        let nat = db.make(Nat, &[]).unwrap();
        let block = check::IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![check::IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![check::CtorDecl { fields: vec![check::FieldDecl::Plain(nat)], result_indices: vec![] }],
            }],
        };
        let bad = invalid(&mut db, 11);
        let items = [
            BatchDecl::Ind { block: &block, fuel: GAS },
            BatchDecl::Term { params: 1, decl: bad, fuel: GAS },
        ];
        assert_eq!(db.add_batch(cp, &items), Err((1, Error::Mismatch)));
        assert_eq!(db.len(), 1);
        assert!(db.kinds.is_empty());
        same(&db, &clean, ty);

        // check_batch with all valid items succeeds and leaves no trace.
        let cp = db.checkpoint();
        let nat = db.make(Nat, &[]).unwrap();
        let val = db.literal(99).unwrap();
        let block = check::IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![check::IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![check::CtorDecl { fields: vec![check::FieldDecl::Plain(nat)], result_indices: vec![] }],
            }],
        };
        let items = [
            BatchDecl::Ind { block: &block, fuel: GAS },
            BatchDecl::Term { params: 0, decl: Decl::Def(nat, val), fuel: GAS },
        ];
        assert_eq!(db.check_batch(cp, &items), Ok(()));
        assert_eq!(db.len(), 1);
        assert!(db.kinds.is_empty());
        same(&db, &clean, ty);

        // add_batch with all valid items publishes every slot in order.
        let cp = db.checkpoint();
        let nat = db.make(Nat, &[]).unwrap();
        let val = db.literal(99).unwrap();
        let block = check::IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![],
            members: vec![check::IndDecl {
                indices: vec![],
                sort: L::zero(),
                ctors: vec![check::CtorDecl { fields: vec![check::FieldDecl::Plain(nat)], result_indices: vec![] }],
            }],
        };
        let items = [
            BatchDecl::Ind { block: &block, fuel: GAS },
            BatchDecl::Term { params: 0, decl: Decl::Def(nat, val), fuel: GAS },
        ];
        let ranges = db.add_batch(cp, &items).unwrap();
        assert_eq!(ranges, vec![1..4, 4..5]);
        assert_eq!(db.len(), 5);
        let entry_ind = db.export_entry(1).unwrap();
        assert!(matches!(entry_ind.kind, k1::Kind::Ind));
        let entry_def = db.export_entry(4).unwrap();
        assert!(matches!(entry_def.kind, k1::Kind::Def(_)));
        assert_eq!(entry_def.ty, k1::Node::Nat.expr());
        let thm_id = db.add(0, Decl::Theorem(nat, val), GAS).unwrap();
        assert!(matches!(db.export_entry(thm_id).unwrap().kind, k1::Kind::Opaque));
        let ax_id = db.add(0, Decl::Axiom(nat), GAS).unwrap();
        assert!(matches!(db.export_entry(ax_id).unwrap().kind, k1::Kind::Axiom));
    }
}

#[test]
fn infer_check_expr_decl_and_instantiate_const_levels_match_reference() {
    let mut db = Arena::new(true);
    let u0 = db.intern_level(&L::param(0)).unwrap();
    let s0 = db.at_level(Sort, u0).unwrap();
    let v0 = db.var(0).unwrap();
    let v1 = db.var(1).unwrap();
    let inner_pi = db.make(Pi, &[v0, v1]).unwrap();
    let id_ty = db.make(Pi, &[s0, inner_pi]).unwrap();
    let inner_lam = db.make(Lam, &[v0, v0]).unwrap();
    let id_body = db.make(Lam, &[s0, inner_lam]).unwrap();
    let id_slot = db.add(1, Decl::Def(id_ty, id_body), GAS).unwrap();
    assert_eq!(id_slot, 0);

    // infer_expr returns the declared type without unfolding.
    let l2 = L::constant(2);
    let c = k1::Node::Const(0, vec![l2.clone()]).expr();
    let inferred = db.infer_expr(0, &c, GAS).unwrap();
    let expected = k1::Fuel::new(GAS).levels(&db.export(id_ty).unwrap(), std::slice::from_ref(&l2)).unwrap();
    assert_eq!(inferred, expected);

    // instantiate_const_levels matches k1::Fuel::levels in-arena.
    let l2_id = db.intern_level(&l2).unwrap();
    let head = db.constant(0, &[l2_id]).unwrap();
    let inst = db.instantiate_const_levels(id_ty, head, GAS).unwrap();
    assert_eq!(db.export(inst).unwrap(), expected);
    assert_eq!(db.const_levels(head).unwrap().cloned().collect::<Vec<_>>(), vec![l2]);
    assert_eq!(db.level_at(s0), Some(&L::param(0)));

    // check_expr_decl checks valid and rejects invalid without publishing.
    let len_before = db.len();
    let good_def = k1::Decl::Def {
        univ_params: 0,
        ty: k1::Node::Nat.expr(),
        body: k1::Node::NatLit(7).expr(),
        reducible: true,
    };
    assert_eq!(db.check_expr_decl(&good_def, GAS), Ok(()));
    let bad_def = k1::Decl::Def {
        univ_params: 0,
        ty: k1::Node::Nat.expr(),
        body: k1::Node::Sort(L::zero()).expr(),
        reducible: true,
    };
    assert_eq!(db.check_expr_decl(&bad_def, GAS), Err(Error::Mismatch));
    assert_eq!(db.len(), len_before);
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
