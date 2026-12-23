#![forbid(unsafe_code)]

mod support;

#[path = "../../k1-corpus/tests/support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Expr, Node::Const};
use heather_k1_codegen::{Error, Ir, erase};
use heather_syntax_v2::parse_file;

fn check(source: &str, calls: &str, cases: &[(&str, &str)]) -> Module {
    let mut m = Module::default();
    m.extend(&parse_file(source)).unwrap();
    m.extend(&parse_file(calls)).unwrap();
    for &(name, expected) in cases {
        eprintln!("checking {name}");
        support::oracle(m.env(), root(&m, name), expected);
    }
    m
}

fn root(m: &Module, name: &str) -> Expr {
    Const(m.lookup(name).unwrap(), vec![]).expr()
}

#[test]
fn pair() {
    check(
        include_str!("../../k1-corpus/wave1/pair.hthr"),
        "fn swapped -> Pair<Nat, Nat> { Pair::swap(Pair::mk(2, 7)) }",
        &[("swapped", "3[7,2]")],
    );
}

#[test]
fn erased() {
    // This module declares only a record and an eta theorem. K1 treats
    // Erased as nominal data; the runtime fn convention is a separate pass.
    check(
        include_str!("../../k1-corpus/wave1/erased.hthr"),
        "fn generation -> Erased<Nat> { Erased::mk(8) }
         fn projected -> Nat { generation.value }
         fn evidence -> Erased<Squash(Nat)> { Erased::mk(Squash::mk(8)) }",
        &[("generation", "2[8]"), ("projected", "8"), ("evidence", "2[]")],
    );
}

#[test]
fn location() {
    // Distinct read/write functions make both uses of the outer lens observable.
    check(
        include_str!("../../k1-corpus/wave1/location.hthr"),
        "fn lens -> Location<Nat, Nat> {
             Location::mk(|s: Nat| Succ(s), |s: Nat, v: Nat| Succ(v))
         }
         fn inner -> Location<Nat, Nat> {
             Location::mk(|s: Nat| Succ(Succ(s)), |s: Nat, v: Nat|
                 match v { Zero => s, Succ(p) => p })
         }
         fn composed -> Location<Nat, Nat> { compose_location(lens, inner) }
         fn read_result -> Nat { read_at(composed, 3) }
         fn write_result -> Nat { write_at(composed, 3, 0) }
         fn update -> Nat { write_at(composed, 3, 7) }",
        &[("read_result", "6"), ("write_result", "5"), ("update", "7")],
    );
}

#[test]
fn option_result() {
    check(
        include_str!("../../k1-corpus/wave1/option_result.hthr"),
        "fn success -> Result<Nat, Nat> { Option::ok_or(Some(3), 9) }
         fn failure -> Result<Nat, Nat> { Option::ok_or(None<Nat>, 9) }",
        &[("success", "3[3]"), ("failure", "4[9]")],
    );
}

#[test]
fn relation_function() {
    check(
        include_str!("../../k1-corpus/wave1/relation_function.hthr"),
        "fn yes -> Nat { choose(True, 4, 6) }
         fn no -> Nat { choose(False, 4, 6) }",
        &[("yes", "4"), ("no", "6")],
    );
}

#[test]
fn certified_lookup() {
    // Unit has decidable equality by eta. The first row wins. Exercise the
    // other lookup_step arm separately, and specialize Valid at both layouts.
    check(
        include_str!("../../k1-corpus/wave1/certified_lookup.hthr"),
        "fn valid(k: Unit, v: Nat) -> Sort { v == v }
         fn equal(x, y: Unit) -> Or::<x == y, x == y → Empty> { Inl::<x == y, x == y → Empty>(Refl()) }
         fn row -> CertifiedEntry<Unit, Nat>(valid) { CertifiedEntry::mk(Triv, 5, Refl(5)) }
         fn other -> CertifiedEntry<Unit, Nat>(valid) { CertifiedEntry::mk(Triv, 8, Refl(8)) }
         fn hit -> Option<Nat> { lookup(valid, equal, Triv, Cons(row, Cons(other, Nil))) }
         fn data(k: Unit, v: Nat) -> Sort { Nat }
         fn live -> CertifiedEntry<Unit, Nat>(data) { CertifiedEntry::mk(Triv, 6, 2) }
         fn live_hit -> Option<Nat> { lookup(data, equal, Triv, Cons(live, Nil)) }
         fn miss -> Option<Nat> { lookup(valid, equal, Triv, Nil) }
         fn found -> Nat { lookup_option_payload(9, hit) }
         fn fallback -> Nat { lookup_option_payload(9, miss) }
         fn skip -> Option<Nat> { lookup_step(Inr<Empty, Nat>(0), 2, Some(7)) }",
        &[
            ("row", "4[(),5]"),
            ("live", "4[(),6,2]"),
            ("live_hit", "3[6]"),
            ("hit", "3[5]"),
            ("miss", "2[]"),
            ("found", "5"),
            ("fallback", "9"),
            ("skip", "3[7]"),
        ],
    );
}

#[test]
fn logic() {
    let m = check(
        include_str!("../../k1-corpus/wave1/logic.hthr"),
        "fn left -> Nat { or_pick(Inl<Nat, Empty>(1), 4, 6) }
         fn right -> Nat { or_pick(Inr<Empty, Nat>(1), 4, 6) }
         fn payload -> Nat { Or::left_or(Inl<Nat, Nat>(3), 8) }
         fn defaulted -> Nat { Or::right_or(Inl<Nat, Nat>(3), 8) }
         fn proof -> Squash(Nat) {
             squash_join(squash_map(Squash::mk(2), |x: Nat| Squash::mk(x)))
         }
         fn plain(n: Nat) -> Nat { eq_succ_fn(n) }
         fn keep(p: 3 == 3, q: Squash(Nat), n: Nat) -> Nat { eq_succ_fn(n) }
         fn applied -> Nat -> Nat { keep(Refl(), proof) }
         fn checked -> Nat { keep(Refl(), proof, 7) }
         fn hidden(q: Squash(Empty)) -> Squash(Empty) { Squash::mk(UnsquashEmpty(q)) }
         fn impossible(q: Squash(Empty)) -> Nat {
             ElimEmpty(|e: Empty| Nat, UnsquashEmpty(q))
         }
         fn safe(x: Or::<Nat, Squash(Empty)>) -> Nat {
             match x { Inl(n) => n, Inr(q) => impossible(q) }
         }
         fn reachable -> Nat { safe(Inl(3)) }
         fn recovered -> Nat { Squash::recover_with(proof, Inl(5)) }",
        &[
            ("reachable", "3"),
            ("left", "6"),
            ("right", "4"),
            ("payload", "3"),
            ("defaulted", "8"),
            ("checked", "8"),
        ],
    );
    let lower = |name| erase(m.env(), &root(&m, name));
    assert!(matches!(lower("proof").unwrap().ir(), Ir::Unit));
    assert_eq!(lower("applied").unwrap().c99(), lower("plain").unwrap().c99());
    assert!(matches!(lower("hidden").unwrap().ir(), Ir::Thunk(body) if **body == Ir::Unit));
    // Only an explicit force (mocking entry without evidence) may trap.
    let impossible = lower("impossible").unwrap();
    assert!(matches!(impossible.ir(), Ir::Thunk(body) if **body == Ir::Trap));
    assert!(matches!(impossible.run(support::FUEL).unwrap(), heather_k1_codegen::Value::Thunk(..)));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let mut src = impossible.c99().replace("Value k1_run(", "static Value suspended(");
        src.push_str("Value k1_run(Arena *a) { return k1_force(a, suspended(a), 128); }");
        support::check_c("gcc", src, 8192, None);
    }
    // Even the untaken refutation branch must pass the opaque dependency audit.
    assert_eq!(
        lower("recovered").unwrap_err(),
        Error::Opaque(m.lookup("false_elim").unwrap())
    );
}

#[test]
fn decreases_compiles_to_nat_loops() {
    use heather_k1::Node::NatLit;
    use heather_k1_codegen::{Value,erase_decls};
    let mut m = heather_elab_v2_arena::Module::default();
    let mut batch = vec![];
    m.extend_with(&parse_file("
        fn halve(n: Nat) -> Nat decreases n {
            match n { 0 => 0, 1 => 0, Succ(Succ(k)) => Succ(halve(k)) }
        }
        fn twice(n: Nat) -> Nat decreases n {
            match n { Zero => 3, Succ(k) => Succ(Succ(twice(k))) }
        }
        fn overflow(n: Nat) -> Nat decreases n {
            match n { Zero => 18446744073709551615, Succ(k) => Succ(overflow(k)) }
        }
        fn countdown(n: Nat) -> Nat decreases n {
            match n { Zero => 0, Succ(k) => countdown(k) }
        }
    "),|d| batch.push(d)).unwrap();
    let decls = m.reference_batch(0,&batch).unwrap();
    for (name,n,expected) in [
        ("halve",19,9), ("countdown",24,0),
        ("twice",1_000,2_003), ("halve",100_000,50_000), ("countdown",100_000,0),
    ] {
        let id = m.lookup(name).unwrap();
        let root = Const(id,vec![]).expr().app(NatLit(n).expr());
        let p = erase_decls(&decls,&root).unwrap();
        if n < 100 {
            assert!(matches!(p.run(10000).unwrap(),Value::Nat(x) if x == expected));
        }
        let c = p.c99();
        assert!(!c.contains(&format!("fn_global_{id}(a, &arg_")));
        assert!(c.contains("for (;;)"));
        // The entry call is the only arena allocation.
        support::compiled(c,1,&expected.to_string());
    }
    let root = Const(m.lookup("overflow").unwrap(), vec![]).expr().app(NatLit(1).expr());
    support::compiled(erase_decls(&decls, &root).unwrap().c99(), 1, "fault 2");
}

#[test]
fn decreases_simultaneous_updates() {
    use heather_k1::Node::NatLit;
    use heather_k1_codegen::{Value, erase_decls};
    let mut m = heather_elab_v2_arena::Module::default();
    let mut batch = vec![];
    m.extend_with(&parse_file("
        fn swap(a: Nat, n: Nat, b: Nat) -> Nat decreases n {
            match n { Zero => b, Succ(k) => swap(b, k, a) }
        }
        fn residual(n: Nat, acc: Nat) -> Nat decreases n {
            match n { Zero => acc, Succ(k) => Succ(Succ(residual(k, Succ(acc)))) }
        }
    "), |d| batch.push(d)).unwrap();
    let decls = m.reference_batch(0, &batch).unwrap();
    for (name, args, expected) in [
        ("swap", vec![7, 3, 42], "7"),
        ("swap", vec![7, 100_000, 42], "42"),
        ("swap", vec![7, 100_001, 42], "7"),
        ("residual", vec![5, 7], "22"),
        ("residual", vec![100_000, 7], "300007"),
        ("residual", vec![1, u64::MAX], "fault 2"),
        ("residual", vec![1, u64::MAX - 2], "fault 2"),
    ] {
        let id = m.lookup(name).unwrap();
        let root = Const(id, vec![]).expr().apps(args.iter().map(|&x| NatLit(x).expr()));
        let p = erase_decls(&decls, &root).unwrap();
        if args.iter().all(|&x| x < 100) {
            assert!(matches!(p.run(10000).unwrap(), Value::Nat(x) if x.to_string() == expected));
        }
        support::compiled(p.c99(), args.len(), expected);
    }
}

#[test]
fn decreases_scrutinee_keeps_depth_guard() {
    use heather_k1::Node::NatLit;
    use heather_k1_codegen::erase_decls;
    let mut m = heather_elab_v2_arena::Module::default();
    let mut batch = vec![];
    m.extend_with(&parse_file("
        fn inspect(n: Nat, acc: Nat) -> Nat decreases n {
            match n {
                Zero => acc,
                Succ(k) => match inspect(k, acc) { Zero => 1, Succ(j) => 0 }
            }
        }
    "), |d| batch.push(d)).unwrap();
    let decls = m.reference_batch(0, &batch).unwrap();
    let id = m.lookup("inspect").unwrap();
    for (n, expected) in [(3, "1"), (500, "fault 4")] {
        let root = Const(id, vec![]).expr().apps([NatLit(n).expr(), NatLit(0).expr()]);
        let p = erase_decls(&decls, &root).unwrap();
        support::compiled(p.c99(), 2, expected);
    }
}
