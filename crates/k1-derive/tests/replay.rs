//! What the generators make, checked by both kernels. In these tests the number
//! of a declaration doesn't count the [prelude].
use heather_k1::{FieldDecl::*, LevelExpr as L, Node::*, *};
use heather_k1_derive::{ArenaTarget, Class, Compared, Comparisons, Error, derive_decidable_eq_arena, derive_ext, derive_ext_arena, field_types, small, target_type_hash};
use k1_arena::{Arena, check};

const GAS: u64 = 100_000_000;

fn rec() -> FieldDecl {
    Rec {
        member: 0,
        tele: vec![],
        indices: vec![],
    }
}
fn block(rows: Vec<Vec<FieldDecl>>) -> IndBlock {
    IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::zero(),
            ctors: rows
                .into_iter()
                .map(|fields| CtorDecl {
                    fields,
                    result_indices: vec![],
                })
                .collect(),
        }],
    }
}
fn generic(rows: Vec<Vec<FieldDecl>>) -> IndBlock {
    let mut b = block(rows);
    b.univ_params = 1;
    b.params.push(Sort(L::param(0)).expr());
    b.members[0].sort = L::param(0);
    b
}

/// `Bool` is 0 to 3, and then come `both`, the class, `cases` and `of`.
const CLASS: Class = Class { class: 5, test: 7, cases: 9, of: 10, bool: 0, no: 1, yes: 2, both: 4 };
const PRELUDE: u32 = 11;

fn var(i: u32) -> Expr { Var(i).expr() }
fn own(i: u32, args: impl IntoIterator<Item = Expr>) -> Expr { Const(i, vec![]).expr().apps(args) }
fn sort() -> Expr { Sort(L::zero()).expr() }
fn arrow(a: Expr, b: Expr) -> Expr { Pi(a, b).expr() }
fn pis<const N: usize>(tele: [Expr; N], body: Expr) -> Expr { tele.into_iter().rev().fold(body, |b, a| Pi(a, b).expr()) }
fn lams<const N: usize>(tele: [Expr; N], body: Expr) -> Expr { tele.into_iter().rev().fold(body, |b, a| Lam(a, b).expr()) }
fn not(p: Expr) -> Expr { arrow(p, Empty(L::zero()).expr()) }

/// `(x y: A) → (R: Bool → Sort) → (x = y → R(yes)) → (¬(x = y) → R(no)) → R(test(x, y))`.
/// `a` and `test` are given under so many binders.
fn cases_type(a: impl Fn(u32) -> Expr, test: impl Fn(u32) -> Expr) -> Expr {
    let same = |by| Id(a(by), var(by - 1), var(by - 2)).expr();
    pis([
        a(0), a(1), arrow(own(0, []), sort()),
        arrow(same(3), var(1).app(own(2, []))), arrow(not(same(4)), var(2).app(own(1, []))),
    ], var(2).app(test(5).apps([var(4), var(3)])))
}

/// The truth values, and a class of types whose values can be compared.
fn prelude() -> Vec<Decl> {
    let bool = || own(0, []);
    let def = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: true };
    let test = |a| pis([var(a), var(a + 1)], bool());
    let cases = || cases_type(|by| var(1 + by), var);
    let mut class = block(vec![vec![Plain(test(0)), Plain(cases())]]);
    class.eta = true;
    class.params.push(sort());
    class.members[0].sort = L::constant(1);
    let both = Const(3, vec![L::zero()]).expr().apps([Lam(bool(), bool()).expr(), own(1, []), var(0), var(1)]);
    vec![
        Decl::IndBlock(block(vec![vec![], vec![]])),
        def(pis([bool(), bool()], bool()), lams([bool(), bool()], both)),
        Decl::IndBlock(class),
        def(pis([sort(), own(5, [var(0)])], cases_type(|by| var(1 + by), |by| own(7, [var(1 + by), var(by)]))), lams([sort(), own(5, [var(0)])], own(8, [var(1), var(0)]))),
        def(pis([sort(), test(0), cases()], own(5, [var(2)])), lams([sort(), test(0), cases()], own(6, [var(2), var(1), var(0)]))),
    ]
}
fn checked(ds: &[Decl]) -> Env {
    let mut env = Env::default();
    for d in prelude().iter().chain(ds) {
        env.add(d, GAS).unwrap();
    }
    env
}
fn replay(ds: &[Decl]) -> Env {
    let bytes = wire::encode(&[&prelude(), ds].concat()).unwrap();
    let env = wire::replay(&bytes, Default::default()).unwrap();
    assert_eq!(
        k1_arena::replay(&bytes, Default::default()).unwrap(),
        (env.len(), 0)
    );
    for i in 0..env.len() {
        assert!(!matches!(env.decl(i as u32).unwrap().kind, Kind::Axiom));
    }
    env
}
/// Make an instance for the block that is declaration `id`, after `ds`.
fn derive_eq(ds: &[Decl], id: u32, known: &Comparisons) -> std::result::Result<Decl, Error> {
    let block = small(ds.iter().rev().find_map(|d| if let Decl::IndBlock(b) = d { Some(b) } else { None }).unwrap()).unwrap();
    let bytes = wire::encode(&[&prelude(), ds].concat()).unwrap();
    let made = [false, true].map(|intern| {
        let mut db = Arena::from_wire(&bytes, Default::default(), intern).unwrap();
        let before = db.nodes().len();
        let target = ArenaTarget { id: PRELUDE + id, block: &block };
        assert!(derive_decidable_eq_arena(&mut db, target, known, CLASS, 0).is_err());
        assert_eq!(db.nodes().len(), before);
        let (_, d) = derive_decidable_eq_arena(&mut db, target, known, CLASS, GAS)?;
        let check::Decl::Def(ty, body) = d else { panic!("an instance is transparent") };
        Ok(Decl::Def { univ_params: 0, ty: db.export(ty).unwrap(), body: db.export(body).unwrap(), reducible: true })
    });
    let [a, b] = made;
    assert!(a == b);
    a
}
/// How to compare each field that needs it, by its type and its instance.
fn known(b: &IndBlock, by: impl Fn(&Expr) -> Expr) -> Comparisons {
    field_types(b).unwrap().into_iter().map(|row| row.into_iter().map(|ty| { let ty = ty?; Some(compared(ty.clone(), by(&ty))) }).collect()).collect()
}
fn compared(ty: Expr, instance: Expr) -> Compared {
    let at = |id| own(id, [ty.clone(), instance.clone()]);
    Compared { level: L::zero(), test: at(CLASS.test), cases: at(CLASS.cases) }
}
fn none(_: &Expr) -> Expr { panic!("no field needs a comparison") }
/// All values of the unit type are equal.
fn units() -> Expr {
    let unit = || Unit(L::zero()).expr();
    let test = lams([unit(), unit()], own(2, []));
    let same = |x, y| Id(unit(), var(x), var(y)).expr();
    let cases = lams([
        unit(), unit(), arrow(own(0, []), sort()),
        arrow(same(2, 1), var(1).app(own(2, []))), arrow(not(same(3, 2)), var(2).app(own(1, []))),
    ], var(1).app(Refl(unit(), var(4)).expr()));
    own(CLASS.of, [unit(), test, cases])
}
fn derive(b: IndBlock, ext: bool) -> (Env, Expr) {
    let known = known(&b, none);
    let mut ds = vec![Decl::IndBlock(b)];
    let i = checked(&ds).len() as u32 - PRELUDE;
    ds.push(derive_eq(&ds, 0, &known).unwrap());
    if ext {
        ds.push(derive_ext(&checked(&ds[..1]), PRELUDE).unwrap());
    }
    (replay(&ds), c(i))
}
fn c(i: u32) -> Expr {
    Const(PRELUDE + i, vec![]).expr()
}
/// The instance has to give this answer, as the test and for whoever goes on.
fn decide(env: &Env, instance: &Expr, ty: Expr, x: Expr, y: Expr, yes: bool) {
    let equal = compared(ty.clone(), instance.clone());
    let test = equal.test.apps([x.clone(), y.clone()]);
    env.infer(0, &test, GAS).unwrap();
    assert_eq!(env.whnf(0, &test, GAS).unwrap(), own(if yes { 2 } else { 1 }, []));
    let p = Id(ty, x.clone(), y.clone()).expr();
    let applied = equal.cases.apps([
        x,
        y,
        Lam(own(0, []), Nat.expr()).expr(),
        Lam(p.clone(), NatLit(1).expr()).expr(),
        Lam(not(p), NatLit(2).expr()).expr(),
    ]);
    env.infer(0, &applied, GAS).unwrap();
    assert_eq!(
        env.whnf(0, &applied, GAS).unwrap(),
        NatLit(if yes { 1 } else { 2 }).expr()
    );
}
#[test]
fn enum_all_pairs() {
    let (env, cmp) = derive(block(vec![vec![]; 4]), false);
    for i in 1..=4 {
        for j in 1..=4 {
            decide(&env, &cmp, c(0), c(i), c(j), i == j);
        }
    }
}
#[test]
fn nominal_nat() {
    let (env, cmp) = derive(block(vec![vec![], vec![rec()]]), false);
    let one = c(2).app(c(1));
    decide(&env, &cmp, c(0), one.clone(), one.clone(), true);
    decide(&env, &cmp, c(0), one.clone(), c(2).app(one), false);
}
#[test]
fn option_and_list() {
    for list in [false, true] {
        let mut fields = vec![Plain(Var(0).expr())];
        if list {
            fields.push(rec());
        }
        let mut ds = vec![Decl::IndBlock(block(vec![vec![], vec![]]))];
        ds.push(derive_eq(&ds, 0, &vec![]).unwrap());
        ds.push(Decl::IndBlock(generic(vec![vec![], fields])));
        ds.push(derive_eq(&ds, 5, &vec![]).unwrap());
        let env = replay(&ds);
        let at = |i| Const(PRELUDE + i, vec![L::zero()]).expr().app(c(0));
        let cmp = c(9).apps([c(0), c(4)]);
        let make = |x: Expr, tail: Expr| {
            if list {
                at(7).apps([x, tail])
            } else {
                at(7).app(x)
            }
        };
        let a = make(c(1), at(6));
        let b = make(c(2), at(6));
        decide(&env, &cmp, at(5), a.clone(), a.clone(), true);
        decide(&env, &cmp, at(5), a.clone(), b.clone(), false);
        if list {
            decide(&env, &cmp, at(5), make(c(1), a), make(c(1), b), false);
        }
    }
}
#[test]
fn record() {
    let mut ds = vec![Decl::IndBlock(block(vec![vec![Plain(Nat.expr()); 2]]))];
    let env = checked(&ds);
    ds.push(derive_ext(&env, PRELUDE).unwrap());
    let env = replay(&ds);
    let pair = |n| c(1).apps([Zero.expr(), NatLit(n).expr()]);
    let path = Refl(Nat.expr(), Zero.expr()).expr();
    env.infer(0, &c(3).apps([pair(0), pair(0), path.clone(), path]), GAS)
        .unwrap();
}
/// The comparison of a field can need the one that the type itself was given.
#[test]
fn field_of_an_applied_type() {
    let at = |i, l, x: Expr| Const(PRELUDE + i, vec![l]).expr().app(x);
    let mut ds = vec![Decl::IndBlock(block(vec![vec![], vec![]]))];
    ds.push(derive_eq(&ds, 0, &vec![]).unwrap());
    ds.push(Decl::IndBlock(generic(vec![vec![], vec![Plain(Var(0).expr())]])));
    ds.push(derive_eq(&ds, 5, &vec![]).unwrap());
    // `Tagged<A> { tag: Color, first: Option<A>, value: A, second: Option<A> }`
    let option = |i| at(5, L::param(0), var(i));
    let b = generic(vec![vec![Plain(c(0)), Plain(option(1)), Plain(var(2)), Plain(option(3))]]);
    let types = field_types(&small(&b).unwrap()).unwrap();
    let option = |i| at(5, L::zero(), var(i));
    assert_eq!(types, [[Some(c(0)), Some(option(0)), None, Some(option(0))]]);
    let known = vec![types[0].iter().map(|ty| Some(match ty.as_ref()? {
        ty if *ty == c(0) => compared(c(0), c(4)),
        _ => compared(option(1), c(9).apps([var(1), var(0)])),
    })).collect()];
    ds.push(Decl::IndBlock(b));
    ds.push(derive_eq(&ds, 10, &known).unwrap());
    let env = replay(&ds);
    let small = |i| at(i, L::zero(), c(0));
    let cmp = c(13).apps([c(0), c(4)]);
    let make = |last| small(11).apps([c(1), small(6), c(2), small(7).app(c(last))]);
    decide(&env, &cmp, small(10), make(1), make(1), true);
    decide(&env, &cmp, small(10), make(1), make(2), false);
}
#[test]
fn generic_record() {
    derive(
        generic(vec![vec![Plain(Var(0).expr()), Plain(Var(1).expr())]]),
        true,
    );
}
#[test]
fn empty_record() {
    derive(block(vec![vec![]]), true);
}
#[test]
fn tree() {
    derive(block(vec![vec![], vec![rec(), rec()]]), false);
}

#[test]
fn empty_enum() {
    derive(block(vec![]), false);
}

#[test]
fn earlier_nominal_field() {
    let b = block(vec![vec![Plain(c(0)), Plain(Unit(L::zero()).expr())]]);
    let mut ds = vec![Decl::IndBlock(block(vec![vec![], vec![]]))];
    ds.push(derive_eq(&ds, 0, &vec![]).unwrap());
    ds.push(Decl::IndBlock(b.clone()));
    assert_eq!(derive_eq(&ds, 5, &vec![]), Err(Error::UnsupportedField((0, 0))));
    let ext = derive_ext(&checked(&ds), PRELUDE + 5).unwrap();
    ds.push(derive_eq(&ds, 5, &known(&b, |ty| if *ty == c(0) { c(4) } else { units() })).unwrap());
    ds.push(ext);
    let env = replay(&ds);
    let row = |n| c(6).apps([c(n), Triv(L::zero()).expr()]);
    decide(&env, &c(8), c(5), row(1), row(2), false);
    decide(&env, &c(8), c(5), row(2), row(2), true);
}

#[test]
fn several_type_parameters() {
    let mut b = generic(vec![vec![Plain(Var(1).expr()), Plain(Var(1).expr())]]);
    b.params.push(Sort(L::param(0)).expr());
    derive(b, true);
}

#[test]
fn higher_universe_projection() {
    let mut b = block(vec![vec![Plain(Sort(L::zero()).expr())]]);
    b.members[0].sort = L::constant(1);
    let mut ds = vec![Decl::IndBlock(b)];
    let env = checked(&ds);
    ds.push(derive_ext(&env, PRELUDE).unwrap());
    replay(&ds);
}

fn rejected(b: IndBlock, reason: Error) {
    let ds = [Decl::IndBlock(b)];
    assert_eq!(derive_eq(&ds, 0, &vec![]).unwrap_err(), reason);
    assert_eq!(derive_ext(&checked(&ds), PRELUDE).unwrap_err(), reason);
}
#[test]
fn functions() {
    rejected(
        block(vec![vec![Plain(Pi(Nat.expr(), Nat.expr()).expr())]]),
        Error::FunctionField((0, 0)),
    );
    rejected(
        block(vec![vec![Rec {
            member: 0,
            tele: vec![Nat.expr()],
            indices: vec![],
        }]]),
        Error::FunctionField((0, 0)),
    );
}
#[test]
fn indexed() {
    let mut b = block(vec![vec![]]);
    b.members[0].indices.push(Nat.expr());
    b.members[0].ctors[0].result_indices.push(Zero.expr());
    rejected(b, Error::Indexed);
}
#[test]
fn dependent() {
    let b = block(vec![vec![
        Plain(Nat.expr()),
        Plain(Id(Nat.expr(), Var(0).expr(), Zero.expr()).expr()),
    ]]);
    assert_eq!(field_types(&b).unwrap_err(), Error::DependentField((0, 1)));
    assert_eq!(derive_ext(&checked(&[Decl::IndBlock(b)]), PRELUDE).unwrap_err(), Error::DependentField((0, 1)));
}
#[test]
fn mutual() {
    let mut b = block(vec![vec![]]);
    b.members.push(b.members[0].clone());
    let ds = [Decl::IndBlock(b)];
    for i in 0..2 {
        assert_eq!(derive_eq(&ds, i, &vec![]), Err(Error::Mutual));
        assert_eq!(derive_ext(&checked(&ds), PRELUDE + i), Err(Error::Mutual));
    }
}
#[test]
fn coinductive() {
    let env = checked(&[Decl::CoInd(CoIndDecl {
        univ_params: 0,
        params: vec![],
        indices: vec![],
        sort: L::zero(),
        fields: vec![Plain(Nat.expr()), rec()],
    })]);
    assert_eq!(derive_ext(&env, PRELUDE), Err(Error::NotInductive(PRELUDE)));
}
#[test]
fn not_struct() {
    for b in [block(vec![vec![], vec![]]), block(vec![vec![rec()]])] {
        let env = checked(&[Decl::IndBlock(b)]);
        assert_eq!(derive_ext(&env, PRELUDE), Err(Error::NotStruct));
        assert_eq!(derive_ext(&env, PRELUDE + 1), Err(Error::NotInductive(PRELUDE + 1)));
    }
}
#[test]
fn oversized_record() {
    rejected(
        block(vec![vec![Plain(Nat.expr()); 17]]),
        Error::TooLarge,
    );
}

#[test]
fn hash_ignores_sharing_and_detects_shape() {
    let t = Nat.expr();
    let shared = block(vec![vec![Plain(Pi(t.clone(), t).expr())]]);
    let split = block(vec![vec![Plain(Pi(Nat.expr(), Nat.expr()).expr())]]);
    let hash = target_type_hash(&shared).unwrap();
    assert_eq!(hash, target_type_hash(&split).unwrap());
    assert_ne!(hash, target_type_hash(&block(vec![vec![rec()]])).unwrap());
    assert_ne!(
        hash,
        target_type_hash(&generic(vec![vec![Plain(Var(0).expr())]])).unwrap()
    );
}

#[test]
fn record_with_alias_and_three_fields() {
    let mut ds = vec![
        Decl::Def {
            univ_params: 0, ty: Sort(L::zero()).expr(),
            body: Nat.expr(), reducible: true,
        },
        Decl::IndBlock(block(vec![vec![Plain(c(0)), Plain(Nat.expr()), Plain(c(0))]])),
    ];
    let env = checked(&ds);
    ds.push(derive_ext(&env, PRELUDE + 1).unwrap());
    replay(&ds);
}

#[test]
fn arena_rewinds_and_matches_reference_wire() {
    let b = block(vec![vec![Plain(Unit(L::zero()).expr()); 2]]);
    let target = ArenaTarget { id: PRELUDE, block: &b };
    let ds = [Decl::IndBlock(b.clone())];
    let env = checked(&ds);
    let expected = derive_ext(&env, PRELUDE).unwrap();
    let bytes = wire::encode(&[&prelude(), &ds[..]].concat()).unwrap();
    for intern in [false, true] {
        let mut db = Arena::from_wire(&bytes, Default::default(), intern).unwrap();
        let before = db.nodes().len();
        assert!(matches!(derive_ext_arena(&mut db, target, Some(&env), 0),
            Err(Error::Kernel(heather_k1::Error::Fuel))));
        assert_eq!(db.nodes().len(), before);
        let (id, d) = derive_ext_arena(&mut db, target, Some(&env), GAS).unwrap();
        assert_eq!(id, env.len() as u32);
        let check::Decl::Theorem(ty, body) = d else { panic!("extensionality is a theorem") };
        let made = Decl::Def { univ_params: 0, ty: db.export(ty).unwrap(), body: db.export(body).unwrap(), reducible: false };
        assert_eq!(wire::encode(&[made]).unwrap(), wire::encode(std::slice::from_ref(&expected)).unwrap());
    }
}
