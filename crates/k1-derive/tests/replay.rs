use heather_k1::{FieldDecl::*, LevelExpr as L, Node::*, *};
use heather_k1_derive::{Error, derive_decidable_eq, derive_ext, target_type_hash};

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
fn checked(ds: &[Decl]) -> Env {
    let mut env = Env::default();
    for d in ds {
        env.add(d, GAS).unwrap();
    }
    env
}
fn replay(ds: &[Decl]) -> Env {
    let bytes = wire::encode(ds).unwrap();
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
fn derive(b: IndBlock, ext: bool) -> (Env, Expr) {
    let mut ds = vec![Decl::IndBlock(b)];
    let env = checked(&ds);
    let d = derive_decidable_eq(&env, 0).unwrap();
    assert_eq!(d, derive_decidable_eq(&env, 0).unwrap());
    ds.push(d);
    if ext {
        ds.push(derive_ext(&env, 0).unwrap());
    }
    (replay(&ds), c(env.len() as u32))
}
fn c(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn decide(env: &Env, cmp: &Expr, ty: Expr, x: Expr, y: Expr, yes: bool) {
    let p = Id(ty, x.clone(), y.clone()).expr();
    let q = Pi(p.clone(), Empty(L::zero()).expr()).expr();
    let applied = cmp.apps([
        x,
        y,
        Nat.expr(),
        Lam(p, NatLit(1).expr()).expr(),
        Lam(q, NatLit(2).expr()).expr(),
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
        ds.push(derive_decidable_eq(&checked(&ds), 0).unwrap());
        ds.push(Decl::IndBlock(generic(vec![vec![], fields])));
        ds.push(derive_decidable_eq(&checked(&ds), 5).unwrap());
        let env = replay(&ds);
        let at = |i| Const(i, vec![L::zero()]).expr().app(c(0));
        let cmp = at(9).app(c(4));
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
    let (env, cmp) = derive(block(vec![vec![Plain(Nat.expr()); 2]]), true);
    let pair = |n| c(1).apps([Zero.expr(), NatLit(n).expr()]);
    decide(&env, &cmp, c(0), pair(3), pair(3), true);
    decide(&env, &cmp, c(0), pair(1), pair(2), false);
    let path = Refl(Nat.expr(), Zero.expr()).expr();
    env.infer(0, &c(4).apps([pair(0), pair(0), path.clone(), path]), GAS)
        .unwrap();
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
    let mut ds = vec![
        Decl::IndBlock(block(vec![vec![], vec![]])),
        Decl::IndBlock(block(vec![vec![Plain(c(0)), Plain(Nat.expr())]])),
    ];
    let env = checked(&ds);
    ds.push(derive_decidable_eq(&env, 4).unwrap());
    ds.push(derive_ext(&env, 4).unwrap());
    let env = replay(&ds);
    let row = |n| c(5).apps([c(n), Zero.expr()]);
    decide(&env, &c(7), c(4), row(1), row(2), false);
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
    assert_eq!(derive_decidable_eq(&env, 0), Err(Error::UnsupportedField));
    ds.push(derive_ext(&env, 0).unwrap());
    replay(&ds);
}

fn rejected(d: Decl, reason: Error) {
    let env = checked(&[d]);
    assert_eq!(derive_decidable_eq(&env, 0).unwrap_err(), reason);
    assert_eq!(derive_ext(&env, 0).unwrap_err(), reason);
}
#[test]
fn functions() {
    rejected(
        Decl::IndBlock(block(vec![vec![Plain(Pi(Nat.expr(), Nat.expr()).expr())]])),
        Error::FunctionField,
    );
    rejected(
        Decl::IndBlock(block(vec![vec![Rec {
            member: 0,
            tele: vec![Nat.expr()],
            indices: vec![],
        }]])),
        Error::FunctionField,
    );
}
#[test]
fn indexed() {
    let mut b = block(vec![vec![]]);
    b.members[0].indices.push(Nat.expr());
    b.members[0].ctors[0].result_indices.push(Zero.expr());
    rejected(Decl::IndBlock(b), Error::Indexed);
}
#[test]
fn dependent() {
    rejected(
        Decl::IndBlock(block(vec![vec![
            Plain(Nat.expr()),
            Plain(Id(Nat.expr(), Var(0).expr(), Zero.expr()).expr()),
        ]])),
        Error::DependentField,
    );
}
#[test]
fn mutual() {
    let mut b = block(vec![vec![]]);
    b.members.push(b.members[0].clone());
    let env = checked(&[Decl::IndBlock(b)]);
    for i in 0..2 {
        assert_eq!(derive_decidable_eq(&env, i), Err(Error::Mutual));
        assert_eq!(derive_ext(&env, i), Err(Error::Mutual));
    }
}
#[test]
fn coinductive() {
    rejected(
        Decl::CoInd(CoIndDecl {
            univ_params: 0,
            params: vec![],
            indices: vec![],
            sort: L::zero(),
            fields: vec![Plain(Nat.expr()), rec()],
        }),
        Error::NotInductive(0),
    );
}
#[test]
fn negative_occurrence_never_enters_prefix() {
    let bad = block(vec![vec![Plain(Pi(c(0), Nat.expr()).expr())]]);
    let mut env = Env::default();
    assert!(env.add(&Decl::IndBlock(bad), GAS).is_err());
    assert_eq!(
        derive_decidable_eq(&env, 0),
        Err(Error::Kernel(heather_k1::Error::Unknown(0)))
    );
}
#[test]
fn not_struct() {
    for b in [block(vec![vec![], vec![]]), block(vec![vec![rec()]])] {
        let env = checked(&[Decl::IndBlock(b)]);
        assert_eq!(derive_ext(&env, 0), Err(Error::NotStruct));
        assert_eq!(derive_decidable_eq(&env, 1), Err(Error::NotInductive(1)));
    }
}
#[test]
fn oversized_record() {
    rejected(
        Decl::IndBlock(block(vec![vec![Plain(Nat.expr()); 17]])),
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
    ds.push(derive_decidable_eq(&env, 1).unwrap());
    ds.push(derive_ext(&env, 1).unwrap());
    let env = replay(&ds);
    let row = |n| c(2).apps([Zero.expr(), Zero.expr(), NatLit(n).expr()]);
    decide(&env, &c(4), c(1), row(2), row(2), true);
    decide(&env, &c(4), c(1), row(1), row(2), false);
}

#[test]
fn arena_rewinds_and_matches_reference_wire() {
    use heather_k1_derive::{ArenaTarget, derive_decidable_eq_arena, derive_ext_arena};
    use k1_arena::{Arena, Tag, check};

    let b = block(vec![vec![Plain(Nat.expr()); 2]]);
    let target = || ArenaTarget { id: 0, block: &b, prefix: None };
    let ds = [Decl::IndBlock(b.clone())];
    let env = checked(&ds);
    let expected = [ds[0].clone(), derive_ext(&env, 0).unwrap(), derive_decidable_eq(&env, 0).unwrap()];
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let nat = db.make(Tag::Nat, &[]).unwrap();
        db.add_ind(&check::IndBlock {
            eta: false,
            univ_params: 0, params: vec![],
            members: vec![check::IndDecl {
                indices: vec![], sort: L::zero(),
                ctors: vec![check::CtorDecl {
                    fields: vec![check::FieldDecl::Plain(nat); 2], result_indices: vec![],
                }],
            }],
        }, GAS).unwrap();
        let before = db.nodes().len();
        assert!(matches!(derive_ext_arena(&mut db, target(), 0),
            Err(Error::Kernel(heather_k1::Error::Fuel))));
        assert_eq!(db.nodes().len(), before);
        assert!(db.decl_type(3).is_err());
        let mut actual = ds.to_vec();
        for slot in [3, 4] {
            let derive = if slot == 3 { derive_ext_arena } else { derive_decidable_eq_arena };
            let (id, d) = derive(&mut db, target(), GAS).unwrap();
            assert_eq!(id, slot);
            let (ty, body, reducible) = match d {
                check::Decl::Def(t, b) => (t, b, true),
                check::Decl::Theorem(t, b) => (t, b, false),
                check::Decl::Axiom(_) => panic!("unexpected axiom"),
            };
            actual.push(Decl::Def {
                univ_params: 0, ty: db.export(ty).unwrap(), body: db.export(body).unwrap(), reducible,
            });
        }
        assert_eq!(wire::encode(&actual).unwrap(), wire::encode(&expected).unwrap());
        replay(&actual);
    }
}
