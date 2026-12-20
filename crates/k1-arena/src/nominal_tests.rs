//! Run the reference kernel's nominal examples against both implementations.
//! Compare every published signature, including all generated binders.
use super::{Arena, Decl as Flat, nominal as flat};
use crate::ExprId as FlatId;
use k1::{
    CoIndDecl, CtorDecl, Decl, Env as Reference, Error, Expr, FieldDecl, IndBlock, IndDecl,
    LevelExpr as L, Node::*, Result,
};
use std::ops::Range;
fn var(i: u32) -> Expr {
    Var(i).expr()
}

fn terms(db: &mut Arena, xs: &[Expr]) -> Vec<FlatId> {
    xs.iter().map(|x| db.import(x).unwrap()).collect()
}
fn fields(db: &mut Arena, xs: &[FieldDecl]) -> Vec<flat::FieldDecl> {
    xs.iter()
        .map(|x| match x {
            Plain(t) => flat::FieldDecl::Plain(db.import(t).unwrap()),
            Rec {
                member,
                tele,
                indices,
            } => flat::FieldDecl::Rec {
                member: *member,
                tele: terms(db, tele),
                indices: terms(db, indices),
            },
        })
        .collect()
}
fn insert(db: &mut Arena, d: &Decl, gas: u64) -> Result<Range<u32>> {
    match d {
        Decl::IndBlock(b) => {
            let b = flat::IndBlock {
                eta: b.eta,
                univ_params: b.univ_params,
                params: terms(db, &b.params),
                members: b
                    .members
                    .iter()
                    .map(|m| flat::IndDecl {
                        indices: terms(db, &m.indices),
                        sort: m.sort.clone(),
                        ctors: m
                            .ctors
                            .iter()
                            .map(|c| flat::CtorDecl {
                                fields: fields(db, &c.fields),
                                result_indices: terms(db, &c.result_indices),
                            })
                            .collect(),
                    })
                    .collect(),
            };
            db.add_ind(&b, gas)
        }
        Decl::CoInd(b) => {
            let b = flat::CoIndDecl {
                univ_params: b.univ_params,
                params: terms(db, &b.params),
                indices: terms(db, &b.indices),
                sort: b.sort.clone(),
                fields: fields(db, &b.fields),
            };
            db.add_coind(&b, gas)
        }
        Decl::Axiom { univ_params, ty } => {
            let ty = db.import(ty).unwrap();
            db.add(*univ_params, Flat::Axiom(ty), gas).map(|i| i..i + 1)
        }
        Decl::Def {
            univ_params,
            ty,
            body,
            reducible: true,
        } => {
            let ty = db.import(ty).unwrap();
            let body = db.import(body).unwrap();
            db.add(*univ_params, Flat::Def(ty, body), gas)
                .map(|i| i..i + 1)
        }
        _ => unreachable!(),
    }
}
struct Env(Reference, [Arena; 2]);
impl Default for Env {
    fn default() -> Self {
        Self(Reference::default(), [Arena::default(), Arena::new(true)])
    }
}
impl Env {
    #[track_caller]
    fn add(&mut self, d: &Decl, gas: u64) -> Result<Range<u32>> {
        let expected = self.0.add(d, gas);
        for db in &mut self.1 {
            assert_eq!(insert(db, d, gas), expected);
            assert_eq!(db.prefix.len(), self.0.len());
            if let Ok(ids) = &expected {
                for id in ids.clone() {
                    let entry = self.0.decl(id).unwrap();
                    assert_eq!(db.prefix[id as usize].params, entry.univ_params);
                    assert_eq!(db.export(db.decl_type(id).unwrap()).unwrap(), entry.ty);
                }
            }
        }
        expected
    }
    fn infer(&mut self, u: u16, x: &Expr, gas: u64) -> Result<Expr> {
        let expected = self.0.infer(u, x, gas);
        for db in &mut self.1 {
            let x = db.import(x).unwrap();
            assert_eq!(
                db.transaction(u, gas, |c| {
                    let ty = c.infer(x)?;
                    c.db.export(ty)
                }),
                expected
            );
        }
        expected
    }
    fn whnf(&mut self, u: u16, x: &Expr, gas: u64) -> Result<Expr> {
        let expected = self.0.whnf(u, x, gas);
        for db in &mut self.1 {
            let x = db.import(x).unwrap();
            assert_eq!(
                db.transaction(u, gas, |c| {
                    let y = c.whnf(x)?;
                    c.db.export(y)
                }),
                expected
            );
        }
        expected
    }
    fn def_eq(&mut self, u: u16, x: &Expr, y: &Expr, gas: u64) -> Result<bool> {
        let expected = self.0.def_eq(u, x, y, gas);
        for db in &mut self.1 {
            let a = db.import(x).unwrap();
            let b = db.import(y).unwrap();
            let snapshot = db.encode(a).unwrap();
            assert_eq!(db.def_eq(u, a, b, gas), expected);
            assert_eq!(db.encode(a).unwrap(), snapshot);
        }
        expected
    }
}
use FieldDecl::*;
const GAS: u64 = 1_000_000;
fn z() -> L {
    L::zero()
}
fn nat() -> Expr {
    Nat.expr()
}
fn zero() -> Expr {
    Zero.expr()
}
fn succ(x: Expr) -> Expr {
    Succ(x).expr()
}
fn lit(n: u64) -> Expr {
    NatLit(n).expr()
}
fn ty() -> Expr {
    Sort(z()).expr()
}
fn con(i: u32) -> Expr {
    Const(i, vec![]).expr()
}
fn poly(i: u32) -> Expr {
    Const(i, vec![z()]).expr()
}
fn lam(a: Expr, b: Expr) -> Expr {
    Lam(a, b).expr()
}
fn pi(a: Expr, b: Expr) -> Expr {
    Pi(a, b).expr()
}
fn axiom(t: Expr) -> Decl {
    Decl::Axiom {
        univ_params: 0,
        ty: t,
    }
}
fn def(t: Expr, x: Expr) -> Decl {
    Decl::Def {
        univ_params: 0,
        ty: t,
        body: x,
        reducible: true,
    }
}
fn eq(env: &mut Env, a: Expr, b: Expr) {
    assert_eq!(env.def_eq(0, &a, &b, GAS), Ok(true))
}
fn add(env: &mut Env, d: Decl) {
    env.add(&d, GAS).unwrap();
}
fn ctor(fields: Vec<FieldDecl>) -> CtorDecl {
    CtorDecl {
        fields,
        result_indices: vec![],
    }
}
fn rec(member: u16) -> FieldDecl {
    Rec {
        member,
        tele: vec![],
        indices: vec![],
    }
}
fn member(ctors: Vec<CtorDecl>) -> IndDecl {
    IndDecl {
        indices: vec![],
        sort: z(),
        ctors,
    }
}
fn block(members: Vec<IndDecl>) -> Decl {
    Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 0,
        params: vec![],
        members,
    })
}
fn stream(fields: Vec<FieldDecl>) -> Decl {
    Decl::CoInd(CoIndDecl {
        univ_params: 0,
        params: vec![],
        indices: vec![],
        sort: z(),
        fields,
    })
}

#[test]
fn negative_and_nested_occurrences_are_rejected() {
    let mut env = Env::default();
    for field in [
        Plain(pi(con(0), Empty(z()).expr())),
        Plain(pi(pi(con(0), nat()), nat())),
        Plain(Squash(con(0)).expr()),
        Rec {
            member: 0,
            tele: vec![pi(con(0), nat())],
            indices: vec![],
        },
        Rec {
            member: 0,
            tele: vec![con(0)],
            indices: vec![],
        },
    ] {
        for d in [
            block(vec![member(vec![ctor(vec![field.clone()])])]),
            stream(vec![field.clone()]),
        ] {
            assert_eq!(env.add(&d, GAS).unwrap_err(), Error::InvalidBlock)
        }
    }
    let mutual = block(vec![
        member(vec![ctor(vec![Plain(pi(con(1), nat()))])]),
        member(vec![]),
    ]);
    assert_eq!(env.add(&mutual, GAS).unwrap_err(), Error::InvalidBlock);
}

#[test]
fn predicativity_includes_recursive_domains_and_mutual_members() {
    let mut env = Env::default();
    for field in [
        Plain(ty()),
        Plain(Sort(L::constant(1)).expr()),
        Rec {
            member: 0,
            tele: vec![ty()],
            indices: vec![],
        },
    ] {
        for d in [
            block(vec![member(vec![ctor(vec![field.clone()])])]),
            stream(vec![field.clone()]),
        ] {
            assert_eq!(env.add(&d, GAS).unwrap_err(), Error::Level);
        }
    }
    let mut big = member(vec![]);
    big.sort = L::constant(1);
    assert_eq!(
        env.add(&block(vec![member(vec![ctor(vec![rec(1)])]), big]), GAS)
            .unwrap_err(),
        Error::Level
    );
}

#[test]
fn mutual_iota_selects_the_sibling_recursor() {
    let mut env = Env::default();
    // Even, Odd, zero, evenSucc, oddSucc, recEven, recOdd.
    add(
        &mut env,
        block(vec![
            member(vec![ctor(vec![]), ctor(vec![rec(1)])]),
            member(vec![ctor(vec![rec(0)])]),
        ]),
    );
    let step = |i| lam(con(i), lam(nat(), succ(var(0))));
    let two = con(3).app(con(4).app(con(2)));
    let count = poly(5).apps([
        lam(con(0), nat()),
        lam(con(1), nat()),
        zero(),
        step(1),
        step(0),
        two,
    ]);
    eq(&mut env, count, lit(2));
}

fn vec_decl() -> Decl {
    Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 1,
        params: vec![Sort(L::param(0)).expr()],
        members: vec![IndDecl {
            indices: vec![nat()],
            sort: L::param(0),
            ctors: vec![
                CtorDecl {
                    fields: vec![],
                    result_indices: vec![zero()],
                },
                CtorDecl {
                    fields: vec![
                        Plain(nat()),
                        Plain(var(1)),
                        Rec {
                            member: 0,
                            tele: vec![],
                            indices: vec![var(1)],
                        },
                    ],
                    result_indices: vec![succ(var(2))],
                },
            ],
        }],
    })
}

#[test]
fn indexed_polymorphic_vec_length() {
    let mut env = Env::default();
    add(&mut env, vec_decl());
    let vec = poly(0).app(nat());
    let nil = poly(1).app(nat());
    let cons = poly(2).app(nat());
    let singleton = cons.apps([zero(), lit(7), nil.clone()]);
    assert!(
        env.infer(0, &cons.apps([lit(1), lit(7), nil]), GAS)
            .is_err()
    );
    let m = lam(nat(), lam(vec.app(var(0)), nat()));
    let s = lam(
        nat(),
        lam(nat(), lam(vec.app(var(1)), lam(nat(), succ(var(0))))),
    );
    let rec = Const(3, vec![z(), z()]).expr().apps([nat(), m, zero(), s]);
    eq(&mut env, rec.app(lit(1)).app(singleton.clone()), lit(1));
    assert_eq!(
        env.infer(0, &rec.app(zero()).app(singleton), GAS),
        Err(Error::Mismatch)
    );
}

#[test]
fn infinitary_tree_ih_is_a_function() {
    let mut env = Env::default();
    let branch = Rec {
        member: 0,
        tele: vec![nat()],
        indices: vec![],
    };
    add(
        &mut env,
        block(vec![member(vec![ctor(vec![]), ctor(vec![branch])])]),
    );
    let tree = con(2).app(lam(nat(), con(1)));
    let step = lam(
        pi(nat(), con(0)),
        lam(pi(nat(), nat()), succ(var(0).app(zero()))),
    );
    eq(
        &mut env,
        poly(3).apps([lam(con(0), nat()), zero(), step, tree]),
        lit(1),
    );
}

#[test]
fn stream_observations_only_no_eta_or_open_unfolding() {
    let mut env = Env::default();
    add(&mut env, stream(vec![Plain(nat()), rec(0)]));
    let builder = poly(3).apps([nat(), lam(nat(), var(0)), lam(nat(), succ(var(0)))]);
    let open = lam(nat(), builder.app(var(0)));
    assert_eq!(env.whnf(0, &open, 500), Ok(open));
    add(&mut env, axiom(nat()));
    let neutral = builder.app(con(4));
    assert_eq!(env.whnf(0, &neutral, 500), Ok(neutral.clone()));
    eq(&mut env, con(1).app(con(2).app(neutral)), succ(con(4)));
    let start = builder.app(zero());
    eq(
        &mut env,
        con(1).app(con(2).app(con(2).app(start.clone()))),
        lit(2),
    );
    let copy = poly(3).apps([con(0), con(1), con(2), start.clone()]);
    assert_eq!(env.def_eq(0, &start, &copy, GAS), Ok(false));
}

#[test]
fn indexed_observation_with_a_function_telescope() {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::CoInd(CoIndDecl {
            univ_params: 0,
            params: vec![ty()],
            indices: vec![nat()],
            sort: z(),
            fields: vec![
                Plain(var(1)),
                Rec {
                    member: 0,
                    tele: vec![nat()],
                    indices: vec![succ(var(0))],
                },
            ],
        }),
    );
    let builder = poly(3).apps([
        nat(),
        lam(nat(), nat()),
        lam(nat(), lam(nat(), var(0))),
        lam(nat(), lam(nat(), lam(nat(), succ(var(1))))),
    ]);
    let root = builder.app(zero()).app(lit(4));
    let next = con(2).apps([nat(), zero(), root, lit(8)]);
    eq(&mut env, con(1).apps([nat(), lit(9), next]), lit(5));
}

#[test]
fn nominal_equality_also_requires_a_variable_endpoint() {
    // Eq A a : A -> Type with one constructor at index a.
    let mut env = Env::default();
    add(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![ty(), var(0)],
            members: vec![IndDecl {
                indices: vec![var(1)],
                sort: z(),
                ctors: vec![CtorDecl {
                    fields: vec![],
                    result_indices: vec![var(0)],
                }],
            }],
        }),
    );
    let family = con(0).apps([nat(), zero()]);
    let refl = con(1).apps([nat(), zero()]);
    let rec = poly(2).apps([nat(), zero()]);
    let motive = lam(nat(), lam(family.app(var(0)), nat()));
    eq(
        &mut env,
        rec.apps([motive, lit(42), zero(), refl.clone()]),
        lit(42),
    );
    let loops = family.app(zero());
    add(&mut env, axiom(loops.clone()));
    let k = lam(
        nat(),
        lam(
            loops.clone(),
            Id(loops.clone(), refl.clone(), var(0)).expr(),
        ),
    );
    let bad = rec.apps([k, Refl(loops, refl).expr(), zero(), con(3)]);
    assert_eq!(env.infer(0, &bad, GAS), Err(Error::Mismatch));
}

#[test]
fn checked_list_length_and_computation_lemma() {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![ty()],
            members: vec![member(vec![
                ctor(vec![]),
                ctor(vec![Plain(var(0)), rec(0)]),
            ])],
        }),
    );
    let list = |a| con(0).app(a);
    let length_ty = pi(ty(), pi(list(var(0)), nat()));
    let motive = lam(list(var(0)), nat());
    let step = lam(var(0), lam(list(var(1)), lam(nat(), succ(var(0)))));
    let length = lam(ty(), poly(3).apps([var(0), motive, zero(), step]));
    add(&mut env, def(length_ty, length));
    let xs = con(2).apps([nat(), lit(17), con(1).app(nat())]);
    let lhs = con(4).apps([nat(), xs]);
    add(
        &mut env,
        def(Id(nat(), lhs, lit(1)).expr(), Refl(nat(), lit(1)).expr()),
    );
}

#[test]
fn large_elimination_and_saturated_spine_with_extra_arguments() {
    let mut env = Env::default();
    add(
        &mut env,
        block(vec![member(vec![ctor(vec![]), ctor(vec![])])]),
    );
    let rec = Const(3, vec![L::constant(1)]).expr();
    eq(
        &mut env,
        rec.apps([lam(con(0), ty()), nat(), Unit(z()).expr(), con(1)]),
        nat(),
    );
    let f = poly(3).apps([
        lam(con(0), pi(nat(), nat())),
        lam(nat(), zero()),
        lam(nat(), var(0)),
        con(2),
    ]);
    eq(&mut env, f.app(lit(12)), lit(12));
}

#[test]
fn recursive_child_cannot_be_inspected_by_a_later_field_or_index() {
    let mut env = Env::default();
    let dependent = Plain(Id(nat(), var(0), zero()).expr());
    let d = block(vec![member(vec![ctor(vec![rec(0), dependent])])]);
    assert_eq!(env.add(&d, GAS), Err(Error::InvalidBlock));
    let d = block(vec![IndDecl {
        indices: vec![nat()],
        sort: z(),
        ctors: vec![CtorDecl {
            fields: vec![Rec {
                member: 0,
                tele: vec![],
                indices: vec![zero()],
            }],
            result_indices: vec![var(0)],
        }],
    }]);
    assert_eq!(env.add(&d, GAS), Err(Error::InvalidBlock));
    assert!(env.0.is_empty());
}

#[test]
fn out_of_scope_indices_and_future_ids_do_not_publish_a_partial_block() {
    let mut env = Env::default();
    let d = block(vec![IndDecl {
        indices: vec![nat()],
        sort: z(),
        ctors: vec![CtorDecl {
            fields: vec![],
            result_indices: vec![var(0)],
        }],
    }]);
    assert_eq!(env.add(&d, GAS), Err(Error::Unbound(0)));
    let d = stream(vec![Plain(nat()), Plain(con(1))]);
    assert_eq!(env.add(&d, GAS), Err(Error::InvalidBlock));
    assert_eq!(env.add(&def(nat(), con(0)), GAS), Err(Error::Unknown(0)));
    assert!(env.0.is_empty());
}

#[test]
fn large_uniform_parameters_allow_small_dependent_indices() {
    let mut env = Env::default();
    add(
        &mut env,
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![ty()],
            members: vec![IndDecl {
                indices: vec![var(0)],
                ..member(vec![])
            }],
        }),
    );
    add(
        &mut env,
        Decl::CoInd(CoIndDecl {
            univ_params: 0,
            params: vec![ty()],
            indices: vec![var(0)],
            sort: z(),
            fields: vec![Plain(nat())],
        }),
    );
}

fn reject_large_index(d: Decl) {
    let mut env = Env::default();
    add(&mut env, axiom(nat()));
    assert_eq!(env.add(&d, GAS), Err(Error::Level));
    assert_eq!(env.0.len(), 1);
    assert_eq!(env.infer(0, &con(0), GAS), Ok(nat()));
}

#[test]
fn empty_inductive_rejects_large_index() {
    reject_large_index(block(vec![IndDecl {
        indices: vec![ty()],
        ..member(vec![])
    }]));
}

#[test]
fn second_index_depends_on_first_and_parameter() {
    // (P : Nat -> Sort 1) (n : Nat) (x : P n)
    let family = |sort| {
        Decl::IndBlock(IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![pi(nat(), Sort(L::constant(1)).expr())],
            members: vec![IndDecl {
                indices: vec![nat(), var(1).app(var(0))],
                sort,
                ctors: vec![],
            }],
        })
    };
    add(&mut Env::default(), family(L::constant(1)));
    reject_large_index(family(z()));
}

#[test]
fn mutual_index_bound_uses_each_member_sort_atomically() {
    let indexed = |sort| IndDecl {
        indices: vec![ty()],
        sort,
        ctors: vec![],
    };
    reject_large_index(block(vec![indexed(L::constant(1)), indexed(z())]));
}

#[test]
fn coinductive_rejects_large_index() {
    reject_large_index(Decl::CoInd(CoIndDecl {
        univ_params: 0,
        params: vec![],
        indices: vec![ty()],
        sort: z(),
        fields: vec![Plain(nat())],
    }));
}

#[test]
fn incomparable_index_and_family_levels_are_rejected() {
    let params = vec![Sort(L::param(0)).expr()];
    reject_large_index(Decl::IndBlock(IndBlock {
        eta: false,
        univ_params: 2,
        params: params.clone(),
        members: vec![IndDecl {
            indices: vec![var(0)],
            sort: L::param(1),
            ctors: vec![],
        }],
    }));
    reject_large_index(Decl::CoInd(CoIndDecl {
        univ_params: 2,
        params,
        indices: vec![var(0)],
        sort: L::param(1),
        fields: vec![],
    }));
}

#[test]
fn exhaustion_leaves_no_partial_signatures() {
    for d in [vec_decl(), stream(vec![Plain(nat()), rec(0)])] {
        // Fuel accounting differs. Exercise every failure point separately.
        let mut reference = Reference::default();
        for gas in 0..=GAS {
            match reference.add(&d, gas) {
                Err(Error::Fuel) => assert!(reference.is_empty()),
                Ok(ids) => {
                    assert_eq!(ids, 0..4);
                    break;
                }
                Err(e) => panic!("{e:?}"),
            }
        }
        assert_eq!(reference.len(), 4);
        let mut db = Arena::new(true);
        let root = db.literal(0).unwrap();
        assert_eq!(insert(&mut db, &d, 0), Err(Error::Fuel));
        let snapshot = db.encode(root).unwrap();
        for gas in 1..=GAS {
            match insert(&mut db, &d, gas) {
                Err(Error::Fuel) => {
                    assert!(db.prefix.is_empty() && db.kinds.is_empty());
                    assert_eq!(db.encode(root).unwrap(), snapshot);
                }
                Ok(ids) => {
                    assert_eq!(ids, 0..4);
                    break;
                }
                Err(e) => panic!("{e:?}"),
            }
        }
        assert_eq!(db.prefix.len(), 4);
    }
}

#[test]
fn elim_nat_releases_scratch_on_success_and_failure() {
    let step = lam(nat(), lam(nat(), var(0)));
    let lhs = ElimNat(lam(nat(), nat()), zero(), step, lit(10_000)).expr();
    let ty = Id(nat(), lhs, zero()).expr();
    for mut db in [Arena::default(), Arena::new(true)] {
        let n = db.import(&nat()).unwrap();
        // Warm the shared closed types, then retain the exact input snapshot.
        db.add(0, Flat::Axiom(n), GAS).unwrap();
        let t = db.import(&ty).unwrap();
        let proof = db.import(&Refl(nat(), zero()).expr()).unwrap();
        let decl = Flat::Def(t, proof);
        let before = db.encode(t).unwrap();
        assert_eq!(db.add(0, decl, 10_000), Err(Error::Fuel));
        assert_eq!(db.encode(t).unwrap(), before);
        for i in 1..=2 {
            assert_eq!(db.add(0, decl, GAS), Ok(i));
            assert_eq!(db.encode(t).unwrap(), before);
            assert!(db.nodes.capacity() <= 4096);
            assert!(db.hashes.capacity() <= 4096);
        }
    }
}

#[test]
fn declaration_cannot_capture_scratch_unit() {
    let mut db = Arena::new(false);
    let ty = db
        .import(&lam(Unit(z()).expr(), ty()).app(Triv(z()).expr()))
        .unwrap();
    let before = db.encode(ty).unwrap();
    // Checking the lambda allocates two sorts and a Pi. Inferring Triv
    // then allocates a Unit which would check against the reduced Sort.
    let guessed = crate::arena::ExprId(db.nodes.len() as u32 + 3);
    db.transaction(0, GAS, |c| {
        c.sort(ty)?;
        assert_eq!(c.db.export(guessed).unwrap(), Unit(z()).expr());
        c.check(guessed, ty)
    })
    .unwrap();
    for d in [
        Flat::Def(ty, guessed),
        Flat::Theorem(ty, guessed),
        Flat::Axiom(guessed),
    ] {
        assert_eq!(db.add(0, d, GAS), Err(Error::InvalidBlock));
    }
    assert_eq!(db.def_eq(0, ty, guessed, GAS), Err(Error::InvalidBlock));
    assert!(db.prefix.is_empty());
    assert_eq!(db.encode(ty).unwrap(), before);
}

#[test]
fn nested_nominal_ids_checked_before_inference() {
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let t = db.import(&nat()).unwrap();
        let bad = crate::arena::ExprId(db.nodes.len() as u32);
        let field = flat::FieldDecl::Rec {
            member: 0,
            tele: vec![t],
            indices: vec![bad],
        };
        let b = flat::IndBlock {
            eta: false,
            univ_params: 0,
            params: vec![t],
            members: vec![flat::IndDecl {
                sort: z(),
                indices: vec![t],
                ctors: vec![flat::CtorDecl {
                    fields: vec![field.clone()],
                    result_indices: vec![t],
                }],
            }],
        };
        let co = flat::CoIndDecl {
            univ_params: 0,
            params: vec![t],
            indices: vec![t],
            sort: z(),
            fields: vec![field],
        };
        assert_eq!(db.add_ind(&b, 5), Err(Error::Fuel));
        assert_eq!(db.add_coind(&co, 3), Err(Error::Fuel));
        assert_eq!(db.add_ind(&b, GAS), Err(Error::InvalidBlock));
        assert_eq!(db.add_coind(&co, GAS), Err(Error::InvalidBlock));
        assert!(db.prefix.is_empty());
    }
}

#[test]
fn undersaturated_targets_are_stuck_in_whnf() {
    for intern in [false, true] {
        for (d, term) in [
            (
                block(vec![member(vec![ctor(vec![rec(0)])])]),
                poly(2).apps([nat(), zero(), con(1)]),
            ),
            (stream(vec![Plain(nat())]), con(1).app(poly(2).app(nat()))),
        ] {
            let mut db = Arena::new(intern);
            insert(&mut db, &d, GAS).unwrap();
            let root = db.import(&term).unwrap();
            let result = db.transaction(0, GAS, |c| {
                let out = c.whnf(root)?;
                c.db.export(out)
            });
            assert_eq!(result, Ok(term));
        }
    }
}

#[test]
fn large_canonical_level_is_metered_and_round_trips() {
    fn level(start: u16, len: u16) -> L {
        if len == 1 {
            return L::param(start);
        }
        let half = len / 2;
        level(start, half).max(&level(start + half, len - half))
    }
    const N: u16 = 16384;
    let l = level(0, N).add(2).unwrap();
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let x = db.import(&Unit(l.clone()).expr()).unwrap();
        let bytes = db.encode(x).unwrap();
        let (copy, id) = Arena::decode(&bytes).unwrap();
        assert_eq!(copy.encode(id).unwrap(), bytes);
        assert_eq!(copy.export(id).unwrap(), Unit(l.clone()).expr());
        assert_eq!(db.add(N, Flat::Axiom(x), N.into()), Err(Error::Fuel));
        assert_eq!(db.encode(x).unwrap(), bytes);
        assert_eq!(db.add(N, Flat::Axiom(x), 4 * u64::from(N)), Ok(0));
        // Exhaust precisely while saving a generated signature.
        let result = db.transaction(N, 1, |c| {
            let ty = c.universe(l.succ()?)?;
            c.db.prefix.push(super::Entry {
                params: N,
                ty,
                body: None,
            });
            Ok(())
        });
        assert_eq!(result, Err(Error::Fuel));
        assert_eq!(db.prefix.len(), 1);
        assert_eq!(db.encode(x).unwrap(), bytes);
    }
}

#[test]
fn beta_exhaustion_rolls_back() {
    let body = (0..80).fold(var(0), |e, _| succ(e));
    let term = lam(nat(), body).app(zero());
    assert_eq!(Reference::default().whnf(0, &term, 40), Err(Error::Fuel));
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let root = db.import(&term).unwrap();
        let before = db.encode(root).unwrap();
        assert_eq!(
            db.transaction(0, 40, |c| c.whnf(root).map(|_| ())),
            Err(Error::Fuel)
        );
        assert_eq!(db.encode(root).unwrap(), before);
    }
}

#[test]
fn neutral_spine_collection_costs_fuel() {
    let mut db = Arena::default();
    let spine = |head: Expr| head.apps(vec![zero(); 64]);
    let x = db.import(&spine(nat())).unwrap();
    let y = db.import(&spine(zero())).unwrap();
    // Both heads normalize in 130 steps. Distinct heads skip argument comparison.
    assert_eq!(db.transaction(0, 150, |c| c.rigid(x, y)), Err(Error::Fuel));
    assert_eq!(db.transaction(0, GAS, |c| c.rigid(x, y)), Ok(false));
}

#[test]
fn repeated_iota_pays_for_retained_arguments() {
    let mut db = Arena::default();
    insert(&mut db, &block(vec![member(vec![ctor(vec![])])]), GAS).unwrap();
    let head = (0..16).fold(zero(), |minor, _| poly(2).apps([nat(), minor, con(1)]));
    let root = db.import(&head.apps(vec![zero(); 64])).unwrap();
    assert_eq!(db.transaction(0, 400, |c| c.whnf(root)), Err(Error::Fuel));
    db.transaction(0, GAS, |c| c.whnf(root).map(|_| ()))
        .unwrap();
}

include!("../../k1/src/eta_tests.rs");

#[test]
fn empty_eliminators_skip_proof_inference() {
    for (domain, elim) in [(Empty(z()), ElimEmpty as fn(Expr, Expr) -> k1::Node),
                            (SEmpty(z()), ElimSEmpty)] {
        let mut db = Arena::default();
        let t = domain.expr();
        insert(&mut db, &axiom(t.clone()), GAS).unwrap();
        let p = (0..40).fold(con(0), |a, _| lam(t.clone(), var(0)).app(a));
        let m = lam(t, nat());
        let a = db.import(&elim(m.clone(), p).expr()).unwrap();
        let b = db.import(&elim(m, con(0)).expr()).unwrap();
        let n = db.import(&nat()).unwrap();
        assert_eq!(db.def_eq(0, a, b, GAS), Ok(true));
        assert_eq!(db.transaction(0, 100, |c| c.equal(a, b, n)), Ok(true));
    }
}
