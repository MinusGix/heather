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
/// The two kernels may stop at different limits, but a verdict that both
/// reach must be the same. Given plenty of fuel, only the reference
/// kernel's depth limit is an excuse.
#[track_caller]
fn agree<T: PartialEq + std::fmt::Debug>(small: &Result<T>, fast: Result<T>, gas: u64) {
    let limit = |r: &Result<T>| matches!(r, Err(Error::Fuel | Error::Depth));
    if gas < GAS && (limit(small) || limit(&fast)) || *small == Err(Error::Depth) { return; }
    assert_eq!(fast, *small, "fuel {gas}");
}
fn head(c: &mut super::Checker<'_>, e: crate::arena::ExprId) -> Result<crate::arena::ExprId> {
    c.sync()?;
    let t = c.delay(e, c.vm.env())?;
    let v = c.force(t)?;
    c.quote(v)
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
            agree(&expected, insert(db, d, gas), gas);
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
            let ty = db.transaction(u, gas, |c| {
                let ty = c.infer_value(x)?;
                let ty = c.quote_delayed(ty)?;
                c.db.export(ty)
            });
            agree(&expected, ty, gas);
        }
        expected
    }
    fn whnf(&mut self, u: u16, x: &Expr, gas: u64) -> Result<Expr> {
        let expected = self.0.whnf(u, x, gas);
        for db in &mut self.1 {
            let x = db.import(x).unwrap();
            agree(&expected, db.whnf(u, x, gas), gas);
        }
        expected
    }
    fn def_eq(&mut self, u: u16, x: &Expr, y: &Expr, gas: u64) -> Result<bool> {
        let expected = self.0.def_eq(u, x, y, gas);
        for db in &mut self.1 {
            let a = db.import(x).unwrap();
            let b = db.import(y).unwrap();
            let snapshot = db.encode(a).unwrap();
            agree(&expected, db.def_eq(u, a, b, gas), gas);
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
    // A node made during a check is gone afterwards, even though it had
    // this type then and its number may be used again.
    let guessed = db.transaction(0, GAS, |c| {
        c.sort(ty)?;
        let unit = c.db.import(&Unit(z()).expr())?;
        c.check(unit, ty)?;
        Ok(unit)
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
                let out = head(c, root)?;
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
                opaque: false,
                ty,
                body: None,
                fact: None,
                steps: 0,
            })
        });
        assert_eq!(result, Err(Error::Fuel));
        assert_eq!(db.prefix.len(), 1);
        assert_eq!(db.encode(x).unwrap(), bytes);
    }
}

#[test]
fn beta_exhaustion_rolls_back() {
    let step = lam(nat(), lam(nat(), var(0)));
    let term = ElimNat(lam(nat(), nat()), zero(), step, lit(1000)).expr();
    assert_eq!(Reference::default().whnf(0, &term, 40), Err(Error::Fuel));
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let root = db.import(&term).unwrap();
        let before = db.encode(root).unwrap();
        assert_eq!(
            db.transaction(0, 40, |c| head(c, root).map(|_| ())),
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
    // Distinct heads skip argument comparison, but building the spines counts.
    let mut same = |gas| db.transaction(0, gas, |c| {
        let (x, y) = (c.delay(x, c.vm.env())?, c.delay(y, c.vm.env())?);
        c.same_type(x, y)
    });
    assert_eq!(same(150), Err(Error::Fuel));
    assert_eq!(same(GAS), Ok(false));
}

#[test]
fn repeated_iota_pays_for_retained_arguments() {
    for (depth, width) in [(16, 64), (64, 64), (16, 256), (256, 1024)] {
        let mut db = Arena::default();
        insert(&mut db, &block(vec![member(vec![ctor(vec![])])]), GAS).unwrap();
        let f = (0..depth).fold(zero(), |minor, _| poly(2).apps([nat(), minor, con(1)]));
        let root = db.import(&f.apps(vec![zero(); width])).unwrap();
        // Each match pays for its call and for the arm it takes, and each
        // argument for being put aside and for being applied in the end.
        let least = 12 * depth + 2 * width as u64;
        assert_eq!(db.transaction(0, least, |c| head(c, root)), Err(Error::Fuel));
        db.transaction(0, GAS, |c| head(c, root).map(|_| ())).unwrap();
    }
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
        assert_eq!(db.transaction(0, 400, |c| {
            let [a, b, n] = [a, b, n].map(|e| c.delay(e, c.vm.env()));
            c.same_term(a?, b?, n?)
        }), Ok(true));
    }
}

impl Env {
    fn open_head(&mut self, dom: Expr, term: Expr) -> Expr {
        let ctx = [dom];
        let expected = self.0.whnf_in(0, &ctx, &term, GAS).unwrap();
        for db in &mut self.1 {
            let ctx = terms(db, &ctx);
            let e = db.import(&term).unwrap();
            assert_eq!(db.whnf_in(0, &ctx, e, GAS).unwrap(), expected);
        }
        expected
    }
}

#[test]
fn demanded_heads_and_discarded_operands_at_the_fuel_boundary() {
    let mut env = Env::default();
    let motive = lam(nat(), nat());
    let ty = pi(nat(), pi(nat(), nat()));
    let step = lam(nat(), lam(nat(), var(0)));
    let slow = ElimNat(lam(nat(), ty.clone()), step.clone(),
        lam(nat(), lam(ty, var(0))), lit(100_000)).expr();
    assert_eq!(env.whnf(0, &slow, 2000), Err(Error::Fuel));
    let elim = |step, x| ElimNat(motive.clone(), lit(7), step, x).expr();
    let lazy = elim(slow, lit(0));
    assert_eq!(env.whnf(0, &lazy, 2000), Ok(lit(7)));
    // A right-recursive function can also discard its extra argument.
    let expensive = elim(step.clone(), lit(100_000));
    assert_eq!(env.whnf(0, &expensive, 2000), Err(Error::Fuel));
    let fun = pi(nat(), nat());
    let ignore = lam(nat(), lit(8));
    let next = lam(nat(), lam(fun.clone(), ignore.clone()));
    let call = ElimNat(lam(nat(), fun), ignore, next, lit(1)).expr().app(expensive);
    assert_eq!(env.whnf(0, &call, 2000), Ok(lit(8)));
    let stuck = elim(step, var(0));
    assert_eq!(env.open_head(nat(), stuck.clone()), stuck);

    // Inference and WHNF each cost one tick here in both kernels.
    for gas in 0..=2 {
        let expected = if gas < 2 { Err(Error::Fuel) } else { Ok(lit(3)) };
        assert_eq!(env.whnf(0, &lit(3), gas), expected);
    }
    let path = Id(nat(), zero(), var(0)).expr();
    let family = lam(nat(), lam(path, nat()));
    let j = |proof| J(family.clone(), lit(4), proof).expr();
    assert_eq!(env.whnf(0, &j(Refl(nat(), zero()).expr()), GAS), Ok(lit(4)));
    let domain = Id(nat(), zero(), zero()).expr();
    assert_eq!(env.open_head(domain, j(var(0))), j(var(0)));
}

#[test]
fn a_shared_argument_is_evaluated_once() {
    // λ x. (λ _. x) x, sixty deep. Copying the argument would double the
    // work at each level.
    let add = |a, b| ElimNat(lam(nat(), nat()), b, lam(nat(), lam(nat(), var(0))), a).expr();
    let term = (0..60).fold(lit(1), |x, _| lam(nat(), add(var(0), var(0))).app(x));
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let e = db.import(&term).unwrap();
        assert_eq!(db.whnf(0, e, 100_000), Ok(lit(1)));
    }
}

#[test]
fn deep_reductions_use_the_heap() {
    use crate::Tag;
    for mut db in [Arena::default(), Arena::new(true)] {
        // Isolate the reducer from the shallower type checker.
        let z = db.literal(0).unwrap();
        let mut deep = z;
        for _ in 0..100_000 { deep = db.make(Tag::Pair, &[z, deep, z]).unwrap(); }
        for _ in 0..100_000 { deep = db.make(Tag::Fst, &[deep]).unwrap(); }
        assert_eq!(db.transaction(0, GAS, |c| { let e = head(c, deep)?; c.db.export(e) }), Ok(lit(0)));
        assert_eq!(db.transaction(0, 1000, |c| head(c, deep)), Err(Error::Fuel));
    }
}

#[test]
fn paired_countdown_matches_unbatched_successors() {
    let mut env = Env::default();
    let motive = lam(nat(), pi(nat(), nat()));
    let inner = lam(nat(), nat());
    let base = lam(nat(), var(0));
    let compare = |x, y, result| {
        let next = lam(nat(), lam(inner.app(var(0)), result));
        let body = ElimNat(inner.clone(), lit(99), next, var(0)).expr();
        let step = lam(nat(), lam(motive.app(var(0)), lam(nat(), body)));
        ElimNat(motive.clone(), base.clone(), step, x).expr().app(y)
    };
    let ih = var(3).app(var(1));
    for (x, y, answer) in [(0, 3, 3), (3, 0, 99), (2, 3, 1), (3, 2, 99), (3, 3, 0)] {
        let call = compare(lit(x), lit(y), ih.clone());
        let unary = (0..y).fold(lit(0), |n, _| succ(n));
        let slow = compare(lit(x), unary, ih.clone());
        assert_eq!(env.whnf(0, &call, GAS), Ok(lit(answer)));
        assert!(env.whnf(0, &slow, GAS).is_ok());
    }
    let different = compare(lit(3), lit(3), var(1));
    assert_eq!(env.whnf(0, &different, GAS), Ok(lit(2)));
    let open = compare(lit(3), var(0), ih.clone());
    env.open_head(nat(), open);
    // A number made one successor at a time, as in a range, is added up once.
    let add = |a, b| ElimNat(lam(nat(), nat()), b, lam(nat(), lam(nat(), succ(var(0)))), a).expr();
    let sum = (0..50).fold(lit(7), |sum, _| add(compare(var(0), var(0), ih.clone()), sum));
    let many = lam(nat(), sum).app((0..200).fold(lit(0), |n, _| succ(n)));
    for db in &mut env.1 {
        let e = db.import(&many).unwrap();
        assert_eq!(db.transaction(0, 5000, |c| { let e = head(c, e)?; c.db.export(e) }), Ok(lit(7)));
    }
    let huge = compare(lit(u64::MAX), lit(u64::MAX), ih);
    assert_eq!(env.whnf(0, &huge, 100), Err(Error::Fuel));
    // The fast kernel walks both down in one step.
    for db in &mut env.1 {
        let e = db.import(&huge).unwrap();
        assert_eq!(db.whnf(0, e, 1000), Ok(lit(0)));
    }
}

#[test]
fn projection_demands_only_the_target_and_selected_field() {
    let mut env = Env::default();
    add(&mut env, structure(vec![Plain(nat()), Plain(nat())]));
    let stuck = con(2).app(var(0));
    assert_eq!(env.open_head(con(0), stuck.clone()), stuck);
    for x in [lit(8), var(0)] {
        let target = con(1).app(x.clone()).app(lit(999));
        let term = con(2).app(target);
        assert_eq!(env.open_head(nat(), term.clone()), x);
        if x == lit(8) {
            assert_eq!(env.whnf(0, &term, GAS), Ok(x));
        }
    }

    let mut env = Env::default();
    add(&mut env, stream(vec![Plain(nat()), rec(0)]));
    let builder = poly(3).apps([nat(), lam(nat(), var(0)), lam(nat(), succ(var(0)))]);
    for seed in [lit(7), var(0)] {
        let head = con(1).app(builder.app(seed.clone()));
        assert_eq!(env.open_head(nat(), head.clone()), seed);
        if seed == lit(7) {
            assert_eq!(env.whnf(0, &head, GAS), Ok(seed));
        }
    }
    let stuck = con(1).app(var(0));
    assert_eq!(env.open_head(con(0), stuck.clone()), stuck);
}

#[test]
fn only_irrelevant_types_equate_different_variables() {
    // Two variables of each type, compared by both kernels.
    let refl = Id(nat(), zero(), zero()).expr();
    let pair = |a: Expr, b: Expr| Sigma(a, b).expr();
    for (t, same) in [
        (Unit(z()).expr(), true),
        (Empty(z()).expr(), true),
        (SEmpty(z()).expr(), true),
        (SEq(nat(), zero(), zero()).expr(), true),
        (Squash(nat()).expr(), true),
        (pi(nat(), Unit(z()).expr()), true),
        (pair(Unit(z()).expr(), Unit(z()).expr()), true),
        (nat(), false),
        (refl.clone(), false),
        (pi(nat(), refl.clone()), false),
        (pair(Unit(z()).expr(), refl), false),
        (ty(), false),
    ] {
        let mut env = Env::default();
        add(&mut env, axiom(t.clone()));
        add(&mut env, axiom(t.clone()));
        assert_eq!(env.def_eq(0, &con(0), &con(1), GAS), Ok(same), "{t:?}");
        assert_eq!(env.def_eq(0, &con(0), &con(0), GAS), Ok(true), "{t:?}");
    }
}

/// Fields that are written out are compared as they are written, so calls in
/// them are compared by their arguments. Projecting would run the calls.
#[test]
fn written_fields_are_compared_without_evaluating_them() {
    let mut env = Env::default();
    add(&mut env, structure(vec![Plain(nat()), Plain(nat())]));
    let count = ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), var(0))), var(0)).expr();
    let unary = pi(nat(), nat());
    let spin = env.add(&def(unary.clone(), lam(nat(), count)), GAS).unwrap().start;
    let pair = pi(nat(), con(0));
    let made = env.add(&def(pair.clone(), lam(nat(), con(1).app(con(spin).app(var(0))).app(var(0)))), GAS).unwrap().start;
    let other = env.add(&axiom(con(0)), GAS).unwrap().start;
    let big = lit(1 << 60);
    let copy = |x: &Expr| lam(nat(), var(0)).app(x.clone());
    let run = |x: Expr| con(spin).app(x);
    let both = |x: Expr, y: Expr| con(1).app(x).app(y);
    for (name, x, y, same) in [
        ("both written", both(run(big.clone()), zero()), both(run(copy(&big)), zero()), true),
        ("after unfolding", con(made).app(big.clone()), both(run(copy(&big)), big.clone()), true),
        ("on the right", both(run(copy(&big)), big.clone()), con(made).app(big.clone()), true),
        ("last field differs", both(run(big.clone()), zero()), both(run(copy(&big)), lit(1)), false),
        ("first field differs", both(lit(1), zero()), both(run(lit(1)), zero()), false),
        ("equal once run", both(zero(), zero()), both(run(lit(3)), zero()), true),
        ("one side unknown", both(zero(), zero()), con(other), false),
    ] {
        for db in &mut env.1 {
            let (a, b) = (db.import(&x).unwrap(), db.import(&y).unwrap());
            assert_eq!(db.def_eq(0, a, b, 5000), Ok(same), "{name}");
        }
    }
}

#[test]
fn opened_definitions_are_counted() {
    let mut db = Arena::default();
    // `down n` counts to zero. `both` opens it twice.
    let down = lam(nat(), ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), var(0))), var(0)).expr());
    let def = |ty: Expr, body: Expr| k1::Decl::Def { univ_params: 0, ty, body, reducible: true };
    insert(&mut db, &def(pi(nat(), nat()), down), GAS).unwrap();
    let both = lam(nat(), con(0).app(con(0).app(var(0))));
    insert(&mut db, &def(pi(nat(), nat()), both), GAS).unwrap();
    let e = db.import(&con(1).app(lit(50))).unwrap();
    let before = db.steps;
    db.whnf(0, e, GAS).unwrap();
    let plain = db.steps - before;
    assert!(crate::tally::take().is_none());
    crate::tally::start();
    db.whnf(0, e, GAS).unwrap();
    let found = crate::tally::take().unwrap();
    crate::tally::stop();
    // Counting changes nothing about the work itself.
    assert_eq!(found.steps, plain);
    assert_eq!((found.opened[&0].times, found.opened[&1].times), (2, 1));
    let steps: u64 = found.opened.values().map(|x| x.steps).sum();
    assert!(found.opened[&0].steps > found.opened[&1].steps && steps <= found.steps && steps * 2 > found.steps, "{:?} of {}", found.opened, found.steps);
}

#[test]
fn matching_says_what_the_holes_must_agree_with() {
    let mut db = Arena::default();
    let to_nat = |body: Expr| lam(nat(), body);
    let mut ask = |ctx: &[Expr], holes: &[usize], a: Expr, b: Expr| -> Option<Vec<(usize, Expr, Expr)>> {
        let found = db.matching(0, ctx, holes, (&a, &b), &mut k1::Fuel::new(GAS)).unwrap();
        found.map(|pairs| pairs.into_iter().map(|p| (p.under.len(), p.left, p.right)).collect())
    };
    let succ = |x: Expr| Succ(x).expr();
    let (one, f) = ([nat()], [pi(nat(), nat())]);
    // ?n + 2 is 5 if ?n is 3, and never 1.
    assert_eq!(ask(&one, &[0], succ(succ(var(0))), lit(5)), Some(vec![(0, var(0), lit(3))]));
    assert_eq!(ask(&one, &[0], succ(succ(var(0))), lit(1)), None);
    // The same variable, where it isn't a hole.
    assert_eq!(ask(&one, &[], succ(succ(var(0))), lit(5)), None);
    // A function that is a hole is found as a whole.
    let next = to_nat(succ(var(0)));
    assert_eq!(ask(&f, &[0], var(0), next.clone()), Some(vec![(0, var(0), next)]));
    // Under a binder, the pair mentions its variable.
    let calls = to_nat(succ(var(1).app(succ(var(0)))));
    let sums = to_nat(succ(succ(var(0))));
    assert_eq!(ask(&f, &[0], calls, sums), Some(vec![(1, var(1).app(succ(var(0))), succ(var(0)))]));
    // What waits for a hole can still turn out equal. What doesn't, can't.
    let double = |x: Expr| ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), succ(succ(var(0))))), x).expr();
    assert_eq!(ask(&one, &[0], double(var(0)), lit(4)), Some(vec![(0, double(var(0)), lit(4))]));
    assert_eq!(ask(&[nat(), nat()], &[0], double(var(0)), lit(4)), None);
    // Any two terms of this type are equal, and the hole still gets one.
    let some = MkSquash(nat(), lit(3)).expr();
    let squash = [Squash(nat()).expr()];
    assert_eq!(ask(&squash, &[0], var(0), some.clone()), Some(vec![(0, var(0), some.clone())]));
    assert_eq!(ask(&squash, &[], var(0), some), Some(vec![]));
}

/// A pair that waits for a hole is refused inside an attempt to compare two
/// calls by their arguments. That refusal must not outlive the attempt.
#[test]
fn matching_forgets_what_an_attempt_refused() {
    let mut db = Arena::default();
    let double = |x: Expr| ElimNat(lam(nat(), nat()), zero(), lam(nat(), lam(nat(), Succ(Succ(var(0)).expr()).expr())), x).expr();
    insert(&mut db, &Decl::Axiom { univ_params: 0, ty: pi(nat(), nat()) }, GAS).unwrap();
    let body = lam(nat(), con(0).app(var(0)));
    insert(&mut db, &Decl::Def { univ_params: 0, ty: pi(nat(), nat()), body, reducible: true }, GAS).unwrap();
    let mut ask = |f: u32| {
        let (a, b) = (con(f).app(double(var(0))), con(f).app(lit(4)));
        let found = db.matching(0, &[nat()], &[0], (&a, &b), &mut k1::Fuel::new(GAS)).unwrap();
        found.map(|pairs| pairs.into_iter().map(|p| (p.left, p.right)).collect::<Vec<_>>())
    };
    let waits = Some(vec![(double(var(0)), lit(4))]);
    assert_eq!(ask(0), waits);
    // The same through a definition, which is unfolded after the attempt.
    assert_eq!(ask(1), waits);
}

#[test]
fn projection_redex_congruence_does_not_unfold_field_def() {
    let mut db = Arena::default();
    let struct_of = |fields: Vec<Expr>| Decl::IndBlock(IndBlock {
        eta: true,
        univ_params: 0,
        params: vec![],
        members: vec![IndDecl {
            indices: vec![],
            sort: L::zero(),
            ctors: vec![CtorDecl {
                fields: fields.into_iter().map(FieldDecl::Plain).collect(),
                result_indices: vec![],
            }],
        }],
    });
    // Box { val: Nat, tag: Nat } -> 0: Box, 1: mk, 2: val, 3: tag, 4: rec
    let box_id = insert(&mut db, &struct_of(vec![nat(), nat()]), GAS).unwrap().start;
    let box_ty = || con(box_id);
    let box_mk = |a: Expr, b: Expr| con(box_id + 1).apps([a, b]);
    let box_val = |x: Expr| con(box_id + 2).app(x);
    let op_ty = || pi(box_ty(), box_ty());
    // Ops { f: Box -> Box, g: Box -> Box } -> ops_id..+5
    let ops_id = insert(&mut db, &struct_of(vec![op_ty(), op_ty()]), GAS).unwrap().start;
    // Super { ops: Ops } -> super_id..+4
    let super_id = insert(&mut db, &struct_of(vec![con(ops_id)]), GAS).unwrap().start;

    // Expensive function: unfolding it blows past small fuel.
    let exp_nat = ElimNat(
        lam(nat(), nat()),
        box_val(var(0)),
        lam(nat(), lam(nat(), ElimNat(lam(nat(), nat()), var(0), lam(nat(), lam(nat(), Succ(var(0)).expr())), var(0)).expr())),
        lit(25),
    ).expr();
    let heavy_body = lam(box_ty(), box_mk(exp_nat, zero()));
    let heavy_id = insert(&mut db, &Decl::Def { univ_params: 0, ty: op_ty(), body: heavy_body, reducible: true }, GAS).unwrap().start;
    let light_a = insert(&mut db, &Decl::Def { univ_params: 0, ty: op_ty(), body: lam(box_ty(), box_mk(zero(), zero())), reducible: true }, GAS).unwrap().start;
    let light_b = insert(&mut db, &Decl::Def { univ_params: 0, ty: op_ty(), body: lam(box_ty(), box_mk(lit(1), zero())), reducible: true }, GAS).unwrap().start;

    let inst_ops = insert(&mut db, &Decl::Def {
        univ_params: 0,
        ty: con(ops_id),
        body: con(ops_id + 1).apps([con(heavy_id), con(light_b)]),
        reducible: true,
    }, GAS).unwrap().start;
    let inst_super = insert(&mut db, &Decl::Def {
        univ_params: 0,
        ty: con(super_id),
        body: con(super_id + 1).app(con(inst_ops)),
        reducible: true,
    }, GAS).unwrap().start;
    let inst_light = insert(&mut db, &Decl::Def {
        univ_params: 0,
        ty: con(ops_id),
        body: con(ops_id + 1).apps([con(light_a), con(light_b)]),
        reducible: true,
    }, GAS).unwrap().start;

    // Different superclass projection chains over `Box` (eta struct) meet at `heavy`
    // without unfolding `heavy` or opening `Box`.
    let proj_super = |x: Expr| con(ops_id + 2).apps([con(super_id + 2).app(con(inst_super)), x]);
    let proj_ops = |x: Expr| con(ops_id + 2).apps([con(inst_ops), x]);
    let mut fuel = k1::Fuel::new(10_000);
    assert_eq!(
        db.agree(0, &[box_ty()], &proj_super(proj_ops(var(0))), &con(heavy_id).app(con(heavy_id).app(var(0))), &mut fuel),
        Ok(true),
    );
    // Negative controls: different fields and different arguments must not match.
    let mut fuel = k1::Fuel::new(100_000);
    assert_eq!(
        db.agree(0, &[box_ty()], &con(ops_id + 2).apps([con(inst_light), var(0)]), &con(ops_id + 3).apps([con(inst_light), var(0)]), &mut fuel),
        Ok(false),
    );
    assert_eq!(
        db.agree(0, &[], &con(ops_id + 2).apps([con(inst_light), box_mk(zero(), zero())]), &con(ops_id + 3).apps([con(inst_light), box_mk(zero(), zero())]), &mut fuel),
        Ok(false),
    );
    // Matching a projection on a hole against a projection on a constructor must
    // step the constructor projection instead of over-constraining the whole struct.
    let a = box_val(var(0));
    let b = box_val(box_mk(lit(3), lit(4)));
    let pairs = db.matching(0, &[box_ty()], &[0], (&a, &b), &mut k1::Fuel::new(GAS)).unwrap().unwrap();
    let pairs: Vec<_> = pairs.into_iter().map(|p| (p.left, p.right)).collect();
    assert_eq!(pairs, vec![(a, b)]);
}

