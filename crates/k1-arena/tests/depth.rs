#[path = "../../k1/tests/common/mod.rs"]
mod common;
mod build;
use k1::{Error, wire::Limits};
use k1_arena::replay_with_interning;

#[test]
fn binary_and_computed_successors() {
    for intern in [false, true] {
        let replay = |bytes: &[u8]| replay_with_interning(bytes, Limits::default(), intern);
        for digits in 6..=8 {
            replay(&common::binary(digits)).unwrap();
        }
        replay(&common::fold(255, false)).unwrap();
        replay(&common::fold(255, true)).unwrap();
        // Nested recursion doesn't use the Rust stack.
        replay(&common::fold(10_000, true)).unwrap();
    }
}

#[test]
fn atom_boundaries_in_both_modes() {
    use k1_arena::{Arena, Tag, check::Decl};
    for intern in [false, true] {
        let mut db = Arena::new(intern);
        let nat = db.make(Tag::Nat, &[]).unwrap();
        let zero = db.make(Tag::Zero, &[]).unwrap();
        assert_eq!(db.add(0, Decl::Def(nat, zero), 1), Err(Error::Fuel));
        assert_eq!(db.add(0, Decl::Def(nat, zero), 20), Ok(0));
        let c = db.constant(0, &[]).unwrap();
        let body = (0..159).fold(c, |x, _| db.make(Tag::Succ, &[x]).unwrap());
        let deeper = db.make(Tag::Succ, &[body]).unwrap();
        let gas = Limits::default().fuel;
        assert_eq!(db.add(0, Decl::Def(nat, deeper), gas), Err(Error::Depth));
        assert_eq!(db.add(0, Decl::Def(nat, body), gas), Ok(1));
    }
}

/// Each function starts from the one before, so finding out what one packs its
/// answers with asks the same of all others, each on top of the last on the
/// stack. Those that need too many get no shortcut, and still work.
#[test]
fn few_shortcuts_are_built_on_each_other() {
    use build::*;
    let mut db = k1_arena::Arena::new(true);
    let h = Halving::new(&mut db);
    let zero = h.make(lit(0), 0);
    let mut base = zero.clone();
    let fast: Vec<bool> = (0..100).map(|_| {
        let id = insert(&mut db, &h.digit(base.clone()), GAS).unwrap().start;
        // (0, no), but only after asking `digit(1)` for a half.
        let half = con(h.pair + 2).app(con(id).app(lit(1)));
        let pair = || con(h.pair);
        base = k1::Node::ElimNat(lam(nat(), pair()), zero.clone(), lam(nat(), lam(pair(), zero.clone())), half).expr();
        db.shortcut(id)
    }).collect();
    assert!(fast[10] && !fast[99]);
    assert_eq!(same(&mut db, &base, &zero), Ok(true));
}

/// Every form of term, nested in every place up to the limit and past it. The
/// stack of a test thread must be enough for whatever a kernel does with it.
#[test]
fn every_form_fits_the_stack_at_the_limit() {
    use build::*;
    use k1::{Decl, Env, Expr, FieldDecl, LevelExpr as L, Node::*};
    use k1_arena::Arena;
    let unit = || Unit(L::zero()).expr();
    let bit = || con(0);
    let family = || lam(nat(), nat());
    let paths = |x: Expr| lam(nat(), lam(Id(nat(), x, v(0)).expr(), nat()));
    let half = |a: Expr, b: Expr| con(5).apps([a, b]);
    let sigma = || Sigma(nat(), nat()).expr();
    // Each takes a term one level further in, and what to start from.
    type Wrap<'a> = Box<dyn Fn(Expr) -> Expr + 'a>;
    let forms: Vec<(&str, Expr, Wrap)> = vec![
        ("Succ", con(8), Box::new(succ)),
        ("Lam body", lit(1), Box::new(|x| lam(nat(), x))),
        ("Lam type", nat(), Box::new(|x| pi(x, nat()))),
        ("Pi", nat(), Box::new(|x| pi(nat(), x))),
        ("Sigma left", nat(), Box::new(|x| Sigma(x, nat()).expr())),
        ("Sigma", nat(), Box::new(|x| Sigma(nat(), x).expr())),
        ("redex", lit(1), Box::new(|x| lam(nat(), v(0)).app(x))),
        ("redex function", lit(1), Box::new(|x| lam(nat(), x).app(lit(0)))),
        ("stuck call", con(8), Box::new(|x| con(9).app(x))),
        ("pair", lit(1), Box::new(|x| Fst(Pair(sigma(), x, lit(0)).expr()).expr())),
        ("Snd", lit(1), Box::new(|x| Snd(Pair(sigma(), lit(0), x).expr()).expr())),
        ("Id", nat(), Box::new(|x| Id(Sort(L::zero()).expr(), x, nat()).expr())),
        ("Squash", nat(), Box::new(|x| Squash(x).expr())),
        ("ElimSquash", MkSquash(nat(), lit(1)).expr(), Box::new(|x|
            ElimSquash(lam(Squash(nat()).expr(), nat()), lam(nat(), MkSquash(nat(), v(0)).expr()), x).expr())),
        ("MkSquash", unit(), Box::new(|x| pi(Id(Squash(nat()).expr(), MkSquash(nat(), lit(0)).expr(), MkSquash(nat(), lit(1)).expr()).expr(), x))),
        ("ElimNat base", con(8), Box::new(|x| ElimNat(family(), x, lam(nat(), lam(nat(), v(0))), con(8)).expr())),
        ("ElimNat step", lit(1), Box::new(|x| ElimNat(family(), lit(0), lam(nat(), lam(nat(), x)), con(8)).expr())),
        ("ElimNat number", con(8), Box::new(|x| ElimNat(family(), lit(0), lam(nat(), lam(nat(), con(9).app(v(0)))), x).expr())),
        ("ElimNat known", lit(1), Box::new(|x| ElimNat(family(), lit(1), lam(nat(), lam(nat(), lit(1))), x).expr())),
        ("J base", lit(1), Box::new(|x| J(paths(lit(0)), x, Refl(nat(), lit(0)).expr()).expr())),
        ("J path", Refl(nat(), lit(0)).expr(), Box::new(|x| {
            let loops = || Id(nat(), lit(0), lit(0)).expr();
            let family = lam(nat(), lam(Id(nat(), lit(0), v(0)).expr(), loops()));
            J(family, Refl(nat(), lit(0)).expr(), x).expr()
        })),
        ("recursor", con(1), Box::new(|x| Const(3, vec![L::zero()]).expr().apps([lam(bit(), bit()), con(2), con(1), x]))),
        ("constructor", con(8), Box::new(|x| con(6).app(half(x, con(1))))),
        ("ElimEmpty", con(10), Box::new(|x| ElimEmpty(lam(Empty(L::zero()).expr(), Empty(L::zero()).expr()), x).expr())),
        ("Unit", unit(), Box::new(|x| pi(unit(), x))),
        ("SEq", nat(), Box::new(|x| SEq(Sort(L::zero()).expr(), x, nat()).expr())),
    ];
    let prelude = [bits(), block(true, vec![], vec![(vec![FieldDecl::Plain(nat()), FieldDecl::Plain(con(0))], vec![])]),
        axiom(nat()), axiom(pi(nat(), nat())), axiom(Empty(L::zero()).expr())];
    let mut wrong = vec![];
    for (name, start, wrap) in &forms {
        let mut decided = [false; 2];
        for depth in [20, 40, 80, 120, 150, 158, 159, 160, 161, 400] {
            let nest = |x: Expr| (0..depth).fold(x, |x, _| wrap(x));
            // The other one is the same after a step at the very inside.
            let (a, b) = (nest(start.clone()), nest(lam(nat(), start.clone()).app(lit(3))));
            let mut small = Env::default();
            let mut fast = Arena::new(true);
            for d in &prelude {
                small.add(d, GAS).unwrap();
                insert(&mut fast, d, GAS).unwrap();
            }
            let results = [small.def_eq(0, &a, &b, 10 * GAS), same(&mut fast, &a, &b)];
            for (kernel, r) in ["small", "fast"].iter().zip(&results) {
                assert!(matches!(r, Ok(true) | Err(Error::Mismatch | Error::Expected(_) | Error::Depth | Error::Fuel)), "{kernel}, {name} {depth} deep: {r:?}");
            }
            for (d, r) in decided.iter_mut().zip(&results) { *d |= *r == Ok(true); }
            let _ = (small.whnf(0, &a, GAS), fast.import(&a).and_then(|a| fast.whnf(0, a, GAS)));
            // As the type of a field, where the block looks for itself.
            let field = block(false, vec![], vec![(vec![FieldDecl::Plain(a.clone())], vec![])]);
            for d in [&field, &def(nat(), a.clone()), &axiom(a.clone())] as [&Decl; 3] {
                let (x, y) = (small.clone().add(d, GAS), insert(&mut fast.copy(), d, GAS));
                if !limited(&x) && !limited(&y) { assert_eq!(x.is_ok(), y.is_ok(), "{name} {depth} deep: {x:?} and {y:?}"); }
            }
        }
        // The universe of `Id` is one too high to put it in another.
        if decided != [!matches!(*name, "Id" | "SEq"); 2] { wrong.push((name, decided)); }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}
