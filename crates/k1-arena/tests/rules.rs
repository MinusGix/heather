#![forbid(unsafe_code)]
//! Every rule of the kernels, once as it should be used and then misused. Both
//! kernels must take the first and refuse the others for the same reason.
//!
//! The rules are those of docs/kernel/k1-spec.md and k1-metatheory.md.
mod build;
use build::*;
use k1::{CoIndDecl, CtorDecl, Decl, Env, Error::{self, *}, Expr, FieldDecl::{self, Plain}, IndBlock, IndDecl, LevelExpr as L, Node::*};
use k1_arena::Arena;

/// Why a kernel refuses. The small one says which former it expected, where the
/// fast one only says `Mismatch`.
fn reason(e: Error) -> String { if let Expected(_) = e { "Mismatch".into() } else { format!("{e:?}") } }

struct Kernels(Env, [Arena; 2]);
impl Kernels {
    fn add(&mut self, d: Decl) -> u32 {
        let at = self.0.add(&d, GAS).unwrap();
        for db in &mut self.1 { assert_eq!(insert(db, &d, GAS), Ok(at.clone())); }
        at.start
    }
    fn takes(&self, rule: &str, d: &Decl) {
        let ids = self.0.check_decl(d, GAS).map(|x| x.len());
        for db in &self.1 {
            assert_eq!(insert(&mut db.copy(), d, GAS).map(|r| r.len()), ids, "{rule}: {d:?}");
        }
        if let Err(e) = ids { panic!("{rule}: {e:?} for {d:?}") }
    }
    fn refuses(&self, rule: &str, why: &str, d: &Decl, error: Error) {
        let want = Err(reason(error));
        assert_eq!(self.0.check_decl(d, GAS).map(|x| x.len()).map_err(reason), want, "{rule}, {why}: {d:?}");
        for db in &self.1 {
            assert_eq!(insert(&mut db.copy(), d, GAS).map(|r| r.len()).map_err(reason), want, "fast, {rule}, {why}: {d:?}");
        }
    }
}
fn sort(n: u64) -> Expr { Sort(L::constant(n)).expr() }
fn at(id: u32, levels: &[u64]) -> Expr { Const(id, levels.iter().map(|&n| L::constant(n)).collect()).expr() }
fn id(t: Expr, a: Expr, b: Expr) -> Expr { Id(t, a, b).expr() }
fn refl(t: Expr, a: Expr) -> Expr { Refl(t, a).expr() }
fn unit(n: u64) -> Expr { Unit(L::constant(n)).expr() }
fn triv(n: u64) -> Expr { Triv(L::constant(n)).expr() }
fn empty(n: u64) -> Expr { Empty(L::constant(n)).expr() }
fn rec(member: u16, tele: Vec<Expr>, indices: Vec<Expr>) -> FieldDecl { FieldDecl::Rec { member, tele, indices } }

struct World { k: Kernels, n: u32, f: u32, a: u32, x: u32, y: u32, family: u32, h: u32, e: u32, se: u32, sq: u32, none: u32, poly: u32, paths: u32,
    of_empty: u32, of_squash: u32, big: u32, two: u32, three: u32, bit: u32, half: u32 }
fn world() -> World {
    let mut k = Kernels(Env::default(), [Arena::new(false), Arena::new(true)]);
    let mut add = |d| k.add(d);
    let bit = add(bits());
    let half = add(block(true, vec![], vec![(vec![Plain(nat()), Plain(con(bit))], vec![])]));
    let mut ax = |t| add(axiom(t));
    let (n, f, a) = (ax(nat()), ax(pi(nat(), nat())), ax(sort(0)));
    let (x, y, family) = (ax(con(a)), ax(con(a)), ax(pi(nat(), sort(0))));
    let h = ax(id(nat(), con(n), con(f).app(con(n))));
    let (e, se) = (ax(empty(0)), ax(SEmpty(L::zero()).expr()));
    let (sq, none) = (ax(Squash(nat()).expr()), ax(Squash(empty(0)).expr()));
    let paths = ax(pi(nat(), pi(id(nat(), con(n), v(0)), sort(0))));
    let (of_empty, of_squash) = (ax(pi(empty(0), sort(0))), ax(pi(Squash(nat()).expr(), sort(0))));
    let big = ax(pi(nat(), sort(1)));
    let two = add(def(nat(), lit(2)));
    let three = add(theorem(nat(), lit(3)));
    let u = Sort(L::param(0)).expr();
    let poly = add(Decl::Def { univ_params: 1, reducible: true, ty: pi(u.clone(), pi(v(0), v(1))), body: lam(u, lam(v(0), v(0))) });
    World { k, n, f, a, x, y, family, h, e, se, sq, none, poly, paths, of_empty, of_squash, big, two, three, bit, half }
}

type Bad = (&'static str, Expr, Expr, Error);
/// A rule: a term with its type, and misuses with the reason to refuse them.
fn rule(w: &World, name: &str, good: Vec<(Expr, Expr)>, bad: Vec<Bad>) {
    assert!(!good.is_empty() && !bad.is_empty(), "{name}");
    for (term, ty) in good { w.k.takes(name, &def(ty, term)); }
    for (why, term, ty, reason) in bad { w.k.refuses(name, why, &def(ty, term), reason); }
}

#[test]
fn formers_and_eliminators() {
    let w = &world();
    let (n, f, x) = (|| con(w.n), || con(w.f), || con(w.x));
    let a = || con(w.a);
    let arrow = || pi(nat(), nat());
    rule(w, "variables", vec![(lam(nat(), v(0)), arrow())], vec![
        ("nothing is bound", v(0), nat(), Unbound(0)),
        ("one too many", lam(nat(), v(1)), arrow(), Unbound(1)),
    ]);
    rule(w, "constants", vec![(con(w.two), nat()), (at(w.poly, &[0]).app(nat()), arrow())], vec![
        ("not declared", con(999), nat(), Unknown(999)),
        ("a universe too few", con(w.poly).app(nat()), arrow(), Level),
        ("a universe too many", at(w.two, &[0]), nat(), Level),
        ("another universe", at(w.poly, &[1]).app(nat()), arrow(), Mismatch),
        ("a universe that isn't a parameter", Const(w.poly, vec![L::param(0)]).expr().app(nat()), arrow(), Level),
    ]);
    rule(w, "sorts", vec![(sort(0), sort(1)), (nat(), sort(0))], vec![
        ("a sort in itself", sort(0), sort(0), Mismatch),
        ("not cumulative", sort(0), sort(2), Mismatch),
        ("not cumulative for a type", nat(), sort(1), Mismatch),
        ("past the last one", Sort(L::constant(u64::MAX)).expr(), sort(0), Overflow),
    ]);
    rule(w, "function types", vec![(arrow(), sort(0)), (pi(sort(0), v(0)), sort(1)), (pi(nat(), sort(0)), sort(1))], vec![
        ("impredicative", pi(sort(0), v(0)), sort(0), Mismatch),
        ("a domain that isn't a type", pi(lit(0), nat()), sort(0), Mismatch),
        ("a result that isn't a type", pi(nat(), lit(0)), sort(0), Mismatch),
    ]);
    rule(w, "functions", vec![(lam(nat(), succ(v(0))), arrow())], vec![
        ("another domain", lam(a(), lit(0)), arrow(), Mismatch),
        ("another result", lam(nat(), x()), arrow(), Mismatch),
        ("not at a function type", lam(nat(), v(0)), nat(), Mismatch),
        ("a domain that isn't a type", lam(lit(0), lit(0)), arrow(), Mismatch),
        ("a domain that isn't a type, applied", lam(lit(0), lit(0)).app(lit(0)), nat(), Mismatch),
    ]);
    rule(w, "application", vec![(f().app(n()), nat())], vec![
        ("not a function", n().app(n()), nat(), Mismatch),
        ("another argument", f().app(x()), nat(), Mismatch),
        ("the result depends on the argument", at(w.poly, &[0]).apps([a(), x()]), nat(), Mismatch),
    ]);
    let sum = || Sigma(sort(0), v(0)).expr();
    rule(w, "pairs", vec![(Pair(sum(), nat(), lit(1)).expr(), sum()), (sum(), sort(1))], vec![
        ("the second doesn't fit the first", Pair(sum(), nat(), x()).expr(), sum(), Mismatch),
        ("the first doesn't fit", Pair(sum(), lit(1), lit(1)).expr(), sum(), Mismatch),
        ("not at a pair type", Pair(nat(), lit(1), lit(1)).expr(), nat(), Mismatch),
        ("impredicative", sum(), sort(0), Mismatch),
        ("a part that isn't a type", Sigma(nat(), lit(0)).expr(), sort(0), Mismatch),
    ]);
    let pair = || Pair(sum(), nat(), lit(1)).expr();
    rule(w, "projections", vec![(Fst(pair()).expr(), sort(0)), (Snd(pair()).expr(), nat()), (Snd(pair()).expr(), Fst(pair()).expr())], vec![
        ("the first of no pair", Fst(n()).expr(), nat(), Mismatch),
        ("the second of no pair", Snd(n()).expr(), nat(), Mismatch),
        ("the type of the second", Snd(pair()).expr(), a(), Mismatch),
    ]);
    rule(w, "unit", vec![(triv(0), unit(0)), (unit(3), sort(3))], vec![
        ("another universe", triv(1), unit(0), Mismatch),
        ("the universe of the type", unit(3), sort(4), Mismatch),
        ("a universe that isn't a parameter", Unit(L::param(0)).expr(), sort(0), Level),
        ("the same for its value", Triv(L::param(0)).expr(), unit(0), Level),
    ]);
    let anything = |t: Expr| lam(empty(0), t);
    rule(w, "empty", vec![(ElimEmpty(anything(nat()), con(w.e)).expr(), nat()), (empty(1), sort(1)),
        (ElimEmpty(con(w.of_empty), con(w.e)).expr(), con(w.of_empty).app(con(w.e)))], vec![
        ("not from something empty", ElimEmpty(lam(nat(), nat()), n()).expr(), nat(), Mismatch),
        ("from the other empty type", ElimEmpty(lam(SEmpty(L::zero()).expr(), nat()), con(w.se)).expr(), nat(), Mismatch),
        ("a family over another type", ElimEmpty(lam(nat(), nat()), con(w.e)).expr(), nat(), Mismatch),
        ("the same without λ", ElimEmpty(con(w.family), con(w.e)).expr(), nat(), Mismatch),
        ("not a family", ElimEmpty(con(w.e), con(w.e)).expr(), nat(), Mismatch),
        ("a family of numbers", ElimEmpty(anything(lit(0)), con(w.e)).expr(), nat(), Mismatch),
        ("the same without λ", ElimEmpty(lam(empty(0), nat()).app(con(w.e)), con(w.e)).expr(), nat(), Mismatch),
    ]);
    rule(w, "strict empty", vec![(ElimSEmpty(lam(SEmpty(L::zero()).expr(), nat()), con(w.se)).expr(), nat())], vec![
        ("from the other empty type", ElimSEmpty(anything(nat()), con(w.e)).expr(), nat(), Mismatch),
        ("a universe that isn't a parameter", SEmpty(L::param(0)).expr(), sort(0), Level),
    ]);
    rule(w, "equality", vec![(refl(nat(), lit(2)), id(nat(), con(w.two), succ(lit(1)))), (id(nat(), n(), lit(0)), sort(0)), (id(sort(0), nat(), a()), sort(1))], vec![
        ("sides that differ", refl(nat(), lit(2)), id(nat(), lit(2), lit(3)), Mismatch),
        ("sides of another type", id(nat(), n(), x()), sort(0), Mismatch),
        ("the left as well", id(nat(), x(), n()), sort(0), Mismatch),
        ("at no type", id(lit(0), n(), n()), sort(0), Mismatch),
        ("a proof at another type", refl(a(), x()), id(nat(), n(), n()), Mismatch),
        ("a proof about another type", refl(nat(), x()), id(nat(), n(), n()), Mismatch),
        ("too small a universe", id(sort(0), nat(), a()), sort(0), Mismatch),
        ("not up to a proof", refl(nat(), n()), id(nat(), n(), f().app(n())), Mismatch),
        ("a theorem doesn't unfold", refl(nat(), lit(3)), id(nat(), con(w.three), lit(3)), Mismatch),
    ]);
}

#[test]
fn eliminators_over_families() {
    let w = &world();
    let (n, f, h) = (|| con(w.n), || con(w.f), || con(w.h));
    let from_n = || id(nat(), n(), v(0));
    let family = |body: Expr| lam(nat(), lam(from_n(), body));
    let end = || con(w.family).app(f().app(n()));
    let start = || con(w.family).app(n());
    let given = |ty: Expr, body: Expr| (lam(ty.clone(), body), ty);
    // From `P n` to `P (f n)`, by `n = f n`.
    let moved = J(family(con(w.family).app(v(1))), v(0), h()).expr();
    let (body, dom) = given(start(), moved);
    let paths = |x: Expr, p: Expr| con(w.paths).apps([x, p]);
    let (generic, base) = given(paths(n(), refl(nat(), n())), J(con(w.paths), v(0), h()).expr());
    rule(w, "J", vec![(body, pi(dom, end())), (generic, pi(base, paths(f().app(n()), h())))], vec![
        ("not a path", J(family(nat()), lit(0), n()).expr(), nat(), Mismatch),
        // K: a family over loops only would make all of them trivial.
        ("a family over loops", J(lam(id(nat(), n(), n()), nat()), lit(0), refl(nat(), n())).expr(), nat(), Mismatch),
        ("a family that fixes the end", J(lam(nat(), lam(id(nat(), n(), n()), nat())), lit(0), refl(nat(), n())).expr(), nat(), Mismatch),
        ("a family from another start", J(lam(nat(), lam(id(nat(), lit(0), v(0)), nat())), lit(0), h()).expr(), nat(), Mismatch),
        ("a family over another type", J(lam(con(w.a), lam(id(con(w.a), con(w.x), v(0)), nat())), lit(0), h()).expr(), nat(), Mismatch),
        ("a family without paths", J(con(w.family), lit(0), h()).expr(), nat(), Mismatch),
        ("a constant family of another path", J(con(w.paths), lit(0), refl(nat(), lit(0))).expr(), nat(), Mismatch),
        ("a base at another type", J(family(con(w.a)), lit(0), h()).expr(), con(w.a), Mismatch),
        ("a base at the end", J(family(con(w.family).app(v(1))), con(w.e), h()).expr(), end(), Mismatch),
        ("the result is at the end", lam(start(), J(family(con(w.family).app(v(1))), v(0), h()).expr()), pi(start(), start()), Mismatch),
        ("a family of numbers", J(family(lit(0)), lit(0), h()).expr(), nat(), Mismatch),
    ]);
    let p = |x: Expr| con(w.family).app(x);
    let step = || pi(nat(), pi(p(v(0)), p(succ(v(1)))));
    let by = |m: Expr, x: Expr| ElimNat(m, v(1), v(0), x).expr();
    let with = |b: Expr| lam(p(lit(0)), lam(step(), b));
    let to = |t: Expr| pi(p(lit(0)), pi(step(), t));
    let count = |b: Expr, s: Expr, x: Expr| ElimNat(lam(nat(), nat()), b, s, x).expr();
    let keep = || lam(nat(), lam(nat(), v(0)));
    rule(w, "recursion on numbers", vec![(with(by(con(w.family), n())), to(p(n()))), (with(by(lam(nat(), p(v(0))), n())), to(p(n()))),
        (count(lit(1), keep(), n()), nat()), (ElimNat(lam(nat(), sort(0)), nat(), lam(nat(), lam(sort(0), v(0))), n()).expr(), sort(0))], vec![
        ("the result is about the number", with(by(con(w.family), n())), to(p(lit(0))), Mismatch),
        ("a base at another type", count(con(w.x), keep(), n()), nat(), Mismatch),
        ("a step that takes no hypothesis", count(lit(1), lam(nat(), v(0)), n()), nat(), Mismatch),
        ("a step that takes them in the other order", ElimNat(lam(nat(), con(w.a)), con(w.x), lam(con(w.a), lam(nat(), v(1))), n()).expr(), con(w.a), Mismatch),
        ("a step for the same number", lam(p(lit(0)), ElimNat(con(w.family), v(0), lam(nat(), lam(p(v(0)), v(0))), n()).expr()), pi(p(lit(0)), p(n())), Mismatch),
        ("not on a number", count(lit(1), keep(), con(w.x)), nat(), Mismatch),
        ("a family over another type", ElimNat(lam(con(w.a), nat()), lit(1), keep(), n()).expr(), nat(), Mismatch),
        ("the same without λ", ElimNat(con(w.of_empty), lit(1), keep(), n()).expr(), nat(), Mismatch),
        ("not a family", ElimNat(con(w.f), lit(1), keep(), n()).expr(), nat(), Mismatch),
    ]);
    let squash = |t: Expr| Squash(t).expr();
    let pack = |t: Expr, x: Expr| MkSquash(t, x).expr();
    let over = |b: Expr| lam(squash(nat()), b);
    rule(w, "squash", vec![(pack(nat(), n()), squash(nat())), (squash(sort(0)), sort(1)),
        (ElimSquash(over(nat()), lam(nat(), pack(nat(), v(0))), con(w.sq)).expr(), squash(nat())),
        (lam(pi(nat(), squash(con(w.of_squash).app(pack(nat(), v(0))))), ElimSquash(con(w.of_squash), v(0), con(w.sq)).expr()),
            pi(pi(nat(), squash(con(w.of_squash).app(pack(nat(), v(0))))), squash(con(w.of_squash).app(con(w.sq))))),
        (UnsquashEmpty(con(w.none)).expr(), empty(0))], vec![
        ("something of another type", pack(nat(), con(w.x)), squash(nat()), Mismatch),
        ("no way out", ElimSquash(over(nat()), lam(nat(), pack(nat(), v(0))), con(w.sq)).expr(), nat(), Mismatch),
        ("a branch that shows the value", ElimSquash(over(nat()), lam(nat(), v(0)), con(w.sq)).expr(), squash(nat()), Mismatch),
        ("a family over another type", ElimSquash(lam(nat(), nat()), lam(nat(), pack(nat(), v(0))), con(w.sq)).expr(), squash(nat()), Mismatch),
        ("the same without λ", ElimSquash(con(w.family), lam(nat(), pack(nat(), v(0))), con(w.sq)).expr(), squash(nat()), Mismatch),
        ("not from a squash", ElimSquash(over(nat()), lam(nat(), pack(nat(), v(0))), n()).expr(), squash(nat()), Mismatch),
        ("only what is empty comes out", UnsquashEmpty(con(w.sq)).expr(), empty(0), Mismatch),
        ("not from a squash", UnsquashEmpty(con(w.e)).expr(), empty(0), Mismatch),
        ("not a type", squash(lit(0)), sort(0), Mismatch),
        ("a universe lower", squash(sort(0)), sort(0), Mismatch),
    ]);
    let strict = |a: Expr, b: Expr| SEq(nat(), a, b).expr();
    rule(w, "strict equality", vec![(SRefl(nat(), lit(2)).expr(), strict(con(w.two), lit(2))), (strict(n(), lit(0)), sort(0))], vec![
        ("sides that differ", SRefl(nat(), lit(2)).expr(), strict(lit(2), lit(3)), Mismatch),
        ("sides of another type", strict(n(), con(w.x)), sort(0), Mismatch),
        ("a proof of the other equality", refl(nat(), n()), strict(n(), n()), Mismatch),
        ("nothing is moved along it", J(family(nat()), lit(0), SRefl(nat(), n()).expr()).expr(), nat(), Mismatch),
    ]);
    rule(w, "numbers", vec![(lit(7), nat()), (NatBig(vec![0, 1]).expr(), nat()), (refl(nat(), NatBig(vec![0, 1]).expr()), id(nat(), succ(lit(u64::MAX)), NatBig(vec![0, 1]).expr()))], vec![
        ("one more than something else", succ(con(w.x)), nat(), Mismatch),
        ("at another type", lit(7), con(w.a), Mismatch),
        ("equal to the next", refl(nat(), lit(7)), id(nat(), lit(7), lit(8)), Mismatch),
        ("zero is no successor", refl(nat(), lit(0)), id(nat(), lit(0), succ(n())), Mismatch),
        ("large numbers that differ", refl(nat(), NatBig(vec![5, 1]).expr()), id(nat(), NatBig(vec![5, 1]).expr(), NatBig(vec![6, 1]).expr()), Mismatch),
        ("a large number and a small one", refl(nat(), NatBig(vec![5, 1]).expr()), id(nat(), NatBig(vec![5, 1]).expr(), lit(5)), Mismatch),
        ("2^64 isn't 0", refl(nat(), NatBig(vec![0, 1]).expr()), id(nat(), NatBig(vec![0, 1]).expr(), lit(0)), Mismatch),
    ]);
}

/// Parts that would compute to the right thing but have no type themselves. If a
/// kernel looks at what they compute to only, it takes these.
#[test]
fn parts_without_a_type() {
    let w = &mut world();
    // `(λ (_ : A). t) 0`, where 0 isn't in A.
    let (a, x) = (con(w.a), con(w.x));
    let odd = |t: Expr| lam(a.clone(), t).app(lit(0));
    let (n, bad, five) = (|| con(w.n), || odd(nat()), || odd(lit(5)));
    let (squash, none, strict) = (|| Squash(nat()).expr(), || empty(0), || SEmpty(L::zero()).expr());
    let from_n = |t: Expr| id(t, n(), v(0));
    let pack = |t: Expr, x: Expr| MkSquash(t, x).expr();
    let keep = || lam(nat(), lam(nat(), v(0)));
    let sum = |a: Expr, b: Expr| Sigma(a, b).expr();
    let refuse = |w: &World, cases: Vec<(&str, Expr, Expr)>| for (name, term, ty) in cases {
        w.k.refuses(name, "a part without a type", &def(ty, term), Mismatch);
    };
    refuse(w, vec![
        ("function type, left", pi(bad(), nat()), sort(0)),
        ("function type, right", pi(nat(), bad()), sort(0)),
        ("λ, its domain", lam(bad(), v(0)), pi(nat(), nat())),
        ("λ, its domain, applied", lam(bad(), v(0)).app(lit(1)), nat()),
        ("λ, its body", lam(nat(), five()), pi(nat(), nat())),
        ("application, the function", odd(con(w.f)).app(n()), nat()),
        ("application, the argument", con(w.f).app(five()), nat()),
        ("an argument that is dropped", lam(nat(), lit(1)).app(five()), nat()),
        ("pair type, left", sum(bad(), nat()), sort(0)),
        ("pair type, right", sum(nat(), bad()), sort(0)),
        ("pair, its type", Pair(sum(bad(), nat()), lit(1), lit(1)).expr(), sum(nat(), nat())),
        ("pair, the first", Pair(sum(nat(), nat()), five(), lit(1)).expr(), sum(nat(), nat())),
        ("pair, the second", Pair(sum(nat(), nat()), lit(1), five()).expr(), sum(nat(), nat())),
        ("a second part that is dropped", Fst(Pair(sum(nat(), nat()), lit(1), five()).expr()).expr(), nat()),
        ("equality, its type", id(bad(), n(), n()), sort(0)),
        ("equality, left", id(nat(), five(), n()), sort(0)),
        ("equality, right", id(nat(), n(), five()), sort(0)),
        ("Refl, its type", refl(bad(), n()), id(nat(), n(), n())),
        ("Refl, its side", refl(nat(), five()), id(nat(), lit(5), lit(5))),
        ("strict equality, its type", SEq(bad(), n(), n()).expr(), sort(0)),
        ("SRefl, its type", SRefl(bad(), n()).expr(), SEq(nat(), n(), n()).expr()),
        ("squash", Squash(bad()).expr(), sort(0)),
        ("MkSquash, its type", pack(bad(), n()), squash()),
        ("MkSquash, its value", pack(nat(), five()), squash()),
        ("a successor", succ(five()), nat()),
        ("ElimEmpty, its value", ElimEmpty(lam(none(), nat()), odd(con(w.e))).expr(), nat()),
        ("ElimEmpty, the domain of its family", ElimEmpty(lam(odd(none()), nat()), con(w.e)).expr(), nat()),
        ("ElimEmpty, its family", ElimEmpty(lam(none(), bad()), con(w.e)).expr(), nat()),
        ("ElimEmpty, its family as a whole", ElimEmpty(odd(lam(none(), nat())), con(w.e)).expr(), nat()),
        ("ElimSEmpty, its family", ElimSEmpty(lam(strict(), bad()), con(w.se)).expr(), nat()),
        ("ElimNat, the domain of its family", ElimNat(lam(bad(), nat()), lit(0), keep(), n()).expr(), nat()),
        ("ElimNat, its family", ElimNat(lam(nat(), bad()), lit(0), keep(), n()).expr(), nat()),
        ("ElimNat, its base", ElimNat(lam(nat(), nat()), five(), keep(), n()).expr(), nat()),
        ("ElimNat, its step", ElimNat(lam(nat(), nat()), lit(0), odd(keep()), n()).expr(), nat()),
        ("ElimNat, its number", ElimNat(lam(nat(), nat()), lit(0), keep(), five()).expr(), nat()),
        ("a step that is dropped", ElimNat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), five())), lit(0)).expr(), nat()),
        ("J, the first domain of its family", J(lam(bad(), lam(from_n(nat()), nat())), lit(0), refl(nat(), n())).expr(), nat()),
        ("J, the second", J(lam(nat(), lam(from_n(bad()), nat())), lit(0), refl(nat(), n())).expr(), nat()),
        ("J, its family", J(lam(nat(), lam(from_n(nat()), bad())), lit(0), refl(nat(), n())).expr(), nat()),
        ("J, its base", J(lam(nat(), lam(from_n(nat()), nat())), five(), refl(nat(), n())).expr(), nat()),
        ("J, its path", J(lam(nat(), lam(from_n(nat()), nat())), lit(0), odd(refl(nat(), n()))).expr(), nat()),
        ("ElimSquash, the domain of its family", ElimSquash(lam(odd(squash()), nat()), lam(nat(), pack(nat(), v(0))), con(w.sq)).expr(), squash()),
        ("ElimSquash, its family", ElimSquash(lam(squash(), bad()), lam(nat(), pack(nat(), v(0))), con(w.sq)).expr(), squash()),
        ("ElimSquash, its branch", ElimSquash(lam(squash(), nat()), odd(lam(nat(), pack(nat(), v(0)))), con(w.sq)).expr(), squash()),
        ("ElimSquash, its value", ElimSquash(lam(squash(), nat()), lam(nat(), pack(nat(), v(0))), odd(con(w.sq))).expr(), squash()),
        ("UnsquashEmpty", UnsquashEmpty(odd(con(w.none))).expr(), none()),
        ("the type of a definition", lit(0), bad()),
    ]);
    let eta = |fields| Decl::IndBlock({ let Decl::IndBlock(b) = block(true, vec![], vec![(fields, vec![])]) else { unreachable!() }; b });
    let co = |params, indices, fields| Decl::CoInd(CoIndDecl { univ_params: 0, params, indices, sort: L::zero(), fields });
    let list = |field: FieldDecl| family(vec![], vec![nat()], 0, vec![(vec![field], vec![lit(0)])]);
    for (name, d) in [
        ("axiom", axiom(bad())),
        ("theorem", theorem(bad(), lit(0))),
        ("a parameter", family(vec![bad()], vec![], 0, vec![])),
        ("an index", family(vec![], vec![bad()], 0, vec![])),
        ("a field", family(vec![], vec![], 0, vec![(vec![Plain(bad())], vec![])])),
        ("a field of a structure", eta(vec![Plain(bad())])),
        ("an argument of a recursive field", list(rec(0, vec![bad()], vec![lit(0)]))),
        ("an index of a recursive field", list(rec(0, vec![], vec![five()]))),
        ("an index of the result", family(vec![], vec![nat()], 0, vec![(vec![], vec![five()])])),
        ("a parameter of a coinductive type", co(vec![bad()], vec![], vec![])),
        ("an index of a coinductive type", co(vec![], vec![bad()], vec![])),
        ("a field of a coinductive type", co(vec![], vec![], vec![Plain(bad())])),
        ("an argument of a recursive field", co(vec![], vec![], vec![rec(0, vec![bad()], vec![])])),
        ("an index of a recursive field", co(vec![], vec![nat()], vec![rec(0, vec![], vec![five()])])),
    ] { w.k.refuses(name, "a part without a type", &d, Mismatch); }
    w.k.takes("the same with a type", &def(nat(), lam(a, lit(5)).app(x)));
}

/// Families that are constants, over another type than what is eliminated.
/// They always give `Nat`, so everything else fits.
#[test]
fn families_over_another_type() {
    let w = &mut world();
    let mut family = |t: Expr| w.k.add(def(pi(t.clone(), sort(0)), lam(t, nat())));
    let (n, e, se, sq) = (|| con(w.n), || con(w.e), || con(w.se), || con(w.sq));
    let squash = || Squash(nat()).expr();
    let of = [con(w.a), nat(), empty(0), SEmpty(L::zero()).expr(), squash()].map(&mut family);
    let path = |k: &mut Kernels, t: Expr, x: Expr| {
        let over = id(t.clone(), x, v(0));
        k.add(def(pi(t.clone(), pi(over.clone(), sort(0))), lam(t, lam(over, nat()))))
    };
    let paths = [path(&mut w.k, nat(), n()), path(&mut w.k, nat(), lit(0)), path(&mut w.k, con(w.a), con(w.x))];
    let keep = || lam(nat(), lam(nat(), v(0)));
    let pack = || lam(nat(), MkSquash(nat(), v(0)).expr());
    for (i, f) in of.into_iter().enumerate() {
        for (name, right, term, ty) in [
            ("ElimNat", 1, ElimNat(con(f), lit(0), keep(), n()).expr(), nat()),
            ("ElimEmpty", 2, ElimEmpty(con(f), e()).expr(), nat()),
            ("ElimSEmpty", 3, ElimSEmpty(con(f), se()).expr(), nat()),
            ("ElimSquash", 4, ElimSquash(con(f), pack(), sq()).expr(), squash()),
        ] {
            let d = def(ty, term);
            if i == right { w.k.takes(name, &d) } else { w.k.refuses(name, "another type", &d, Mismatch) }
        }
    }
    for (i, f) in paths.into_iter().enumerate() {
        let d = def(nat(), J(con(f), lit(0), con(w.h)).expr());
        if i == 0 { w.k.takes("J", &d) } else { w.k.refuses("J", "another start or type", &d, Mismatch) }
    }
    // The first domain fits, and the second doesn't, or the other way round.
    let under = lam(nat(), con(of[1]));
    w.k.refuses("J", "no path", &def(nat(), J(under, lit(0), con(w.h)).expr()), Mismatch);
}

/// The same spelling means something else where a variable has another type.
/// What a kernel remembers about it must not leave its context.
#[test]
fn the_same_spelling_in_two_contexts() {
    let w = &world();
    let (a, sum) = (|| con(w.a), |a: Expr, b: Expr| Sigma(a, b).expr());
    let arrow = || pi(nat(), nat());
    // Each is right for a number `v0`, and not for one of `A`.
    for (name, term, ty) in [
        ("variable", v(0), nat()),
        ("successor", succ(v(0)), nat()),
        ("λ", lam(nat(), v(1)), arrow()),
        ("λ in λ", lam(nat(), lam(nat(), v(2))), pi(nat(), arrow())),
        ("λ with an unused argument", lam(nat(), lam(id(nat(), v(1), v(1)), lit(0)).app(refl(nat(), v(1)))), arrow()),
        ("application", con(w.f).app(v(0)), nat()),
        ("equality", id(nat(), v(0), v(0)), sort(0)),
        ("Refl", refl(nat(), v(0)), id(nat(), v(0), v(0))),
        ("pair", Pair(sum(nat(), nat()), v(0), v(0)).expr(), sum(nat(), nat())),
        ("MkSquash", MkSquash(nat(), v(0)).expr(), Squash(nat()).expr()),
        ("recursion", ElimNat(lam(nat(), nat()), v(0), lam(nat(), lam(nat(), v(0))), v(0)).expr(), nat()),
    ] {
        let both = |x: Expr, y: Expr| {
            let ty = |x: Expr| pi(x, ty.clone());
            let all = sum(ty(x.clone()), ty(y.clone()));
            def(all.clone(), Pair(all, lam(x, term.clone()), lam(y, term.clone())).expr())
        };
        w.k.takes(name, &both(nat(), nat()));
        w.k.refuses(name, "the second at another type", &both(nat(), a()), Mismatch);
        w.k.refuses(name, "the first", &both(a(), nat()), Mismatch);
    }
}

/// `lam(x: T, Refl x)` proves `x = y` at `T` when they are convertible.
#[test]
fn conversion() {
    let w = &world();
    let (n, x, y, a) = (|| con(w.n), || con(w.x), || con(w.y), || con(w.a));
    let arrow = || pi(nat(), nat());
    let under = |t: Expr, ty: Expr, l: Expr, r: Expr| (lam(t.clone(), refl(ty.clone(), l.clone())), pi(t, id(ty, l, r)));
    let two = |t: Expr, ty: Expr, l: Expr, r: Expr| { let (b, c) = under(t.clone(), ty, l, r); (lam(t.clone(), b), pi(t, c)) };
    let bad = |why, (term, ty): (Expr, Expr)| -> Bad { (why, term, ty, Mismatch) };
    rule(w, "β and η for functions", vec![
        under(arrow(), arrow(), v(0), lam(nat(), v(1).app(v(0)))),
        under(nat(), nat(), lam(nat(), succ(v(0))).app(v(0)), succ(v(0)))], vec![
        bad("another argument", under(arrow(), arrow(), v(0), lam(nat(), v(1).app(lit(0))))),
        bad("two functions", two(arrow(), arrow(), v(0), v(1))),
        bad("no extensionality", under(arrow(), arrow(), lam(nat(), v(0)), lam(nat(), ElimNat(lam(nat(), nat()), lit(0), lam(nat(), lam(nat(), succ(v(0)))), v(0)).expr()))),
    ]);
    let sum = || Sigma(nat(), a()).expr();
    let pair = |l, r| Pair(sum(), l, r).expr();
    let parts = |p: fn() -> Expr| (Fst(p()).expr(), Snd(p()).expr());
    let (l, r) = parts(|| v(0));
    rule(w, "β and η for pairs", vec![under(sum(), sum(), v(0), pair(l.clone(), r.clone())), under(sum(), nat(), Fst(pair(lit(1), x())).expr(), lit(1))], vec![
        bad("another part", under(sum(), sum(), v(0), pair(succ(l), r.clone()))),
        bad("another second part", under(sum(), sum(), v(0), pair(Fst(v(0)).expr(), x()))),
        bad("two pairs", two(sum(), sum(), v(0), v(1))),
    ]);
    let half = || con(w.half);
    let of = |p: Expr| con(w.half + 1).apps([con(w.half + 2).app(p.clone()), con(w.half + 3).app(p)]);
    rule(w, "η for structures", vec![under(half(), half(), v(0), of(v(0)))], vec![
        bad("another field", under(half(), half(), v(0), con(w.half + 1).apps([lit(0), con(w.half + 3).app(v(0))]))),
        bad("the last field", under(half(), half(), v(0), con(w.half + 1).apps([con(w.half + 2).app(v(0)), con(w.bit + 1)]))),
        bad("two of them", two(half(), half(), v(0), v(1))),
    ]);
    // Types where any two are equal, and ones close to them where they aren't.
    let squash = || Squash(nat()).expr();
    let strict = || SEq(nat(), n(), lit(0)).expr();
    for t in [unit(0), empty(0), SEmpty(L::zero()).expr(), squash(), strict(), pi(nat(), unit(0)), pi(nat(), pi(nat(), squash()))] {
        let (term, ty) = two(t.clone(), t.clone(), v(0), v(1));
        w.k.takes("irrelevance", &def(ty, term));
    }
    for t in [nat(), a(), con(w.bit), id(nat(), n(), n()), pi(unit(0), nat()), Sigma(nat(), unit(0)).expr(), sort(0)] {
        let (term, ty) = two(t.clone(), t.clone(), v(0), v(1));
        w.k.refuses("irrelevance", "it matters which", &def(ty, term), Mismatch);
    }
    rule(w, "irrelevance", vec![(refl(squash(), MkSquash(nat(), lit(0)).expr()), id(squash(), MkSquash(nat(), lit(0)).expr(), con(w.sq)))], vec![
        bad("the type that is squashed matters", (refl(sort(0), squash()), id(sort(0), squash(), Squash(a()).expr()))),
        bad("the sides of an equality matter", (refl(sort(0), strict()), id(sort(0), strict(), SEq(nat(), n(), lit(1)).expr()))),
        bad("a number isn't one", (refl(nat(), n()), id(nat(), n(), lit(0)))),
    ]);
    let nothing = |l: u64| SEq(sort(l), sort(0), sort(0)).expr();
    rule(w, "types", vec![(refl(sort(1), pi(nat(), sort(0))), id(sort(1), pi(nat(), sort(0)), pi(nat(), sort(0))))], vec![
        bad("another domain", (refl(sort(0), pi(nat(), a())), id(sort(0), pi(nat(), a()), pi(a(), a())))),
        bad("another result", (refl(sort(0), pi(nat(), a())), id(sort(0), pi(nat(), a()), arrow()))),
        bad("functions aren't pairs", (refl(sort(0), pi(nat(), a())), id(sort(0), pi(nat(), a()), sum()))),
        bad("the two empty types", (refl(sort(0), empty(0)), id(sort(0), empty(0), SEmpty(L::zero()).expr()))),
        bad("the two equalities", (refl(sort(0), id(nat(), n(), n())), id(sort(0), id(nat(), n(), n()), SEq(nat(), n(), n()).expr()))),
        bad("another universe", (refl(sort(2), sort(1)), id(sort(2), sort(1), sort(0)))),
        bad("an ill-typed side", (nothing(0), sort(1))),
    ]);
    // Terms that are stuck agree when all their parts do.
    let stuck = |b: Expr, s: Expr, t: Expr| ElimNat(lam(nat(), nat()), b, lam(nat(), lam(nat(), s)), t).expr();
    let same = |l: Expr, r: Expr| (refl(nat(), l.clone()), id(nat(), l, r));
    let loops = |p: Expr| J(lam(nat(), lam(id(nat(), con(w.n), v(0)), nat())), lit(0), p).expr();
    rule(w, "stuck terms", vec![same(stuck(lit(0), v(0), n()), stuck(lit(0), v(0), n())), same(con(w.f).app(con(w.two)), con(w.f).app(lit(2))), same(loops(refl(nat(), n())), lit(0))], vec![
        bad("another base", same(stuck(lit(0), v(0), n()), stuck(lit(1), v(0), n()))),
        bad("another step", same(stuck(lit(0), v(0), n()), stuck(lit(0), v(1), n()))),
        bad("another number", same(stuck(lit(0), v(0), n()), stuck(lit(0), v(0), con(w.f).app(n())))),
        bad("another argument", same(con(w.f).app(n()), con(w.f).app(lit(0)))),
        // J computes on `Refl` only, even where both ends are the same.
        bad("J on an unknown path", { let (t, u) = under(id(nat(), n(), n()), nat(), loops(v(0)), lit(0)); (t, u) }),
    ]);
    // Along an unknown loop at `n`. The families only agree at its end, and
    // taking them as the same would make the loop trivial, which is K.
    let p = |x: Expr| con(w.family).app(x);
    let turn = |at: Expr, base: u32, path: u32| J(lam(nat(), lam(id(nat(), con(w.n), v(0)), p(at))), v(base), v(path)).expr();
    let around = |l: Expr, r: Expr| {
        let tele = [id(nat(), n(), n()), id(nat(), n(), n()), p(n()), p(n())];
        let close = |x: Expr, wrap: fn(Expr, Expr) -> Expr| tele.iter().rev().fold(x, |x, t| wrap(t.clone(), x));
        (close(refl(p(n()), l.clone()), lam), close(id(p(n()), l, r), pi))
    };
    rule(w, "J along a loop", vec![around(turn(v(1), 1, 3), turn(v(1), 1, 3))], vec![
        bad("families that agree at the end only", around(turn(v(1), 1, 3), turn(n(), 1, 3))),
        bad("the other way round", around(turn(n(), 1, 3), turn(v(1), 1, 3))),
        bad("another loop", around(turn(v(1), 1, 3), turn(v(1), 1, 2))),
        bad("another base", around(turn(v(1), 1, 3), turn(v(1), 0, 3))),
        bad("no loop at all", around(turn(v(1), 1, 3), v(1))),
    ]);
    let (alpha, beta) = (at(w.poly, &[0]).apps([a(), x()]), x());
    rule(w, "definitions", vec![(refl(a(), alpha.clone()), id(a(), alpha.clone(), beta))], vec![
        bad("to something else", (refl(a(), alpha.clone()), id(a(), alpha, y()))),
        bad("an axiom has no value", same(n(), con(w.two))),
        bad("families of another universe", (con(w.big), pi(nat(), sort(0)))),
    ]);
}

#[test]
fn declarations() {
    let w = &world();
    let next = w.k.0.len() as u32;
    let of = |univ_params, ty: Expr| Decl::Axiom { univ_params, ty };
    w.k.takes("axioms", &of(2, Sort(L::param(1)).expr()));
    w.k.refuses("axioms", "not a type", &axiom(lit(0)), Mismatch);
    w.k.refuses("axioms", "a parameter too many", &of(2, Sort(L::param(2)).expr()), Level);
    w.k.refuses("axioms", "itself", &axiom(con(next)), Unknown(next));
    for transparent in [true, false] {
        let of = |ty, body| Decl::Def { univ_params: 0, ty, body, reducible: transparent };
        w.k.takes("definitions", &of(nat(), lit(0)));
        w.k.refuses("definitions", "itself", &of(nat(), con(next)), Unknown(next));
        w.k.refuses("definitions", "a later one", &of(nat(), con(next + 1)), Unknown(next + 1));
        w.k.refuses("definitions", "at another type", &of(nat(), con(w.x)), Mismatch);
        w.k.refuses("definitions", "at no type", &of(lit(0), lit(0)), Mismatch);
        w.k.refuses("definitions", "an ill-typed type that would reduce", &of(lam(con(w.a), nat()).app(lit(0)), lit(0)), Mismatch);
    }
}

fn family(params: Vec<Expr>, indices: Vec<Expr>, sort: u64, ctors: Vec<(Vec<FieldDecl>, Vec<Expr>)>) -> Decl {
    let ctors = ctors.into_iter().map(|(fields, result_indices)| CtorDecl { fields, result_indices }).collect();
    Decl::IndBlock(IndBlock { eta: false, univ_params: 0, params, members: vec![IndDecl { indices, sort: L::constant(sort), ctors }] })
}

#[test]
fn inductive_types() {
    let w = &world();
    let next = w.k.0.len() as u32;
    let plain = |fields: Vec<Expr>| family(vec![], vec![], 0, vec![(fields.into_iter().map(Plain).collect(), vec![])]);
    let one = |fields| family(vec![], vec![], 0, vec![(fields, vec![])]);
    let takes = |rule, d: Decl| w.k.takes(rule, &d);
    let refuses = |rule, why, d: Decl, e| w.k.refuses(rule, why, &d, e);
    let me = || con(next);

    let r = "positivity";
    takes(r, one(vec![rec(0, vec![nat()], vec![])]));
    // A type that contains the functions out of it has a term of any type.
    refuses(r, "left of an arrow", plain(vec![pi(me(), nat())]), InvalidBlock);
    refuses(r, "left of an arrow in a recursive field", one(vec![rec(0, vec![me()], vec![])]), InvalidBlock);
    refuses(r, "left of two arrows", plain(vec![pi(pi(me(), nat()), nat())]), InvalidBlock);
    refuses(r, "inside another type", plain(vec![Squash(me()).expr()]), InvalidBlock);
    refuses(r, "in an equality", plain(vec![id(sort(0), me(), nat())]), InvalidBlock);
    refuses(r, "written as an ordinary field", plain(vec![me()]), InvalidBlock);
    refuses(r, "its constructor", plain(vec![id(nat(), lit(0), con(next + 1))]), InvalidBlock);
    refuses(r, "its recursor in a parameter", family(vec![con(next + 2)], vec![], 0, vec![]), InvalidBlock);
    refuses(r, "in an index", family(vec![], vec![me()], 0, vec![]), InvalidBlock);
    refuses(r, "in the result", family(vec![], vec![sort(0)], 1, vec![(vec![], vec![me()])]), InvalidBlock);
    refuses(r, "a later field about a recursive one", one(vec![rec(0, vec![], vec![]), Plain(id(nat(), lit(0), v(0)))]), InvalidBlock);
    refuses(r, "a recursive field in an index", family(vec![], vec![nat()], 0, vec![(vec![rec(0, vec![], vec![lit(0)]), rec(0, vec![], vec![v(0)])], vec![lit(0)])]), InvalidBlock);

    let r = "universes of fields";
    takes(r, family(vec![sort(3)], vec![], 0, vec![]));
    takes(r, family(vec![], vec![], 1, vec![(vec![Plain(sort(0))], vec![])]));
    refuses(r, "a field too large", plain(vec![sort(0)]), Level);
    refuses(r, "functions from something too large", one(vec![rec(0, vec![sort(0)], vec![])]), Level);
    refuses(r, "an index too large", family(vec![], vec![sort(0)], 0, vec![]), Level);
    refuses(r, "a parameter as a field", family(vec![sort(1)], vec![], 0, vec![(vec![Plain(v(0))], vec![])]), Level);
    let open = |sort: L| Decl::IndBlock(IndBlock { eta: false, univ_params: 2, params: vec![Sort(L::param(0)).expr()],
        members: vec![IndDecl { indices: vec![], sort, ctors: vec![CtorDecl { fields: vec![Plain(v(0))], result_indices: vec![] }] }] });
    takes(r, open(L::param(0)));
    takes(r, open(L::param(0).max(&L::param(1))));
    refuses(r, "levels that can't be compared", open(L::param(1)), Level);
    refuses(r, "a parameter too many", open(L::param(2)), Level);

    let r = "indices";
    let vec_of = |fields, index| family(vec![], vec![nat()], 0, vec![(vec![], vec![lit(0)]), (fields, vec![index])]);
    takes(r, vec_of(vec![Plain(nat()), rec(0, vec![], vec![v(0)])], succ(v(1))));
    refuses(r, "of another type", vec_of(vec![], con(w.x)), Mismatch);
    refuses(r, "of another type in a field", vec_of(vec![rec(0, vec![], vec![con(w.x)])], lit(0)), Mismatch);
    refuses(r, "missing", family(vec![], vec![nat()], 0, vec![(vec![], vec![])]), InvalidBlock);
    refuses(r, "one too many", family(vec![], vec![], 0, vec![(vec![], vec![lit(0)])]), InvalidBlock);
    refuses(r, "missing in a field", vec_of(vec![rec(0, vec![], vec![])], lit(0)), InvalidBlock);
    refuses(r, "one too many in a field", vec_of(vec![rec(0, vec![], vec![lit(0), lit(0)])], lit(0)), InvalidBlock);

    let r = "the shape of a block";
    refuses(r, "no such member", one(vec![rec(1, vec![], vec![])]), InvalidBlock);
    refuses(r, "no member", Decl::IndBlock(IndBlock { eta: false, univ_params: 0, params: vec![], members: vec![] }), InvalidBlock);
    refuses(r, "a parameter that isn't a type", family(vec![lit(0)], vec![], 0, vec![]), Mismatch);
    refuses(r, "a field that isn't a type", plain(vec![lit(0)]), Mismatch);
    refuses(r, "an index that isn't a type", family(vec![], vec![lit(0)], 0, vec![]), Mismatch);

    let r = "structures with η";
    let eta = |indices, ctors| { let Decl::IndBlock(b) = block(true, indices, ctors) else { unreachable!() }; b };
    takes(r, Decl::IndBlock(eta(vec![], vec![(vec![Plain(nat())], vec![])])));
    refuses(r, "two constructors", Decl::IndBlock(eta(vec![], vec![(vec![], vec![]), (vec![], vec![])])), InvalidBlock);
    refuses(r, "no constructor", Decl::IndBlock(eta(vec![], vec![])), InvalidBlock);
    refuses(r, "an index", Decl::IndBlock(eta(vec![nat()], vec![(vec![], vec![lit(0)])])), InvalidBlock);
    refuses(r, "a recursive field", Decl::IndBlock(eta(vec![], vec![(vec![rec(0, vec![], vec![])], vec![])])), InvalidBlock);
    let mut twice = eta(vec![], vec![(vec![], vec![])]);
    twice.members.push(twice.members[0].clone());
    refuses(r, "two members", Decl::IndBlock(twice), InvalidBlock);
}

/// Every recursor needs its cases, and cases for the right constructor.
#[test]
fn recursors() {
    let w = &mut world();
    let tail = vec![Plain(nat()), rec(0, vec![], vec![v(0)])];
    let vector = w.k.add(family(vec![], vec![nat()], 0, vec![(vec![], vec![lit(0)]), (tail, vec![succ(v(1))])]));
    let of = |n: Expr| con(vector).app(n);
    let xs = w.k.add(axiom(of(con(w.n))));
    let constant = |t: Expr| lam(nat(), lam(of(v(0)), t));
    let count = || lam(nat(), lam(of(v(0)), lam(nat(), succ(v(0)))));
    let elim = |m: Expr, base: Expr, step: Expr, n: Expr, x: Expr| at(vector + 3, &[0]).apps([m, base, step, n, x]);
    let cons = con(vector + 2).apps([lit(0), con(vector + 1)]);
    let length = |x: Expr, n: Expr| elim(constant(nat()), lit(0), count(), n, x);
    rule(w, "recursors", vec![(length(con(xs), con(w.n)), nat()), (cons.clone(), of(lit(1))),
        (refl(nat(), lit(1)), id(nat(), length(cons.clone(), lit(1)), lit(1)))], vec![
        ("another index", length(con(xs), lit(0)), nat(), Mismatch),
        ("another base", elim(constant(nat()), con(w.x), count(), con(w.n), con(xs)), nat(), Mismatch),
        ("a step without a hypothesis", elim(constant(nat()), lit(0), lam(nat(), lam(of(v(0)), lit(0))), con(w.n), con(xs)), nat(), Mismatch),
        ("a family over another type", elim(lam(nat(), lam(nat(), nat())), lit(0), count(), con(w.n), con(xs)), nat(), Mismatch),
        ("a family in another universe", elim(constant(sort(0)), nat(), lam(nat(), lam(of(v(0)), lam(sort(0), nat()))), con(w.n), con(xs)), sort(0), Mismatch),
        ("on another type", length(con(w.x), con(w.n)), nat(), Mismatch),
        ("a wrong length", refl(nat(), lit(2)), id(nat(), length(cons, lit(1)), lit(2)), Mismatch),
        ("a recursor's universe", con(vector + 3).apps([constant(nat())]), nat(), Level),
        // An unknown vector of a known length still is unknown.
        ("no computation without a constructor", refl(nat(), lit(0)), id(nat(), length(con(xs), con(w.n)), lit(0)), Mismatch),
    ]);
    // Constructors are different, but only by proof.
    let truth = |x: Expr| at(w.bit + 3, &[1]).apps([lam(con(w.bit), sort(0)), unit(0), empty(0), x]);
    rule(w, "constructors differ", vec![(triv(0), truth(con(w.bit + 1)))], vec![
        ("the other one", triv(0), truth(con(w.bit + 2)), Mismatch),
        ("as they are", refl(con(w.bit), con(w.bit + 1)), id(con(w.bit), con(w.bit + 1), con(w.bit + 2)), Mismatch),
    ]);
}

#[test]
fn coinductive_types() {
    let w = &mut world();
    let next = w.k.0.len() as u32;
    let co = |indices, sort, fields| Decl::CoInd(CoIndDecl { univ_params: 0, params: vec![], indices, sort: L::constant(sort), fields });
    let me = || rec(0, vec![], vec![]);
    let r = "coinductive types";
    let stream = co(vec![], 0, vec![Plain(nat()), me()]);
    w.k.takes(r, &stream);
    w.k.takes(r, &co(vec![nat()], 0, vec![rec(0, vec![nat()], vec![succ(v(1))])]));
    for (why, d, e) in [
        ("left of an arrow", co(vec![], 0, vec![Plain(pi(con(next), nat()))]), InvalidBlock),
        ("left of an arrow in a recursive field", co(vec![], 0, vec![rec(0, vec![con(next)], vec![])]), InvalidBlock),
        ("inside another type", co(vec![], 0, vec![Plain(Squash(con(next)).expr())]), InvalidBlock),
        ("in an index", co(vec![con(next)], 0, vec![]), InvalidBlock),
        ("no such member", co(vec![], 0, vec![rec(1, vec![], vec![])]), InvalidBlock),
        ("a missing index", co(vec![nat()], 0, vec![me()]), InvalidBlock),
        ("an index of another type", co(vec![nat()], 0, vec![rec(0, vec![], vec![con(w.x)])]), Mismatch),
        ("a field too large", co(vec![], 0, vec![Plain(sort(0))]), Level),
        ("an index too large", co(vec![sort(0)], 0, vec![]), Level),
        ("a field that isn't a type", co(vec![], 0, vec![Plain(lit(0))]), Mismatch),
    ] { w.k.refuses(r, why, &d, e); }

    let s = w.k.add(stream);
    let (head, tail) = (|x: Expr| con(s + 1).app(x), |x: Expr| con(s + 2).app(x));
    let make = |h: Expr, t: Expr, x: Expr| at(s + 3, &[0]).apps([nat(), h, t, x]);
    let from = |x: Expr| make(lam(nat(), v(0)), lam(nat(), succ(v(0))), x);
    let (x, same) = (w.k.add(axiom(con(s))), |a: Expr, b: Expr| (refl(con(s), a.clone()), id(con(s), a, b)));
    let bad = |why, (term, ty): (Expr, Expr)| -> Bad { (why, term, ty, Mismatch) };
    rule(w, "corecursion", vec![(refl(nat(), lit(2)), id(nat(), head(tail(tail(from(lit(0))))), lit(2))), same(tail(from(lit(0))), from(lit(1)))], vec![
        ("another number", refl(nat(), lit(2)), id(nat(), head(tail(from(lit(0)))), lit(2)), Mismatch),
        ("a next state of another type", make(lam(nat(), v(0)), lam(nat(), con(w.x)), lit(0)), con(s), Mismatch),
        ("a first state of another type", from(con(w.x)), con(s), Mismatch),
        ("a field at another type", make(lam(nat(), con(w.x)), lam(nat(), v(0)), lit(0)), con(s), Mismatch),
        bad("another state", same(from(lit(0)), from(lit(1)))),
        // No η, and no unfolding unless something is observed.
        bad("the same numbers from other steps", same(from(lit(0)), make(lam(nat(), v(0)), lam(nat(), succ(succ(v(0)))), lit(0)))),
        bad("what it shows isn't what it is", same(con(x), make(lam(nat(), head(con(x))), lam(nat(), v(0)), lit(0)))),
    ]);
}

/// Only a term that has a type can be reduced.
#[test]
fn reduction_needs_a_type() {
    let w = &world();
    let (good, bad) = (lam(nat(), succ(v(0))).app(lit(1)), lam(nat(), lit(1)).app(con(w.x)));
    assert_eq!(w.k.0.whnf(0, &bad, GAS), Err(Mismatch));
    for db in &w.k.1 {
        let mut db = db.copy();
        let (good, bad) = (db.import(&good).unwrap(), db.import(&bad).unwrap());
        assert_eq!(db.whnf(0, good, GAS), Ok(succ(lit(1))));
        assert_eq!(db.whnf(0, bad, GAS), Err(Mismatch));
    }
}

/// The fast kernel remembers that two terms are equal by their spelling, not
/// by their type. So compare the same shapes first at a type where any two are
/// equal, and then at one where they aren't, in one declaration.
#[test]
fn equal_at_one_type_and_not_at_another() {
    let mut w = world();
    let sum = |a: Expr, b: Expr| Sigma(a, b).expr();
    let pair = |t: Expr, a: Expr, b: Expr| Pair(t, a, b).expr();
    let sq = |n| MkSquash(nat(), lit(n)).expr();
    let holder = |eta, field| Decl::IndBlock(IndBlock { eta, univ_params: 0, params: vec![sort(0)], members: vec![IndDecl {
        indices: vec![], sort: L::zero(), ctors: vec![CtorDecl { fields: vec![Plain(field)], result_indices: vec![] }],
    }] });
    let (plain, eta) = (w.k.add(holder(false, v(0))), w.k.add(holder(true, v(0))));
    let units = w.k.add(block(true, vec![], vec![(vec![Plain(unit(0)), Plain(unit(0))], vec![])]));
    // `by(0)` is `Unit`, and `by(1)` is `Nat`.
    let by = w.k.add(def(pi(nat(), sort(0)),
        lam(nat(), ElimNat(lam(nat(), sort(0)), unit(0), lam(nat(), lam(sort(0), nat())), v(0)).expr())));
    let of = |n| con(by).app(lit(n));
    // Forgets a term of any type, so two calls are equal whatever they hold.
    let forget = w.k.add(def(pi(sort(0), pi(v(0), nat())), lam(sort(0), lam(v(0), lit(0)))));
    let same = w.k.add(def(pi(sort(0), pi(v(0), v(1))), lam(sort(0), lam(v(0), v(0)))));
    let opaque = w.k.add(axiom(pi(sort(0), pi(v(0), v(1)))));

    let any = [unit(0), empty(0), SEmpty(L::zero()).expr(), Squash(nat()).expr(), SEq(nat(), lit(0), lit(0)).expr(),
        pi(nat(), unit(0)), sum(unit(0), unit(0)), con(units), of(0), con(eta).app(unit(0))];
    // Two unknown values of `plain` differ, even when its field can't.
    let not = [nat(), con(w.bit), pi(unit(0), nat()), sum(unit(0), nat()), con(w.a), of(1), con(eta).app(nat()), con(plain).app(unit(0))];

    // Every shape holds the variable `i` of type `t`.
    type Shape<'a> = (&'a str, Box<dyn Fn(&Expr, u32) -> (Expr, Expr) + 'a>);
    let shapes: Vec<Shape> = vec![
        ("variable", Box::new(|t, i| (t.clone(), v(i)))),
        ("pair", Box::new(|t, i| { let s = sum(t.clone(), t.clone()); (s.clone(), pair(s, v(i), v(i))) })),
        ("pair with a type", Box::new(|t, i| { let s = sum(sort(0), v(0)); (s.clone(), pair(s, t.clone(), v(i))) })),
        ("pair with a number", Box::new(|t, i| { let s = sum(nat(), t.clone()); (s.clone(), pair(s, lit(0), v(i))) })),
        ("λ", Box::new(|t, i| (pi(nat(), t.clone()), lam(nat(), v(i + 1))))),
        ("λ of a function", Box::new(|t, i| {
            let f = pi(t.clone(), t.clone());
            (pi(f.clone(), t.clone()), lam(f, v(0).app(v(i + 1))))
        })),
        ("constructor", Box::new(|t, i| (con(plain).app(t.clone()), con(plain + 1).app(t.clone()).app(v(i))))),
        ("structure", Box::new(|t, i| (con(eta).app(t.clone()), con(eta + 1).app(t.clone()).app(v(i))))),
        ("call", Box::new(|t, i| (t.clone(), con(same).app(t.clone()).app(v(i))))),
        ("unknown call", Box::new(|t, i| (t.clone(), con(opaque).app(t.clone()).app(v(i))))),
        ("recursion", Box::new(|t, i| (t.clone(),
            ElimNat(lam(nat(), t.clone()), v(i), lam(nat(), lam(t.clone(), v(0))), con(w.n)).expr()))),
    ];
    // `λ x y: t. Refl x`, which says that a shape with `x` is one with `y`.
    let claim = |shape: &Shape, t: &Expr| {
        let ((ty, x), (_, y)) = ((shape.1)(t, 1), (shape.1)(t, 0));
        (pi(t.clone(), pi(t.clone(), id(ty.clone(), x.clone(), y))), lam(t.clone(), lam(t.clone(), refl(ty, x))))
    };
    // The same inside `forget`. The arguments are compared first, in an attempt.
    let forgotten = |shape: &Shape, t: &Expr| {
        let hide = |(ty, x): (Expr, Expr)| con(forget).app(ty).app(x);
        let (x, y) = (hide((shape.1)(t, 1)), hide((shape.1)(t, 0)));
        (pi(t.clone(), pi(t.clone(), id(nat(), x.clone(), y))), lam(t.clone(), lam(t.clone(), refl(nat(), x))))
    };
    let both = |(s, p): (Expr, Expr), (t, q): (Expr, Expr)| {
        let all = sum(s, t);
        def(all.clone(), pair(all, p, q))
    };
    for (i, shape) in shapes.iter().enumerate() {
        for (j, a) in any.iter().enumerate() {
            let (fits, name) = (claim(shape, a), format!("{} at {a:?}", shape.0));
            w.k.takes(&name, &both(fits.clone(), claim(&shapes[(i + 1) % shapes.len()], &any[(j + 1) % any.len()])));
            for b in &not {
                w.k.refuses(&name, "then where it matters", &both(fits.clone(), claim(shape, b)), Mismatch);
                w.k.refuses(&name, "first where it matters", &both(claim(shape, b), fits.clone()), Mismatch);
                // `forget` only takes small types.
                if shape.0 == "pair with a type" { continue }
                w.k.takes(&name, &both(forgotten(shape, b), fits.clone()));
                w.k.takes(&name, &both(fits.clone(), forgotten(shape, b)));
                w.k.refuses(&name, "after an attempt", &both(forgotten(shape, b), claim(shape, b)), Mismatch);
            }
        }
    }

    // Closed terms, which differ in nothing but the type that a λ takes.
    let arrow = |t: &Expr| pi(t.clone(), pi(t.clone(), t.clone()));
    let twice = |t: &Expr, body: Expr| lam(t.clone(), lam(t.clone(), body));
    let square = |t: &Expr| sum(t.clone(), t.clone());
    let held = |t: &Expr, id: u32, i| con(id + 1).app(t.clone()).app(v(i));
    type Closed<'a> = (&'a str, Box<dyn Fn(&Expr) -> [Expr; 3] + 'a>);
    let closed: Vec<Closed> = vec![
        ("which argument", Box::new(|t| [arrow(t), twice(t, v(1)), twice(t, v(0))])),
        ("which part", Box::new(|t| [pi(square(t), t.clone()), lam(square(t), Fst(v(0)).expr()), lam(square(t), Snd(v(0)).expr())])),
        ("swapped", Box::new(|t| [pi(square(t), square(t)), lam(square(t), v(0)),
            lam(square(t), pair(square(t), Snd(v(0)).expr(), Fst(v(0)).expr()))])),
        ("in a constructor", Box::new(|t| [pi(t.clone(), pi(t.clone(), con(plain).app(t.clone()))),
            twice(t, held(t, plain, 1)), twice(t, held(t, plain, 0))])),
        ("in a structure", Box::new(|t| [pi(t.clone(), pi(t.clone(), con(eta).app(t.clone()))),
            twice(t, held(t, eta, 1)), twice(t, held(t, eta, 0))])),
        ("in a pair", Box::new(|t| {
            let all = sum(arrow(t), nat());
            [all.clone(), pair(all.clone(), twice(t, v(1)), lit(0)), pair(all, twice(t, v(0)), lit(0))]
        })),
    ];
    let equal = |[t, a, b]: [Expr; 3]| (id(t.clone(), a.clone(), b), refl(t, a));
    for (name, terms) in &closed {
        for a in &any {
            for b in &not {
                w.k.takes(name, &both(equal(terms(a)), equal(terms(a))));
                w.k.refuses(name, "then where it matters", &both(equal(terms(a)), equal(terms(b))), Mismatch);
                w.k.refuses(name, "first where it matters", &both(equal(terms(b)), equal(terms(a))), Mismatch);
            }
        }
    }

    // Values inside `Squash` are never compared, and then they are.
    let eq = |t: Expr, a: Expr, b: Expr| (id(t.clone(), a.clone(), b), refl(t, a));
    let squashed = || eq(Squash(nat()).expr(), sq(1), sq(2));
    w.k.takes("Squash", &both(squashed(), eq(nat(), lit(1), lit(1))));
    w.k.refuses("Squash", "and then its value", &both(squashed(), eq(nat(), lit(1), lit(2))), Mismatch);
    let mixed = sum(Squash(nat()).expr(), nat());
    let with = |n| pair(mixed.clone(), sq(n), lit(n));
    w.k.refuses("Squash", "next to its value", &both(squashed(), eq(mixed.clone(), with(1), with(2))), Mismatch);
}
