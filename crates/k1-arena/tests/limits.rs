#![forbid(unsafe_code)]
//! Input that is too large, too deep or damaged ends in a refusal that says so.
mod build;
use build::*;
use k1::{Decl, Env, Error, Expr, Node::*, wire};
use k1_arena::Arena;

fn eq(a: Expr, b: Expr) -> (Expr, Expr) { (Id(nat(), a.clone(), b).expr(), Refl(nat(), a).expr()) }
fn big(words: Vec<u64>) -> Expr { NatBig(words).expr() }
fn rec(base: Expr, step: Expr, n: Expr) -> Expr { ElimNat(lam(nat(), nat()), base, lam(nat(), lam(nat(), step)), n).expr() }

/// Numbers may have 16,384 words. Both kernels must stay below what they
/// allow, and must not say that a result past the limit is another number.
#[test]
fn numbers_past_the_limit() {
    const MOST: usize = 1 << 14;
    let (mut small, mut db) = (Env::default(), Arena::new(true));
    let binary = |step: Expr| def(pi(nat(), pi(nat(), nat())), lam(nat(), lam(nat(), step)));
    let add = |a: Expr, b: Expr| rec(a, succ(v(0)), b);
    for d in [
        // mul (Succ n) y = y + mul n y, and pow a (Succ n) = mul a (pow a n).
        binary(rec(lit(0), rec(v(0), succ(v(0)), v(2)), v(1))),
        binary(rec(lit(1), con(0).apps([v(3), v(0)]), v(0))),
    ] {
        small.add(&d, GAS).unwrap();
        insert(&mut db, &d, GAS).unwrap();
    }
    let (mul, pow) = (|a, b| con(0).apps([a, b]), |a, b| con(1).apps([a, b]));
    let two_to = |bits: usize| { let mut n = vec![0; bits / 64 + 1]; n[bits / 64] = 1 << (bits % 64); n };
    let full = vec![u64::MAX; MOST];
    let less = { let mut n = full.clone(); n[0] -= 1; n };
    let gas = 1 << 30;
    let fast = |(ty, proof): (Expr, Expr)| insert(&mut db.copy(), &theorem(ty, proof), gas).map(|_| ());
    assert_eq!(fast(eq(mul(lit(1 << 40), lit(1 << 40)), big(two_to(80)))), Ok(()), "mul has no shortcut");
    // Two numbers that are compared, added or multiplied have at most 16,385
    // words together, so these are the largest to compare with each other.
    let half = 64 * (MOST / 2) - 1;
    assert_eq!(fast(eq(pow(lit(2), lit(half as u64)), big(two_to(half)))), Ok(()));
    assert_eq!(fast(eq(pow(lit(2), lit(half as u64)), big(two_to(half - 1)))), Err(Error::Mismatch));
    assert_eq!(fast(eq(pow(lit(2), lit(half as u64 + 65)), big(two_to(half + 65)))), Err(Error::Overflow));
    assert_eq!(fast(eq(add(big(less), lit(1)), big(full.clone()))), Ok(()));
    for (name, x) in [
        ("one more", succ(big(full.clone()))),
        ("a sum", add(big(full.clone()), lit(1))),
        ("a product", mul(big(full.clone()), lit(2))),
        ("a large product", mul(big(full.clone()), big(full.clone()))),
        ("a power", pow(lit(2), lit(64 * MOST as u64))),
        ("a far larger power", pow(lit(3), lit(u64::MAX))),
        ("a power with a large exponent", pow(lit(2), big(vec![0, 1]))),
    ] {
        for other in [lit(0), big(full.clone())] {
            let r = fast(eq(x.clone(), other.clone()));
            assert!(matches!(r, Err(Error::Overflow | Error::Fuel | Error::Mismatch)), "{name}: {r:?}");
            let (ty, proof) = eq(x.clone(), other);
            let r = small.check_decl(&theorem(ty, proof), GAS).map(|_| ());
            assert!(matches!(r, Err(Error::Overflow | Error::Fuel | Error::Mismatch | Error::Depth)), "small, {name}: {r:?}");
        }
        // The same term on both sides is equal, however large it is.
        let r = fast(eq(x.clone(), x));
        assert!(matches!(r, Ok(()) | Err(Error::Overflow)), "{name}: {r:?}");
    }
    assert!(matches!(fast(eq(big(vec![1; MOST + 1]), lit(0))), Err(Error::Overflow | Error::Mismatch)));
}

/// More parameters, indices or fields than terms may nest.
#[test]
fn wide_blocks() {
    use k1::{CtorDecl, FieldDecl::Plain, IndBlock, IndDecl, LevelExpr as L};
    for (n, good) in [(20, true), (400, false), (70_000, false)] {
        let many = || vec![nat(); n];
        let of = |params, indices, fields: Vec<_>| Decl::IndBlock(IndBlock { eta: false, univ_params: 0, params,
            members: vec![IndDecl { indices, sort: L::zero(), ctors: vec![CtorDecl { fields, result_indices: vec![] }] }] });
        let mut co = k1::CoIndDecl { univ_params: 0, params: many(), indices: vec![], sort: L::zero(), fields: vec![] };
        let mut all = vec![of(many(), vec![], vec![]), of(vec![], vec![], many().into_iter().map(Plain).collect()), Decl::CoInd(co.clone())];
        (co.params, co.fields) = (vec![], many().into_iter().map(Plain).collect());
        all.push(Decl::CoInd(co));
        if !good { all.push(of(vec![], many(), vec![])); }
        for (i, d) in all.iter().enumerate() {
            let small = Env::default().add(d, GAS).map(|r| r.len());
            let fast = insert(&mut Arena::new(true), d, GAS).map(|r| r.len());
            assert_eq!([small.is_ok(), fast.is_ok()], [good; 2], "{i}, {n} wide: {small:?} and {fast:?}");
            if !good { assert!(limited(&small) && limited(&fast), "{i}, {n} wide: {small:?} and {fast:?}"); }
        }
    }
}

/// `decode_local` reads one simple declaration from a module, and nothing else.
#[test]
fn damaged_local_declarations() {
    let decode = |bytes: &[u8]| Arena::new(false).decode_local(bytes, &mut Ok).map(|(params, _)| params);
    let one = wire::encode(&[theorem(nat(), lit(3))]).unwrap();
    assert_eq!(decode(&one), Ok(0));
    for (why, bytes) in [
        ("no declaration", wire::encode(&[]).unwrap()),
        ("two of them", wire::encode(&[axiom(nat()), axiom(nat())]).unwrap()),
        ("a type", wire::encode(&[bits()]).unwrap()),
        ("something after it", [&one[..], &[0]].concat()),
        ("neither a definition nor a theorem", { let mut b = one.clone(); *b.last_mut().unwrap() = 2; b }),
        ("nothing", vec![]),
    ] { assert_eq!(decode(&bytes), Err(Error::Wire), "{why}"); }
    for end in 0..one.len() { assert_eq!(decode(&one[..end]), Err(Error::Wire), "the first {end} bytes"); }
    // The caller says which declaration an ID means, and may refuse.
    let bytes = wire::encode(&[axiom(con(7))]).unwrap();
    let r = Arena::new(false).decode_local(&bytes, &mut |id| Err(Error::Unknown(id)));
    assert_eq!(r.map(|_| ()), Err(Error::Unknown(7)));
}

/// Neither kernel writes or reads terms that are nested too deep.
#[test]
fn files_nested_too_deep() {
    let nested = |n| (0..n).fold(nat(), |x, _| Squash(x).expr());
    assert!(wire::encode(&[axiom(nested(150))]).is_ok());
    assert_eq!(wire::encode(&[axiom(nested(300))]), Err(Error::Depth));
    // A chain of nodes that no declaration refers to.
    for (n, good) in [(150, true), (200, false)] {
        let mut bytes = b"K1\0\x02".to_vec();
        bytes.extend((n as u32).to_le_bytes());
        bytes.push(25);
        for i in 0..n as u32 - 1 { bytes.push(21); bytes.extend(i.to_le_bytes()); }
        bytes.extend(wire::encode(&[axiom(nat())]).unwrap().split_off(9));
        let small = wire::replay(&bytes, wire::Limits::default()).map(|_| ());
        let fast = k1_arena::replay_with_interning(&bytes, wire::Limits::default(), true).map(|_| ());
        let want = if good { Ok(()) } else { Err(Error::Wire) };
        assert_eq!([small, fast], [want, if good { Ok(()) } else { Err(Error::Wire) }], "{n} nodes");
    }
}

/// Leading zeros and small numbers written as large ones.
#[test]
fn large_numbers_have_one_spelling() {
    for words in [vec![], vec![0], vec![7], vec![7, 0], vec![0, 0], vec![0, 1, 0]] {
        for d in [def(nat(), big(words.clone())), theorem(nat(), succ(big(words.clone())))] {
            assert!(matches!(Env::default().add(&d, GAS), Err(Error::Expected(_))), "{words:?}");
            assert_eq!(insert(&mut Arena::new(true), &d, GAS), Err(Error::Wire), "{words:?}");
        }
    }
}

/// A recursion that needs its own answer first, 2^40 times.
#[test]
fn recursion_too_deep() {
    let known = |x: Expr| rec(lit(1), lit(1), x);
    let (ty, proof) = eq(rec(lit(0), known(v(0)), lit(1 << 40)), lit(1));
    let d = theorem(ty, proof);
    assert_eq!(insert(&mut Arena::new(true), &d, 1 << 34), Err(Error::Depth));
    assert_eq!(Env::default().add(&d, 1 << 34).err(), Some(Error::Depth));
}

/// A loop that never ends, and keeps something new in every round.
#[test]
#[ignore = "fills 2 GB"]
fn memory_runs_out() {
    let arrow = || pi(nat(), nat());
    let next = rec(lit(1), lit(1), v(0));
    let step = lam(nat(), lam(arrow(), lam(nat(), v(1).app(next))));
    let rounds = ElimNat(lam(nat(), arrow()), lam(nat(), v(0)), step, lit(1 << 40)).expr().app(lit(0));
    let (ty, proof) = eq(rounds, lit(1));
    assert_eq!(insert(&mut Arena::new(true), &theorem(ty, proof), 1 << 34), Err(Error::Overflow));
}

/// Two calls are compared by their arguments first, with a share of the steps.
/// When those run out, the answer is still open: it must not become a yes, and
/// comparing them in full can still find one.
#[test]
fn an_attempt_that_runs_out_decides_nothing() {
    let mut db = Arena::new(true);
    let mut small = Env::default();
    for d in [def(pi(nat(), nat()), lam(nat(), v(0))), def(pi(nat(), nat()), lam(nat(), lit(7)))] {
        insert(&mut db, &d, GAS).unwrap();
        small.add(&d, GAS).unwrap();
    }
    // `out`, after counting down from `n` and looking at every answer.
    let slow = |n: u64, out: u64| rec(lit(0), rec(lit(out), lit(out), v(0)), lit(n));
    let mut most = 0;
    for gas in (1..60).map(|k| k * 5_000) {
        let claim = |f: u32, a: Expr, b: Expr| {
            let (ty, proof) = eq(con(f).app(a), con(f).app(b));
            insert(&mut db.copy(), &theorem(ty, proof), gas).map(|_| ())
        };
        // The first ignores what it isn't asked for, the second never holds.
        let (id, constant) = (0, 1);
        let same = claim(id, slow(1000, 1), slow(1001, 1));
        assert!(matches!(same, Ok(()) | Err(Error::Fuel)), "{gas}: {same:?}");
        assert!(matches!(claim(constant, slow(1000, 1), slow(1000, 2)), Ok(()) | Err(Error::Fuel)), "{gas}");
        let other = claim(id, slow(1000, 1), slow(1000, 2));
        assert!(matches!(other, Err(Error::Mismatch | Error::Fuel)), "{gas}: {other:?}");
        most += usize::from(other == Err(Error::Mismatch));
    }
    assert!(most > 10, "{most}");
}

/// A term of another arena, by its ID, is refused where it is outside this one.
#[test]
fn terms_of_another_arena() {
    use k1_arena::check::{CoIndDecl, CtorDecl, FieldDecl::{self, Plain, Rec}, IndBlock, IndDecl};
    use k1::LevelExpr as L;
    let mut other = Arena::new(false);
    for i in 0..100 { other.literal(i).unwrap(); }
    let bad = other.literal(100).unwrap();
    let ind = |params, indices, fields: Vec<FieldDecl>, result_indices| IndBlock { eta: false, univ_params: 0, params,
        members: vec![IndDecl { indices, sort: L::zero(), ctors: vec![CtorDecl { fields, result_indices }] }] };
    let co = |params, indices, fields| CoIndDecl { univ_params: 0, params, indices, sort: L::zero(), fields };
    let within = |tele, indices| Rec { member: 0, tele, indices };
    let db = Arena::new(true);
    for (i, b) in [ind(vec![bad], vec![], vec![], vec![]), ind(vec![], vec![bad], vec![], vec![]), ind(vec![], vec![], vec![Plain(bad)], vec![]),
        ind(vec![], vec![], vec![within(vec![bad], vec![])], vec![]), ind(vec![], vec![], vec![within(vec![], vec![bad])], vec![]),
        ind(vec![], vec![], vec![], vec![bad])].iter().enumerate() {
        assert_eq!(db.copy().add_ind(b, GAS), Err(Error::InvalidBlock), "{i}");
    }
    for (i, b) in [co(vec![bad], vec![], vec![]), co(vec![], vec![bad], vec![]), co(vec![], vec![], vec![Plain(bad)]),
        co(vec![], vec![], vec![within(vec![bad], vec![])]), co(vec![], vec![], vec![within(vec![], vec![bad])])].iter().enumerate() {
        assert_eq!(db.copy().add_coind(b, GAS), Err(Error::InvalidBlock), "{i}");
    }
    assert_eq!(db.copy().whnf(0, bad, GAS), Err(Error::InvalidBlock));
    let mut mine = db.copy();
    let zero = mine.literal(0).unwrap();
    assert_eq!(mine.whnf_in(0, &[bad], zero, GAS), Err(Error::InvalidBlock));
    assert_eq!(mine.whnf_in(0, &[zero], zero, GAS), Err(Error::Mismatch));
    assert_eq!(mine.def_eq(0, zero, bad, GAS), Err(Error::InvalidBlock));
}

/// Each value is used below a binder of its own and beside it, as in
/// `let u = t + 1; t := u + t`. Its type is worked out once at each depth, and
/// not once for each way there.
#[test]
fn values_used_below_binders() {
    let steps = |n: usize| {
        // The value below `i` more binders, for each `i` that is needed.
        let mut t: Vec<_> = (0..=n as u32).map(v).collect();
        for _ in 0..n {
            t = t.windows(2).map(|t| App(lam(nat(), succ(t[1].clone())), succ(t[0].clone())).expr()).collect();
        }
        let mut db = Arena::new(true);
        insert(&mut db, &def(pi(nat(), nat()), lam(nat(), t.remove(0))), GAS).unwrap();
        db.steps
    };
    let (half, full) = (steps(20), steps(40));
    assert!(full < 5 * half, "{half} steps, and {full} for twice as many");
}

/// A call that costs a lot, below variables that it doesn't mention: `λ c. sum of (λ i. slow(c))(i)`
/// for each `i` below `n`. It is computed once, and not for each `i`.
#[test]
fn a_call_below_variables_that_it_does_not_mention() {
    let steps = |n: u64| {
        let mut db = Arena::new(true);
        let slow = lam(nat(), rec(v(0), v(0), lit(1000)));
        let look = lam(nat(), rec(lit(0), lit(0), con(0).app(v(1))));
        for d in [def(pi(nat(), nat()), slow), def(pi(nat(), nat()), lam(nat(), rec(lit(0), v(0), v(0))))] { insert(&mut db, &d, GAS).unwrap(); }
        let sum = (0..n).fold(lit(0), |sum, i| rec(sum, v(0), look.clone().app(lit(i))));
        let (l, r) = (lam(nat(), sum).app(lit(3)), lit(0));
        insert(&mut db, &theorem(eq(l.clone(), r.clone()).0, eq(l, r).1), GAS).unwrap();
        db.steps
    };
    let (few, many) = (steps(5), steps(50));
    assert!(many < 2 * few, "{few} steps, and {many} for ten times as many");
}
