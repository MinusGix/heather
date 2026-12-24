//! Which variables a term mentions, and what the kernel remembers by them.
use super::*;
use std::collections::BTreeSet;

/// The variables that a term mentions, found by looking at all of it.
fn free(db: &Arena, e: E, depth: u32, found: &mut BTreeSet<u32>) {
    let n = db.node(e);
    if n.tag == Var && n.operands[0] >= depth { found.insert(n.operands[0] - depth); }
    for (i, x) in n.children().enumerate() { free(db, x, depth + n.tag.binds(i), found); }
}

/// Terms made at random from these variables. `check` gets each, with those that
/// are in it, once the kernel was asked for the innermost one.
fn random_terms(vars: &[u32], mut check: impl FnMut(&Checker, E, u32, BTreeSet<u32>)) {
    let mut db = Arena::new(true);
    let mut seed = 1u64;
    let mut next = |n: usize| { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (seed >> 33) as usize % n };
    let mut terms: Vec<_> = vars.iter().map(|&i| db.var(i).unwrap()).collect();
    let formers: Vec<_> = Tag::ALL.iter().copied().filter(|t| t.arity() > 0).collect();
    for _ in 0..4000 {
        let tag = [Lam, App, Pi, formers[next(formers.len())]][next(4)];
        // Mostly small ones, so that they don't all mention everything.
        let among = if next(3) == 0 { terms.len() } else { terms.len().min(30) };
        let xs: Vec<_> = (0..tag.arity()).map(|_| terms[next(among)]).collect();
        terms.push(db.make(tag, &xs).unwrap());
    }
    db.transaction(0, 1_000_000, |c| {
        // The large ones come first, so that they ask for their parts.
        for &e in terms.iter().rev().filter(|&&e| c.db.node(e).loose_bvars > 0).collect::<Vec<_>>() {
            let mut found = BTreeSet::new();
            free(c.db, e, 0, &mut found);
            let innermost = c.innermost(e)?;
            check(c, e, innermost, found);
        }
        Ok(())
    }).unwrap();
}

fn mentions(c: &Checker, e: E, i: u32) -> bool { c.mentioned(e, i / 64) >> (i % 64) & 1 == 1 }

#[test]
fn every_term_knows_its_variables() {
    let mut far = 0;
    // On both sides of a word, and of two.
    random_terms(&[0, 1, 2, 62, 63, 64, 65, 126, 127, 128, 129, 700], |c, e, innermost, found| {
        assert_eq!((0..c.db.node(e).loose_bvars).filter(|&i| mentions(c, e, i)).collect::<BTreeSet<_>>(), found);
        assert_eq!(innermost, *found.first().unwrap());
        far += usize::from(innermost > 63);
    });
    assert!(far > 20, "{far}");
}

/// If a term reaches out too far, it may say too many, but never too few.
#[test]
fn a_term_never_forgets_a_variable() {
    random_terms(&[0, 1, 5, 63, 64, 1022, 1023, 1024, 1025, 5000, u32::MAX - 1], |c, e, innermost, found| {
        assert!(innermost <= *found.first().unwrap());
        assert!(found.iter().all(|&i| mentions(c, e, i)));
    });
}

/// `λ z. (λ p. p.fst, λ q. q.fst)`: `p` and `q` have different types, and the two
/// bodies are one term. If the kernel thinks that it doesn't mention them, its type
/// is wrong in the second. That is refused here by luck, and noticed with doubts.
fn two_pairs(mistaken: bool, doubting: bool) -> Result<()> {
    let mut db = Arena::new(true);
    let level = db.intern_level(&L::zero())?;
    let (nat, unit, x) = (db.make(Nat, &[])?, db.at_level(Unit, level)?, db.var(0)?);
    let fst = db.make(Fst, &[x])?;
    let [first, second] = [nat, unit].map(|a| {
        let both = db.make(Sigma, &[a, nat]).unwrap();
        [db.make(Pi, &[both, a]).unwrap(), db.make(Lam, &[both, fst]).unwrap()]
    });
    let ty = db.make(Sigma, &[first[0], second[0]])?;
    let pair = db.make(Pair, &[ty, first[1], second[1]])?;
    let (ty, f) = (db.make(Pi, &[nat, ty])?, db.make(Lam, &[nat, pair])?);
    if doubting { db.doubts = Some(0); }
    db.transaction(0, 100_000, |c| {
        if mistaken { c.vm.mentions.insert(fst, 2); }
        c.check(f, ty)
    })
}

#[test]
fn a_type_belongs_to_its_variables() {
    assert_eq!(two_pairs(false, false), Ok(()));
    assert_eq!(two_pairs(false, true), Ok(()));
    assert_eq!(two_pairs(true, false), Err(Error::Mismatch));
}

#[test]
#[should_panic(expected = "a remembered type is another one here")]
fn a_wrong_memory_is_noticed() { let _ = two_pairs(true, true); }
