//! Check a wire file declaration by declaration. The small kernel has no fast
//! arithmetic, so it can run out on proofs the fast one finishes. Those are
//! listed, along with everything that rests on them. Nothing here is trusted
//! to accept a proof: an unfinished one enters the kernel as an axiom.
//!
//! A proof is used by later declarations only through its statement. So the
//! statements and the definitions are checked first, in order, and then the
//! proofs, on every core. By then the kernel also knows later declarations,
//! and a proof that mentions one is refused.
use heather_k1::hash::HashSet;
use super::ms;
use heather_k1::{Decl, Env, Error, Expr, FieldDecl, wire};
use std::{fs, sync::{OnceLock, atomic::{AtomicUsize, Ordering}}, thread, time::Instant};

#[derive(Default)]
struct Report {
    entries: usize,
    axioms: usize,
    /// First slot of each declaration whose proof the kernel didn't finish.
    unfinished: Vec<u32>,
    /// Finished declarations that use an unfinished one, directly or not.
    dependent: Vec<u32>,
}

/// `fuel` applies to each declaration separately.
fn reference(decls: &[Decl], fuel: u64) -> Result<Report, (usize, Error)> {
    let mut env = Env::default();
    // Where each declaration starts, and what came of checking it.
    let mut starts = vec![];
    let mut results: Vec<OnceLock<Result<(), Error>>> = vec![];
    let mut proofs = vec![];
    // What rests on a definition that never finished, and so no longer unfolds.
    // A mismatch there may only reflect that, so it isn't reported as wrong.
    let mut stuck = HashSet::default();
    let uses = |d: &Decl, set: &HashSet<u32>| !set.is_empty() && mentions(d, |id| set.contains(&id));
    for (i, d) in decls.iter().enumerate() {
        let start = env.len() as u32;
        starts.push(start);
        results.push(OnceLock::new());
        let rests = uses(d, &stuck);
        let excused = |e: &Error| matches!(e, Error::Fuel | Error::Depth) || rests;
        let proof = matches!(d, Decl::Def { reducible: false, .. });
        let mut failed = if proof { None } else { env.add(d, fuel).err() };
        if let Decl::Def { univ_params, ty, .. } = d
            && (proof || failed.as_ref().is_some_and(excused))
        {
            // The statement is checked even where the rest never finished.
            let statement = Decl::Axiom { univ_params: *univ_params, ty: ty.clone() };
            match env.add(&statement, fuel) {
                Ok(_) if proof => proofs.push(i),
                Ok(_) => {}
                // It can't be assumed, so whatever mentions it fails too.
                Err(e) if excused(&e) => {
                    env.leave(start as usize + 1);
                    failed = Some(e);
                }
                Err(e) => {
                    env.truncate(start as usize);
                    failed = Some(e);
                }
            }
        }
        if rests || failed.is_some() {
            stuck.extend(start..env.len() as u32);
        }
        let refused = failed.is_some() && env.len() as u32 == start;
        if !proof || failed.is_some() {
            let _ = results[i].set(failed.map_or(Ok(()), Err));
        }
        // An earlier proof may still be wrong, and is then reported instead.
        if refused { break }
    }
    let next = AtomicUsize::new(0);
    let width = thread::available_parallelism().map_or(1, usize::from).min(proofs.len());
    thread::scope(|scope| {
        for _ in 0..width {
            heather_k1::nesting::spawn(scope, || {
                while let Some(&i) = proofs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let result = if mentions(&decls[i], |id| id >= starts[i]) {
                        Err(Error::Unknown(starts[i]))
                    } else {
                        env.check_decl(&decls[i], fuel).map(|_| ())
                    };
                    let _ = results[i].set(result);
                }
            });
        }
    });
    let mut r = Report { entries: env.len(), ..Report::default() };
    let mut tainted = HashSet::default();
    for (i, (d, result)) in decls.iter().zip(results).enumerate() {
        let slots = starts[i]..starts.get(i + 1).copied().unwrap_or(env.len() as u32);
        match result.into_inner().expect("every declaration was checked") {
            Ok(()) => {
                r.axioms += usize::from(matches!(d, Decl::Axiom { .. }));
                if uses(d, &tainted) {
                    r.dependent.push(slots.start);
                    tainted.extend(slots);
                }
            }
            Err(e) if slots.is_empty() || !matches!(e, Error::Fuel | Error::Depth) && !uses(d, &stuck) => {
                return Err((i, e));
            }
            Err(_) => {
                r.unfinished.push(slots.start);
                tainted.insert(slots.start);
            }
        }
    }
    Ok(r)
}

/// Whether a declaration uses a constant that `wanted` accepts.
fn mentions(d: &Decl, wanted: impl Fn(u32) -> bool) -> bool {
    let mut todo: Vec<&Expr> = vec![];
    fn fields<'a>(fs: &'a [FieldDecl], todo: &mut Vec<&'a Expr>) {
        for f in fs {
            match f {
                FieldDecl::Plain(t) => todo.push(t),
                FieldDecl::Rec { tele, indices, .. } => todo.extend(tele.iter().chain(indices)),
            }
        }
    }
    match d {
        Decl::Axiom { ty, .. } => todo.push(ty),
        Decl::Def { ty, body, .. } => todo.extend([ty, body]),
        Decl::IndBlock(b) => {
            todo.extend(&b.params);
            for m in &b.members {
                todo.extend(&m.indices);
                for c in &m.ctors {
                    fields(&c.fields, &mut todo);
                    todo.extend(&c.result_indices);
                }
            }
        }
        Decl::CoInd(b) => {
            todo.extend(b.params.iter().chain(&b.indices));
            fields(&b.fields, &mut todo);
        }
    }
    let mut seen = HashSet::default();
    let mut todo: Vec<Expr> = todo.into_iter().cloned().collect();
    while let Some(e) = todo.pop() {
        if !seen.insert(std::ptr::from_ref(&*e)) {
            continue;
        }
        if let heather_k1::Node::Const(id, _) = &*e
            && wanted(*id)
        {
            return true;
        }
        // The root declaration keeps every visited node alive.
        let _ = e.map(&mut todo, |todo, x, _| { todo.push(x.clone()); Ok(x.clone()) }, |_, l| Ok(l.clone()));
    }
    false
}

pub fn run(
    path: &str, limits: wire::Limits, arena: bool, partial: bool, json: bool, start: Instant,
) -> Result<(), String> {
    let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let failed = |e: Error, at: &str| {
        let reason = match e {
            Error::Fuel => format!("fuel exhausted (limit {})", limits.fuel),
            Error::Depth => "depth limit exceeded".into(),
            Error::Wire => "malformed wire data or size limit exceeded".into(),
            _ => format!("kernel rejected declaration: {e:?}"),
        };
        format!("{path}: replay failed{at}: {reason}")
    };
    let (entries, axioms, unfinished, dependent) = if arena {
        // Share intermediate terms during conversion too. Wave 4 otherwise exhausts default fuel.
        let (n, axioms) = k1_arena::replay_with_interning(&bytes, limits, true).map_err(|e| failed(e, ""))?;
        (n, axioms, vec![], vec![])
    } else {
        let decls = wire::decode(&bytes).map_err(|e| failed(e, ""))?;
        let r = reference(&decls, limits.fuel).map_err(|(i, e)| failed(e, &format!(" at declaration {}", i + 1)))?;
        (r.entries, r.axioms, r.unfinished, r.dependent)
    };
    if json {
        let mode = if arena { "arena" } else { "ref" };
        println!(
            r#"{{"entries":{entries},"axioms":{axioms},"elapsed_ms":{:.3},"unfinished":{unfinished:?},"dependent":{dependent:?},"mode":"{mode}"}}"#,
            ms(start)
        );
    } else {
        println!("{path}: replayed {entries} entries ({:.2} ms)", ms(start));
        if axioms > 0 {
            println!("axioms: {axioms}");
        }
        for (what, ids) in [("not independently checked (limit reached)", &unfinished),
            ("checked, but resting on those", &dependent)] {
            if !ids.is_empty() {
                let more = if ids.len() > 20 { ", ..." } else { "" };
                let ids: Vec<_> = ids.iter().take(20).map(u32::to_string).collect();
                println!("{what}: entries {}{more}", ids.join(", "));
            }
        }
    }
    if !unfinished.is_empty() && !partial {
        return Err(format!(
            "{path}: replay incomplete: {} declarations reached the limit (fuel {} each). Raise --fuel, or pass --partial to accept this",
            unfinished.len(), limits.fuel
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_k1::{LevelExpr, Node::*};

    fn def(ty: Expr, body: Expr, reducible: bool) -> Decl {
        Decl::Def { univ_params: 0, ty, body, reducible }
    }
    fn id(i: u32) -> Expr { Const(i, vec![]).expr() }
    fn lit(n: u64) -> Expr { NatLit(n).expr() }
    /// Count `n` down to zero.
    fn slow(n: u64) -> Expr {
        let nat = || Nat.expr();
        let step = Lam(nat(), Lam(nat(), Var(0).expr()).expr()).expr();
        ElimNat(Lam(nat(), nat()).expr(), lit(0), step, lit(n)).expr()
    }
    fn zero_is(e: Expr) -> (Expr, Expr) {
        (Id(Nat.expr(), lit(0), e).expr(), Refl(Nat.expr(), lit(0)).expr())
    }

    #[test]
    fn unfinished_proofs_are_listed_with_their_dependents() {
        let (ty, proof) = zero_is(slow(100_000));
        let ds = [
            def(ty.clone(), proof, false),
            def(Nat.expr(), lit(3), true),
            def(ty.clone(), id(0), false),
            def(ty, id(2), false),
        ];
        let r = reference(&ds, 10_000).unwrap();
        assert_eq!((r.unfinished, r.dependent, r.axioms), (vec![0], vec![2, 3], 0));
        let r = reference(&ds, 100_000_000).unwrap();
        assert!(r.unfinished.is_empty() && r.dependent.is_empty());
    }

    #[test]
    fn wrong_proofs_and_statements_still_fail() {
        let (ty, proof) = zero_is(slow(100_000));
        let good = def(ty, proof, false);
        let (wrong, refl) = zero_is(lit(1));
        let wrong = def(wrong, refl, false);
        // Including after an unfinished theorem that it doesn't use.
        assert_eq!(reference(&[good, wrong], 10_000).err(), Some((1, Error::Mismatch)));
        // A statement that doesn't check is never assumed.
        let sort = Sort(LevelExpr::zero()).expr();
        let bad = def(Id(sort, lit(0), slow(100_000)).expr(), lit(0), false);
        assert!(reference(&[bad], 10_000).is_err());
    }

    #[test]
    fn an_unfinished_statement_is_never_assumed() {
        let (zero, refl) = zero_is(slow(100_000));
        let slow_statement = def(Id(zero, refl.clone(), refl).expr(), lit(0), false);
        let (ty, proof) = zero_is(lit(0));
        // One declaration uses it, and one doesn't.
        let ds = [slow_statement, def(ty.clone(), id(0), false), def(ty, proof, false)];
        let r = reference(&ds, 10_000).unwrap();
        assert_eq!((r.unfinished, r.dependent, r.entries), (vec![0, 1], vec![], 3));
        assert_eq!(reference(&ds, 100_000_000).err().unwrap().0, 0);
    }

    #[test]
    fn a_proof_uses_only_what_came_before_it() {
        let (ty, proof) = zero_is(lit(0));
        // Two proofs that use each other, and one that uses itself.
        for (first, second) in [(1, 0), (0, 0)] {
            let ds = [def(ty.clone(), id(first), false), def(ty.clone(), id(second), false)];
            assert_eq!(reference(&ds, 10_000).err(), Some((0, Error::Unknown(0))));
        }
        // The first wrong proof is reported, even before a wrong statement.
        let (wrong, refl) = zero_is(lit(1));
        let nonsense = def(lit(0), lit(0), false);
        let ds = [def(ty, proof, false), def(wrong, refl, false), nonsense];
        assert_eq!(reference(&ds, 10_000).err(), Some((1, Error::Mismatch)));
        assert_eq!(reference(&ds[2..], 10_000).err().unwrap().0, 0);
    }
}
