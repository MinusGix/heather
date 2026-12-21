//! Check a wire file declaration by declaration. The small kernel has no fast
//! arithmetic, so it can run out on proofs the fast one finishes. Those are
//! listed, along with everything that rests on them. Nothing here is trusted
//! to accept a proof: an unfinished one enters the kernel as an axiom.
use heather_k1::hash::HashSet;
use super::ms;
use heather_k1::{Decl, Env, Error, Expr, FieldDecl, Kind, wire};
use std::{fs, time::Instant};

#[derive(Default)]
struct Report {
    env: Env,
    axioms: usize,
    /// First slot of each declaration whose proof the kernel didn't finish.
    unfinished: Vec<u32>,
    /// Finished declarations that use an unfinished one, directly or not.
    dependent: Vec<u32>,
}

/// `fuel` applies to each declaration separately.
fn reference(decls: &[Decl], fuel: u64) -> Result<Report, (usize, Error)> {
    let mut r = Report::default();
    let mut tainted = HashSet::default();
    // A definition that never finished no longer unfolds. A later mismatch
    // may only reflect that, so it isn't reported as a wrong proof.
    let mut stuck = HashSet::default();
    for (i, d) in decls.iter().enumerate() {
        let start = r.env.len() as u32;
        let uses = |set: &HashSet<u32>| !set.is_empty() && mentions(d, set);
        let mut finished = true;
        if let Err(e) = r.env.add(d, fuel) {
            let Decl::Def { univ_params, ty, reducible, .. } = d else { return Err((i, e)) };
            if !matches!(e, Error::Fuel | Error::Depth) && !uses(&stuck) {
                return Err((i, e));
            }
            // Still check the statement itself. Report the original failure.
            let assumed = Decl::Axiom { univ_params: *univ_params, ty: ty.clone() };
            r.env.add(&assumed, fuel).map_err(|_| (i, e))?;
            finished = false;
            if *reducible {
                stuck.insert(start);
            }
        }
        let slots = start..r.env.len() as u32;
        r.axioms += usize::from(matches!(d, Decl::Axiom { .. }));
        if !finished {
            r.unfinished.push(start);
            tainted.insert(start);
        } else if uses(&tainted) {
            r.dependent.push(start);
            tainted.extend(slots.clone());
        }
        if finished && uses(&stuck) {
            stuck.extend(slots);
        }
    }
    Ok(r)
}

fn mentions(d: &Decl, ids: &HashSet<u32>) -> bool {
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
            && ids.contains(id)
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
        debug_assert_eq!(count_axioms(&r.env), r.axioms + r.unfinished.len());
        (r.env.len(), r.axioms, r.unfinished, r.dependent)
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

fn count_axioms(env: &Env) -> usize {
    (0..env.len() as u32)
        .filter(|&id| matches!(env.decl(id).unwrap().kind, Kind::Axiom))
        .count()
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
}
