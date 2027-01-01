//! Long carry chains learn many clauses by following the same hints.
//! Read the hints backwards as binary resolutions, sharing equal clauses,
//! then turn the live part back into ordinary propagation steps. This is
//! only a smaller input to the same checker in `bv/clause.hthr`.
use super::{Learned, Literal, Refutation};
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Copy)]
struct Resolution {
    hint: usize,
    pivot: Literal,
    rest: usize,
}

fn opposite(l: Literal) -> Literal { Literal { yes: !l.yes, ..l } }

// Both inputs are sorted, without repeated variables. Remove the pivot
// on each side. If the result is tautological, keep the original proof.
fn resolve(a: &[Literal], b: &[Literal], pivot: Literal) -> Option<Vec<Literal>> {
    let mut out = Vec::with_capacity(a.len() + b.len() - 2);
    let mut a = a.iter().copied().filter(|&l| l != pivot).peekable();
    let mut b = b.iter().copied().filter(|&l| l != opposite(pivot)).peekable();
    while let (Some(x), Some(y)) = (a.peek(), b.peek()) {
        match x.var.cmp(&y.var) {
            std::cmp::Ordering::Less => out.push(a.next()?),
            std::cmp::Ordering::Greater => out.push(b.next()?),
            std::cmp::Ordering::Equal if x == y => { out.push(a.next()?); b.next(); }
            _ => return None,
        }
    }
    out.extend(a);
    out.extend(b);
    Some(out)
}

pub(super) fn shorten(proof: &Refutation, given: &[Vec<Literal>]) -> Option<Refutation> {
    // Storing every intermediate result can take quadratic space for a
    // long chain of wide clauses. Bound the extra work and storage.
    let hints = proof.learned.iter().map(|s| s.hints.len()).sum::<usize>();
    if proof.learned.len() < 2 || given.len() + hints > 1_000_000 { return None }
    let mut budget = 32_000_000usize;
    let mut clauses: Vec<Rc<[Literal]>> = given.iter().map(|c| Rc::from(c.as_slice())).collect();
    let mut index: HashMap<_, _> = clauses.iter().cloned().zip(0..).collect();
    let mut resolutions = Vec::new();
    let mut known: Vec<_> = (0..given.len()).collect();
    for step in &proof.learned {
        let mut rest = known[step.last];
        for &(c, pivot) in step.hints.iter().rev() {
            let hint = known[c];
            let (a, b) = (&clauses[hint], &clauses[rest]);
            budget = budget.checked_sub(a.len() + b.len())?;
            // An earlier step can now give a stronger clause. If either
            // side no longer needs the pivot, that side alone suffices.
            if b.binary_search(&opposite(pivot)).is_err() { continue }
            if a.binary_search(&pivot).is_err() { rest = hint; continue }
            let result = resolve(a, b, pivot)?;
            if let Some(&id) = index.get(result.as_slice()) {
                rest = id;
            } else {
                let clause = Rc::from(result);
                resolutions.push(Resolution { hint, pivot, rest });
                rest = clauses.len();
                index.insert(Rc::clone(&clause), rest);
                clauses.push(clause);
            }
        }
        known.push(rest);
    }
    let root = *known.last()?;
    if root < given.len() || !clauses[root].is_empty() { return None }
    drop(index);

    // Count edges from reachable nodes only. Each resolution becomes
    // exactly one hint. Prefer following a single-use parent as the rest
    // of the step so that we needn't store it as a separate clause.
    let n = given.len();
    let mut uses = vec![0usize; clauses.len()];
    uses[root] = 1;
    let mut keep = vec![false; clauses.len()];
    keep[root] = true;
    for i in (n..=root).rev() {
        if uses[i] == 0 { continue }
        let r = resolutions[i - n];
        uses[r.hint] += 1;
        uses[r.rest] += 1;
    }
    for (i, r) in resolutions.iter_mut().enumerate() {
        if uses[n + i] == 0 { continue }
        if (r.rest < n || uses[r.rest] > 1) && r.hint >= n && uses[r.hint] == 1 {
            std::mem::swap(&mut r.hint, &mut r.rest);
            r.pivot = opposite(r.pivot);
        }
        keep[r.hint] = true;
        if uses[r.rest] > 1 { keep[r.rest] = true }
    }
    let mut out = Refutation { given: vec![], learned: vec![] };
    let mut place = vec![usize::MAX; clauses.len()];
    for (i, g) in proof.given.iter().enumerate() {
        if uses[i] > 0 {
            place[i] = out.given.len();
            out.given.push(g.clone());
        }
    }
    let mut left = hints + proof.learned.len();
    for i in n..=root {
        if !keep[i] { continue }
        let mut hints = vec![];
        let mut last = i;
        loop {
            let r = resolutions[last - n];
            hints.push((place[r.hint], r.pivot));
            last = r.rest;
            if last < n || keep[last] { break }
        }
        left = left.checked_sub(hints.len() + 1)?;
        place[i] = out.given.len() + out.learned.len();
        out.learned.push(Learned { clause: clauses[i].to_vec(), hints, last: place[last] });
    }
    (left > 0).then_some(out)
}
