//! Termination measures inferred, not written (issues/measure-inference.md,
//! docs/language/recursion/termination-measures-design.md §8).
//!
//! A `fn` or `theorem` whose recursion neither the structural lowering nor
//! recursion at the top accepts is tried, before its refusal is reported, as
//! if it had been declared `decreases m` for each `m` this module proposes,
//! in order; the first that elaborates is the declaration. Nothing here is
//! trusted: a candidate is only a guess, which the `decreases` route checks
//! obligation by obligation and the kernel re-checks, so a wrong guess is a
//! refused attempt and never a wrong function. Every measure that checks
//! defines the same function (each call terminates under it), so which one
//! wins changes how the function unfolds, not what it computes.
//!
//! The candidates are what a `decreases` clause in the library usually says,
//! read off the explicit parameters' written types: a `Nat` parameter itself,
//! a `List`'s `len()`, a word's `toNat()`; then the distance between two of
//! the same kind (`n - i`, `(n - i).toNat()`: a loop counting up to a bound);
//! then the sum of two (`xs.len() + ys.len()`: `merge`); then two of them
//! lexicographically, both ways round (`(m, n)`: Ackermann).

use heather_syntax::{Decl, Expr, Span, Ty, TyKind};

use crate::R;

/// At most this many candidates are tried: each failed one is a whole
/// declaration elaborated and rolled back, on a path that would otherwise
/// have been a refusal.
pub(crate) const MAX_CANDIDATES: usize = 24;

/// What an explicit parameter is measured by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Nat,
    List,
    Word,
}

fn kind_of(ty: &Ty) -> Option<Kind> {
    match &ty.kind {
        TyKind::Nat => Some(Kind::Nat),
        TyKind::Named { name, .. } if name.rsplit("::").next() == Some("List") => Some(Kind::List),
        _ if crate::loops::is_word_ty(ty) => Some(Kind::Word),
        _ => None,
    }
}

/// The candidate measures for `decl`, as source text, most likely first.
pub(crate) fn candidates(decl: &Decl) -> Vec<String> {
    let params: Vec<(&str, Kind)> = decl
        .params
        .iter()
        .filter(|p| !p.implicit)
        .filter_map(|p| kind_of(&p.ty).map(|k| (p.name.as_str(), k)))
        .collect();
    let single = |(name, kind): (&str, Kind)| match kind {
        Kind::Nat => name.to_string(),
        Kind::List => format!("{name}.len()"),
        Kind::Word => format!("{name}.toNat()"),
    };
    let mut out: Vec<String> = params.iter().map(|&p| single(p)).collect();
    let mut pairs = Vec::new();
    for (i, &a) in params.iter().enumerate() {
        for &b in &params[i + 1..] {
            pairs.push((a, b));
        }
    }
    for &((a, ka), (b, kb)) in &pairs {
        match (ka, kb) {
            (Kind::Nat, Kind::Nat) => {
                out.push(format!("{b} - {a}"));
                out.push(format!("{a} - {b}"));
            }
            (Kind::Word, Kind::Word) => {
                out.push(format!("({b} - {a}).toNat()"));
                out.push(format!("({a} - {b}).toNat()"));
            }
            _ => {}
        }
    }
    for &(a, b) in &pairs {
        out.push(format!("{} + {}", single(a), single(b)));
    }
    // Lexicographic pairs, both ways round (§9): Ackermann's `(m, n)`.
    for &(a, b) in &pairs {
        out.push(format!("({}, {})", single(a), single(b)));
        out.push(format!("({}, {})", single(b), single(a)));
    }
    out.truncate(MAX_CANDIDATES);
    out
}

/// `text` parsed as an expression, every node placed at `span`, so a
/// refusal raised at the measure points at the declaration.
pub(crate) fn parse(text: &str, span: Span) -> R<Expr> {
    let source = format!("fn generated() -> Nat {{ {text} }}");
    let mut file = heather_syntax::parse_file(&source).map_err(|e| crate::ElabError::Elab { msg: e.msg, span })?;
    let Some(heather_syntax::Item::Decl(d)) = file.items.pop() else {
        return crate::err("internal: a candidate measure parsed as no expression", span);
    };
    let mut e = *d.body.result;
    crate::alpha::walk_expr_mut(&mut e, &mut |node| {
        node.span = span;
        false
    });
    Ok(e)
}

/// What a refused attempt at `measure` says, in one line: the obligation
/// that was not proved, where the refusal names one.
pub(crate) fn why_refused(measure: &str, msg: &str) -> String {
    let unproved = msg
        .split_once("and `")
        .and_then(|(_, rest)| rest.split_once("` was not proved"))
        .map(|(obligation, _)| obligation);
    match unproved {
        Some(obligation) => format!("`{measure}` (`{obligation}` was not proved)"),
        None => {
            let first = msg.lines().next().unwrap_or("");
            let short: String = first.chars().take(120).collect();
            let more = if short.len() < first.len() { "…" } else { "" };
            format!("`{measure}` ({short}{more})")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn decl(src: &str) -> Decl {
        let mut file = heather_syntax::parse_file(src).unwrap();
        match file.items.pop() {
            Some(heather_syntax::Item::Decl(d)) => d,
            _ => panic!("no declaration"),
        }
    }

    #[test]
    fn singles_then_distances_then_sums() {
        let d = decl("fn f(i: Nat, n: Nat, xs: List<Nat>, b: Bool) -> Nat { 0 }");
        assert_eq!(
            candidates(&d),
            [
                "i", "n", "xs.len()", "n - i", "i - n", "i + n", "i + xs.len()", "n + xs.len()",
                "(i, n)", "(n, i)", "(i, xs.len())", "(xs.len(), i)", "(n, xs.len())", "(xs.len(), n)",
            ]
        );
    }

    #[test]
    fn words_are_measured_by_to_nat() {
        let d = decl("fn f(n, i: BitVec(64)) -> Nat { 0 }");
        assert_eq!(
            candidates(&d),
            [
                "n.toNat()", "i.toNat()", "(i - n).toNat()", "(n - i).toNat()", "n.toNat() + i.toNat()",
                "(n.toNat(), i.toNat())", "(i.toNat(), n.toNat())",
            ]
        );
    }

    #[test]
    fn implicit_and_unmeasured_parameters_propose_nothing() {
        assert!(candidates(&decl("fn f<A>(x: A, b: Bool) -> Nat { 0 }")).is_empty());
    }

    #[test]
    fn candidates_parse() {
        let d = decl("fn f(i: Nat, n: Nat, xs: List<Nat>, w: u64) -> Nat { 0 }");
        for c in candidates(&d) {
            parse(&c, d.span).unwrap_or_else(|e| panic!("{c}: {e}"));
        }
    }
}
