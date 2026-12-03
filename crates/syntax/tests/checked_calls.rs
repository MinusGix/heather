//! The checked call `f?(args)` / `x.m?(args)`: a `?` written tight against
//! both its callee and its `(`. It is a marker around the call the elaborator
//! expands (`Option::checked`), distinct from postfix propagation `e?`, which
//! it composes with.

use heather_syntax::fmt::format_source;
use heather_syntax::{parse_file, Expr, ExprKind, CHECKED};

fn body(src: &str) -> Expr {
    *parse_file(src).unwrap_or_else(|e| panic!("{src}: {e:?}")).items[0].clone().into_decl().body.result
}

fn checked_inner(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::App { head, args, .. } if matches!(&head.kind, ExprKind::Var(n) if n == CHECKED) && args.len() == 1 => {
            Some(&args[0])
        }
        _ => None,
    }
}

fn mentions_checked(e: &Expr) -> bool { format!("{e:?}").contains("checked-call") }

#[test]
fn plain_checked_call_wraps_the_call() {
    let e = body("fn f(a, b: Nat) -> Option<Nat> { safe_div?(a, b) }");
    let inner = checked_inner(&e).expect("a checked-call marker");
    let ExprKind::App { head, args, named, .. } = &inner.kind else { panic!("{inner:?}") };
    assert!(matches!(&head.kind, ExprKind::Var(n) if n == "safe_div"));
    assert_eq!(args.len(), 2);
    assert!(named.is_empty());
}

#[test]
fn method_checked_call_wraps_the_member_call() {
    let e = body("fn f(xs: List<Nat>, i: Nat) -> Option<Nat> { xs.at?(i) }");
    let inner = checked_inner(&e).expect("a checked-call marker");
    let ExprKind::Dot { name, args, .. } = &inner.kind else { panic!("{inner:?}") };
    assert_eq!(name, "at");
    assert_eq!(args.as_ref().map(Vec::len), Some(1));
}

#[test]
fn checked_calls_take_named_and_type_arguments() {
    let e = body("fn f(xs: List<Nat>, i: Nat) -> Option<Nat> { List::at?(xs, i, h := p) }");
    let inner = checked_inner(&e).expect("a checked-call marker");
    let ExprKind::App { named, .. } = &inner.kind else { panic!("{inner:?}") };
    assert_eq!(named.len(), 1);
    let e = body("fn f(x: Nat) -> Option<Nat> { g<Nat>?(x) }");
    assert!(checked_inner(&e).is_some(), "{e:?}");
}

#[test]
fn composes_with_postfix_propagation() {
    // The outer `?` propagates the `Option` the checked call returns; in a
    // function returning an `Option` it is `Option::and_then`/`map`.
    let e = body("fn f(xs: List<Nat>, i: Nat) -> Option<Nat> { let v = xs.at?(i)?; Some(v) }");
    let shown = format!("{e:?}");
    assert!(shown.contains("checked-call"), "{shown}");
    assert!(shown.contains("Option::"), "{shown}");
    assert!(!shown.contains("result::"), "{shown}");
    assert!(!shown.contains("result-propagate"), "{shown}");
    // In a function returning a `Result` it stays `Result` propagation.
    let e = body("fn f(xs: List<Nat>, i: Nat) -> Result<Nat, E> { let v = xs.at?(i).ok_or(e)?; Ok(v) }");
    let shown = format!("{e:?}");
    assert!(shown.contains("checked-call") && shown.contains("result::"), "{shown}");
    // Chained: a checked call on a checked call's propagated value.
    let e = body("fn f(xs, ys: List<Nat>) -> Option<Nat> { xs.at?(ys.at?(0)?) }");
    assert!(format!("{e:?}").matches("checked-call").count() == 2, "{e:?}");
}

#[test]
fn a_lambda_inside_an_option_function_keeps_result_propagation() {
    let file = parse_file("fn f(r: R) -> Option<Nat> { let k = fun x => Ok(r?); None }").unwrap();
    let shown = format!("{file:?}");
    assert!(shown.contains("result::"), "{shown}");
}

#[test]
fn spacing_keeps_the_old_readings() {
    // `?` apart from its `(`: propagation of `f`, then a call of the result.
    let e = body("fn f(g: R) -> R { g? (x) }");
    assert!(!mentions_checked(&e), "{e:?}");
    // `?` apart from the callee: not a checked call either.
    if let Ok(file) = parse_file("fn f(g: R) -> R { g ?(x) }") {
        assert!(!format!("{file:?}").contains("checked-call"));
    }
    // A goal hole in argument position is still a hole.
    let e = body("theorem t(): P { g(a, ?) }");
    assert!(!mentions_checked(&e), "{e:?}");
    // Postfix propagation before a member is unchanged.
    parse_file("fn f(r: R) -> R { r?.field }").unwrap();
}

#[test]
fn checked_calls_sit_in_heads_and_conditions() {
    let e = body("fn f(xs: List<Nat>) -> Nat { match xs.at?(0) { None => 0, Some(v) => v } }");
    assert!(mentions_checked(&e), "{e:?}");
    let e = body("fn f(xs: List<Nat>) -> Nat { if xs.at?(0).is_some() { 1 } else { 0 } }");
    assert!(mentions_checked(&e), "{e:?}");
}

#[test]
fn a_checked_call_needs_no_enclosing_function() {
    // Unlike postfix `?`, a checked call returns nothing early: a `def`'s
    // value or a theorem's statement may hold one.
    parse_file("def d: Option<Nat> = xs.at?(0);").unwrap();
    parse_file("theorem t(): [1].at?(0) = Some(1) { refl }").unwrap();
}

#[test]
fn formatting_keeps_a_checked_call_tight() {
    for src in [
        "fn f(xs: List<Nat>, i: Nat) → Option<Nat> { xs.at?(i)? }\n",
        "fn f(a, b: Nat) → Option<Nat> { safe_div?(a, b) }\n",
    ] {
        assert_eq!(format_source(src), src);
    }
}
