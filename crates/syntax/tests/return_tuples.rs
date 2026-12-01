//! Return tuples (issues/named-dependent-return-tuples.md): `→ (x1: T1, …)`
//! and the shorthand `→ (T1, T2)`, `&{…}` views on components, the tuple
//! expression `(e1, e2)`, `let (a, b) = e;`, and the flat tuple a `fn` with
//! several `&mut` parameters returns. The elaborator lowers a tuple to a
//! record (`crates/elab/src/return_tuples.rs`); what is pinned here is the
//! shape the parser hands it.

use heather_syntax::*;

fn decl(src: &str) -> Decl {
    let file = parse_file(src).unwrap_or_else(|e| panic!("{src}: {}", e.msg));
    file.items
        .into_iter()
        .rev()
        .find_map(|i| match i {
            Item::Decl(d) => Some(d),
            _ => None,
        })
        .expect("a declaration")
}

fn refused(src: &str, says: &str) {
    match parse_file(src) {
        Ok(_) => panic!("{src}: parsed, but should be refused with `{says}`"),
        Err(e) => assert!(e.msg.contains(says), "{src}: refused with `{}`, not `{says}`", e.msg),
    }
}

fn components(d: &Decl) -> (Vec<Option<String>>, bool) {
    match &d.result.kind {
        TyKind::Tuple { fields, dependent } => (fields.iter().map(|f| f.name.clone()).collect(), *dependent),
        other => panic!("not a return tuple: {other:?}"),
    }
}

#[test]
fn named_components_with_a_dependent_view() {
    let d = decl("fn field(line: L, k: N) → (lo: N, hi: N, f: &{line[lo..hi]} L) { (k, k, line) }");
    let (names, dependent) = components(&d);
    assert_eq!(names, [Some("lo".into()), Some("hi".into()), Some("f".into())]);
    assert!(dependent, "a written tuple's names are in scope after them");
    let TyKind::Tuple { fields, .. } = &d.result.kind else { unreachable!() };
    assert!(matches!(&fields[2].view, Some(ReturnView::Places(ps)) if ps.len() == 1 && matches!(ps[0].kind, ExprKind::Slice { .. })));
    assert!(fields[0].view.is_none() && d.return_view.is_none());
    // The elided view, and a component whose type depends on an earlier one.
    let d = decl("fn g(xs: L) → (n: N, all: &L, ok: n = n) { (0, xs, refl) }");
    let TyKind::Tuple { fields, .. } = &d.result.kind else { unreachable!() };
    assert!(matches!(&fields[1].view, Some(ReturnView::Elided)));
    assert!(matches!(&fields[2].ty.kind, TyKind::Eq(..)));
}

#[test]
fn the_unnamed_shorthand_and_its_positional_names() {
    let d = decl("fn p(n: N) → (N, D<A, B>) { (n, x) }");
    let (names, _) = components(&d);
    assert_eq!(names, [None, None]);
    let TyKind::Tuple { fields, .. } = &d.result.kind else { unreachable!() };
    assert_eq!(tuple_field_name(&fields[1], 1), "_1");
    // `D<A, B>`'s comma is the type's, not the tuple's.
    assert!(matches!(&decl("fn p(n: N) → (D<A, B>) { x }").result.kind, TyKind::Named { name, .. } if name == "D"));
}

#[test]
fn parentheses_that_are_not_a_tuple_stay_what_they_were() {
    // A dependent function type, a grouped one, a grouped expression type.
    assert!(matches!(decl("fn f(n: N) → (x: A) → B { g }").result.kind, TyKind::Fn { .. }));
    assert!(matches!(decl("fn f(n: N) → (A → B) { g }").result.kind, TyKind::Fn { .. }));
    assert!(!matches!(decl("fn f(n: N) → (a + b) = c { g }").result.kind, TyKind::Tuple { .. }));
}

#[test]
fn a_tuple_names_every_component_or_none_and_each_once() {
    refused("fn f(n: N) → (lo: N, N) { x }", "names every component or none");
    refused("fn f(n: N) → (lo: N, lo: N) { x }", "names `lo` twice");
}

#[test]
fn tuple_expressions_and_let_patterns_are_positional() {
    let d = decl("fn f(n: N) → (N, N) { let (a, _) = g(n); (a, a) }");
    let Stmt::LetRecord { fields, .. } = &d.body.stmts[0] else { panic!("{:?}", d.body.stmts[0]) };
    assert_eq!(fields.len(), 2);
    assert!(fields[0].name.starts_with(POSITIONAL_FIELD_PREFIX));
    assert!(matches!(&d.body.result.kind, ExprKind::App { head, args, .. }
        if matches!(&head.kind, ExprKind::Var(h) if h == ANON_CTOR_ONLY) && args.len() == 2));
    // A parenthesised expression with no comma is still just that.
    let d = decl("fn f(n: N) → N { (n) }");
    assert!(matches!(&d.body.result.kind, ExprKind::Var(v) if v == "n"));
}

#[test]
fn several_live_paths_return_one_flat_tuple() {
    let d = decl("fn f(a: &mut A, n: N, b: &mut B) → R { n }");
    let TyKind::Tuple { fields, dependent } = &d.result.kind else { panic!("{:?}", d.result) };
    assert!(!dependent, "the `&mut` tuple's types are the parameters' own");
    let names: Vec<_> = fields.iter().map(|f| f.name.clone().unwrap()).collect();
    assert_eq!(names, ["a", "b", "value"]);
    // The answer steps aside for a parameter named `value`.
    assert_eq!(mut_tuple_answer(&["value".into(), "b".into()]), "value_");
    // A written tuple is the answer, inside.
    let d = decl("fn f(a: &mut A, b: &mut B) → (lo: N, hi: N) { (1, 2) }");
    let TyKind::Tuple { fields, .. } = &d.result.kind else { unreachable!() };
    assert!(matches!(&fields[2].ty.kind, TyKind::Tuple { dependent: true, .. }));
    // One path keeps the `Mutated` pair.
    assert!(matches!(&decl("fn f(a: &mut A) → R { a }").result.kind, TyKind::Named { name, .. } if name == "Mutated"));
}

#[test]
fn a_lending_call_is_destructured_after_it_runs() {
    let d = decl("fn f(x: N) → N { let mut p = x; let (s, t) = g(&mut p); s }");
    // The call is bound under a private name and its place rebound before
    // the pattern reads it.
    let last = d.body.stmts.iter().rposition(|s| matches!(s, Stmt::LetRecord { .. })).expect("the pattern stays");
    assert!(matches!(&d.body.stmts[last], Stmt::LetRecord { expr, .. } if matches!(&expr.kind, ExprKind::Var(v) if v.contains("tuple"))));
}
