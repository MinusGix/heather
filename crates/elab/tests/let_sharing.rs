//! How much of a block `let`'s value the elaborated body shares
//! (issues/elaborated-let-sharing-lost.md). A `let` is an alias: each use
//! splices a clone of the value's root node, whose children are the value's
//! own, so the body is a DAG linear in the source — one extra root per extra
//! use, never a copy of the subtree under it. This pins that bound; a fix
//! that makes every use the value's own node lowers the count to zero.

use heather_elab::Elaborator;
use heather_kernel::term::{GlobalBinding, Term};

fn last_body(src: &str) -> Term {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_source(src).unwrap_or_else(|err| panic!("{}", err.render(src)));
    match e.psi().bindings.last().expect("a binding") {
        GlobalBinding::Tm { body: Some(b), .. } => (**b).clone(),
        other => panic!("expected a bodied binding, found {other:?}"),
    }
}

/// Distinct application nodes that are `==` to an earlier distinct one:
/// one value held at two addresses. Leaves (variables, global references)
/// are cheap to repeat and not counted.
fn copied_applications(t: &Term) -> usize {
    let nodes = t.distinct_term_nodes();
    (0..nodes.len())
        .filter(|&i| matches!(&*nodes[i], Term::App { .. }))
        .filter(|&i| nodes[..i].iter().any(|n| **n == *nodes[i]))
        .count()
}

#[test]
fn a_let_chain_copies_at_most_each_root() {
    // Each value used twice by the next: a tree of 2⁴ leaves, three lets.
    let body = last_body(
        "fn pair(a: Nat, b: Nat) -> Nat { a }\n\
         fn chain(x: Nat) -> Nat { let a = pair(x, x); let b = pair(a, a); let c = pair(b, b); pair(c, c) }",
    );
    let copies = copied_applications(&body);
    assert!(copies <= 3, "{copies} copied applications: a let's value is copied below its root");
}
