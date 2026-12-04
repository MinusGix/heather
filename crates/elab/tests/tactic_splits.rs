//! Round 3 of `docs/metaprogramming/host-elaboration-interface-design.md`: the split requests
//! `Cases`, `Constructor` and `Close` that `tactic_split_all.rs`'s `split_all`
//! is written on, used directly. A checking position (an annotated `let`), a
//! quoted scrutinee, and the refusals: a scrutinee no `match` splits, a
//! dependent field, a wrong number of proofs, a proof of another branch's
//! goal.

use std::sync::OnceLock;

use heather_elab::{ElabError, Elaborator, SemanticImage};

use crate::support;

const MODULES: &[(&str, &str)] = &[
    ("logic", include_str!("../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../lib/std/num/nat.hthr")),
    ("option", include_str!("../../../lib/std/core/option.hthr")),
    ("pair", include_str!("../../../lib/std/core/pair.hthr")),
    ("list", include_str!("../../../lib/std/data/list.hthr")),
    ("char", include_str!("../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../lib/std/text/string.hthr")),
    ("tactic", include_str!("../../../lib/std/tactic/tactic.hthr")),
];

static BASE: OnceLock<SemanticImage> = OnceLock::new();

fn elaborator() -> Elaborator {
    BASE.get_or_init(|| support::semantic_test_base(MODULES).semantic_image()).elaborator()
}

const HEADER: &str = "import tactic;\nimport nat;\nimport bool;\nimport logic;\nimport list;\nimport string;\nimport char;\n";

fn check(src: &str) {
    let src = format!("{HEADER}{src}");
    elaborator().elab_source(&src).unwrap_or_else(|err| panic!("{}", err.render(&src)));
}

fn refused(src: &str) -> String {
    let src = format!("{HEADER}{src}");
    match elaborator().elab_source(&src) {
        Err(ElabError::Elab { msg, .. }) => msg,
        Err(other) => other.to_string(),
        Ok(()) => panic!("expected an error, but this elaborated:\n{src}"),
    }
}

/// A checking position: the goal is an annotation's.
#[test]
fn splits_at_an_annotated_let() {
    check(
        "theorem t(a, b: Bool): (a || b) = (b || a) {
             let p: ((a || b) = (b || a)) = by split_all(reflexivity());
             p
         }",
    );
}

/// `cases_on` splits on a quoted term of the goal's context, a recursive
/// inductive's included; a scrutinee of a type no `match` splits, or a goal
/// that is not a function of it, is refused or left as it is.
#[test]
fn cases_on_a_quoted_scrutinee() {
    check(
        "theorem not_not(b: Bool): b.not().not() = b { by cases_on(b, reflexivity()) }
         theorem unused(a, b: Bool): b = b { by cases_on(a, reflexivity()) }
         theorem list(l: List<Nat>): l = l { by cases_on(l, reflexivity()) }",
    );
    let msg = refused("theorem t(n: Nat): n = n { by cases_on(n, reflexivity()) }");
    assert!(msg.contains("the tactic failed: cases: its type `Nat` is not an inductive type"), "{msg}");
    let msg = refused(
        "inductive Branchy { Leaf, Node(kids: Nat → Branchy) }
         theorem t(b: Branchy): b = b { by cases_on(b, reflexivity()) }",
    );
    assert!(msg.contains("has a function-typed recursive field"), "{msg}");
}

/// `Constructor` splits a goal into its fields, and refuses a field whose
/// statement mentions an earlier field.
#[test]
fn constructor_splits_independent_fields() {
    let fields = "fn fields(t: tactic::Tac<tactic::Expr>) → tactic::Tac<tactic::Expr> {
             goal().bind(λ g => constructor(g.target).bind(λ c => match c {
                 Refused(why) => fail(why, []),
                 Accepted(s) => close_by(s, g.locals, t),
             }))
         }";
    check(&format!("{fields}\ntheorem both(a: Bool): (a = a) ∧ (1 + 1 = 2) {{ by fields(reflexivity()) }}"));
    let msg = refused(&format!(
        "{fields}\nrecord Zeroed {{ n: Nat, p: n = 0 }}\ntheorem z(): Zeroed {{ by fields(reflexivity()) }}"
    ));
    assert!(msg.contains("a branch's statement depends on another branch's proof"), "{msg}");
    let msg = refused(&format!("{fields}\ntheorem t(n: Nat): n = n {{ by fields(reflexivity()) }}"));
    assert!(msg.contains("is not a type with one constructor"), "{msg}");
}

/// `Close` checks what it is given: one proof per branch, each of its own
/// branch's goal.
#[test]
fn close_checks_its_proofs() {
    let msg = refused(
        "fn none() → tactic::Tac<tactic::Expr> {
             goal().bind(λ g => match g.locals {
                 Nil => fail(\"no local\", []),
                 Cons(l, _) => cases(Local(l.ref), g.target).bind(λ c => match c {
                     Refused(why) => fail(why, []),
                     Accepted(s) => close(s.id, []).bind(λ c2 => match c2 {
                         Refused(why) => fail(why, []),
                         Accepted(h) => Pure(Hd(h)),
                     }),
                 }),
             })
         }
         theorem t(b: Bool): b.not().not() = b { by none() }",
    );
    assert!(msg.contains("the split has 2 branches, and 0 proofs were given"), "{msg}");
    // Both branches given a proof of the first branch's goal, quoted from
    // the goal's context: the second is refused at its own goal.
    let msg = refused(
        "fn swapped(q: tactic::Expr) → tactic::Tac<tactic::Expr> {
             goal().bind(λ g => match g.locals {
                 Nil => fail(\"no local\", []),
                 Cons(_, rest) => match rest {
                     Nil => fail(\"one local\", []),
                     Cons(l, _) => cases(Local(l.ref), g.target).bind(λ c => match c {
                         Refused(why) => fail(why, []),
                         Accepted(s) => close(s.id, [q, q]).bind(λ c2 => match c2 {
                             Refused(why) => fail(why, []),
                             Accepted(h) => Pure(Hd(h)),
                         }),
                     }),
                 },
             })
         }
         theorem t(b: Bool, q: (True && True) = True): (b && True) = b { by swapped(q) }",
    );
    assert!(msg.contains("proof proves `True && True = True`, not its goal `False && True = False`"), "{msg}");
}



/// `Abstract` of a constructor field a split hands over (a read of the
/// branch's payload local): over the branch's goal, which holds the
/// constructor's encoding around the whole payload, the motive binds the
/// field; over a term that reads the payload but not that field, it is
/// refused rather than answered with a constant function
/// (issues/abstract-field-of-encoded-ctor-constant-motive.md).
#[test]
fn abstract_of_a_payload_field() {
    let msg = refused(
        "inductive Two { Mk(a: Nat, b: Nat) }
         fn probe() → tactic::Tac<tactic::Expr> {
             goal().bind(λ g => match g.locals {
                 Nil => fail(\"no local\", []),
                 Cons(l, _) => cases(Local(l.ref), g.target).bind(λ c => match c {
                     Refused(why) => fail(why, []),
                     Accepted(s) => match s.branches {
                         Cons(br, _) => match br.fields {
                             Cons(fa, Cons(fb, _)) => abstract_over(br.goal, Hd(fb)).bind(λ m1 => match m1 {
                                 Refused(why) => fail(\"over the goal: \" ++ why, []),
                                 Accepted(mot) => as_type(App(Hd(mot), NatLit(7))).bind(λ tc => match tc {
                                     Refused(why) => fail(\"applied: \" ++ why, []),
                                     Accepted(t7) => defeq(Hd(t7), Hd(br.goal)).bind(λ same => {
                                         let goal_says = match same { True => \"constant\", False => \"binds\" };
                                         abstract_over(fb, Hd(fa)).bind(λ m2 => match m2 {
                                             Refused(why) => fail(\"goal motive \" ++ goal_says ++ \"; other field refused: \" ++ why, []),
                                             Accepted(_) => fail(\"goal motive \" ++ goal_says ++ \"; other field accepted\", []),
                                         })
                                     }),
                                 }),
                             }),
                             _ => fail(\"fewer than two fields\", []),
                         },
                         Nil => fail(\"no branch\", []),
                     },
                 }),
             })
         }
         theorem t(x: Two): x = x { by probe() }",
    );
    assert!(msg.contains("goal motive binds"), "{msg}");
    assert!(msg.contains("other field refused") && msg.contains("no occurrence of the field was found"), "{msg}");
}
