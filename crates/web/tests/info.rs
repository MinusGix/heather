//! The info tree as the page reads it (`Session::goal_at`, `type_at`): the
//! goal wherever the cursor is in a proof, as a tutorial needs it, and the
//! type under it for hover (docs/elaborator/info-tree-design.md).

use heather_web::{Goal, Session, position};

const NAT: &str = "inductive MyNat { Z, S(MyNat) }

fn add(a: MyNat, b: MyNat) → MyNat {
    match b {
        Z => a,
        S(k) => S(add(a, k)),
    }
}

theorem add_succ(a: MyNat, b: MyNat): add(a, S(b)) = S(add(a, b)) {
    refl
}
";

/// Check `NAT` + `proof` and answer the goal at the first `|` in `proof`
/// (which is removed first).
fn goal(proof: &str) -> (Session, Option<Goal>) {
    let at = proof.find('|').expect("a cursor mark");
    let src = format!("{NAT}{}{}", &proof[..at], &proof[at + 1..]);
    let mut session = Session::new();
    session.check_text("main", &src);
    let goal = session.goal_at(position(&src, NAT.len() + at).utf16);
    (session, goal)
}

fn names(goal: &Goal) -> Vec<&str> {
    goal.context.iter().map(|(name, _)| name.as_str()).collect()
}

const STATEMENTS: &str = "
theorem t(a: MyNat, k: MyNat, h: add(a, k) = add(k, a)): S(add(a, k)) = S(add(k, a)) {
    |let two = S(S(Z));
    have e = add_succ(a, k);
    rewrite h;
}
";

#[test]
fn the_goal_before_the_first_statement_is_the_statement() {
    let (_, goal) = goal(STATEMENTS);
    let goal = goal.expect("a goal");
    assert_eq!(goal.statement, "S(add(a, k)) = S(add(k, a))");
    assert_eq!(names(&goal), ["a", "k", "h"]);
}

#[test]
fn each_statement_adds_its_name_in_source_order() {
    let (_, after_let) = goal(&STATEMENTS.replace("|let", "let").replace("    have", "    |have"));
    assert_eq!(names(&after_let.expect("a goal")), ["a", "k", "h", "two"]);
    let (_, after_have) = goal(&STATEMENTS.replace("|let", "let").replace("    rewrite", "    |rewrite"));
    let after_have = after_have.expect("a goal");
    assert_eq!(names(&after_have), ["a", "k", "h", "two", "e"]);
    assert_eq!(after_have.context[4].1, "add(a, S(k)) = S(add(a, k))");
}

#[test]
fn a_rewrite_statement_changes_the_goal_after_it_and_not_inside_it() {
    let inside = STATEMENTS.replace("|let", "let").replace("rewrite h;", "rewrite |h;");
    assert_eq!(goal(&inside).1.expect("a goal").statement, "S(add(a, k)) = S(add(k, a))");
    let after = STATEMENTS.replace("|let", "let").replace("rewrite h;", "rewrite h;|");
    assert_eq!(goal(&after).1.expect("a goal").statement, "S(add(k, a)) = S(add(k, a))");
}

#[test]
fn hover_reads_the_synthesized_type() {
    let src = format!("{NAT}{}", STATEMENTS.replace('|', ""));
    let mut session = Session::new();
    assert!(session.check_text("main", &src).ok());
    let h = src.rfind("rewrite h").unwrap() + "rewrite ".len();
    let at = session.type_at(position(&src, h).utf16).expect("a type");
    assert_eq!(at.inferred.as_deref(), Some("add(a, k) = add(k, a)"));
    assert_eq!((at.start.byte, at.end.byte), (h, h + 1));
}

#[test]
fn a_match_arm_has_its_case_goal_and_binders() {
    let (_, goal) = goal(
        "
theorem zero_add(n: MyNat): add(Z, n) = n {
    match n {
        Z => refl,
        S(m) => {
            |rewrite zero_add(m);
        },
    }
}
",
    );
    let goal = goal.expect("a goal");
    assert_eq!(goal.statement, "add(Z, S(m)) = S(m)");
    assert!(names(&goal).contains(&"m"), "{goal:#?}");
}

#[test]
fn a_failing_proof_still_shows_the_goal_where_it_failed() {
    let (session, goal) = goal(
        "
theorem broken(x: MyNat, y: MyNat, h: x = y): S(x) = S(y) {
    rewrite h;
    |not_a_lemma(x)
}
",
    );
    let goal = goal.expect("a goal");
    assert_eq!(goal.statement, "S(y) = S(y)");
    assert!(session.info_len() > 0);
}

#[test]
fn a_hole_is_a_goal_like_any_other_position() {
    let (_, goal) = goal(
        "
theorem holey(x: MyNat): add(x, Z) = x {
    ?|
}
",
    );
    assert_eq!(goal.expect("a goal").statement, "add(x, Z) = x");
}

#[test]
fn outside_every_declaration_there_is_no_goal() {
    let (_, goal) = goal("\n|// nothing here\n");
    assert_eq!(goal, None);
}
