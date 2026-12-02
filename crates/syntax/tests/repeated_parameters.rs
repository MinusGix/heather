//! A signature binds each parameter name once
//! (issues/repeated-parameter-name-shadows.md). A repeated name used to
//! shadow the earlier binder silently, leaving that argument dead and an
//! `x := …` named argument ambiguous; it is refused at the second binder,
//! naming what the first one was. A parse error refuses the whole file, so a
//! Heather probe cannot state these.
use heather_syntax::parse_file;

/// `src` is refused with a message containing `says`, at the written
/// occurrence of the repeated name numbered `nth` (from 0): the second
/// binder, which is the first written one when the earlier binder is
/// generated (`x_pos`).
fn refused_at(src: &str, says: &str, nth: usize) {
    match parse_file(src) {
        Ok(_) => panic!("{src}: parsed, but should be refused with `{says}`"),
        Err(e) => {
            assert!(e.msg.contains(says), "{src}: refused with `{}`, not `{says}`", e.msg);
            let name = says.split('`').nth(1).unwrap();
            let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
            let want = src
                .match_indices(name)
                .map(|(i, _)| i)
                .filter(|&i| !word(src[..i].chars().last()) && !word(src[i + name.len()..].chars().next()))
                .nth(nth)
                .unwrap();
            assert_eq!(e.span.start, want, "{src}: refused at `{}`", &src[e.span.start..e.span.end]);
        }
    }
}

fn refused(src: &str, says: &str) {
    refused_at(src, says, 1);
}

fn parses(src: &str) {
    if let Err(e) = parse_file(src) {
        panic!("{src}: {}", e.msg);
    }
}

#[test]
fn a_repeated_name_is_refused_at_the_second_binder() {
    let tail = "of this signature: a repeated name would silently shadow it";
    refused("fn dup(x: Nat, x: Nat) -> Nat { x }", &format!("`x` is already an earlier parameter {tail}"));
    refused("theorem t(x: Nat, x: Nat): x = x { refl }", &format!("`x` is already an earlier parameter {tail}"));
    // One run of names sharing an annotation.
    refused("fn dup(x, x: Nat) -> Nat { x }", &format!("`x` is already an earlier parameter {tail}"));
    refused("fn dup({n: Nat}, n: Nat) -> Nat { n }", &format!("`n` is already an earlier implicit parameter {tail}"));
    refused("fn dup(n: Nat, {n: Nat}) -> Nat { n }", &format!("`n` is already an earlier parameter {tail}"));
    refused("fn T::m(self t: T, t: T) -> T { t }", &format!("`t` is already the `self` parameter {tail}"));
    refused("fn T::m(t: T, self t: T) -> T { t }", &format!("`t` is already an earlier parameter {tail}"));
    // A `requires` binder leads the list, so a written parameter repeating it
    // is the second binder.
    refused(
        "fn f<A> requires m: Monoid<A> (m: A) -> A { m }",
        &format!("`m` is already an earlier solver parameter {tail}"),
    );
    // `x: Pos<A>` adds `x_pos`, which is a parameter name like any other.
    refused_at(
        "fn f(x: Pos<Nat>, x_pos: Nat) -> Nat { x }",
        &format!("`x_pos` is already an earlier solver parameter {tail}"),
        0,
    );
    // A section's own head is a signature too. (A `record`'s or `instance`'s
    // value parameters are refused by the elaborator, "duplicate value
    // parameter" / "duplicate value binder": value_parameters.rs,
    // value_generic_instances.rs.)
    refused(
        "section(x: Nat, x: Nat) {\nfn f() -> Nat { x }\n}\n",
        &format!("`x` is already an earlier parameter {tail}"),
    );
}

/// Negative controls: distinct names, a name reused by a *different*
/// declaration, and a type parameter beside a value parameter of another name.
#[test]
fn distinct_names_still_parse() {
    parses("fn f(x: Nat, y: Nat) -> Nat { x }\nfn g(x: Nat) -> Nat { x }");
    parses("fn f({n: Nat}, m: Nat) -> Nat { n }");
    parses("fn f(x: Pos<Nat>, y: Pos<Nat>) -> Nat { x }");
}
