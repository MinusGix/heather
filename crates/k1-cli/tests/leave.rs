//! `e?`, `return`, `break` and `continue` leave early.
mod programs;
use programs::check;

#[test]
fn a_function_and_a_loop_can_be_left_early() {
    let (ok, text) = check("leave", &[include_str!("leave.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// Each source, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    ("fn f(o: Option<Nat>) → Nat { let x := o?; x }",
        "`?` can leave the function here, so it has to return an `Option`. It returns `Nat`"),
    ("fn f(o: Option<Nat>) → Result<Nat, Bool> { let x := o?; Ok(x) }",
        "this is an `Option`, and the function returns a `Result`. Say which error it is, as in `o.ok_or(e)?`"),
    ("fn f(o: Result<Nat, Nat>) → Result<Nat, Bool> { let x := o?; Ok(x) }",
        "the error here is a `Nat`, and the function returns a `Result` with a `Bool`. Change it with `.map_err(…)` before the `?`"),
    ("fn f(o: Result<Nat, Nat>) → Option<Nat> { let x := o?; Some(x) }",
        "this is a `Result`, and the function returns an `Option`. Leave out the error with a `match`"),
    ("fn f(o: Nat) → Option<Nat> { let x := o?; Some(x) }",
        "`?` takes the value out of an `Option` or a `Result`, and this is a `Nat`"),
    ("fn f(o: Option<Nat>) → Option<Nat> { let g := λ (y: Nat) => y + o?; Some(g(1)) }",
        "`?` leaves a function, and here is none that says what it returns"),
    ("theorem t(o: Option<Nat>): o = o { have x := o?; Refl() }",
        "`?` can leave the function here, so it has to return an `Option`. It returns `o == o`"),
    ("fn f(n: Nat) → Nat { break; n }",
        "`break` is for a loop, and there is none around it"),
    ("fn f(n: Nat) → Nat { return n; 3 }",
        "nothing after `return` runs"),
    ("fn f(n: Nat) → Nat { if n = 0 { return; } 3 }",
        "this function returns a `Nat`, so `return` needs a value"),
    ("fn f(o: Option<Nat>) → Option<Nat> { o?; None }",
        "this also gives an answer, which would be lost here. Use it, or write `let _ = …`"),
    ("fn f(b: Bool, o: Option<Nat>) → Option<Nat> { let x := b && Option::is_some(Some(o?)); None }",
        "`?` can't stand here, since this may run later or not at all. Name the value first, as in `let x := …;`"),
    // In an argument, `return 7` would once give the variables of the statement the value 7.
    ("fn g(a, b: Nat) → Nat { a + b }\nfn f(n: Nat) → Nat { g({ let mut i := 0; if n = 0 { return 7 } else { i := 5 }; i }, 1) }",
        ":53: error: `return` can't stand here, since this may run later or not at all. Name the value first, as in `let x := …;`, or begin with the call, as in `apply Some;`"),
    ("fn f(n: Nat) → Option<Nat> { Some({ match n { 0 => { return None; }, _ => {} }; n + 1 }) }",
        "`return` can't stand here"),
    ("fn f(o: Option<Nat>) → List<Nat> { [{ if o = None { o?; }; 1 }] }",
        "`?` can't stand here"),
    ("fn f(n: Nat) → Option<Nat> { let x := { apply Some; if n = 0 { return None; } n }; x }",
        "`apply` works on a goal, and nothing here says what to prove"),
    ("fn f(o: Option<Nat>, n: Nat) → Option<Nat> { let mut m := n; while m > 0 { let x := o?; } Some(m) }",
        "nothing shows that this loop ends: "),
    ("fn f(n: Nat) → Nat { let mut m := n; while { if m = 3 { return 1; } m > 0 } { m := m - 1; } m }",
        "the condition of a loop can't leave the function. Test it in the body"),
    ("fn f(o: Nat) → Option<Nat> { let x <- o; Some(x + 1) }",
        "`<-` needs `Nat::bind`, and there is none. This is a `Nat`. `let x := …;` names a value as it is"),
    ("fn f(o: List<Nat>) → List<Nat> { let x <- o; [x] }",
        "`<-` needs `List::bind`, and there is none. This is a `List<Nat>`"),
];

#[test]
fn what_cannot_leave_is_refused() {
    let sources: Vec<_> = REFUSED.iter().map(|x| format!("import std::core;\nimport std::core::result;\nimport std::num;\nimport std::data;\n{}\n", x.0)).collect();
    for ((source, reason), (ok, text)) in REFUSED.iter().zip(check("leave_refused", &sources)) {
        assert!(!ok, "accepted: {source}");
        assert!(text.contains(reason), "{source}\nexpected {reason:?} in\n{text}");
    }
}
