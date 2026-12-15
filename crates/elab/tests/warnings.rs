//! The warning channel and its first customer
//! (`docs/elaborator/diagnostic-warnings-design.md`).
//!
//! Two things are under test and they are independent. The **channel**: a
//! diagnostic that is not a failure, said about a file that checks, without
//! disturbing `check_source`'s "empty means the file is good" contract or the
//! exit status. The **customer**: an arm that can never be reached, which the
//! pattern compiler has always known about — `Compile.uses[i] == 0` is the
//! census §5 computes for sharing — and until now had nowhere to say.

use heather_elab::{Elaborator, Lint, LintProfile};

const TOK: &str = "
inductive Tok { TA, TB }
inductive P { Mk(a: Tok, b: Tok) }
";
const LIST_DECL: &str = "inductive List<A> { Nil, Cons(head: A, tail: List<A>) }\n";
const LIST: &str = r#"
inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
instance<A>(n: Nat) CollectionLiteral<List<A>>(n) {
    element := A,
    fromLiteral := λ (xs: [A; n]) =>
        xs.fold(Nil<A>, λ (head: A) (tail: List<A>) => Cons(head, tail)),
}
"#;

fn with_standard_list() -> Elaborator {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("list", LIST).expect("canonical list module");
    e
}

/// Check a good file and return its warnings' messages.
fn warns(src: &str) -> Vec<String> {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!("{TOK}{src}");
    let errs = e.check_source(&src);
    assert!(errs.is_empty(), "expected a clean check, got: {}", errs[0].render(&src));
    e.take_warnings().into_iter().map(|w| w.msg).collect()
}

// -- the channel -----------------------------------------------------------

/// §2: the contract `check_source` has always had is untouched. A file with a
/// warning still returns **no errors**, which is what every caller in the tree
/// reads as "this file is good" — the cache's end-to-end asserts, the bench
/// fixtures, the CLI's `ok` line.
#[test]
fn a_warning_does_not_make_a_good_file_bad() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!("{TOK}fn f(t: Tok) -> Nat {{ match t {{ TA => 0, TB => 1, _ => 2 }} }}");
    assert!(e.check_source(&src).is_empty(), "the file checks");
    assert_eq!(e.take_warnings().len(), 1, "and it warns");
}

/// §3: draining, not borrowing. The CLI renders each module against its own
/// source, so a warning must leave with the text its span indexes into.
#[test]
fn take_warnings_drains() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!("{TOK}fn f(t: Tok) -> Nat {{ match t {{ TA => 0, TB => 1, _ => 2 }} }}");
    e.check_source(&src);
    assert_eq!(e.take_warnings().len(), 1);
    assert!(e.take_warnings().is_empty(), "the second take sees nothing");
}

/// The prelude is elaborated inside `with_prelude`, so a warning raised there
/// would be pre-loaded into every session and attributed to the first file
/// anyone checks. It is clean, and this is the assertion that keeps it clean.
#[test]
fn a_fresh_elaborator_carries_no_warnings() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    assert!(e.take_warnings().is_empty());
}

/// §4: a declaration that fails says nothing. Its warnings are as speculative
/// as the rest of it — the same rule, at the same site, as its pending
/// derivations.
#[test]
fn a_failed_declaration_raises_no_warnings() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    // The `_` arm is unreachable (so `prepare_arms` warns) and the first arm's
    // body is an unbound name (so the declaration then fails). Order matters:
    // the pass runs before any arm body is elaborated, so the warning really
    // is raised and really is withdrawn.
    let src = format!("{TOK}fn f(t: Tok) -> Nat {{ match t {{ TA => nope, TB => 1, _ => 2 }} }}");
    let errs = e.check_source(&src);
    assert_eq!(errs.len(), 1, "the declaration fails");
    assert!(e.take_warnings().is_empty(), "and takes its warning with it");
}

/// The other half of the same rule: `check_source` recovers per declaration,
/// so a *later* failure must not withdraw an *earlier* declaration's warning.
#[test]
fn a_later_failure_keeps_an_earlier_declarations_warning() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!(
        "{TOK}
fn good(t: Tok) -> Nat {{ match t {{ TA => 0, TB => 1, _ => 2 }} }}
fn bad(t: Tok) -> Nat {{ nope }}
"
    );
    assert_eq!(e.check_source(&src).len(), 1, "the second declaration fails");
    let ws = e.take_warnings();
    assert_eq!(ws.len(), 1, "the first declaration's warning stands: {ws:?}");
}

/// §5: the rendering is the error renderer with one word changed, so a reader
/// meets one shape, headed with the lint's code. The span is the arm's, not
/// the whole `match`'s.
#[test]
fn a_warning_renders_like_an_error_with_its_severity() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!("{TOK}fn f(t: Tok) -> Nat {{ match t {{ TA => 0, TB => 1, _ => 2 }} }}");
    e.check_source(&src);
    let w = e.take_warnings().pop().expect("a warning");
    let snip = w.render_snippet(&src, "f.hthr");
    assert!(snip.starts_with("warning[lint/unreachable-match-arm]: "), "{snip}");
    assert!(snip.contains("f.hthr:4:"), "the location line: {snip}");
    assert!(snip.contains("^^^^^^"), "the caret line: {snip}");
    assert!(w.render(&src).contains("4:"), "the compact form carries a position");
}

// -- the customer: unreachable arms ---------------------------------------

/// The redundant `_`, which the pattern compiler silently **drops** today.
#[test]
fn a_dead_default_arm_is_reported() {
    let ws = warns("fn f(t: Tok) -> Nat { match t { TA => 0, TB => 1, _ => 2 } }");
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert!(ws[0].contains("`_` arm can never be reached"), "{}", ws[0]);
    assert!(ws[0].contains("already cover every constructor"), "{}", ws[0]);
}

#[test]
fn warnings_carry_a_stable_lint_identity() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!("{TOK}fn f(t: Tok) -> Nat {{ match t {{ TA => 0, TB => 1, _ => 2 }} }}");
    assert!(e.check_source(&src).is_empty());
    let w = e.take_warnings().pop().expect("a warning");
    assert_eq!(w.lint, Lint::UnreachableMatchArm);
    assert_eq!(w.lint.name(), "unreachable-match-arm");
}

#[test]
fn a_finite_manual_list_spine_recommends_list_literal_syntax_once() {
    let mut e = with_standard_list();
    let src = r#"
        import list;
        fn xs() -> List<Nat> { Cons(1, Cons(2, Nil)) }
    "#;
    e.elab_module_source("manual_list_warning", src).expect("source checks");
    let warnings = e.take_warnings();
    let list_warnings = warnings
        .iter()
        .filter(|warning| warning.lint == Lint::ManualListConstruction)
        .collect::<Vec<_>>();
    assert_eq!(list_warnings.len(), 1, "one warning for the outer spine: {warnings:?}");
    assert_eq!(list_warnings[0].lint.name(), "manual-list-construction");
    assert!(list_warnings[0].msg.contains("write `[…]` instead"));
}

#[test]
fn recursive_list_construction_and_literal_syntax_do_not_warn() {
    let mut e = with_standard_list();
    let src = r#"
        import list;
        fn keep<A>(x: A, tail: List<A>) -> List<A> { Cons(x, tail) }
        fn empty<A>() -> List<A> { Nil }
        fn literal() -> List<Nat> { [1, 2] }
    "#;
    e.elab_module_source("recursive_list_no_warning", src).expect("source checks");
    assert!(
        e.take_warnings().iter().all(|warning| warning.lint != Lint::ManualListConstruction),
        "open constructor work, bare Nil, and the preferred syntax stay quiet",
    );
}

#[test]
fn an_inferred_finite_list_spine_is_also_concrete_enough_to_warn() {
    let mut e = with_standard_list();
    let src = r#"
        import list;
        fn xs() -> List<Nat> { let inferred = Cons(1, Cons(2, Nil)); inferred }
    "#;
    e.elab_module_source("inferred_list_warning", src).expect("source checks");
    let warnings = e.take_warnings();
    assert_eq!(
        warnings.iter().filter(|warning| warning.lint == Lint::ManualListConstruction).count(),
        1,
        "the inferred outer spine is the one finding: {warnings:?}",
    );
}

#[test]
fn a_nominal_list_impostor_does_not_receive_the_standard_list_lint() {
    let mut e = with_standard_list();
    e.elab_module_source("other", LIST).expect("unrelated list module");
    let src = r#"
        import other;
        fn xs() -> other::List<Nat> { Cons(1, Cons(2, Nil)) }
    "#;
    e.elab_module_source("impostor_list_warning", src).expect("source checks");
    assert!(
        e.take_warnings().iter().all(|warning| warning.lint != Lint::ManualListConstruction),
        "a nominally unrelated declaration must not inherit standard-list syntax policy",
    );
}

#[test]
fn the_standard_list_without_literal_opt_in_receives_no_unusable_suggestion() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("list", LIST_DECL).expect("canonical list declaration");
    let src = r#"
        import list;
        fn xs() -> List<Nat> { Cons(1, Cons(2, Nil)) }
    "#;
    e.elab_module_source("list_without_literal_instance", src).expect("source checks");
    assert!(
        e.take_warnings().iter().all(|warning| warning.lint != Lint::ManualListConstruction),
        "a lint must not suggest syntax the declaration has not opted into",
    );
}

// -- registered source lints ----------------------------------------------

#[test]
fn an_immediately_applied_function_match_is_reported() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "fn old(n: Nat) -> Nat -> Nat {
        λ m => match n as λ z => Nat -> Nat {
            Zero => λ x => x,
            Succ(k) => λ x => x,
        }(m)
    }";
    assert!(e.check_source(src).is_empty());
    let ws = e.take_warnings();
    let w = ws
        .iter()
        .find(|w| w.lint == Lint::MatchFunctionApplication)
        .expect("the match-function lint");
    assert_eq!(w.lint.name(), "match-function-application");
    assert!(w.msg.contains("checking position"), "{}", w.msg);
    assert!(w.msg.contains("motive may be inferable"), "{}", w.msg);
}

#[test]
fn a_match_used_as_a_function_value_is_not_reported() {
    let direct = "fn kept(n: Nat) -> Nat -> Nat {
        match n as λ z => Nat -> Nat { Zero => λ x => x, Succ(k) => λ x => x }
    }";
    let nonbinder = "fn applied(n: Nat) -> Nat -> Nat {
        λ m => match n as λ z => Nat -> Nat {
            Zero => λ x => x, Succ(k) => λ x => x
        }(0)
    }";
    let mut e = Elaborator::with_prelude().expect("prelude");
    assert!(e.check_source(direct).is_empty());
    assert!(e.check_source(nonbinder).is_empty());
    assert!(
        e.take_warnings().iter().all(|w| w.lint != Lint::MatchFunctionApplication),
        "neither control is an immediately applied function match"
    );
}

#[test]
fn unicode_spelling_is_a_stdlib_profile_not_a_language_rule() {
    let src = "// ASCII examples remain useful: fun x -> x\nfn id(n: Nat) -> Nat { (fun (x: Nat) => x)(n) }";
    let mut ordinary = Elaborator::with_prelude().expect("prelude");
    let errs = ordinary.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    assert!(ordinary.take_warnings().is_empty());

    let mut stdlib = Elaborator::with_prelude().expect("prelude");
    stdlib.set_lint_profile(LintProfile::Stdlib);
    let errs = stdlib.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws = stdlib.take_warnings();
    assert_eq!(ws.len(), 2, "{ws:?}");
    assert!(ws.iter().all(|w| w.lint == Lint::StdlibUnicodeSpelling));
    assert!(ws.iter().any(|w| w.msg.contains("replace `->` with `→`")));
    assert!(ws.iter().any(|w| w.msg.contains("replace `fun` with `λ`")));
    assert!(ws.iter().all(|w| w.fix.is_some()), "alias replacements are structured fixes");
}

#[test]
fn consecutive_direct_calls_prefer_one_argument_list() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        record Foo { x: Nat }
        fn Foo::bar(a: Nat, b: Nat, c: Nat) → Nat { a }
        fn apply(f: Nat → Nat → Nat) → Nat { f(0)(1) }
        fn qualified_pair() → Nat → Nat { Foo::bar(0)(1) }
        fn qualified_triple() → Nat { Foo::bar(0)(1)(2) }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws = e.take_warnings();
    assert_eq!(ws.len(), 3, "{ws:?}");
    for w in &ws {
        assert_eq!(w.lint, Lint::NestedCall);
        assert_eq!(w.lint.name(), "nested-call");
        assert!(w.msg.contains("`f(a, b)`"));
    }
}

#[test]
fn template_emission_does_not_suggest_invalid_call_flattening() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "meta fn identity(g: Ctx) -> Code(g |- Nat -> Nat) {
        code { fun (n: Nat) => n }
    }
    fn use_it(n: Nat) -> Nat { emit_code(identity)(n) }";
    let errors = e.check_source(src);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(e.take_warnings().iter().all(|w| w.lint != Lint::NestedCall));
}

#[test]
fn staged_or_computed_function_values_are_not_nested_call_style() {
    let src = "
        fn staged(f: Nat → Nat → Nat) → Nat { let g = f(0); g(1) }
        fn computed() → Nat { (λ (x: Nat) => λ (y: Nat) => x)(0)(1) }
    ";
    let mut e = Elaborator::with_prelude().expect("prelude");
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    assert!(e.take_warnings().is_empty());
}

#[test]
fn unused_pattern_payloads_are_identity_aware_and_fixable() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!(
        "{TOK}
         fn one(p: P) → Nat {{
             match p {{ Mk(x, y) => match x {{ TA => 0, TB => 1 }} }}
         }}
         fn shadowed(p: P) → Nat {{
             match p {{ Mk(x, y) => (λ (x: Nat) => x)(0) }}
         }}"
    );
    assert!(e.check_source(&src).is_empty());
    let ws = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::UnusedPatternBinder)
        .collect::<Vec<_>>();
    assert_eq!(ws.len(), 3, "{ws:?}");
    assert_eq!(ws.iter().filter(|w| w.msg.contains("`y`")).count(), 2);
    assert_eq!(ws.iter().filter(|w| w.msg.contains("`x`")).count(), 1);
    assert!(ws.iter().all(|w| w.fix.as_ref().is_some_and(|f| f.replacement == "_")));
}

#[test]
fn an_unused_explicit_induction_hypothesis_has_a_distinct_warning() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "fn predecessor(n: Nat) → Nat {
        match n { Zero => 0, Succ(k, ih) => k }
    }";
    assert!(e.check_source(src).is_empty());
    let ws = e.take_warnings();
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert_eq!(ws[0].lint, Lint::UnusedPatternBinder);
    assert_eq!(ws[0].lint.name(), "unused-pattern-binder");
    assert!(ws[0].msg.contains("induction hypothesis `ih`"), "{}", ws[0].msg);
    assert!(ws[0].msg.contains("case analysis"), "{}", ws[0].msg);
}

#[test]
fn operator_fallback_warns_only_after_a_known_carrier_misses_designation() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        inductive A { A0 }
        inductive B { B0 }
        fn add(a: A, b: A) → A { a }
        fn add_b(a: B, b: B) → B { a }
        designation + at B := add_b
        fn fallback(a: A, b: A) → A { a + b }
        fn designated(a: B, b: B) → B { a + b }
    ";
    assert!(e.check_source(src).is_empty());
    let ws = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::OperatorFallback)
        .collect::<Vec<_>>();
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert_eq!(ws[0].lint.name(), "operator-fallback");
    assert!(ws[0].msg.contains("no designation at `A`"), "{}", ws[0].msg);
    assert!(ws[0].msg.contains("fallback `add`"), "{}", ws[0].msg);
    assert!(ws[0].msg.contains("designation + at A := add"), "{}", ws[0].msg);
}

#[test]
fn a_later_designation_prevents_an_operator_fallback_warning() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        inductive A { A0 }
        inductive B { B0 }
        fn add(a: A, b: A) → A { a }
        fn add_b(a: B, b: B) → B { a }
        designation + at B := add_b
        fn forward(a: A, b: A) → A { a + b }
        designation + at A := add
    ";
    assert!(e.check_source(src).is_empty());
    assert!(e.take_warnings().iter().all(|w| w.lint != Lint::OperatorFallback));
}

#[test]
fn compatibility_fallback_without_any_designation_remains_silent() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "fn add(a: Nat, b: Nat) → Nat { a }
               fn old_surface(a: Nat, b: Nat) → Nat { a + b }";
    assert!(e.check_source(src).is_empty());
    assert!(e.take_warnings().iter().all(|w| w.lint != Lint::OperatorFallback));
}

#[test]
fn a_match_motive_verified_redundant_in_checking_position_has_an_exact_fix() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let src = "fn choose(n: Nat) → Nat {
        match n as λ z => Nat { Zero => 0, Succ(k) => k }
    }";
    assert!(e.check_source(src).is_empty());
    let ws = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::RedundantMatchMotive)
        .collect::<Vec<_>>();
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert_eq!(ws[0].lint.name(), "redundant-match-motive");
    let fix = ws[0].fix.as_ref().expect("omission is an exact source edit");
    assert!(src[fix.span.start..fix.span.end].contains("as λ z => Nat"));
    let fixed = format!("{}{}{}", &src[..fix.span.start], fix.replacement, &src[fix.span.end..]);
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "the suggested omission checks");
}

/// Nested written motives are each probed once, by the pass that elaborates
/// them for real, and never again inside an enclosing motive's probe (that
/// doubled the work per level of nesting: `ir_v1::step_mono`, 2026-09-17).
/// The inner warning must still be found — it is the real pass's, not the
/// probe's.
#[test]
fn nested_redundant_motives_are_each_reported_once() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let src = "fn choose(n: Nat, m: Nat) → Nat {
        match n as λ z => Nat {
            Zero => 0,
            Succ(k) => match m as λ w => Nat { Zero => k, Succ(j) => j },
        }
    }";
    assert!(e.check_source(src).is_empty());
    let ws = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::RedundantMatchMotive)
        .collect::<Vec<_>>();
    assert_eq!(ws.len(), 2, "{ws:?}");
    let mut spans = ws.iter().map(|w| w.fix.as_ref().expect("exact edit").span).collect::<Vec<_>>();
    spans.sort_by_key(|s| s.start);
    assert!(src[spans[0].start..spans[0].end].contains("as λ z => Nat"));
    assert!(src[spans[1].start..spans[1].end].contains("as λ w => Nat"));
}

/// Without `set_review_lints(true)` — every ordinary check — the motive is
/// not probed at all and nothing is reported, redundant or not.
#[test]
fn the_redundant_motive_lint_is_silent_outside_review_mode() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "fn choose(n: Nat) → Nat {
        match n as λ z => Nat { Zero => 0, Succ(k) => k }
    }";
    assert!(e.check_source(src).is_empty());
    assert!(e.take_warnings().iter().all(|w| w.lint != Lint::RedundantMatchMotive));
}

#[test]
fn a_motive_required_for_inference_is_not_called_redundant() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let src = "fn choose(n: Nat) → Nat {
        let answer = match n as λ z => Nat { Zero => 0, Succ(k) => k };
        answer
    }";
    assert!(e.check_source(src).is_empty());
    assert!(e.take_warnings().iter().all(|w| w.lint != Lint::RedundantMatchMotive));
}

/// A `_` that stands for a constructor with no arm of its own is the whole
/// point of the feature and is not a warning. Without this control, "warn on
/// every `_`" would pass the test above.
#[test]
fn a_working_default_arm_is_silent() {
    assert!(warns("fn f(t: Tok) -> Nat { match t { TA => 0, _ => 2 } }").is_empty());
    // …as is a `match` with no `_` at all, which never enters the pass.
    assert!(warns("fn g(t: Tok) -> Nat { match t { TA => 0, TB => 1 } }").is_empty());
}

/// The other shape the redundancy issue lists: a row shadowed by an earlier
/// one, which needs the deep-pattern matrix to arise at all (a shallow
/// duplicate is the existing `duplicate arm` **error**).
#[test]
fn a_shadowed_deep_row_is_reported() {
    let ws = warns(
        "fn f(p: P) -> Nat {
             match p { Mk(TA, y) => 0, Mk(x, y) => 1, Mk(TB, TB) => 2 } }",
    );
    let w = ws.iter().find(|w| w.contains("can never be reached")).expect("dead arm warning");
    assert!(w.contains("`Mk` arm can never be reached"), "{w}");
    assert!(w.contains("an earlier `Mk` arm"), "{w}");
    // What the warning is *for*: a body that never runs was also never
    // checked, so the silence hid a second thing.
    assert!(w.contains("never checked"), "{w}");
}

/// §7.1, and the control the whole `generated` flag exists for: the pattern
/// compiler emits `_` arms of its own, and re-runs this pass over them. Here
/// every written arm is reachable, while the level generated for the first
/// column covers `TA`, `TB` **and** a fallthrough — so without the flag this
/// file reports a `_` arm nobody wrote, pointed at the whole `match`.
/// Verified by removing the guard and watching it fire.
#[test]
fn a_generated_levels_own_default_arm_is_not_reported() {
    assert!(
        warns(
            "fn h(p: P) -> Nat {
                 match p { Mk(TA, TA) => 0, Mk(TB, TA) => 1, Mk(x, y) => 2 } }",
        )
        .iter()
        .all(|w| !w.contains("can never be reached"))
    );
}

/// The message names the form the writer used, like every other message that
/// names one (issues/diagnostics-name-the-written-form.md).
#[test]
fn the_message_names_the_written_form() {
    let ws = warns("fn f(t: Tok) -> Nat { split t; on TA := 0; on TB := 1; on _ := 2; }");
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert!(ws[0].contains("this `split` means"), "{}", ws[0]);
}

/// §4.1: a span into generated text does not index into any file a reader has.
/// A `datarepr`'s emission is elaborated *inside* an ordinary check of the
/// declaration that owns it, so a warning raised there would be rendered
/// against the user's source and point its caret at an unrelated line.
#[test]
fn generated_source_raises_no_warnings() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_source(TOK).expect("the inductives");
    let dead = "fn f(t: Tok) -> Nat { match t { TA => 0, TB => 1, _ => 2 } }";
    e.elab_generated_source(dead).expect("the generated declaration checks");
    assert!(e.take_warnings().is_empty(), "generated code warns nobody");
    // The control: the very same text as *user* source does warn, so what is
    // being tested is the boundary and not the example.
    e.elab_source("fn g(t: Tok) -> Nat { match t { TA => 0, TB => 1, _ => 2 } }")
        .expect("the user declaration checks");
    assert_eq!(e.take_warnings().len(), 1);
}

fn apply_one_fix(src: &str, fix: &heather_elab::LintFix) -> String {
    format!("{}{}{}", &src[..fix.span.start], fix.replacement, &src[fix.span.end..])
}

#[test]
fn review_redundant_motive_ignores_measure_lowered_matches() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let nat_src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/num/nat.hthr"))
        .expect("read nat.hthr");
    let logic_src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/core/logic.hthr"))
        .expect("read logic.hthr");
    let bool_src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/core/bool.hthr"))
        .expect("read bool.hthr");
    let option_src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib/std/core/option.hthr"))
        .expect("read option.hthr");
    e.elab_module_source("logic", &logic_src).expect("logic");
    e.elab_module_source("bool", &bool_src).expect("bool");
    e.elab_module_source("option", &option_src).expect("option");
    e.elab_module_source("nat", &nat_src).expect("nat");
    let _ = e.take_warnings();
    e.set_review_lints(true);
    let src = "
        import nat;
        fn down(n: Nat) → Nat decreases n {
            match n {
                Zero => 0,
                Succ(k) => down(k),
            }
            on ?dec1 := Nat::lt_succ_self(k);
        }
    ";
    e.elab_module_source("measure_review_clean", src).expect("decreases fn checks");
    assert!(
        e.take_warnings().iter().all(|w| w.lint != Lint::RedundantMatchMotive),
        "measure lowering's generated matches must not fire redundant-match-motive",
    );
}

#[test]
fn unused_pattern_binder_respects_type_args_underscore_prefix_and_ambient_tactics() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = format!(
        "{TOK}
         fn id<A>(x: A) → A {{ x }}
         inductive TyWrap {{ Wrap(Type) }}
         fn id_type<A>() → Type {{ A }}
         fn use_only_as_tyarg(w: TyWrap) → Type {{
             match w {{ Wrap(t) => id_type<t>() }}
         }}
         fn unused_tyarg(w: TyWrap) → Nat {{
             match w {{ Wrap(t) => 0 }}
         }}
         fn underscore_prefix(p: P) → Nat {{
             match p {{ Mk(_x, y) => match y {{ TA => 0, TB => 1 }} }}
         }}
         inductive ProofWrap {{ PW(0 = 1) }}
         fn ambient_known(w: ProofWrap) → Nat {{
             match w {{ PW(h) => known }}
         }}"
    );
    let errs = e.check_source(&src);
    assert!(errs.is_empty(), "{}", errs[0].render(&src));
    let unused: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::UnusedPatternBinder)
        .collect();
    // Only `unused_tyarg`'s `t` should warn; `use_only_as_tyarg`,
    // `underscore_prefix`, and `ambient_known` must stay silent.
    assert_eq!(unused.len(), 1, "{unused:?}");
    assert!(unused[0].msg.contains("`t`"), "{}", unused[0].msg);
}

#[test]
fn nested_call_emits_exact_fixes_and_withholds_across_comments() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        record Foo { x: Nat }
        fn Foo::bar(a: Nat, b: Nat, c: Nat) → Nat { a }
        fn pair() → Nat → Nat { Foo::bar(0)(1) }
        fn triple() → Nat { Foo::bar(0)(1)(2) }
        fn commented() → Nat {
            Foo::bar(0) // keep
                (1)(2)
        }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e.take_warnings().into_iter().filter(|w| w.lint == Lint::NestedCall).collect();
    assert_eq!(ws.len(), 3, "{ws:?}");
    let pair_fix = ws[0].fix.as_ref().expect("pair fix");
    assert!(apply_one_fix(src, pair_fix).contains("Foo::bar(0, 1)"));
    let triple_fix = ws[1].fix.as_ref().expect("triple fix");
    let fixed_triple = apply_one_fix(src, triple_fix);
    assert!(fixed_triple.contains("Foo::bar(0, 1, 2)"), "{fixed_triple}");
    assert!(ws[2].fix.is_none(), "comment between `)` and `(` withholds fix");

    let mut verify = Elaborator::with_prelude().expect("prelude");
    let mut all_fixed = src.to_string();
    for fix in [triple_fix, pair_fix] {
        all_fixed.replace_range(fix.span.start..fix.span.end, &fix.replacement);
    }
    assert!(verify.check_source(&all_fixed).is_empty(), "{all_fixed}");
}

#[test]
fn manual_list_construction_emits_fix_only_in_checking_position_and_without_comments() {
    let mut e = with_standard_list();
    let src = r#"
        import list;
        fn checked() → List<Nat> { Cons(1, Cons(2, Nil)) }
        fn inferred() → List<Nat> { let xs = Cons(1, Nil); xs }
        fn commented() → List<Nat> {
            Cons(
                // keep
                1,
                Nil
            )
        }
    "#;
    e.elab_module_source("manual_list_fixes", src).expect("source checks");
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::ManualListConstruction)
        .collect();
    assert_eq!(ws.len(), 3, "{ws:?}");
    let checked_fix = ws[0].fix.as_ref().expect("checking-position list fix");
    assert_eq!(checked_fix.replacement, "[1, 2]");
    let fixed = apply_one_fix(src, checked_fix);
    let mut verify = with_standard_list();
    verify.elab_module_source("manual_list_fixes_v", &fixed).expect("fixed checks");
    assert!(ws[1].fix.is_none(), "inferring-position list literal cannot be autofixed safely");
    assert!(ws[2].fix.is_none(), "comment inside Cons spine withholds fix");
}

#[test]
fn redundant_false_elim_warns_and_fixes_to_absurd() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        inductive Empty {}
        theorem false_elim<P>(h: Empty): P { match h {} }
        theorem drop_it(h: 0 = 1): Nat { false_elim(absurd(h)) }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::RedundantFalseElim)
        .collect();
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert_eq!(ws[0].lint.name(), "redundant-false-elim");
    let fix = ws[0].fix.as_ref().expect("exact fix");
    assert_eq!(fix.replacement, "absurd(h)");
    let fixed = apply_one_fix(src, fix);
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn nested_rewrite_warns_on_call_form_and_ignores_block_statements() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        theorem nested(a: Nat, b: Nat, c: Nat, p: a = b, q: b = c): a = c {
            rewrite(p, rewrite(q, refl))
        }
        theorem stmts(a: Nat, b: Nat, c: Nat, p: a = b, q: b = c): a = c {
            rewrite p;
            rewrite q;
            refl
        }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::NestedRewrite)
        .collect();
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert_eq!(ws[0].lint.name(), "nested-rewrite");
    let fix = ws[0].fix.as_ref().expect("exact fix");
    assert_eq!(fix.replacement, "rewrite(p, q, refl)");
    let fixed = apply_one_fix(src, fix);
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn review_j_rewrite_and_cong_fn_probed_and_fixable() {
    let src = "
        theorem cong_fn<A, B>(f: A → B, {a: A}, {b: A}, p: a = b): f(a) = f(b) {
            j(p, λ y _ => f(a) = f(y), refl)
        }
        theorem via_j_sym(a: Nat, b: Nat, h: a = b): Succ(a) = Succ(b) {
            j(sym(h), λ x _ => Succ(x) = Succ(b), refl)
        }
        theorem via_j_plain(a: Nat, b: Nat, h: a = b): Succ(b) = Succ(a) {
            j(h, λ x _ => Succ(x) = Succ(a), refl)
        }
        theorem via_cong_fn(a: Nat, b: Nat, h: a = b): Succ(a) = Succ(b) {
            cong_fn(λ x => Succ(x), h)
        }
        theorem Nat::cong(f: Nat → Nat, {a: Nat}, {b: Nat}, p: a = b): f(a) = f(b) {
            j(p, λ y _ => f(a) = f(y), refl)
        }
        theorem via_nat_cong(a: Nat, b: Nat, h: a = b): Succ(a) = Succ(b) {
            Nat::cong(λ x => Succ(x), h)
        }
        fn Nat::keep_eq(self n: Nat, m: Nat, h: n = m) → n = m { h }
        theorem j_with_paren_receiver_case(a: Nat, b: Nat, h: a = b): b = a {
            j(h, λ y _ => y = a, (a).keep_eq(a, refl))
        }
        theorem dependent_j_uses_proof(a: Nat, b: Nat, h: a = b): j(h, λ y _ => a = y, refl) = h {
            j(h, λ y q => j(q, λ z _ => a = z, refl) = q, refl)
        }
    ";
    // Silent outside review mode.
    let mut plain = Elaborator::with_prelude().expect("prelude");
    let errs = plain.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    assert!(plain.take_warnings().iter().all(|w| w.lint != Lint::JRewrite && w.lint != Lint::RedundantCongFn));

    // Verified findings and fixes in review mode.
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws = e.take_warnings();
    let j_ws: Vec<_> = ws.iter().filter(|w| w.lint == Lint::JRewrite).collect();
    let c_ws: Vec<_> = ws.iter().filter(|w| w.lint == Lint::RedundantCongFn).collect();
    // `cong_fn`, `via_j_sym`, `via_j_plain`, `Nat::cong`, and `j_with_paren_receiver_case`
    // rewrite; `dependent_j_uses_proof` uses its 2nd binder `q` and stays silent.
    assert_eq!(j_ws.len(), 5, "{j_ws:?}");
    assert_eq!(c_ws.len(), 2, "{c_ws:?}");
    assert_eq!(j_ws[1].fix.as_ref().expect("fix").replacement, "rewrite(h, refl)");
    assert_eq!(j_ws[2].fix.as_ref().expect("fix").replacement, "rewrite(sym(h), refl)");
    assert_eq!(j_ws[4].fix.as_ref().expect("fix").replacement, "rewrite(sym(h), (a).keep_eq(a, refl))");
    assert_eq!(c_ws[0].fix.as_ref().expect("fix").replacement, "cong(h)");
    assert_eq!(c_ws[1].fix.as_ref().expect("fix").replacement, "cong(h)");

    let mut fixes: Vec<_> = ws.iter().filter_map(|w| w.fix.clone()).collect();
    fixes.sort_by_key(|f| f.span.start);
    let mut fixed = src.to_string();
    for f in fixes.iter().rev() {
        fixed.replace_range(f.span.start..f.span.end, &f.replacement);
    }
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn redundant_eq_combinator_warns_and_fixes_outside_types() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        theorem t_refl_l(a: Nat, b: Nat, h: a = b): a = b { trans(refl, h) }
        theorem t_refl_r(a: Nat, b: Nat, h: a = b): a = b { trans(h, refl) }
        theorem s_sym(a: Nat, b: Nat, h: a = b): a = b { sym(sym(h)) }
        theorem s_refl(a: Nat): a = a { sym(refl) }
        // In a type signature, `sym(sym(h))` and `trans(h, refl)` are under test, not redundant proof noise.
        theorem in_sig(a: Nat, b: Nat, h: a = b, p: sym(sym(h)) = trans(h, refl)): sym(sym(h)) = trans(h, refl) { p }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::RedundantEqCombinator)
        .collect();
    assert_eq!(ws.len(), 4, "{ws:?}");
    assert_eq!(ws[0].lint.name(), "redundant-eq-combinator");
    assert_eq!(ws[0].fix.as_ref().expect("fix").replacement, "h");
    assert_eq!(ws[1].fix.as_ref().expect("fix").replacement, "h");
    assert_eq!(ws[2].fix.as_ref().expect("fix").replacement, "h");
    assert_eq!(ws[3].fix.as_ref().expect("fix").replacement, "refl");

    let mut fixed = src.to_string();
    for w in ws.iter().rev() {
        let f = w.fix.as_ref().expect("fix");
        fixed.replace_range(f.span.start..f.span.end, &f.replacement);
    }
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn match_function_application_emits_safe_fix() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    let src = "
        inductive Ok { MkOk }
        inductive No {}
        inductive Bit { B0, B1 }
        fn Bit::is0(b: Bit) → Type { match b { B0 => Ok, B1 => No } }
        theorem drop_all(b: Bit): Bit::is0(b) → Bit::is0(b) {
            λ h => (match b as λ x => Bit::is0(x) → Bit::is0(x) {
                B0 => λ u => u,
                B1 => λ no => no,
            })(h)
        }
        theorem drop_partial(): (b: Bit) → Bit::is0(b) → Bit::is0(b) {
            λ b h => (match b as λ x => Bit::is0(x) → Bit::is0(x) {
                B0 => λ u => u,
                B1 => λ no => no,
            })(h)
        }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::MatchFunctionApplication)
        .collect();
    assert_eq!(ws.len(), 2, "{ws:?}");
    let mut fixed = src.to_string();
    for w in ws.iter().rev() {
        let f = w.fix.as_ref().expect("exact fix");
        fixed.replace_range(f.span.start..f.span.end, &f.replacement);
    }
    assert!(!fixed.contains(")(h)"), "{fixed}");
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn redundant_match_motive_handles_parenthesized_scrutinee_and_eqbind() {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let src = "
        inductive Bit { B0, B1 }
        fn paren_scrut(b: Bit) → Bit {
            match (b) as λ _ => Bit {
                B0 => B1,
                B1 => B0,
            }
        }
        fn eq_scrut(b: Bit) → b = b {
            match h: b as λ x => x = x {
                B0 => refl,
                B1 => refl,
            }
        }
        fn with_comment(b: Bit) → Bit {
            match (b) // keep comment
            as λ _ => Bit {
                B0 => B1,
                B1 => B0,
            }
        }
    ";
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::RedundantMatchMotive)
        .collect();
    assert_eq!(ws.len(), 3, "{ws:?}");
    assert!(ws[0].fix.is_some(), "paren_scrut should have a fix");
    assert!(ws[1].fix.is_some(), "eq_scrut should have a fix");
    assert!(ws[2].fix.is_none(), "comment inside motive gap must withhold fix");

    let mut fixed = src.to_string();
    for w in ws.iter().rev() {
        if let Some(f) = &w.fix {
            fixed.replace_range(f.span.start..f.span.end, &f.replacement);
        }
    }
    assert!(fixed.contains("match (b) {"), "{fixed}");
    assert!(fixed.contains("match h: b {"), "{fixed}");
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn review_redundant_match_convoy_probed_and_fixable() {
    let src = "
        inductive Ok { MkOk }
        inductive No {}
        inductive Bit { B0, B1 }
        fn Bit::flip(b: Bit) → Bit { match b { B0 => B1, B1 => B0 } }
        fn Bit::is0(b: Bit) → Type { match b { B0 => Ok, B1 => No } }

        theorem hyp_convoy(b: Bit, h: Bit::is0(b)): Bit::is0(b) {
            (match b as λ s => Bit::is0(s) → Bit::is0(s) {
                B0 => λ (u: Ok) => u,
                B1 => λ no => no,
            })(h)
        }

        theorem eq_convoy(b: Bit): Bit::flip(b) = Bit::flip(b) {
            (match Bit::flip(b) as λ s => Bit::flip(b) = s → Bit::flip(b) = Bit::flip(b) {
                B0 => λ eq => trans(eq, sym(eq)),
                B1 => λ _ => refl,
            })(refl)
        }

        // Covered by MatchFunctionApplication, must not double-warn as RedundantMatchConvoy.
        theorem via_lam(b: Bit): Bit::is0(b) → Bit::is0(b) {
            λ h => (match b as λ s => Bit::is0(s) → Bit::is0(s) {
                B0 => λ u => u,
                B1 => λ no => no,
            })(h)
        }
    ";
    // Silent outside review mode.
    let mut plain = Elaborator::with_prelude().expect("prelude");
    let errs = plain.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    assert!(plain.take_warnings().iter().all(|w| w.lint != Lint::RedundantMatchConvoy));

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws = e.take_warnings();
    let convoys: Vec<_> = ws.iter().filter(|w| w.lint == Lint::RedundantMatchConvoy).collect();
    assert_eq!(convoys.len(), 2, "{convoys:?}");
    assert_eq!(convoys[0].lint.name(), "redundant-match-convoy");
    let f0 = convoys[0].fix.as_ref().expect("hyp convoy fix");
    let f1 = convoys[1].fix.as_ref().expect("eq convoy fix");
    assert!(f0.replacement.contains("match b {"), "{}", f0.replacement);
    assert!(f0.replacement.contains("B0 => h,"), "{}", f0.replacement);
    assert!(f1.replacement.contains("match eq: Bit::flip(b) {"), "{}", f1.replacement);
    assert!(f1.replacement.contains("B0 => trans(eq, sym(eq)),"), "{}", f1.replacement);

    let mut fixed = src.to_string();
    for f in [f1, f0] {
        fixed.replace_range(f.span.start..f.span.end, &f.replacement);
    }
    let mut verify = Elaborator::with_prelude().expect("prelude");
    assert!(verify.check_source(&fixed).is_empty(), "{fixed}");
}

#[test]
fn review_j_rewrite_nested_chains_inferred_and_controls() {
    let src = "
        inductive PairNat { MkPair(x: Nat, y: Nat) }
        fn pair_fn(a: Nat, b: Nat) → PairNat { MkPair(a, b) }

        // 1. Nested non-dependent `j`-chain in checking position (mix of plain + `sym`):
        //    must emit ONE warning (`rewrite(sym(e1), e2, h)`) and suppress inner duplicate.
        theorem nested_check(a1, a2, b1, b2: Nat, e1: a1 = a2, e2: b2 = b1, h: pair_fn(a1, b1) = MkPair(0, 0)):
            pair_fn(a2, b2) = MkPair(0, 0)
        {
            j(e1, λ gx _ => pair_fn(gx, b2) = MkPair(0, 0),
                j(sym(e2), λ lx _ => pair_fn(a1, lx) = MkPair(0, 0), h))
        }

        // 2. Comment inside an inner motive of a nested chain withholds the fix.
        theorem nested_comment_withholds_fix(a1, a2, b1, b2: Nat, e1: a1 = a2, e2: b1 = b2, h: pair_fn(a1, b1) = MkPair(0, 0)):
            pair_fn(a2, b2) = MkPair(0, 0)
        {
            j(e1, λ gx _ => pair_fn(gx, b2) = MkPair(0, 0),
                j(e2, // keep comment
                    λ lx _ => pair_fn(a1, lx) = MkPair(0, 0), h))
        }

        // 3. True inference position (unannotated `let` RHS): single `j` and nested `j`-chain
        //    use `in :=` with innermost equation applied first (`rewrite(e2, e1, in := h)`),
        //    and suppress duplicate inner warnings.
        theorem inferred_single(a, b: Nat, c: PairNat, eq: a = b, h1: pair_fn(a, 0) = c, h2: c = MkPair(0, 0)):
            pair_fn(b, 0) = MkPair(0, 0)
        {
            let step = j(eq, λ x _ => pair_fn(x, 0) = c, h1);
            trans(step, h2)
        }

        theorem inferred_nested(a1, a2, b1, b2: Nat, c: PairNat, e1: a1 = a2, e2: b1 = b2,
            h1: pair_fn(a1, b1) = c, h2: c = MkPair(0, 0)):
            pair_fn(a2, b2) = MkPair(0, 0)
        {
            let step = j(e1, λ gx _ => pair_fn(gx, b2) = c,
                j(e2, λ lx _ => pair_fn(a1, lx) = c, h1));
            trans(step, h2)
        }

        // 4. Non-dependent `j` in checking position where goal hides `a` behind a defined
        //    proposition whose WHNF over-unfolds `wrap_nat`: single-step head unfolding in
        //    `rewrite_motive` lets goal-form `rewrite` work directly (including when both
        //    the source hypothesis and the goal are wrapped).
        fn wrap_nat(n: Nat) → Nat { match n { Zero => 0, Succ(k) => k } }
        fn WrapEq(n: Nat) → Type { wrap_nat(n) = 0 }
        theorem defined_prop_goal(a, b: Nat, eq: wrap_nat(a) = b, hb: b = 0): WrapEq(a) {
            j(sym(eq), λ x _ => x = 0, hb)
        }
        theorem defined_prop_both_wrapped(a, b: Nat, eq: wrap_nat(a) = wrap_nat(b), ha: WrapEq(a)): WrapEq(b) {
            j(eq, λ x _ => x = 0, ha)
        }

        // 5. Truly-dependent `j` and selective-occurrence controls: must stay silent.
        theorem dep_only(a, b: Nat, h: a = b): j(h, λ y _ => a = y, refl) = h {
            j(h, λ y q => j(q, λ z _ => a = z, refl) = q, refl)
        }
        theorem selective_occurrence_inferred(a, b: Nat, eq: a = b, h1: pair_fn(a, a) = MkPair(0, 0)):
            pair_fn(b, a) = MkPair(0, 0)
        {
            // Unannotated `let` (inference position): only rewrites the first occurrence of `a`;
            // `rewrite(eq, in := h1)` would rewrite both and infer `pair_fn(b, b) = MkPair(0, 0)`,
            // which does not convert to `pair_fn(b, a) = MkPair(0, 0)`, so JRewrite must stay silent.
            let step = j(eq, λ x _ => pair_fn(x, a) = MkPair(0, 0), h1);
            step
        }
    ";

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_review_lints(true);
    let errs = e.check_source(src);
    assert!(errs.is_empty(), "{}", errs[0].render(src));
    let ws: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == Lint::JRewrite)
        .collect();
    // Expect exactly 6 findings: nested_check, nested_comment_withholds_fix,
    // inferred_single, inferred_nested, defined_prop_goal, defined_prop_both_wrapped.
    // `dep_only` and `selective_occurrence_inferred` must stay silent, and no
    // duplicate inner `j` warnings may appear.
    assert_eq!(ws.len(), 6, "{ws:?}");
    assert_eq!(ws[0].fix.as_ref().expect("nested_check fix").replacement, "rewrite(sym(e1), e2, h)");
    assert!(ws[1].fix.is_none(), "comment inside nested chain must withhold fix");
    assert_eq!(ws[2].fix.as_ref().expect("inferred_single fix").replacement, "rewrite(eq, in := h1)");
    assert_eq!(ws[3].fix.as_ref().expect("inferred_nested fix").replacement, "rewrite(e2, e1, in := h1)");
    assert_eq!(ws[4].fix.as_ref().expect("defined_prop_goal fix").replacement, "rewrite(eq, hb)");
    assert_eq!(ws[5].fix.as_ref().expect("defined_prop_both_wrapped fix").replacement, "rewrite(sym(eq), ha)");

    let mut fixes: Vec<_> = ws.iter().filter_map(|w| w.fix.clone()).collect();
    fixes.sort_by_key(|f| f.span.start);
    let mut fixed = src.to_string();
    for f in fixes.iter().rev() {
        fixed.replace_range(f.span.start..f.span.end, &f.replacement);
    }
    let mut verify = Elaborator::with_prelude().expect("prelude");
    let verrs = verify.check_source(&fixed);
    assert!(verrs.is_empty(), "fixed source failed to check:\n{}\n---\n{fixed}", verrs[0].render(&fixed));
}
