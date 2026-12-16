//! Declaration-slice replay (`docs/infrastructure/declaration-slice-replay-design.md`): after
//! an edit, `check_module_delta_from` reproduces the unchanged items of a
//! module from its previous delta and elaborates the rest, and what comes out
//! is what fresh elaboration produces — the same Ψ, the same events, the same
//! scope, the same warnings. Each edit shape below states which items may
//! replay; the negative shapes are the ones where nothing after the edit may.
//!
//! Every shape runs at gate width one and four: replayed bindings are
//! rechecked on the elaborator's thread whatever the width, beside the pool
//! the elaborated items use.

use heather_elab::{Elaborator, ModuleDelta, ModuleDependencyIdentity, SliceReport};

use crate::support;

const ADD: &str = "fn add(m: Nat, n: Nat) -> Nat {
    match m {
        Zero => n,
        Succ(k, ih) => Succ(ih),
    }
}";
const DOUBLE: &str = "fn double(n: Nat) -> Nat { add(n, n) }";
const ADD_ZERO_A: &str = "theorem add_zero(n: Nat): add(n, 0) = n {
    match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }
}";
const DOUBLE_ZERO: &str = "theorem double_zero(): double(0) = 0 { refl }";
const TRIPLE: &str = "fn triple(n: Nat) -> Nat { add(n, double(n)) }";

fn module(items: &[&str]) -> String {
    items.join("\n\n") + "\n"
}

fn base() -> String {
    module(&[ADD, DOUBLE, ADD_ZERO_A, DOUBLE_ZERO, TRIPLE])
}

fn elaborator(workers: usize) -> Elaborator {
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_kernel_workers(workers);
    e
}

fn fresh(workers: usize, src: &str) -> (Elaborator, ModuleDelta) {
    let mut e = elaborator(workers);
    let delta = e
        .check_module_delta("m", src, ModuleDependencyIdentity::default())
        .unwrap_or_else(|errs| panic!("the fixture must check: {}", errs[0].render(src)));
    (e, delta)
}

fn sliced(workers: usize, previous: &ModuleDelta, src: &str) -> (Elaborator, ModuleDelta, SliceReport) {
    let mut e = elaborator(workers);
    let (delta, report) = e
        .check_module_delta_from("m", src, ModuleDependencyIdentity::default(), previous)
        .unwrap_or_else(|errs| panic!("the edited fixture must check: {}", errs[0].render(src)));
    (e, delta, report)
}

fn warnings(delta: &ModuleDelta) -> Vec<(String, usize, usize)> {
    delta.warnings().iter().map(|w| (w.msg.clone(), w.span.start, w.span.end)).collect()
}

/// The sliced check of `edited` against `previous` equals a fresh check of
/// `edited`, and did what the shape says.
fn same_as_fresh(previous: &ModuleDelta, edited: &str, expect: SliceReport, shape: &str) {
    for workers in [1usize, 4] {
        let (fresh_elab, fresh_delta) = fresh(workers, edited);
        let (sliced_elab, sliced_delta, report) = sliced(workers, previous, edited);
        assert_eq!(report, expect, "{shape}, width {workers}: what the pass did");
        assert_eq!(
            sliced_delta.to_image_bytes(),
            fresh_delta.to_image_bytes(),
            "{shape}, width {workers}: the delta (Ψ, events, scope)"
        );
        assert_eq!(sliced_delta.items(), fresh_delta.items(), "{shape}, width {workers}: the slices");
        assert_eq!(warnings(&sliced_delta), warnings(&fresh_delta), "{shape}, width {workers}: warnings");
        assert_eq!(sliced_elab.psi(), fresh_elab.psi(), "{shape}, width {workers}: the elaborator's Ψ");
        // The world is usable afterwards, the same way: a consumer of the
        // edited module checks in both.
        for e in [fresh_elab, sliced_elab] {
            let mut e = e;
            let consumer = "import m;\ntheorem t3(): triple(1) = 3 { refl }\n";
            let errs = e.check_module_delta("consumer", consumer, ModuleDependencyIdentity::default());
            assert!(errs.is_ok(), "{shape}, width {workers}: the consumer checks after");
        }
    }
}

#[test]
fn slices_partition_the_delta() {
    let (_, delta) = fresh(1, &base());
    let items = delta.items();
    assert_eq!(items.len(), 5);
    let mut psi = 0;
    let mut events = 0;
    for (item, text) in items.iter().zip([ADD, DOUBLE, ADD_ZERO_A, DOUBLE_ZERO, TRIPLE]) {
        assert_eq!(item.text(), text);
        assert_eq!(item.psi.start, psi, "contiguous Ψ ranges");
        assert_eq!(item.events.start, events, "contiguous event ranges");
        psi = item.psi.end;
        events = item.events.end;
        assert!(!item.psi.is_empty(), "every declaration lands in Ψ");
    }
    assert_eq!(psi, delta.binding_count(), "the slices cover the extension");
}

#[test]
fn the_same_source_replays_every_item() {
    let (_, previous) = fresh(1, &base());
    same_as_fresh(&previous, &base(), SliceReport { replayed: 5, elaborated: 0, forced: 0 }, "unchanged");
}

#[test]
fn an_appended_declaration_replays_everything_before_it() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, DOUBLE, ADD_ZERO_A, DOUBLE_ZERO, TRIPLE, "fn quad(n: Nat) -> Nat { double(double(n)) }"]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 5, elaborated: 1, forced: 0 }, "append");
}

/// The edit the design is for: a proof edit re-elaborates the theorem, its
/// opaque binding comes out identical, and everything after it replays.
#[test]
fn a_proof_body_edit_replays_the_declarations_after_it() {
    let (_, previous) = fresh(1, &base());
    let proof_b = "theorem add_zero(n: Nat): add(n, 0) = n {
    @sym(n, add(n, 0), @sym(add(n, 0), n, match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }))
}";
    let edited = module(&[ADD, DOUBLE, proof_b, DOUBLE_ZERO, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 4, elaborated: 1, forced: 0 }, "proof edit");
}

/// A theorem whose statement carries data keeps its proof sealed, and a
/// declaration that projects its witness opens it
/// (`issues/theorem-witness-unfolding.md`). `WIT_B` is another proof of the
/// same statement with the same witness, so every opener still checks.
const WIT_REC: &str = "record Wit { n: Nat, ok: n = 2 }";
const WIT_A: &str = "theorem wit(): Wit { Wit(n := 2, ok := refl) }";
const WIT_B: &str = "theorem wit(): Wit { Wit(n := add(1, 1), ok := refl) }";
const OPENER: &str = "theorem wit_two(): wit().n = 2 { refl }";

/// The firewall still holds for a sealed proof nobody opened: editing it
/// re-elaborates only the theorem itself.
#[test]
fn an_unopened_sealed_proof_edit_replays_the_declarations_after_it() {
    let (_, previous) = fresh(1, &module(&[ADD, WIT_REC, WIT_A, DOUBLE, TRIPLE]));
    let edited = module(&[ADD, WIT_REC, WIT_B, DOUBLE, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 4, elaborated: 1, forced: 0 }, "unopened sealed proof");
}

/// Editing a sealed proof re-elaborates exactly the declarations that opened
/// it: the opener computed with the old proof, the rest did not.
#[test]
fn an_opened_sealed_proof_edit_re_elaborates_its_openers() {
    let (_, previous) = fresh(1, &module(&[ADD, WIT_REC, WIT_A, OPENER, DOUBLE, TRIPLE]));
    let opener = previous.items().iter().find(|i| i.text() == OPENER).expect("the opener's slice");
    assert!(!opener.unsealed.is_empty(), "the opener records the proof it opened");
    let others = previous.items().iter().filter(|i| i.text() != OPENER);
    assert!(others.clone().all(|i| i.unsealed.is_empty()), "nothing else opens a proof");
    let edited = module(&[ADD, WIT_REC, WIT_B, OPENER, DOUBLE, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 4, elaborated: 2, forced: 0 }, "opened sealed proof");
}

#[test]
fn forward_demand_preserves_opened_proofs_but_disables_positional_replay() {
    let src = "import d;
        fn before() -> Nat { 1 }
        fn middle() -> Nat { after() }
        fn after() -> Nat { 3 }
        theorem wit_two(): wit().n = 2 { refl }";
    let deps = ModuleDependencyIdentity::default();
    for workers in [1, 4] {
        let with_dep = |wit: &str| {
            let mut e = elaborator(workers);
            e.check_module_delta("d", &module(&[ADD, WIT_REC, wit]), deps.clone()).unwrap();
            e
        };
        for check in [false, true] {
            let mut e = with_dep(WIT_A);
            let prefix = e.psi().clone();
            let delta = if check {
                e.check_module_delta("c", src, deps.clone()).unwrap()
            } else {
                e.elab_module_delta("c", src, deps.clone()).unwrap()
            };
            let decoded = ModuleDelta::from_image_bytes(&delta.to_image_bytes(), prefix, Default::default())
                .unwrap().with_warnings(delta.warnings().to_vec()).unwrap();
            assert_eq!(decoded.opened_dependency_indices().count(), 1);
            with_dep(WIT_A).replay_module_delta(&decoded, &deps).unwrap();
            assert!(matches!(
                with_dep(WIT_B).replay_module_delta(&decoded, &deps),
                Err(heather_elab::ModuleReplayError::OpenedProofChanged)
            ));
            let edited = src.replace("after() -> Nat { 3 }", "after() -> Nat { 4 }");
            let (_, report) = with_dep(WIT_A).check_module_delta_from("c", &edited, deps.clone(), &decoded).unwrap();
            assert_eq!(report.replayed, 0, "commit order is not a source index");
        }
    }
}

/// A module that opened a dependency's sealed proof is not replayed whole
/// over a dependency whose proof changed under the same statement: the
/// interface is the same, the computation is not. Over the same proof it is.
#[test]
fn a_module_image_that_opened_a_changed_dependency_proof_is_a_miss() {
    let dep = |wit: &str| module(&[ADD, WIT_REC, wit]);
    let client = "import d;\ntheorem wit_two(): wit().n = 2 { refl }\nfn after() -> Nat { 3 }\n";
    let with_dep = |wit: &str| {
        let mut e = elaborator(1);
        e.check_module_delta("d", &dep(wit), ModuleDependencyIdentity::default()).expect("the dependency checks");
        e
    };
    let mut first = with_dep(WIT_A);
    let delta = first.check_module_delta("c", client, ModuleDependencyIdentity::default()).expect("the client checks");
    assert_eq!(delta.opened_dependency_indices().count(), 1, "the client opened `wit`");
    let mut same = with_dep(WIT_A);
    assert!(same.replay_module_delta(&delta, &ModuleDependencyIdentity::default()).is_ok());
    let mut changed = with_dep(WIT_B);
    assert!(matches!(
        changed.replay_module_delta(&delta, &ModuleDependencyIdentity::default()),
        Err(heather_elab::ModuleReplayError::OpenedProofChanged)
    ));
    // The slice path then re-elaborates the opener alone; the import and
    // `after` replay.
    let (_, report) = changed
        .check_module_delta_from("c", client, ModuleDependencyIdentity::default(), &delta)
        .expect("the client checks over the new proof");
    assert_eq!(report, SliceReport { replayed: 2, elaborated: 1, forced: 0 });
}

/// A forward call rules out replaying a source prefix. Whole-module replay
/// still needs the imported proofs opened on either side of the call.
#[test]
fn forward_demand_preserves_opened_dependency_proofs() {
    let client = module(&[
        "import d;", OPENER, TRIPLE, DOUBLE,
        "theorem other_two(): other().n = 2 { refl }",
    ]);
    let id = ModuleDependencyIdentity::default();
    for workers in [1, 4] {
        let with_dep = |wit: &str| {
            let mut e = elaborator(workers);
            e.set_theorem_workers(workers);
            let dep = module(&[ADD, WIT_REC, wit, "theorem other(): Wit { Wit(n := 2, ok := refl) }"]);
            e.check_module_delta("d", &dep, id.clone()).expect("the dependency checks");
            e
        };
        for fail_fast in [false, true] {
            let mut first = with_dep(WIT_A);
            let delta = if fail_fast {
                first.elab_module_delta("c", &client, id.clone()).expect("the client elaborates")
            } else {
                first.check_module_delta("c", &client, id.clone()).expect("the client checks")
            };
            let mut same = with_dep(WIT_A);
            let decoded = ModuleDelta::from_image_bytes(
                &delta.to_image_bytes(), same.psi().clone(), heather_elab::ModuleImageLimits::default(),
            ).expect("the reordered image decodes");
            let (_, report) = with_dep(WIT_A).check_module_delta_from("c", &client, id.clone(), &decoded).unwrap();
            assert_eq!(report.replayed, 0, "commit order is not a source prefix");
            assert_eq!(decoded.opened_dependencies_count(), 2);
            same.replay_module_delta(&decoded, &id).expect("unchanged proofs replay");
            assert!(matches!(
                with_dep(WIT_B).replay_module_delta(&decoded, &id),
                Err(heather_elab::ModuleReplayError::OpenedProofChanged)
            ));
        }
    }
}

/// Two proof edits: the prefix is restored after each, so only the two
/// theorems are elaborated.
#[test]
fn two_proof_edits_each_restore_the_prefix() {
    let with_two = module(&[ADD, DOUBLE, ADD_ZERO_A, DOUBLE_ZERO, TRIPLE, "theorem triple_zero(): triple(0) = 0 { refl }"]);
    let (_, previous) = fresh(1, &with_two);
    let edited = module(&[
        ADD,
        DOUBLE,
        "theorem add_zero(n: Nat): add(n, 0) = n {
    @sym(n, add(n, 0), @sym(add(n, 0), n, match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }))
}",
        DOUBLE_ZERO,
        TRIPLE,
        "theorem triple_zero(): triple(0) = 0 {\n    refl\n}",
    ]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 4, elaborated: 2, forced: 0 }, "two proof edits");
}

/// A comment or reformatting inside a definition: the text differs, the
/// contribution does not, so the rest replays.
#[test]
fn a_formatting_edit_replays_the_declarations_after_it() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, "fn double(n: Nat) -> Nat {\n    // twice\n    add(n, n)\n}", ADD_ZERO_A, DOUBLE_ZERO, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 4, elaborated: 1, forced: 0 }, "formatting");
}

/// A changed `fn` body changes its binding, and every later declaration may
/// have unfolded it: nothing after it replays.
#[test]
fn a_definition_body_edit_re_elaborates_everything_after_it() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, "fn double(n: Nat) -> Nat { add(n, add(n, 0)) }", ADD_ZERO_A, DOUBLE_ZERO, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 1, elaborated: 4, forced: 0 }, "fn body edit");
}

#[test]
fn an_inserted_declaration_re_elaborates_everything_after_it() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, "fn one() -> Nat { 1 }", DOUBLE, ADD_ZERO_A, DOUBLE_ZERO, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 1, elaborated: 5, forced: 0 }, "insert");
}

#[test]
fn a_deleted_declaration_re_elaborates_everything_after_it() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, DOUBLE, ADD_ZERO_A, TRIPLE]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 3, elaborated: 1, forced: 0 }, "delete");
}

#[test]
fn reordered_declarations_re_elaborate_from_the_first_moved_one() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, DOUBLE, ADD_ZERO_A, TRIPLE, DOUBLE_ZERO]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 3, elaborated: 2, forced: 0 }, "reorder");
}

#[test]
fn a_rename_re_elaborates_everything_after_it() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[
        ADD,
        "fn dbl(n: Nat) -> Nat { add(n, n) }",
        ADD_ZERO_A,
        "theorem double_zero(): dbl(0) = 0 { refl }",
        "fn triple(n: Nat) -> Nat { add(n, dbl(n)) }",
    ]);
    same_as_fresh(&previous, &edited, SliceReport { replayed: 1, elaborated: 4, forced: 0 }, "rename");
}

/// A mutual measure group is one slice at its first member, keyed by every
/// member's text: editing the *second* member re-elaborates the group.
#[test]
fn a_mutual_group_is_one_slice_keyed_by_every_member() {
    // `decreases` states its obligations through omega over the flattened
    // measure, so the group's module sits over the library's arithmetic
    // prefix — the same image base `mutual_recursion.rs` forks.
    const EV: &str = "fn ev(n: Nat) -> Nat decreases n { match n { Zero => 1, Succ(k) => od(k) } }";
    const OD: &str = "fn od(n: Nat) -> Nat decreases n { match n { Zero => 0, Succ(k) => ev(k) } }";
    const EV4: &str = "theorem ev4(): ev(4) = 1 { refl }";
    const IMPORTS: &str = "import logic; import nat; import list; import int; import omega; import pair;";
    let image = support::semantic_test_base(&[
        ("logic", include_str!("../../../lib/std/core/logic.hthr")),
        ("bool", include_str!("../../../lib/std/core/bool.hthr")),
        ("nat", include_str!("../../../lib/std/num/nat.hthr")),
        ("option", include_str!("../../../lib/std/core/option.hthr")),
        ("pair", include_str!("../../../lib/std/core/pair.hthr")),
        ("list", include_str!("../../../lib/std/data/list.hthr")),
        ("relation", include_str!("../../../lib/std/relation/relation.hthr")),
        ("relation_props", include_str!("../../../lib/std/relation/relation_props.hthr")),
        ("algebra_rel", include_str!("../../../lib/std/algebra/algebra_rel.hthr")),
        ("algebra", include_str!("../../../lib/std/algebra/algebra.hthr")),
        ("morphism", include_str!("../../../lib/std/algebra/morphism.hthr")),
        ("int", include_str!("../../../lib/std/num/int.hthr")),
        ("omega", include_str!("../../../lib/std/tactic/omega.hthr")),
    ])
    .semantic_image();
    let over_nat = |workers: usize| {
        let mut e = image.elaborator();
        e.set_kernel_workers(workers);
        e
    };
    let src = module(&[IMPORTS, ADD, EV, OD, EV4]);
    let previous = over_nat(1)
        .check_module_delta("m", &src, ModuleDependencyIdentity::default())
        .unwrap_or_else(|errs| panic!("the group checks: {}", errs[0].render(&src)));
    // Six import items precede `add`.
    let ev_at = previous.items().iter().position(|i| i.text().starts_with("fn ev")).expect("ev's slice");
    assert_eq!(ev_at, 7);
    assert!(previous.items()[ev_at].text().contains("fn od"), "the group's slice names both members");
    assert!(previous.items()[ev_at + 1].psi.is_empty(), "the second member's own slice is empty");
    for (edited, expect, shape) in [
        // Unchanged: the group replays as one, its second member as an empty slice.
        (src.clone(), SliceReport { replayed: 10, elaborated: 0, forced: 0 }, "group unchanged"),
        // The second member's text changes without changing what it means:
        // the group's first member sees the new text and the group is
        // elaborated (the second member's own empty slice too), comes out
        // equal, and the theorem after it replays.
        (
            module(&[IMPORTS, ADD, EV, "fn od(n: Nat) -> Nat decreases n { match n { Zero => 0, Succ(k) => ev(k) }  }", EV4]),
            SliceReport { replayed: 8, elaborated: 2, forced: 0 },
            "group member reformatted",
        ),
        // The second member's body changes: the group is elaborated and so
        // is everything after it.
        (
            module(&[IMPORTS, ADD, EV, "fn od(n: Nat) -> Nat decreases n { match n { Zero => 2, Succ(k) => ev(k) } }", "theorem ev5(): ev(5) = 2 { refl }"]),
            SliceReport { replayed: 7, elaborated: 3, forced: 0 },
            "group member edited",
        ),
    ] {
        for workers in [1usize, 4] {
            let fresh_delta = over_nat(workers)
                .check_module_delta("m", &edited, ModuleDependencyIdentity::default())
                .unwrap_or_else(|errs| panic!("{shape}: {}", errs[0].render(&edited)));
            let (sliced_delta, report) = over_nat(workers)
                .check_module_delta_from("m", &edited, ModuleDependencyIdentity::default(), &previous)
                .unwrap_or_else(|errs| panic!("{shape}: {}", errs[0].render(&edited)));
            assert_eq!(report, expect, "{shape}, width {workers}");
            assert_eq!(sliced_delta.to_image_bytes(), fresh_delta.to_image_bytes(), "{shape}, width {workers}");
            assert_eq!(sliced_delta.items(), fresh_delta.items(), "{shape}, width {workers}");
        }
    }
}

/// A previous delta from a different dependency world replays nothing.
#[test]
fn a_different_dependency_world_replays_nothing() {
    let (_, previous) = fresh(1, &base());
    let mut e = elaborator(1);
    e.check_module_delta("extra", "fn extra() -> Nat { 0 }\n", ModuleDependencyIdentity::default())
        .expect("extra checks");
    let (delta, report) = e
        .check_module_delta_from("m", &base(), ModuleDependencyIdentity::default(), &previous)
        .expect("checks");
    assert_eq!(report, SliceReport { replayed: 0, elaborated: 5, forced: 0 });
    let mut plain = elaborator(1);
    plain.check_module_delta("extra", "fn extra() -> Nat { 0 }\n", ModuleDependencyIdentity::default()).unwrap();
    let fresh_delta = plain.check_module_delta("m", &base(), ModuleDependencyIdentity::default()).unwrap();
    assert_eq!(delta.to_image_bytes(), fresh_delta.to_image_bytes());
}

/// A slice whose binding was tampered with is refused by the kernel, rolled
/// back, and the item elaborated instead; the result is still fresh
/// elaboration's.
#[test]
fn a_forged_slice_is_refused_and_the_item_elaborated() {
    use heather_kernel::term::{GlobalBinding, Term};
    let (_, mut previous) = fresh(1, &base());
    let at = previous.items()[0].psi.start;
    let GlobalBinding::Tm { body, .. } = &mut previous.extension_mut()[at] else { unreachable!() };
    *body = Some(heather_kernel::rc::Rc::new(Term::TmNat));
    for workers in [1usize, 4] {
        let (_, fresh_delta) = fresh(workers, &base());
        let (_, sliced_delta, report) = sliced(workers, &previous, &base());
        assert_eq!(sliced_delta.to_image_bytes(), fresh_delta.to_image_bytes(), "width {workers}");
        // `add` is elaborated (its forged slice was refused) and comes out
        // different from the forged binding, so the prefix is broken and
        // nothing after it replays either.
        assert_eq!(report, SliceReport { replayed: 0, elaborated: 5, forced: 0 }, "width {workers}");
    }
}

/// An edit that breaks the module reports what fresh elaboration reports,
/// and the elaborator is usable afterwards.
#[test]
fn a_broken_edit_reports_the_fresh_errors() {
    let (_, previous) = fresh(1, &base());
    let edited = module(&[ADD, DOUBLE, "theorem add_zero(n: Nat): add(n, 0) = n { refl }", DOUBLE_ZERO, TRIPLE]);
    let mut plain = elaborator(1);
    let Err(fresh_errs) = plain.check_module_delta("m", &edited, ModuleDependencyIdentity::default()) else {
        panic!("the edit breaks the proof")
    };
    let mut e = elaborator(1);
    let Err(sliced_errs) =
        e.check_module_delta_from("m", &edited, ModuleDependencyIdentity::default(), &previous)
    else {
        panic!("the edit breaks the proof")
    };
    let render = |errs: &Vec<heather_elab::ElabError>| errs.iter().map(|e| e.render(&edited)).collect::<Vec<_>>();
    assert_eq!(render(&sliced_errs), render(&fresh_errs));
    // Usable afterwards, with no plan left behind.
    e.check_module_delta("again", "fn z() -> Nat { 0 }\n", ModuleDependencyIdentity::default()).expect("checks");
}

/// `--only` (`docs/infrastructure/check-only-design.md`): a forced item is elaborated from
/// source over an exact prefix, every other item replays, and the result is
/// the fresh elaboration's — for an unchanged source, where nothing would
/// have been elaborated otherwise, and for a name in a mutual group.
#[test]
fn a_forced_item_is_elaborated_and_the_rest_replays() {
    let src = base();
    let (_, previous) = fresh(1, &src);
    for workers in [1usize, 4] {
        let (fresh_elab, fresh_delta) = fresh(workers, &src);
        let mut e = elaborator(workers);
        let force = ["double_zero".to_string()].into_iter().collect();
        let (delta, report, met) = e
            .check_module_delta_only("m", &src, ModuleDependencyIdentity::default(), &previous, force)
            .unwrap_or_else(|refused| panic!("{}", refused.errors[0].render(&src)));
        assert_eq!(report, SliceReport { replayed: 4, elaborated: 1, forced: 1 }, "width {workers}");
        assert_eq!(met, ["double_zero".to_string()].into_iter().collect(), "width {workers}");
        assert_eq!(delta.to_image_bytes(), fresh_delta.to_image_bytes(), "width {workers}: the delta");
        assert_eq!(delta.items(), fresh_delta.items(), "width {workers}: the slices");
        assert_eq!(e.psi(), fresh_elab.psi(), "width {workers}: Ψ");
    }
    // A name nothing declares is reported as unmet, and forces nothing.
    let mut e = elaborator(1);
    let force = ["nope".to_string()].into_iter().collect();
    let (_, report, met) = e
        .check_module_delta_only("m", &src, ModuleDependencyIdentity::default(), &previous, force)
        .unwrap_or_else(|refused| panic!("{}", refused.errors[0].render(&src)));
    assert_eq!(report, SliceReport { replayed: 5, elaborated: 0, forced: 0 });
    assert!(met.is_empty());
}

/// A pass that refuses another item still elaborated the forced one, and
/// its refusal says so: `heather check list::decl` reports the target's own
/// verdict beside the module's (docs/infrastructure/cli-design.md §11.1.8).
#[test]
fn a_refusal_names_the_forced_items_it_met() {
    let (_, previous) = fresh(1, &base());
    let broken = module(&[ADD, DOUBLE, ADD_ZERO_A, DOUBLE_ZERO, TRIPLE, "theorem wrong(): double(1) = 3 { refl }"]);
    let mut e = elaborator(1);
    let force = ["double_zero".to_string()].into_iter().collect();
    let refused = e
        .check_module_delta_only("m", &broken, ModuleDependencyIdentity::default(), &previous, force)
        .err()
        .expect("`wrong` is refused");
    assert_eq!(refused.met, ["double_zero".to_string()].into_iter().collect());
    assert_eq!(refused.errors.len(), 1, "{}", refused.errors[0].render(&broken));
    assert!(refused.errors[0].to_string().contains("`wrong`"), "{}", refused.errors[0].render(&broken));
}

/// A gate that vouches for nothing: every binding is kernel-checked, and a
/// slice replay takes the gated path through `recheck_extension`, as it does
/// under `heather check --cache`, whose verdict store is always installed.
struct VouchesForNothing;

impl heather_elab::gate::KernelGate for VouchesForNothing {
    fn admits(&self, _psi: &heather_kernel::term::GlobalCtx, _item: &heather_elab::gate::GateItem<'_>) -> bool {
        false
    }
    fn accepted(&self, _psi: &heather_kernel::term::GlobalCtx, _item: &heather_elab::gate::GateItem<'_>, _unsealed: &[usize], _glued: &[usize]) {}
}

/// A proof the elaborator lets through and the kernel refuses, edited into
/// the prefix, with the items after it replayable. At width > 1 its body is
/// queued on the pool; a slice replayed later in the same pass must not
/// consume that pending verdict. It once did — the replay's recheck joined
/// the module's pool, took the rejection as its own failure, elaborated its
/// item instead, and the module's join found nothing: the refused proof
/// checked.
#[test]
fn a_refused_proof_before_a_replayed_slice_still_refuses_the_module() {
    let (_, previous) = fresh(1, &base());
    let refused = "theorem add_zero(n: Nat): add(n, 0) = n { refl }";
    let edited = module(&[ADD, DOUBLE, refused, DOUBLE_ZERO, TRIPLE]);
    for workers in [1usize, 4] {
        let mut e = elaborator(workers);
        e.set_gate(std::sync::Arc::new(VouchesForNothing));
        let errors = e
            .check_module_delta_from("m", &edited, ModuleDependencyIdentity::default(), &previous)
            .err()
            .unwrap_or_else(|| panic!("width {workers}: a module with a refused proof checked"));
        assert!(
            errors.iter().any(|err| matches!(err, heather_elab::ElabError::Kernel { decl, .. } if decl == "add_zero")),
            "width {workers}: the refused declaration is named: {}",
            errors.iter().map(|err| err.render(&edited)).collect::<Vec<_>>().join("\n"),
        );
    }
}

/// Copy-on-write stays O(1) per module, not per declaration
/// (`heather_elab::stats::make_mut`, docs/infrastructure/instrumentation-design.md). A
/// registry layer is copied when something still holds it at the next
/// write; a per-declaration holder — a checkpoint around each replayed
/// slice, as there once was (issues/check-module-delta-certificate-cost.md)
/// — makes every declaration copy the module's layers so far. Counted here
/// over a module of many declarations, elaborated and then slice-replayed;
/// the persistent Ψ (`GlobalCtx`) and the committed world's handle struct
/// copy in O(1) and are expected per commit.
#[test]
fn registry_layers_are_not_copied_per_declaration() {
    const N: usize = 60;
    let items: Vec<String> = (0..N)
        .map(|i| format!("fn f{i}(n: Nat) -> Nat {{ add(n, {i}) }}\n\ntheorem t{i}(): f{i}(0) = {i} {{ refl }}"))
        .collect();
    let src = module(&[&[ADD.to_string()], items.as_slice()].concat().iter().map(String::as_str).collect::<Vec<_>>());
    let layer_copies = |sites: &str| -> u64 {
        sites
            .lines()
            .filter(|line| !matches!(line.split('\t').nth(2), Some("GlobalCtx" | "CommittedWorld")))
            .filter_map(|line| line.split('\t').next()?.parse::<u64>().ok())
            .sum()
    };
    heather_elab::stats::take_cow_sites();
    let (_, previous) = fresh(1, &src);
    let elaborated = heather_elab::stats::take_cow_sites();
    let edited = src.clone() + "\nfn appended() -> Nat { 0 }\n";
    let (_, _, report) = sliced(1, &previous, &edited);
    let replayed = heather_elab::stats::take_cow_sites();
    assert_eq!(report.replayed, 2 * N + 1, "everything before the append replays");
    for (pass, sites) in [("elaboration", &elaborated), ("slice replay", &replayed)] {
        assert!(layer_copies(sites) < N as u64 / 2, "{pass} copied registry layers per declaration:\n{sites}");
    }
}

/// Measured against `heather-elab-lib` (`opt-level = 3`), where production
/// decoding runs, so `heather-elab-unit` can stay unoptimized for fast rebuilds.
#[test]
fn every_nesting_level_fits_the_decoders_frame_bound() {
    heather_elab::module_image_stack_checks::check_every_nesting_level_fits_frame_bound();
}

#[test]
fn the_depth_budget_holds_on_a_small_callers_stack() {
    heather_elab::module_image_stack_checks::check_depth_budget_holds_on_small_callers_stack();
}

#[test]
fn the_depth_budget_encodes_on_half_a_main_threads_stack() {
    heather_elab::module_image_stack_checks::check_depth_budget_encodes_on_half_main_stack();
}
