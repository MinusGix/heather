//! Stage 1 of semantic module images: the explicit in-memory committed-state
//! boundary. Persistent images and imported-binding rechecks are later stages
//! of `docs/infrastructure/semantic-module-images-design.md`.

use heather_elab::{Elaborator, ModuleDependencyIdentity, ModuleReplayError};

use crate::support;

const LOGIC: &str = include_str!("../../../lib/std/core/logic.hthr");
const BOOL: &str = include_str!("../../../lib/std/core/bool.hthr");
const VEC_CODE: &str = include_str!("../../../lib/lang/vec_code.hthr");

fn prefix() -> Elaborator {
    let mut elab = Elaborator::with_prelude().expect("prelude");
    elab.elab_module_source("logic", LOGIC).expect("logic");
    elab.elab_module_source("bool", BOOL).expect("bool");
    elab.elab_module_source(
        "fixture",
        r#"
import bool;

inductive Parcel<A> { Wrap(value: A) }

fn wrap<A>(value: A) -> Parcel<A> { Wrap(value) }
"#,
    )
    .expect("fixture");
    elab
}

const SUFFIX: &str = r#"
import fixture;
import bool;

fn wrapped_true() -> Parcel<Bool> { wrap(True) }

theorem wrapped_true_is_wrap(): wrapped_true() = Wrap(True) { refl }
"#;

#[test]
fn a_restored_image_elaborates_the_exact_fresh_suffix() {
    let base = prefix();
    let image = base.semantic_image();

    let mut restored = image.elaborator();
    restored.elab_module_source("consumer", SUFFIX).expect("restored suffix");

    let mut fresh = prefix();
    fresh.elab_module_source("consumer", SUFFIX).expect("fresh suffix");

    assert_eq!(restored.psi(), fresh.psi());
    assert_eq!(support::psi_hash(restored.psi()), support::psi_hash(fresh.psi()));
}

#[test]
fn image_forks_commit_isolated_suffixes() {
    let base = prefix();
    let prefix_len = base.psi().bindings.len();
    let image = base.semantic_image();

    let mut left = image.elaborator();
    left.elab_module_source(
        "left",
        "import bool;\nfn chosen() -> Bool { True }",
    )
    .expect("left suffix");

    let mut right = image.elaborator();
    let error = right
        .elab_module_source(
            "right",
            "import left;\nfn observed() -> Bool { chosen() }",
        )
        .expect_err("one image fork must not observe another fork's module");
    assert!(error.to_string().contains("unknown module `left`"), "{error}");

    right
        .elab_module_source("right", "import bool;\nfn chosen() -> Bool { False }")
        .expect("independent right suffix");

    assert_eq!(base.psi().bindings.len(), prefix_len);
    assert!(left.psi().bindings.len() > prefix_len);
    assert!(right.psi().bindings.len() > prefix_len);

    let before_failed_bundle = right.psi().bindings.len();
    right
        .elab_generated_source(
            "fn speculative() -> Nat { 0 }\nfn broken() -> Nat { missing }",
        )
        .expect_err("a failed generated bundle rolls its earlier declaration back");
    assert_eq!(right.psi().bindings.len(), before_failed_bundle);
}

#[test]
fn a_fork_starts_without_diagnostic_history() {
    let mut base = prefix();
    base.enable_item_timings();
    base.elab_module_source(
        "warning_source",
        r#"
inductive Token { A, B }
fn choose(token: Token) -> Nat {
    match token { A => 0, B => 1, _ => 2 }
}
"#,
    )
    .expect("warning source");
    assert!(!base.take_warnings().is_empty(), "fixture must produce a warning");
    let timings = base.take_item_timings();
    assert_eq!(timings.len(), 2);
    assert_eq!(timings.last().unwrap().item, "choose");
    assert!(timings.iter().all(|timing| timing.kernel_ns <= timing.total_ns));

    let image = base.semantic_image();
    let mut fork = image.elaborator();
    assert!(fork.take_warnings().is_empty());
    assert!(fork.take_omega_reports().is_empty());
    assert!(fork.take_omega_failure_reports().is_empty());
    assert!(fork.take_item_timings().is_empty(), "instrumentation policy is transient");
}

#[test]
fn a_logical_module_delta_replays_over_an_independently_rebuilt_prefix() {
    let dependencies = ModuleDependencyIdentity::new(vec![[7; 32], [11; 32]]);
    let mut source = prefix();
    let delta = source
        .elab_module_delta("consumer", SUFFIX, dependencies.clone())
        .expect("extract consumer delta");

    let mut replayed = prefix();
    replayed
        .replay_module_delta(&delta, &dependencies)
        .expect("recheck and replay consumer delta");

    assert_eq!(delta.module(), "consumer");
    assert!(delta.binding_count() >= 2);
    assert_eq!(replayed.psi(), source.psi());
    assert_eq!(support::psi_hash(replayed.psi()), support::psi_hash(source.psi()));

    let downstream = r#"
import consumer;
import fixture;
import bool;
fn observed() -> Parcel<Bool> { wrapped_true() }
theorem observed_is_wrap(): observed() = Wrap(True) { refl }
"#;
    source
        .elab_module_source("downstream", downstream)
        .expect("source-built downstream");
    replayed
        .elab_module_source("downstream", downstream)
        .expect("replay-built downstream");
    assert_eq!(replayed.psi(), source.psi());
}

#[test]
fn replay_refuses_wrong_dependency_identity_without_mutating_the_world() {
    let expected = ModuleDependencyIdentity::new(vec![[1; 32]]);
    let mut source = prefix();
    let delta = source
        .elab_module_delta("consumer", SUFFIX, expected)
        .expect("extract consumer delta");

    let mut target = prefix();
    let before = target.psi().clone();
    let wrong = ModuleDependencyIdentity::new(vec![[2; 32]]);
    assert!(matches!(
        target.replay_module_delta(&delta, &wrong),
        Err(ModuleReplayError::DependencyIdentity)
    ));
    assert_eq!(target.psi(), &before);
}

#[test]
fn failed_delta_extraction_rolls_back_the_whole_module() {
    let mut elab = prefix();
    let before = elab.psi().clone();
    let result = elab.elab_module_delta(
        "broken",
        "import bool;\nfn landed() -> Bool { True }\nfn broken() -> Bool { missing }",
        ModuleDependencyIdentity::default(),
    );
    let error = match result {
        Ok(_) => panic!("a module delta cannot contain a successful prefix"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("missing"), "{error}");
    assert_eq!(elab.psi(), &before);
    elab.elab_module_source("broken", "import bool;\nfn landed() -> Bool { True }")
        .expect("the rolled-back name is reusable");
}

#[test]
fn replay_restores_a_canonical_derived_dictionary() {
    let module = r#"
class Mag<A> { op: A -> A -> A }
record Pair<A, B> { fst: A, snd: B }
inductive Z { Z0, Z1 }
instance Mag<Z> { fn op(x: Z, y: Z) -> Z { y } }
instance<A, B> Mag<Pair<A, B>> requires ma: Mag<A>, mb: Mag<B> {
    fn op(x: Pair<A, B>, y: Pair<A, B>) -> Pair<A, B> {
        Pair { fst: ma.op(x.fst, y.fst), snd: mb.op(x.snd, y.snd) }
    }
}
fn combine<A> requires m: Mag<A> (x: A, y: A) -> A { m.op(x, y) }
fn choose(p: Pair<Z, Z>, q: Pair<Z, Z>) -> Pair<Z, Z> { combine(p, q) }
"#;
    let identity = ModuleDependencyIdentity::default();
    let mut source = Elaborator::with_prelude().unwrap();
    let delta = source
        .elab_module_delta("derivation", module, identity.clone())
        .expect("extract derived dictionary");
    assert_eq!(source.derived_instances().len(), 1);

    let mut replayed = Elaborator::with_prelude().unwrap();
    replayed.replay_module_delta(&delta, &identity).unwrap();
    assert_eq!(support::psi_hash(replayed.psi()), support::psi_hash(source.psi()));
    assert_eq!(replayed.derived_instances(), source.derived_instances());
    let downstream = r#"
import derivation;
theorem computes():
    choose(Pair { fst: Z0, snd: Z1 }, Pair { fst: Z1, snd: Z0 }).fst = Z1
{ refl }
"#;
    source
        .elab_module_source("derived_user", downstream)
        .expect("source-built canonical dictionary computes downstream");
    replayed
        .elab_module_source("derived_user", downstream)
        .expect("the replayed canonical dictionary computes downstream");
    assert_eq!(replayed.psi(), source.psi());
}

#[test]
fn replay_restores_meta_slot_dispatch() {
    let identity = ModuleDependencyIdentity::default();
    let mut source = Elaborator::with_prelude().unwrap();
    let delta = source
        .elab_module_delta("vec_code", VEC_CODE, identity.clone())
        .expect("extract vec.map meta slot");

    let mut replayed = Elaborator::with_prelude().unwrap();
    replayed.replay_module_delta(&delta, &identity).unwrap();
    let downstream = r#"
import vec_code;
fn bump(xs: [Nat; 2]) -> [Nat; 2] { xs.map(λ (n: Nat) => Succ(n)) }
theorem computes(): bump([1, 2]) = [2, 3] { refl }
"#;
    source
        .elab_module_source("meta_user", downstream)
        .expect("source-built meta slot dispatches");
    replayed
        .elab_module_source("meta_user", downstream)
        .expect("replayed meta slot dispatches");
    assert_eq!(replayed.psi(), source.psi());
}

#[test]
fn replay_restores_repr_impl_access_and_obligations() {
    const DERIVED_IMPL: &str = r#"
impl add for BinNat {
    body := bin_add_derived,
    refines := bin_add_derived_refines,
    refines_inv := bin_add_derived_inv,
}
"#;
    let module = format!("{}{}{}", support::BIN_REPR, support::BIN_ADD, DERIVED_IMPL);
    let identity = ModuleDependencyIdentity::default();
    let mut source = Elaborator::with_prelude().unwrap();
    let delta = source
        .elab_module_delta("reprs", &module, identity.clone())
        .expect("extract repr and impl");

    let mut replayed = Elaborator::with_prelude().unwrap();
    replayed.replay_module_delta(&delta, &identity).unwrap();
    assert_eq!(support::psi_hash(replayed.psi()), support::psi_hash(source.psi()));
    assert_eq!(replayed.impl_global("BinNat", "add"), source.impl_global("BinNat", "add"));
    let source_obligations: Vec<_> = source
        .obligations()
        .iter()
        .map(|row| (&row.owner, &row.path, &row.field, row.state, row.provenance, &row.statement))
        .collect();
    let replayed_obligations: Vec<_> = replayed
        .obligations()
        .iter()
        .map(|row| (&row.owner, &row.path, &row.field, row.state, row.provenance, &row.statement))
        .collect();
    assert_eq!(replayed_obligations, source_obligations);

    let downstream = r#"
import reprs;
fn add_repr(a: Bin, b: Bin) -> Bin { Impl(add, BinNat)::body(a, b) }
theorem refines(a: Bin, b: Bin):
    BinNat::abs(add_repr(a, b)) = add(BinNat::abs(a), BinNat::abs(b))
{ Impl(add, BinNat)::refines(a, b, refl, refl) }
"#;
    source
        .elab_module_source("repr_user", downstream)
        .expect("source-built repr metadata is observable");
    replayed
        .elab_module_source("repr_user", downstream)
        .expect("replayed repr metadata is observable");
    assert_eq!(replayed.psi(), source.psi());
}

/// A module image keeps its sealed theorem proofs as their encoding
/// (`issues/sealed-proof-memory.md`): replaying the image loads none of
/// them, writing the image again copies the bytes without loading them, and
/// a downstream declaration that projects a witness loads exactly that
/// proof and computes with it as a cold run would.
#[test]
fn a_replayed_image_loads_a_sealed_proof_only_where_it_is_opened() {
    use heather_elab::{ModuleDelta, ModuleImageLimits};

    let module = r#"
record Wit { n: Nat, ok: n = 2 }
theorem wit(): Wit { Wit(n := 2, ok := refl) }
theorem other(): Wit { Wit(n := 2, ok := refl) }
"#;
    let identity = ModuleDependencyIdentity::default();
    let mut source = Elaborator::with_prelude().unwrap();
    let base = source.psi().bindings.len();
    let delta = source.elab_module_delta("wit", module, identity.clone()).expect("extract the witnesses");
    let bytes = delta.to_image_bytes();
    let decoded = ModuleDelta::from_image_bytes(&bytes, Elaborator::with_prelude().unwrap().psi().clone(), ModuleImageLimits::default())
        .expect("decode the image");
    assert_eq!(decoded.to_image_bytes(), bytes, "an unloaded proof is written back as it was read");

    let mut replayed = Elaborator::with_prelude().unwrap();
    replayed.replay_module_delta(&decoded, &identity).unwrap();
    let kept: Vec<usize> = replayed.psi().sealed.iter().map(|(i, _)| i).filter(|i| *i >= base).collect();
    assert_eq!(kept.len(), 2, "both witnesses carry data, so both proofs are kept");
    let loaded = |e: &Elaborator| kept.iter().map(|i| e.psi().sealed_kept(*i).unwrap().loaded().is_some()).collect::<Vec<_>>();
    assert_eq!(loaded(&replayed), [false, false], "a replay opens nothing");

    let downstream = "import wit;\ntheorem wit_two(): wit().n = 2 { refl }\n";
    replayed.elab_module_source("user", downstream).expect("the replayed witness computes");
    assert_eq!(loaded(&replayed), [true, false], "only `wit`, which `wit_two` projects, is loaded");
    source.elab_module_source("user", downstream).expect("the cold witness computes");
    assert_eq!(replayed.psi(), source.psi());

    // Negative control: the loaded witness is 2, not 3.
    let mut wrong = Elaborator::with_prelude().unwrap();
    wrong.replay_module_delta(&decoded, &identity).unwrap();
    assert!(wrong.elab_module_source("user", "import wit;\ntheorem wit_three(): wit().n = 3 { refl }\n").is_err());
}

/// Which theorems keep their proofs (`sealing.rs`) is settled for a
/// statement like `x.IsTrue()` without running `x`: no instance of the family
/// carries data, so the answer is the opaque one whatever `x` computes. Before,
/// the test ran `x` to its fuel only to learn that — every `checked` statement
/// of a write-elf certificate (`issues/native-tool-test-cold-certificate-rail.md`).
/// The control: a family with one data arm still keeps its proof.
#[test]
fn a_proposition_family_statement_is_opaque_without_running_its_argument() {
    let module = r#"
inductive Flag { No, Yes }
fn spin(n: Nat) -> Flag { match n { Zero => Yes, Succ(k) => spin(k) } }
fn holds(f: Flag) -> Type { match f { No => 0 = 1, Yes => 0 = 0 } }
fn pick(f: Flag) -> Type { match f { No => 0 = 0, Yes => Nat } }
axiom far(): holds(spin(1000000));
axiom near(): pick(spin(3));
theorem far_again(): holds(spin(1000000)) { far() }
theorem near_again(): pick(spin(3)) { near() }
"#;
    let mut e = Elaborator::with_prelude().unwrap();
    let base = e.psi().bindings.len();
    let before = heather_kernel::stats::snapshot();
    e.elab_module_source("families", module).expect("the module checks");
    let steps = heather_kernel::stats::snapshot().since(&before).eval_steps;
    let kept = e.psi().sealed.iter().filter(|(i, _)| *i >= base).count();
    assert_eq!(kept, 1, "only `near_again`, whose statement is `Nat`, keeps its proof");
    assert!(steps < 1 << 14, "{steps} evaluator steps: `spin(1000000)` ran");
}

/// A completed module restricts its own helpers. It must not restrict the
/// references inside a different module's still-under-construction family,
/// even when the first module was loaded from an image.
#[test]
fn generated_names_are_local_across_module_images() {
    use heather_elab::{ModuleDelta, ModuleImageLimits};
    let base = support::semantic_test_base(&[
        ("logic", LOGIC),
        ("bool", BOOL),
        ("nat", include_str!("../../../lib/std/num/nat.hthr")),
        ("option", include_str!("../../../lib/std/core/option.hthr")),
        ("pair", include_str!("../../../lib/std/core/pair.hthr")),
        ("list", include_str!("../../../lib/std/data/list.hthr")),
    ]).semantic_image();
    let deps = ModuleDependencyIdentity::new(vec![[42; 32]]);
    let source = r#"
import logic; import bool; import nat; import list;
fn count_down(n: Nat) → Nat decreases n {
    match n { Zero => 0, Succ(k) => count_down(k) }
    on ?dec1 := nat::Nat::lt_succ_self(k);
}
theorem count_down_lit(): count_down(3) = 0 { refl }
fn first_big(c: Bool, xs: List<Nat>) → Nat {
    if c { return 1; }
    for x in xs {
        if 10 <= x { return x }
    }
    0
}
theorem first_big_found(): first_big(False, [3, 12, 40]) = 12 { refl }
"#;
    // One public path can also have two different minted spellings.
    let left = format!("{source}{}", r#"
inductive Choice { Yes, No }
fn Walk(x: Choice, y: Bool) → Nat {
    match x { Yes => if y { 1 } else { 2 }, No => 3 }
}
theorem nested(): Walk::Yes::True = Walk::Yes::True { refl }
"#);
    let right = format!("{source}{}", r#"
record Walk { x: Nat }
fn Walk::Yes(y: Bool) → Nat { if y { 1 } else { 2 } }
theorem nested(): Walk::Yes::True = Walk::Yes::True { refl }
"#);
    let source_for = |name| if name == "left" { left.as_str() } else { right.as_str() };
    for (a, b) in [("left", "right"), ("right", "left")] {
        let mut cold = base.elaborator();
        let mut warm = base.elaborator();
        for name in [a, b] {
            let source = source_for(name);
            let prefix = cold.psi().clone();
            let delta = cold.elab_module_delta(name, source, deps.clone())
                .unwrap_or_else(|err| panic!("{name}: {}", err.render(source)));
            let image = ModuleDelta::from_image_bytes(
                &delta.to_image_bytes(), prefix, ModuleImageLimits::default(),
            ).expect("decode generated access paths");
            warm.replay_module_delta(&image, &deps).expect("replay generated access paths");
            if name == a {
                let mut mixed = warm.semantic_image().elaborator();
                mixed.elab_module_source(b, source_for(b))
                    .unwrap_or_else(|err| panic!("fresh {b} after replay: {}", err.render(source_for(b))));
            }
        }
        let client = r#"
import left; import right;
fn keep(l: left::first_big::State, r: right::first_big::State) → left::first_big::State { l }
"#;
        for e in [&mut cold, &mut warm] {
            e.elab_module_source("client", client)
                .unwrap_or_else(|err| panic!("{}", err.render(client)));
            for module in [a, b] {
                let key = format!("{module}::count_down#obl_1");
                let alias = format!("{module}::count_down::obl_1");
                assert_eq!(e.qualified_global(&alias).as_ref(), Some(&key));
                assert_eq!(e.qualified_global(&key), None);
            }
            assert_eq!(e.qualified_global("left::Walk::Yes::True").as_deref(), Some("left::Walk#Yes#True"));
            assert_eq!(e.qualified_global("right::Walk::Yes::True").as_deref(), Some("right::Walk::Yes#True"));
            assert_eq!(e.qualified_global("Walk::Yes::True"), None, "ambiguous path");
            let forged = "import left; fn leak(n: Nat) → Nat { left::count_down#obl_1(n) }";
            e.elab_module_source("forged", forged).expect_err("internal names stay unspellable");
        }
    }
}
