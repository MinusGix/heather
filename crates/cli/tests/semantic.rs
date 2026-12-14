//! The semantic loader is a library boundary, not merely an implementation
//! detail of the `heather` binary.

use heather_cli::loader::Module;
use heather_cache::module_image::{ImageFreshness, ModuleCacheKey, ModuleImageCache, SemanticsIdentity};
use heather_cli::semantic::{CacheNoticeKind, SemanticSession};
use heather_elab::ModuleDependencyIdentity;
use heather_elab::{Elaborator, LintProfile};

fn temp(tag: &str) -> std::path::PathBuf {
    let path = std::env::temp_dir().join(format!(
        "heather-semantic-session-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    path
}

#[test]
fn a_fresh_consumer_can_replay_a_previous_sessions_module() {
    let cache = temp("replay");
    let module = Module {
        name: "sample".into(),
        path: "sample.hthr".into(),
        src: "theorem stable(n: Nat): n = n { refl }\nfn value() -> Nat { 0 }\n".into(),
    };

    let mut cold_elab = Elaborator::with_prelude().unwrap();
    let mut cold = SemanticSession::new(Some(cache.clone()));
    let outcome = cold.check(&mut cold_elab, &module, LintProfile::Default);
    assert!(outcome.errors.is_empty());
    assert!(!outcome.replayed);
    assert_eq!(cold.hits(), 0);

    let expected_psi = cold_elab.psi().clone();
    let mut warm_elab = Elaborator::with_prelude().unwrap();
    let mut warm = SemanticSession::new(Some(cache.clone()));
    let outcome = warm.check(&mut warm_elab, &module, LintProfile::Default);
    assert!(outcome.errors.is_empty());
    assert!(outcome.replayed);
    assert_eq!(warm.hits(), 1);
    assert_eq!(warm_elab.psi(), &expected_psi);

    let _ = std::fs::remove_dir_all(cache);
}

#[test]
fn an_uncached_session_preserves_the_plain_source_path() {
    let module = Module {
        name: "bad".into(),
        path: "bad.hthr".into(),
        src: "theorem open(n: Nat): n = n { ? }".into(),
    };
    let mut elab = Elaborator::with_prelude().unwrap();
    let mut session = SemanticSession::new(None);
    let outcome = session.check(&mut elab, &module, LintProfile::Default);
    assert!(!outcome.errors.is_empty());
    assert!(!outcome.replayed);
    assert!(outcome.notices.is_empty());
    assert_eq!(session.hits(), 0);
}

/// The inner-loop policy after a compiler edit: an image another build wrote
/// is replayed and said so, per module; the default policy rebuilds instead.
#[test]
fn a_stale_image_is_replayed_only_under_the_accepting_policy_and_is_reported() {
    let cache = temp("stale");
    let module = Module {
        name: "sample".into(),
        path: "sample.hthr".into(),
        src: "theorem stable(n: Nat): n = n { refl }\nfn value() -> Nat { 0 }\n".into(),
    };
    // Stage the artifact a previous build would have left behind.
    let dependencies = ModuleDependencyIdentity::default();
    let key = ModuleCacheKey::for_source(&module.name, &module.src, &dependencies, LintProfile::Default);
    let mut writer = Elaborator::with_prelude().unwrap();
    let delta = writer
        .elab_module_delta(&module.name, &module.src, dependencies)
        .unwrap();
    let expected_psi = writer.psi().clone();
    ModuleImageCache::new(cache.clone())
        .publish_as(key, &delta, &[], SemanticsIdentity::of("older", "build"))
        .unwrap();

    let mut exact_elab = Elaborator::with_prelude().unwrap();
    let mut exact = SemanticSession::new(Some(cache.clone()));
    let outcome = exact.check(&mut exact_elab, &module, LintProfile::Default);
    assert!(outcome.errors.is_empty());
    assert!(!outcome.replayed, "the exact policy rebuilds");
    assert!(outcome.notices.is_empty(), "{:?}", outcome.notices);
    assert_eq!(exact.stale_hits(), 0);

    // The rebuild overwrote the artifact; stage the stale one again.
    ModuleImageCache::new(cache.clone())
        .publish_as(key, &delta, &[], SemanticsIdentity::of("older", "build"))
        .unwrap();
    let mut stale_elab = Elaborator::with_prelude().unwrap();
    let mut stale = SemanticSession::new(Some(cache.clone()))
        .with_freshness(ImageFreshness::AcceptStale);
    let outcome = stale.check(&mut stale_elab, &module, LintProfile::Default);
    assert!(outcome.errors.is_empty());
    assert!(outcome.replayed);
    assert_eq!(stale.hits(), 1);
    assert_eq!(stale.stale_hits(), 1);
    assert_eq!(outcome.notices.len(), 1);
    assert_eq!(outcome.notices[0].kind, CacheNoticeKind::StaleReplayed);
    assert!(outcome.notices[0].to_string().contains("another build"), "{}", outcome.notices[0]);
    assert_eq!(stale_elab.psi(), &expected_psi);

    let _ = std::fs::remove_dir_all(cache);
}

#[test]
fn reexport_dependencies_load_replay_and_invalidate_through_a_facade() {
    let root = temp("reexports");
    std::fs::create_dir_all(&root).unwrap();
    let cache = root.join("cache");
    let origin = root.join("origin.hthr");
    let facade = root.join("facade.hthr");
    let client = root.join("client.hthr");
    std::fs::write(&origin, "fn value() -> Nat { 7 } fn hidden() -> Nat { 9 }").unwrap();
    std::fs::write(&facade, "export origin::{value};").unwrap();
    std::fs::write(&client, "import facade; theorem correct(): facade::value() = 7 { refl }").unwrap();
    for warm in [false, true] {
        let modules = heather_cli::loader::load(&client, &[]).unwrap_or_else(|e| panic!("{}", e.msg));
        assert_eq!(modules.iter().map(|m| m.name.as_str()).collect::<Vec<_>>(), ["origin", "facade", "client"]);
        let mut e = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone()));
        for module in &modules {
            let out = session.check(&mut e, module, LintProfile::Default);
            assert!(out.errors.is_empty(), "{}", module.name);
            assert_eq!(out.replayed, warm, "{}", module.name);
        }
    }
    // A changed origin invalidates the unchanged facade and its client.
    std::fs::write(&origin, "fn value() -> Nat { 8 } fn hidden() -> Nat { 9 }").unwrap();
    let modules = heather_cli::loader::load(&client, &[]).unwrap_or_else(|e| panic!("{}", e.msg));
    let mut e = Elaborator::with_prelude().unwrap();
    let mut session = SemanticSession::new(Some(cache.clone()));
    for module in &modules {
        let out = session.check(&mut e, module, LintProfile::Default);
        assert!(!out.replayed, "{}", module.name);
        assert_eq!(out.errors.is_empty(), module.name != "client");
    }
    // Export edges participate in the loader's ordinary cycle check.
    std::fs::write(&origin, "export facade::{value};").unwrap();
    assert!(heather_cli::loader::load(&client, &[]).is_err());
    let _ = std::fs::remove_dir_all(root);
}

/// Two processes missing one key at once build it once: the second waits on
/// the key's build lock, looks again, and replays what the first published
/// (`ModuleImageCache::build_lock`). The test holds the lock itself as the
/// "first process", so the session under test must be blocked while it is
/// held and must replay, not elaborate, once it is released.
#[test]
fn a_miss_waits_for_a_concurrent_build_of_the_same_key_and_replays_it() {
    let cache = temp("single-flight");
    let name = "sample";
    let src = "theorem stable(n: Nat): n = n { refl }\nfn value() -> Nat { 0 }\n";
    let dependencies = ModuleDependencyIdentity::default();
    let key = ModuleCacheKey::for_source(name, src, &dependencies, LintProfile::Default);
    let store = ModuleImageCache::new(cache.clone());
    let lock = store.build_lock(key).expect("a fresh store can take a build lock");

    let (done, finished) = std::sync::mpsc::channel();
    let waiter = std::thread::spawn({
        let cache = cache.clone();
        move || {
            let module = Module { name: name.into(), path: "sample.hthr".into(), src: src.into() };
            let mut elab = Elaborator::with_prelude().unwrap();
            let mut session = SemanticSession::new(Some(cache));
            let outcome = session.check(&mut elab, &module, LintProfile::Default);
            done.send(()).unwrap();
            (outcome.errors.is_empty(), outcome.replayed, session.hits(), elab.psi().clone())
        }
    });
    // Elaborating this module takes milliseconds; a session that did not
    // wait would be finished long before this.
    assert!(
        finished.recv_timeout(std::time::Duration::from_millis(500)).is_err(),
        "the session elaborated instead of waiting on the build lock"
    );

    let mut writer = Elaborator::with_prelude().unwrap();
    let delta = writer.elab_module_delta(name, src, dependencies).unwrap();
    store.publish(key, &delta, &[]).unwrap();
    drop(lock);

    let (clean, replayed, hits, psi) = waiter.join().unwrap();
    assert!(clean);
    assert!(replayed, "the waiter rebuilt a key the lock holder published");
    assert_eq!(hits, 1);
    assert_eq!(&psi, writer.psi());

    let _ = std::fs::remove_dir_all(cache);
}

/// One pass over `client`'s closure in `root`: per module, whether it was
/// replayed and the kinds of the notices it got; the session's relocation
/// count; and the Ψ it left.
struct Pass {
    modules: Vec<(String, bool, Vec<CacheNoticeKind>)>,
    relocated: usize,
    psi: heather_kernel::term::GlobalCtx,
}

fn pass(client: &std::path::Path, cache: Option<&std::path::Path>, freshness: ImageFreshness, audit: Option<&std::path::Path>) -> Pass {
    let modules = heather_cli::loader::load(client, &[]).unwrap_or_else(|e| panic!("{}", e.msg));
    let mut e = Elaborator::with_prelude().unwrap();
    let mut session = SemanticSession::new(cache.map(|c| c.to_path_buf()))
        .with_freshness(freshness)
        .with_audit(audit.map(|a| a.to_path_buf()));
    let mut out = Vec::new();
    for module in &modules {
        let o = session.check(&mut e, module, LintProfile::Default);
        assert!(o.errors.is_empty(), "{}: {:?}", module.name, o.errors);
        out.push((module.name.clone(), o.replayed, o.notices.iter().map(|n| n.kind).collect()));
    }
    Pass { modules: out, relocated: session.relocated(), psi: e.psi().clone() }
}

/// A library edit under a client: the client is checked once over `before`,
/// then `before` becomes `after` and the stale lane runs again. Returns that
/// second pass, after asserting that it left exactly the Ψ an uncached
/// elaboration of the edited closure does — whether the client was moved or
/// re-elaborated, the result is the same world.
fn edit(tag: &str, before: &str, after: &str, client: &str) -> Pass {
    let root = temp(tag);
    std::fs::create_dir_all(&root).unwrap();
    let cache = root.join("cache");
    let origin = root.join("origin.hthr");
    let client_path = root.join("client.hthr");
    std::fs::write(&origin, before).unwrap();
    std::fs::write(&client_path, client).unwrap();
    pass(&client_path, Some(&cache), ImageFreshness::AcceptStale, None);
    std::fs::write(&origin, after).unwrap();
    let moved = pass(&client_path, Some(&cache), ImageFreshness::AcceptStale, None);
    let fresh = pass(&client_path, None, ImageFreshness::Exact, None);
    assert!(moved.psi == fresh.psi, "{tag}: the stale lane's world differs from a fresh elaboration");
    assert!(!moved.modules[0].1, "{tag}: the edited module itself replayed");
    let _ = std::fs::remove_dir_all(root);
    moved
}

const ORIGIN: &str = "fn value() -> Nat { 7 }\ninductive Shade { Light, Dark }\nfn shade() -> Shade { Shade::Dark }\n";
const CLIENT: &str = "import origin;\ntheorem correct(): origin::value() = 7 { refl }\nfn pick(s: origin::Shade) -> Nat { match s { Light => 0, Dark => origin::value() } }\ntheorem picked(): pick(origin::shade()) = 7 { refl }\n";

/// Early cutoff (`docs/infrastructure/module-interface-cutoff-design.md`): a theorem added
/// to a dependency, ahead of everything the client refers to so that every
/// reference moves, leaves the client's elaboration unobserved. The stale
/// lane moves its image onto the new world instead of elaborating it.
#[test]
fn a_client_moves_over_a_theorem_added_ahead_of_what_it_uses() {
    let after = format!("theorem unrelated(n: Nat): n = n {{ refl }}\n{ORIGIN}");
    let moved = edit("cutoff-prepend", ORIGIN, &after, CLIENT);
    assert_eq!(moved.relocated, 1);
    assert_eq!(moved.modules[1].0, "client");
    assert!(moved.modules[1].1);
    assert_eq!(moved.modules[1].2, [CacheNoticeKind::Relocated]);
}

/// A changed statement the client never refers to is not observed either.
#[test]
fn a_client_moves_over_a_changed_theorem_it_does_not_use() {
    let before = format!("{ORIGIN}theorem unrelated(n: Nat): n = n {{ refl }}\n");
    let after = format!("{ORIGIN}theorem unrelated(n: Nat): 0 = 0 {{ refl }}\n");
    assert_eq!(edit("cutoff-unused", &before, &after, CLIENT).relocated, 1);
}

/// A module's registry digest does not depend on which world first asked for
/// it (`issues/registry-digest-taken-in-observer-coordinates.md`). `shape`
/// declares a record and stands after `wide` in `client`'s world (`wide` has
/// the larger closure, so its world is the spine), not where its own world
/// puts it. The first session meets `shape` only under
/// `client`; the second, after an edit to `origin`, meets it first under
/// `near`, where it stands in its own place. Both take the same digest, and
/// `client` is moved.
#[test]
fn a_registry_digest_is_the_same_whichever_world_asks_first() {
    let root = temp("cutoff-digest-coordinates");
    std::fs::create_dir_all(&root).unwrap();
    let cache = root.join("cache");
    let write = |name: &str, src: &str| std::fs::write(root.join(name), src).unwrap();
    write("origin.hthr", ORIGIN);
    write("shape.hthr", "import origin;\nrecord Shape { side: Nat }\nfn round() -> Shape { Shape { side: origin::value() } }\n");
    let wide: String =
        (0..12).map(|i| format!("fn wide{i}() -> Nat {{ origin::value() }}\ntheorem wide{i}_is(): wide{i}() = 7 {{ refl }}\n")).collect();
    write("pad.hthr", "import origin;\nfn pad() -> Nat { origin::value() }\n");
    write("wide.hthr", &format!("import origin;\nimport pad;\n{wide}"));
    write(
        "client.hthr",
        "import wide;\nimport shape;\nfn side(s: shape::Shape) -> Nat { s.side }\nfn flat() -> Nat { side(shape::round()) }\ntheorem flat_is(): flat() = wide::wide0() { refl }\n",
    );
    write("near.hthr", "import shape;\nfn again() -> shape::Shape { shape::round() }\n");
    write("top.hthr", "import near;\nimport client;\n");
    let first = pass(&root.join("client.hthr"), Some(&cache), ImageFreshness::AcceptStale, None);
    assert_eq!(first.relocated, 0);
    write("origin.hthr", &format!("theorem unrelated(n: Nat): n = n {{ refl }}\n{ORIGIN}"));
    let moved = pass(&root.join("top.hthr"), Some(&cache), ImageFreshness::AcceptStale, None);
    let order: Vec<&str> = moved.modules.iter().map(|m| m.0.as_str()).collect();
    let at = |name: &str| order.iter().position(|m| *m == name).unwrap_or_else(|| panic!("{name} in {order:?}"));
    assert!(at("near") < at("client"), "{order:?}");
    let client = &moved.modules[at("client")];
    assert!(client.1, "the client was elaborated again: {:?}", client.2);
    assert_eq!(client.2, [CacheNoticeKind::Relocated]);
    let fresh = pass(&root.join("top.hthr"), None, ImageFreshness::Exact, None);
    assert!(moved.psi == fresh.psi, "the stale lane's world differs from a fresh elaboration");
    let _ = std::fs::remove_dir_all(root);
}

/// Negative controls: each edit below is something the client observed, and
/// the client is elaborated again, never moved.
#[test]
fn a_client_is_elaborated_again_when_it_observed_the_edit() {
    let client = "import origin;\ntheorem same(): origin::value() = origin::value() { refl }\nfn helper(unrelated: Nat) -> Nat { unrelated }\n";
    for (tag, after) in [
        // The body of a definition it refers to (its content hash).
        ("cutoff-body", ORIGIN.replace("{ 7 }", "{ 8 }")),
        // A new declaration named like an identifier the client wrote.
        ("cutoff-name", format!("{ORIGIN}fn unrelated() -> Nat {{ 0 }}\n")),
        // A new inductive: a registry change anywhere in the world.
        ("cutoff-registry", format!("{ORIGIN}inductive Hue {{ Red, Green }}\n")),
    ] {
        let p = edit(tag, ORIGIN, &after, client);
        assert_eq!(p.relocated, 0, "{tag}");
        assert!(!p.modules[1].1, "{tag}: the client replayed");
    }
}

/// The exact lane never moves an image, and does not replay one the stale
/// lane moved (it was written under another semantics identity). With an
/// audit file it does attempt the move and records that the elaboration
/// reproduced it.
#[test]
fn the_exact_lane_never_relocates_and_audits_the_move() {
    let root = temp("cutoff-exact");
    std::fs::create_dir_all(&root).unwrap();
    let cache = root.join("cache");
    let audit = root.join("audit.tsv");
    let origin = root.join("origin.hthr");
    let client = root.join("client.hthr");
    std::fs::write(&origin, ORIGIN).unwrap();
    std::fs::write(&client, CLIENT).unwrap();
    pass(&client, Some(&cache), ImageFreshness::Exact, None);
    std::fs::write(&origin, format!("theorem unrelated(n: Nat): n = n {{ refl }}\n{ORIGIN}")).unwrap();
    let exact = pass(&client, Some(&cache), ImageFreshness::Exact, Some(&audit));
    assert_eq!(exact.relocated, 0);
    assert!(exact.modules.iter().all(|m| !m.1));
    assert_eq!(std::fs::read_to_string(&audit).unwrap(), "client\tsame\t\n");

    // A stale-lane move, then the exact lane over the same world: the moved
    // image is not the exact lane's to replay.
    std::fs::write(&origin, format!("theorem unrelated2(n: Nat): n = n {{ refl }}\n{ORIGIN}")).unwrap();
    assert_eq!(pass(&client, Some(&cache), ImageFreshness::AcceptStale, None).relocated, 1);
    let again = pass(&client, Some(&cache), ImageFreshness::AcceptStale, None);
    assert_eq!(again.modules[1].2, [CacheNoticeKind::Relocated], "a moved image replays as moved");
    let exact = pass(&client, Some(&cache), ImageFreshness::Exact, None);
    assert!(!exact.modules[1].1, "the exact lane replayed a moved image");
    let _ = std::fs::remove_dir_all(root);
}

/// A theorem turned into an assumption of the same statement is a change to
/// every client of it, though the kernel binding is the same shape: the
/// client's provenance now reaches an axiom.
#[test]
fn a_client_is_elaborated_again_when_a_theorem_it_uses_becomes_an_assumption() {
    let before = "theorem same_at(n: Nat): n = n { refl }\n";
    let after = "axiom same_at(n: Nat): n = n;\n";
    let client = "import origin;\ntheorem mine(m: Nat): m = m { origin::same_at(m) }\n";
    let p = edit("cutoff-axiom", before, after, client);
    assert_eq!(p.relocated, 0);
    assert!(!p.modules[1].1);
}

/// A name the elaboration looked up that the source never spells: `+` falls
/// back to whatever `add` resolves to. Renaming the old `add` and declaring
/// a new one leaves every binding the client referred to in place, by
/// content, under another name; only the lookup record notices that `+`
/// now means something else.
#[test]
fn a_client_is_elaborated_again_when_a_name_it_looked_up_changes_meaning() {
    let before = "fn add(a: Nat, b: Nat) -> Nat { a }\n";
    let after = "fn add_first(a: Nat, b: Nat) -> Nat { a }\nfn add(a: Nat, b: Nat) -> Nat { b }\n";
    let client = "import origin;\nfn sum(x: Nat, y: Nat) -> Nat { x + y }\n";
    let p = edit("cutoff-fallback", before, after, client);
    assert_eq!(p.relocated, 0);
    assert!(!p.modules[1].1);
}

fn module(name: &str, src: &str) -> Module {
    Module { name: name.into(), path: format!("{name}.hthr").into(), src: src.into() }
}

const SHADES: &str = "inductive Shade { Light, Dark }\nfn dark() -> Shade { Shade::Dark }\n";
const PICKER: &str = "import shades;\nfn pick(s: shades::Shade) -> Nat { match s { Light => 0, Dark => 1 } }\ntheorem picked(): pick(shades::dark()) = 1 { refl }\n";
const UNRELATED: &str = "inductive Other { A, B, C }\nfn first() -> Other { Other::A }\n";

/// A module is checked over its import closure alone
/// (`docs/infrastructure/module-dag-design.md` §2): a session that checked an unrelated
/// module, one with an inductive of its own, before it keys and builds it
/// exactly as a session that did not, so the second replays the first's
/// images. Before, a module's image was keyed by everything its process had
/// loaded before it, and the unrelated inductive also moved every later
/// nominal tag.
#[test]
fn a_module_means_the_same_whatever_else_its_process_loaded() {
    let cache = temp("closure");
    let mut alone = Elaborator::with_prelude().unwrap();
    let mut first = SemanticSession::new(Some(cache.clone()));
    for m in [module("shades", SHADES), module("picker", PICKER)] {
        let out = first.check(&mut alone, &m, LintProfile::Default);
        assert!(out.errors.is_empty() && !out.replayed, "{}", m.name);
    }

    let mut beside = Elaborator::with_prelude().unwrap();
    let prelude = beside.psi().bindings.len();
    let mut second = SemanticSession::new(Some(cache.clone()));
    let out = second.check(&mut beside, &module("unrelated", UNRELATED), LintProfile::Default);
    assert!(out.errors.is_empty() && !out.replayed);
    let unrelated = beside.psi().bindings.len() - prelude;
    for m in [module("shades", SHADES), module("picker", PICKER)] {
        let out = second.check(&mut beside, &m, LintProfile::Default);
        assert!(out.errors.is_empty(), "{}", m.name);
        assert!(out.replayed, "{} was elaborated again over a prefix holding an unrelated module", m.name);
    }
    assert_eq!(second.hits(), 2);
    // The caller's world holds all three, the two replayed ones moved past
    // the unrelated module.
    assert_eq!(beside.psi().bindings.len(), alone.psi().bindings.len() + unrelated);

    let _ = std::fs::remove_dir_all(cache);
}

/// A session that planned on an image and then finds it gone elaborates
/// the module again (`issues/image-sweep-removes-planned-image.md`). A
/// module replayed straight into the caller's world keeps no canonical
/// delta; a later module checked out of place needs its canonical world and
/// decodes it from the store again. Another process's sweep may have removed
/// the image between the two (here, the test removes every image), and that
/// is an ordinary miss: the module is rebuilt with the identity its
/// dependents were keyed by and published again, and the client checks.
#[test]
fn a_planned_image_swept_from_the_store_is_elaborated_again() {
    let cache = temp("swept");
    let mut cold = Elaborator::with_prelude().unwrap();
    let mut first = SemanticSession::new(Some(cache.clone()));
    let out = first.check(&mut cold, &module("shades", SHADES), LintProfile::Default);
    assert!(out.errors.is_empty() && !out.replayed);

    let mut beside = Elaborator::with_prelude().unwrap();
    let mut second = SemanticSession::new(Some(cache.clone()));
    let out = second.check(&mut beside, &module("unrelated", UNRELATED), LintProfile::Default);
    assert!(out.errors.is_empty());
    // Out of place behind `unrelated`: moved into the caller's world from
    // its image, its canonical delta not kept.
    let out = second.check(&mut beside, &module("shades", SHADES), LintProfile::Default);
    assert!(out.errors.is_empty() && out.replayed);

    let images = cache.join("modules-v1");
    for entry in std::fs::read_dir(&images).unwrap().flatten() {
        if entry.path().extension().and_then(|x| x.to_str()) == Some("hmi") {
            std::fs::remove_file(entry.path()).unwrap();
        }
    }

    // A client nothing has published, checked out of place: its world is
    // `shades`'s canonical one, whose image is gone.
    let client = module("picker", PICKER);
    let out = second.check(&mut beside, &client, LintProfile::Default);
    let text = out.errors.iter().map(|e| e.render(&client.src)).collect::<Vec<_>>().join("\n");
    assert!(out.errors.is_empty(), "{text}");
    assert!(!out.replayed);
    assert_eq!(second.hits(), 1, "the rebuild counted as one of the caller's modules");
    let key = ModuleCacheKey::for_source("shades", SHADES, &ModuleDependencyIdentity::default(), LintProfile::Default);
    assert!(ModuleImageCache::new(cache.clone()).path(key).exists(), "the rebuilt image was not published again");

    let _ = std::fs::remove_dir_all(cache);
}

const MAG: &str = "class Mag<A> { op: A -> A -> A }\nfn combine<A> requires m: Mag<A> (x: A, y: A) -> A { m.op(x, y) }\n";
const MAG_NAT: &str = "import mag;\ninstance Mag<Nat> { fn op(x: Nat, y: Nat) -> Nat { y } }\n";
const TWICE: &str = "fn twice(x: Nat) -> Nat { combine(x, x) }\ntheorem second(): twice(3) = 3 { refl }\n";

/// What a module sees of the registries is what its closure contributes
/// (`docs/infrastructure/module-dag-design.md` §2): an instance declared in a module the
/// client does not import is not found, although the session checked that
/// module first, and importing it is the fix. Before, every module checked
/// earlier in the process was visible, imported or not, so whether `twice`
/// checked depended on what else the process loaded.
#[test]
fn an_instance_is_visible_only_through_imports() {
    for cache in [None, Some(temp("instances"))] {
        let mut e = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(cache.clone());
        for m in [module("mag", MAG), module("mag_nat", MAG_NAT)] {
            assert!(session.check(&mut e, &m, LintProfile::Default).errors.is_empty(), "{}", m.name);
        }
        let blind = format!("import mag;\n{TWICE}");
        let out = session.check(&mut e, &module("blind", &blind), LintProfile::Default);
        assert!(!out.errors.is_empty(), "an instance from a module `blind` does not import was found");
        let seeing = format!("import mag;\nimport mag_nat;\n{TWICE}");
        let out = session.check(&mut e, &module("seeing", &seeing), LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors.iter().map(|e| e.render(&seeing)).collect::<Vec<_>>());
        if let Some(cache) = cache {
            let _ = std::fs::remove_dir_all(cache);
        }
    }
}

/// A module whose closure holds one that did not check is not checked:
/// there is no world to check it in. One beside it, outside that closure,
/// is checked as usual, with its image.
#[test]
fn a_failed_import_stops_its_dependents_and_nothing_else() {
    let cache = temp("failed-import");
    let mut e = Elaborator::with_prelude().unwrap();
    let mut session = SemanticSession::new(Some(cache.clone()));
    let broken = module("broken", "fn bad() -> Nat { Type }\n");
    assert!(!session.check(&mut e, &broken, LintProfile::Default).errors.is_empty());
    let dependent = module("dependent", "import broken;\nfn ok() -> Nat { 0 }\n");
    let out = session.check(&mut e, &dependent, LintProfile::Default);
    let text = out.errors.iter().map(|e| e.render(&dependent.src)).collect::<Vec<_>>().join("\n");
    assert!(text.contains("`broken`, which did not check"), "{text}");
    let beside = module("shades", SHADES);
    let out = session.check(&mut e, &beside, LintProfile::Default);
    assert!(out.errors.is_empty());
    let mut again = Elaborator::with_prelude().unwrap();
    let mut warm = SemanticSession::new(Some(cache.clone()));
    assert!(warm.check(&mut again, &beside, LintProfile::Default).replayed, "a module checked after a failure was not published");
    let _ = std::fs::remove_dir_all(cache);
}

const LEFT: &str = "import shades;\nfn left() -> shades::Shade { shades::dark() }\n";
const RIGHT: &str = "import shades;\nfn right() -> Nat { 2 }\n";
const TOP: &str = "import left;\nimport right;\ntheorem both(): right::right() = 2 { refl }\n";

/// A session told its load (`expect_load`) keeps a module's world only while
/// a module still to come imports it, and its delta only while one holds it
/// in its closure (`docs/infrastructure/module-dag-design.md` §8), so a folder of test
/// modules does not hold a world per test. A load that leaves an importer
/// out costs that importer a rebuilt world, never a verdict.
#[test]
fn a_session_lets_go_of_what_nothing_left_needs() {
    let diamond = || [module("shades", SHADES), module("left", LEFT), module("right", RIGHT), module("top", TOP)];
    for (tag, told) in [("load-all", 4), ("load-part", 2)] {
        let cache = temp(tag);
        let mut e = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        let modules = diamond();
        let imports: Vec<Vec<String>> = modules.iter().map(|m| heather_cli::semantic::written_imports(&m.src)).collect();
        session.expect_load(modules.iter().zip(&imports).take(told).map(|(m, i)| (m.name.as_str(), i.as_slice())));
        let mut held = Vec::new();
        for m in &modules {
            let out = session.check(&mut e, m, LintProfile::Default);
            assert!(out.errors.is_empty(), "{tag} {}: {:?}", m.name, out.errors.iter().map(|e| e.render(&m.src)).collect::<Vec<_>>());
            held.push(session.held());
        }
        if told == 4 {
            // `shades` is the spine of both `left` and `right` (never off-spine);
            // `left` is the spine of `top` (lexicographically before `right`);
            // `right` is only needed off-spine as a delta by `top`. After `top`
            // nothing remains held.
            assert_eq!(held, [(1, 0), (2, 0), (1, 1), (0, 0)], "{tag}");
        } else {
            // Only `shades` and `left` were announced, so after `left` nothing
            // is needed. `right` and `top` (unannounced) rebuild what they need
            // from the store without re-pinning the announced modules' states,
            // and keep their own states and deltas.
            assert_eq!(held[1], (0, 0), "{tag}");
            assert_eq!(held[3], (2, 2), "{tag}");
        }
        let _ = std::fs::remove_dir_all(cache);
    }
}

const REFUSING: &str = "fn good() -> Nat { 1 }\n\n// expect-error: unbound name\nfn bad() -> Nat { nope() }\n";
const OVER_REFUSING: &str = "import refusing;\ntheorem uses(): refusing::good() = 1 { refl }\n";

/// A module refused exactly as its directives say is, to a session that
/// judges them, a module that checked: it has an image, which replays with
/// its refusal count, and its dependents are checked over what did check
/// (`docs/infrastructure/module-dag-design.md` §11).
#[test]
fn a_module_refused_as_it_says_replays_for_a_judging_session() {
    let cache = temp("refusing");
    let (refusing, over) = (module("refusing", REFUSING), module("over_refusing", OVER_REFUSING));
    for warm in [false, true] {
        let mut e = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).with_expectations();
        let out = session.check(&mut e, &refusing, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors.iter().map(|e| e.render(REFUSING)).collect::<Vec<_>>());
        assert_eq!((out.replayed, out.expected_refusals), (warm, 1));
        let out = session.check(&mut e, &over, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors.iter().map(|e| e.render(OVER_REFUSING)).collect::<Vec<_>>());
        assert_eq!(out.replayed, warm);
    }
    // A session that does not judge refusals never replays one: its refused
    // declaration is an error again.
    let mut e = Elaborator::with_prelude().unwrap();
    let mut plain = SemanticSession::new(Some(cache.clone()));
    let out = plain.check(&mut e, &refusing, LintProfile::Default);
    assert!(!out.replayed);
    assert_eq!(out.expected_refusals, 0);
    let text = out.errors.iter().map(|e| e.render(REFUSING)).collect::<Vec<_>>().join("\n");
    assert!(text.contains("unbound name"), "{text}");
    let _ = std::fs::remove_dir_all(cache);
}

/// A refusal another build recorded is not this build's verdict, and no
/// kernel recheck can make it one: the stale lane elaborates the module
/// again and judges it afresh.
#[test]
fn a_stale_image_of_refusals_is_elaborated_again() {
    let cache = temp("stale-refusing");
    let refusing = module("refusing", REFUSING);
    let dependencies = ModuleDependencyIdentity::default();
    let key = ModuleCacheKey::for_source(&refusing.name, &refusing.src, &dependencies, LintProfile::Default);
    let mut writer = Elaborator::with_prelude().unwrap();
    let (delta, errors) = writer.check_module_delta_refusing(&refusing.name, &refusing.src, dependencies);
    assert_eq!(errors.len(), 1);
    ModuleImageCache::new(cache.clone())
        .publish_refused(key, &delta, &[], SemanticsIdentity::of("older", "build"), None, 1)
        .unwrap();
    let mut e = Elaborator::with_prelude().unwrap();
    let mut stale = SemanticSession::new(Some(cache.clone()))
        .with_freshness(ImageFreshness::AcceptStale)
        .with_expectations();
    let out = stale.check(&mut e, &refusing, LintProfile::Default);
    assert!(!out.replayed, "a stale refusal was replayed");
    assert_eq!(stale.stale_hits(), 0);
    assert!(out.errors.is_empty());
    assert_eq!(out.expected_refusals, 1);
    let _ = std::fs::remove_dir_all(cache);
}

const JUDGED: &str = "import origin;\nfn before() -> Nat { origin::value() }\n\n// expect-error: unbound name\nfn bad() -> Nat { origin::nope() }\n\ntheorem after(): before() = 7 { refl }\n";

/// One judging pass over `root/judged.hthr` and its import: the client's
/// outcome, the session's relocation count and the Ψ it left.
fn judging(root: &std::path::Path, cache: Option<&std::path::Path>, freshness: ImageFreshness) -> (heather_cli::semantic::ModuleOutcome, usize, heather_kernel::term::GlobalCtx) {
    let modules = heather_cli::loader::load(&root.join("judged.hthr"), &[]).unwrap_or_else(|e| panic!("{}", e.msg));
    let mut e = Elaborator::with_prelude().unwrap();
    let mut session = SemanticSession::new(cache.map(|c| c.to_path_buf())).with_freshness(freshness).with_expectations();
    let mut last = None;
    for module in &modules {
        last = Some(session.check(&mut e, module, LintProfile::Default));
    }
    (last.expect("a module"), session.relocated(), e.psi().clone())
}

/// A module with directives over an edited dependency
/// (`issues/expected-refusal-modules-never-moved.md`): `before` writes
/// `judged.hthr` over `ORIGIN` and checks it, `after` rewrites `origin.hthr`.
fn judged_edit(tag: &str, after: &str) -> (std::path::PathBuf, std::path::PathBuf) {
    let root = temp(tag);
    std::fs::create_dir_all(&root).unwrap();
    let cache = root.join("cache");
    std::fs::write(root.join("origin.hthr"), ORIGIN).unwrap();
    std::fs::write(root.join("judged.hthr"), JUDGED).unwrap();
    let (first, relocated, _) = judging(&root, Some(&cache), ImageFreshness::AcceptStale);
    assert!(first.errors.is_empty(), "{tag}: {:?}", first.errors);
    assert_eq!((first.expected_refusals, first.replayed_items, relocated), (1, 0, 0), "{tag}");
    std::fs::write(root.join("origin.hthr"), after).unwrap();
    (root, cache)
}

/// The stale lane moves the accepted declarations of a module with
/// directives over an edit it did not observe, and elaborates the refused
/// one again: the refusal it reports is this build's, over this world. The
/// image it leaves says it holds moved declarations, so a later stale pass
/// does the same again and the exact lane elaborates the module whole.
#[test]
fn a_module_with_directives_moves_what_it_accepted_and_judges_its_refusals_again() {
    let (root, cache) = judged_edit("refusing-moves", &format!("theorem unrelated(n: Nat): n = n {{ refl }}\n{ORIGIN}"));
    let (fresh, _, fresh_psi) = judging(&root, Some(&root.join("fresh")), ImageFreshness::Exact);
    assert_eq!((fresh.expected_refusals, fresh.replayed_items), (1, 0));
    for again in [false, true] {
        let (moved, relocated, psi) = judging(&root, Some(&cache), ImageFreshness::AcceptStale);
        assert!(moved.errors.is_empty(), "{again}: {:?}", moved.errors);
        assert!(!moved.replayed, "{again}: an image of refusals replayed whole");
        // The import, `before` and `after` replay; `bad` is elaborated.
        assert_eq!((moved.expected_refusals, moved.replayed_items), (1, 3), "{again}");
        assert!(moved.notices.iter().any(|n| n.kind == CacheNoticeKind::Relocated), "{again}");
        assert!(relocated >= 1, "{again}");
        assert!(psi == fresh_psi, "{again}: the stale lane's world differs from a fresh elaboration");
    }
    let (exact, relocated, psi) = judging(&root, Some(&cache), ImageFreshness::Exact);
    assert_eq!((exact.replayed, exact.expected_refusals, exact.replayed_items, relocated), (false, 1, 0, 0));
    assert!(psi == fresh_psi);
    let _ = std::fs::remove_dir_all(root);
}

/// What a refusal says can draw on a note an earlier declaration's
/// elaboration left in the pass: why `tally` has no branch equation. A
/// declaration reproduced from a moved image leaves no note, the refusal
/// reads as a plain unbound name, and the directive would be missed. The
/// module is then elaborated whole and judged on that.
#[test]
fn a_refusal_that_reads_differently_over_moved_declarations_is_judged_on_a_whole_elaboration() {
    let noted = "import origin;\nimport bool;\nfn tally(b: Bool, n: Nat) -> Nat { if b { origin::value() } else { match n { Zero => 0, Succ(m) => tally(b, m) } } }\n\n// expect-error: no branch equation `tally::True`\ntheorem tally_true(n: Nat): tally(True, n) = 7 { tally::True(True, n) }\n";
    let root = temp("refusing-noted");
    std::fs::create_dir_all(&root).unwrap();
    // Copy `logic.hthr` and `bool.hthr` directly so `judged.hthr` imports the
    // real stdlib `bool` without putting `lib/` (and `common.hthr`) on the path.
    let core = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/std/core");
    for name in ["logic.hthr", "bool.hthr"] {
        std::fs::copy(core.join(name), root.join(name)).unwrap();
    }
    let cache = root.join("cache");
    std::fs::write(root.join("origin.hthr"), ORIGIN).unwrap();
    std::fs::write(root.join("judged.hthr"), noted).unwrap();
    let (first, _, _) = judging(&root, Some(&cache), ImageFreshness::AcceptStale);
    assert!(first.errors.is_empty(), "{:?}", first.errors);
    assert_eq!(first.expected_refusals, 1);
    std::fs::write(root.join("origin.hthr"), format!("theorem unrelated(n: Nat): n = n {{ refl }}\n{ORIGIN}")).unwrap();
    let (out, relocated, psi) = judging(&root, Some(&cache), ImageFreshness::AcceptStale);
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!((out.expected_refusals, out.replayed_items, relocated), (1, 0, 0));
    let (_, _, fresh_psi) = judging(&root, Some(&root.join("fresh")), ImageFreshness::Exact);
    assert!(psi == fresh_psi, "the world after the second elaboration differs from a fresh one");
    let _ = std::fs::remove_dir_all(root);
}

/// Negative controls. An edit the accepted declarations observed moves
/// nothing, and what they now fail with is reported. An edit that gives the
/// refused declaration its missing name moves nothing either, and the
/// declaration is accepted: no refusal is counted for a directive the
/// module no longer meets.
#[test]
fn a_module_with_directives_is_elaborated_again_when_it_observed_the_edit() {
    let (root, cache) = judged_edit("refusing-observed", &ORIGIN.replace("{ 7 }", "{ 8 }"));
    let (out, relocated, _) = judging(&root, Some(&cache), ImageFreshness::AcceptStale);
    assert_eq!((out.replayed_items, relocated), (0, 0));
    assert_eq!(out.errors.len(), 2, "{:?}", out.errors);
    let _ = std::fs::remove_dir_all(root);

    let (root, cache) = judged_edit("refusing-met", &format!("{ORIGIN}fn nope() -> Nat {{ 0 }}\n"));
    let (out, relocated, _) = judging(&root, Some(&cache), ImageFreshness::AcceptStale);
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!((out.expected_refusals, out.replayed_items, relocated), (0, 0, 0));
    let _ = std::fs::remove_dir_all(root);
}

/// Refusals that do not meet their directives leave no image: the module
/// failed, and its raw errors go to the caller to judge.
#[test]
fn a_module_that_misses_its_directives_is_not_published() {
    let cache = temp("misses-directive");
    let src = REFUSING.replace("unbound name", "a reason it is not refused for");
    let refusing = module("refusing", &src);
    for _ in 0..2 {
        let mut e = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).with_expectations();
        let out = session.check(&mut e, &refusing, LintProfile::Default);
        assert!(!out.replayed);
        assert_eq!(out.expected_refusals, 0);
        assert_eq!(out.errors.len(), 1);
    }
    let _ = std::fs::remove_dir_all(cache);
}

const TACTIC_HELPER: &str = "fn helper() -> Nat { 5 }\n";
const TACTIC_HELPER_EDITED: &str = "fn helper() -> Nat { 6 }\nfn more() -> Nat { 7 }\n";
const TACTIC_USER: &str = "import tactic_helper for tactics;\ntheorem one(): 1 = 1 { refl }\n";
const TACTIC_CLIENT: &str = "import tactic_user;\ntheorem two(): one() = one() { refl }\n";

/// A tactic-only import (`import m for tactics;`, issues/tactic-only-imports.md)
/// widens the world its importer is elaborated in and nothing else: the
/// importer's canonical world, which its image is over and its clients build
/// on, and the client's, hold no tactic module. The importer's key still
/// covers the tactic module, since another tactic may give another proof; its
/// interface does not, so a client of it replays across an edit to the
/// tactic module.
#[test]
fn a_tactic_only_import_is_in_no_world_but_its_importers_elaboration() {
    let cache = temp("tactic-only");
    let run = |helper: &str| {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone()));
        let mut replayed = Vec::new();
        for m in [module("tactic_helper", helper), module("tactic_user", TACTIC_USER), module("tactic_client", TACTIC_CLIENT)] {
            let out = session.check(&mut elab, &m, LintProfile::Default);
            assert!(out.errors.is_empty(), "{}: {:?}", m.name, out.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>());
            replayed.push(out.replayed);
        }
        assert_eq!(session.world_of("tactic_user").unwrap(), Vec::<String>::new());
        assert_eq!(session.world_of("tactic_client").unwrap(), ["tactic_user"]);
        replayed
    };
    assert_eq!(run(TACTIC_HELPER), [false, false, false]);
    assert_eq!(run(TACTIC_HELPER), [true, true, true]);
    // The tactic module changed: its importer is elaborated again, and its
    // client, whose world does not hold it, replays.
    assert_eq!(run(TACTIC_HELPER_EDITED), [false, false, true]);

    // Outside a `by`, a tactic-only import's names are unbound.
    let mut elab = Elaborator::with_prelude().unwrap();
    let mut session = SemanticSession::new(None);
    assert!(session.check(&mut elab, &module("tactic_helper", TACTIC_HELPER), LintProfile::Default).errors.is_empty());
    let out = session.check(
        &mut elab,
        &module("tactic_user", "import tactic_helper for tactics;\nfn uses() -> Nat { helper() }\n"),
        LintProfile::Default,
    );
    let errors: Vec<String> = out.errors.iter().map(|e| e.to_string()).collect();
    assert!(errors.iter().any(|e| e.contains("unbound name `helper`")), "{errors:?}");

    let _ = std::fs::remove_dir_all(cache);
}

/// Header-only deferral of tactic-only modules (`issues/lazy-closure-module-loading.md`):
/// on warm cache hits, tactic-only modules are deferred via a 192-byte `.hmi`
/// header peek (zero decode, zero replay, zero process-world pollution). On a
/// cache miss, they are materialized on demand — including recovering cleanly
/// from a corrupted `.hmi` payload on disk.
#[test]
fn lazy_tactic_only_deferral_and_demand_materialization() {
    let cache = temp("lazy-tactic-deferral");
    let t_dep_src = "fn dep_val() -> Nat { 5 }\n";
    let t_mid_src = "import t_dep;\nfn mid_val() -> Nat { dep_val() }\n";
    let user_src = "import t_mid for tactics;\ntheorem one(): 1 = 1 { refl }\n";
    let user_edited = "import t_mid for tactics;\ntheorem one(): 1 = 1 { refl }\ntheorem two(): 2 = 2 { refl }\n";
    let client_src = "import user;\ntheorem use_one(): one() = one() { refl }\n";

    let t_dep = module("t_dep", t_dep_src);
    let t_mid = module("t_mid", t_mid_src);
    let user = module("user", user_src);
    let client = module("client", client_src);

    // 1. Cold run: build and cache all 4 modules.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        for m in [&t_dep, &t_mid, &user, &client] {
            let out = session.check(&mut elab, m, LintProfile::Default);
            assert!(out.errors.is_empty(), "{}: {:?}", m.name, out.errors);
        }
        assert_eq!(session.deferred_tactic_modules(), 0);
    }

    // 2. Warm run: defer `t_dep` and `t_mid`, replay `user` and `client` cleanly.
    //    `t_dep` and `t_mid` stay deferred (zero semantic replay / decode).
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.try_defer_tactic_module(&t_dep, LintProfile::Default, None, None));
        assert!(session.try_defer_tactic_module(&t_mid, LintProfile::Default, None, None));
        let u = session.check(&mut elab, &user, LintProfile::Default);
        let c = session.check(&mut elab, &client, LintProfile::Default);
        assert!(u.errors.is_empty() && u.replayed, "{:?}", u.errors);
        assert!(c.errors.is_empty() && c.replayed, "{:?}", c.errors);
        assert_eq!(session.deferred_tactic_modules(), 2);
        assert_eq!(session.hits(), 2);
    }

    // 3. Warm run WITH process_world (like `--deny-axioms`): deferred tactic modules
    //    stay deferred and never enter `elab`'s process world.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone()));
        assert!(session.try_defer_tactic_module(&t_dep, LintProfile::Default, None, None));
        assert!(session.try_defer_tactic_module(&t_mid, LintProfile::Default, None, None));
        let u = session.check(&mut elab, &user, LintProfile::Default);
        let c = session.check(&mut elab, &client, LintProfile::Default);
        assert!(u.errors.is_empty() && u.replayed, "{:?}", u.errors);
        assert!(c.errors.is_empty() && c.replayed, "{:?}", c.errors);
        assert_eq!(session.deferred_tactic_modules(), 2);
        assert!(elab.qualified_global("t_dep::dep_val").is_none());
        assert!(elab.qualified_global("user::one").is_some());
    }

    // 4. Edit `user`: cache miss automatically materializes `t_dep` and `t_mid`
    //    on demand, elaborates `user` over `wide`, and succeeds.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.try_defer_tactic_module(&t_dep, LintProfile::Default, None, None));
        assert!(session.try_defer_tactic_module(&t_mid, LintProfile::Default, None, None));
        let u = session.check(&mut elab, &module("user", user_edited), LintProfile::Default);
        assert!(u.errors.is_empty() && !u.replayed, "{:?}", u.errors);
        assert_eq!(session.deferred_tactic_modules(), 0);
    }

    // 5. Corrupt a tactic module's `.hmi` payload (leaving the 192-byte header
    //    intact): warm hit of `user` still replays over `canon`; a miss of `user`
    //    detects corruption during demand materialization and rebuilds cleanly.
    let hmi_files: Vec<std::path::PathBuf> = std::fs::read_dir(cache.join("modules-v1"))
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("hmi"))
        .collect();
    let mut corrupted = 0;
    for path in &hmi_files {
        let mut bytes = std::fs::read(path).unwrap();
        // Flip a byte in the semantic payload of `t_dep`/`t_mid` (keep header intact)
        // by checking whether the decoded module name isn't `user` or `client`.
        if bytes.len() > 260 && bytes.windows(5).any(|w| w == b"t_dep") {
            let last = bytes.len() - 1;
            bytes[last] ^= 0xff;
            std::fs::write(path, &bytes).unwrap();
            corrupted += 1;
        }
    }
    assert!(corrupted >= 1, "expected at least one t_dep .hmi file");
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.try_defer_tactic_module(&t_dep, LintProfile::Default, None, None));
        assert!(session.try_defer_tactic_module(&t_mid, LintProfile::Default, None, None));
        let u = session.check(
            &mut elab,
            &module("user", "import t_mid for tactics;\ntheorem three(): 3 = 3 { refl }\n"),
            LintProfile::Default,
        );
        assert!(u.errors.is_empty(), "corrupt tactic image should rebuild cleanly: {:?}", u.errors);
        assert_eq!(session.deferred_tactic_modules(), 0);
    }

    // 6. Defense in depth: if an ordinary importer depends on a deferred module,
    //    it is materialized automatically before keying/replaying.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.try_defer_tactic_module(&t_dep, LintProfile::Default, None, None));
        let ord = session.check(
            &mut elab,
            &module("ord_user", "import t_dep;\ntheorem use_dep(): dep_val() = 5 { refl }\n"),
            LintProfile::Default,
        );
        assert!(ord.errors.is_empty(), "{:?}", ord.errors);
        assert_eq!(session.deferred_tactic_modules(), 0);
    }

    let _ = std::fs::remove_dir_all(cache);
}

/// Declaration-slice replay and `--only` work on modules with `import … for tactics;`:
/// unchanged declarations replay from the previous `canon` image relocated onto
/// `wide`, while editing a tactic-only dependency invalidates the tactic-keyed
/// `.latest` pointer so every declaration re-elaborates over the new tactic world.
#[test]
fn tactic_world_slice_replay_and_only_and_tactic_edit_invalidation() {
    let cache = temp("tactic-slice-replay");
    let ord_base = module("ord_base", "fn base_val() -> Nat { 7 }\n");
    let t_helper_v1 = module("t_helper", "fn tac_v() -> Nat { 1 }\n");
    let t_helper_v2 = module("t_helper", "fn tac_v() -> Nat { 2 }\nfn extra_tac() -> Nat { 3 }\n");
    let user_v1 = module(
        "user",
        "import ord_base;\n\
         import t_helper for tactics;\n\
         theorem t1(): base_val() = 7 { refl }\n\
         theorem t2(): 2 = 2 { refl }\n\
         theorem t3(): 3 = 3 { refl }\n",
    );
    let user_v2 = module(
        "user",
        "import ord_base;\n\
         import t_helper for tactics;\n\
         theorem t1(): base_val() = 7 { refl }\n\
         theorem t2(): 2 = 2 { refl }\n\
         theorem t3(): 4 = 4 { refl }\n",
    );

    // 1. Cold check builds and caches `user_v1`.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        for m in [&ord_base, &t_helper_v1, &user_v1] {
            let out = session.check(&mut elab, m, LintProfile::Default);
            assert!(out.errors.is_empty(), "{}: {:?}", m.name, out.errors);
        }
        assert_eq!(session.replayed_items(), 0);
    }

    // 2. Edit only `t3`: `t1` and `t2` slice-replay over `wide`, while `t3` elaborates.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord_base, LintProfile::Default).errors.is_empty());
        assert!(session.try_defer_tactic_module(&t_helper_v1, LintProfile::Default, None, None));
        let out = session.check(&mut elab, &user_v2, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(!out.replayed);
        assert_eq!(out.replayed_items, 4, "2 imports + t1 + t2 should slice-replay");
        assert_eq!(session.replayed_items(), 4);
    }

    // 3. `--only t2` on `user_v2`: replays 2 imports + `t1` + `t3`, forces `t2`, does not publish.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut only = std::collections::BTreeMap::new();
        only.insert("user".to_string(), ["t2".to_string()].into_iter().collect());
        let mut session = SemanticSession::new(Some(cache.clone()))
            .without_process_world()
            .with_only(only);
        assert!(session.check(&mut elab, &ord_base, LintProfile::Default).errors.is_empty());
        assert!(session.try_defer_tactic_module(&t_helper_v1, LintProfile::Default, None, None));
        let out = session.check(&mut elab, &user_v2, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert_eq!(out.replayed_items, 4, "2 imports + t1 + t3 should replay under --only t2");
        assert_eq!(out.forced_items, 1, "t2 should be forced");
        assert!(session.only_unmet().is_empty());
    }

    // 4. Edit `t_helper` (`t_helper_v2`): tactic-keyed `.latest` misses so `user_v2`
    //    elaborates all 3 declarations fresh (0 replayed_items).
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord_base, LintProfile::Default).errors.is_empty());
        assert!(session.check(&mut elab, &t_helper_v2, LintProfile::Default).errors.is_empty());
        let out = session.check(&mut elab, &user_v2, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(!out.replayed);
        assert_eq!(out.replayed_items, 0, "edited tactic module must invalidate slice replay");
    }

    let _ = std::fs::remove_dir_all(cache);
}

/// Under `ImageFreshness::AcceptStale`, a module with `import … for tactics;`
/// relocates via `WorldRecord` when an ordinary dependency shifts (even keeping
/// deferred tactic-only modules unmaterialized), and refuses relocation when
/// a tactic-only dependency changes (`SourceKey::for_source_with_tactics`).
#[test]
fn tactic_world_module_relocates_on_accept_stale_and_invalidates_on_tactic_edit() {
    let cache = temp("tactic-stale-reloc");
    let ord_v1 = module("ord", "fn base_val() -> Nat { 7 }\n");
    let ord_v2 = module(
        "ord",
        "fn base_val() -> Nat { 7 }\ntheorem unrelated(): 0 = 0 { refl }\n",
    );
    let t_v1 = module("t_helper", "fn tac_val() -> Nat { 1 }\n");
    let t_v2 = module("t_helper", "fn tac_val() -> Nat { 2 }\n");
    let user = module(
        "user",
        "import ord;\nimport t_helper for tactics;\ntheorem t1(): base_val() = 7 { refl }\n",
    );

    // 1. Cold exact build publishes `user` with its tactic-keyed WorldRecord.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        for m in [&ord_v1, &t_v1, &user] {
            let out = session.check(&mut elab, m, LintProfile::Default);
            assert!(out.errors.is_empty(), "{}: {:?}", m.name, out.errors);
        }
    }

    // 2. Append an unrelated theorem to `ord` under AcceptStale: `user`
    //    relocates onto `ord_v2` WITHOUT materializing deferred `t_helper`!
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone()))
            .without_process_world()
            .with_freshness(ImageFreshness::AcceptStale);
        assert!(session.check(&mut elab, &ord_v2, LintProfile::Default).errors.is_empty());
        assert!(session.try_defer_tactic_module(&t_v1, LintProfile::Default, None, None));
        let out = session.check(&mut elab, &user, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(out.replayed, "expected stale relocation replay");
        assert_eq!(session.relocated(), 1);
        assert!(
            out.notices.iter().any(|n| n.kind == CacheNoticeKind::Relocated),
            "{:?}",
            out.notices
        );
        assert_eq!(
            session.deferred_tactic_modules(),
            1,
            "stale relocation must keep deferred tactic-only modules unmaterialized"
        );
    }

    // 3. Edit `t_helper` (`t_v2`): tactic-world SourceKey changes so `user`
    //    must NOT relocate and instead elaborates fresh over `t_v2`.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone()))
            .without_process_world()
            .with_freshness(ImageFreshness::AcceptStale);
        assert!(session.check(&mut elab, &ord_v2, LintProfile::Default).errors.is_empty());
        assert!(session.check(&mut elab, &t_v2, LintProfile::Default).errors.is_empty());
        let out = session.check(&mut elab, &user, LintProfile::Default);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(!out.replayed, "edited tactic module must not relocate");
        assert_eq!(session.relocated(), 0);
    }

    let _ = std::fs::remove_dir_all(cache);
}

/// `SemanticSession::prepare_parallel` checks modules with `import … for tactics;`
/// on worker threads (both cold elaboration, warm vouched hits keeping tactic
/// modules deferred, edited slice-replay over `wide`, and tactic-leak refusal).
#[test]
fn prepare_parallel_spawns_and_commits_tactic_world_modules() {
    let cache = temp("tactic-parallel");
    let ord = module("ord", "fn base_val() -> Nat { 7 }\n");
    let t_helper = module("t_helper", "fn tac_val() -> Nat { 9 }\n");
    let user_v1 = module(
        "user",
        "import ord;\nimport t_helper for tactics;\n\
         theorem t1(): base_val() = 7 { refl }\n\
         theorem t2(): 2 = 2 { refl }\n",
    );
    let user_v2 = module(
        "user",
        "import ord;\nimport t_helper for tactics;\n\
         theorem t1(): base_val() = 7 { refl }\n\
         theorem t2(): 3 = 3 { refl }\n",
    );
    let client = module("client", "import user;\ntheorem ok(): t1() = t1() { refl }\n");
    let leaky = module(
        "leaky",
        "import ord;\nimport t_helper for tactics;\nfn bad() -> Nat { tac_val() }\n",
    );

    // 1. Cold parallel build spawns `user_v1` onto a worker thread and commits cleanly.
    let gate: std::sync::Arc<dyn heather_elab::gate::KernelGate> =
        std::sync::Arc::new(heather_cache::Cache::in_process());
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        elab.set_gate(std::sync::Arc::clone(&gate));
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord, LintProfile::Default).errors.is_empty());
        assert!(session.check(&mut elab, &t_helper, LintProfile::Default).errors.is_empty());
        let prepared = match session.prepare_parallel(
            &mut elab,
            2,
            &user_v1,
            LintProfile::Default,
            Some(&["ord".into(), "t_helper".into()]),
            1,
        ) {
            heather_cli::semantic::ParallelPlan::Spawn(p) => p.with_theorem_workers(2),
            heather_cli::semantic::ParallelPlan::Done(_) => panic!("expected Spawn on cold run, got Done"),
            heather_cli::semantic::ParallelPlan::Serial => panic!("expected Spawn for tactic module, got Serial"),
        };
        let completed = std::thread::spawn(move || prepared.execute(false)).join().unwrap();
        let out = session.commit_parallel(completed);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(!out.replayed);

        // Downstream client checks cleanly over `user_v1`'s canon world.
        let cout = session.check(&mut elab, &client, LintProfile::Default);
        assert!(cout.errors.is_empty(), "{:?}", cout.errors);
    }

    // 2a. Warm parallel run with a verdict gate and deferred `t_helper` resolves
    //     `user_v1` as `Done` via vouched hit without materializing `t_helper`.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        elab.set_gate(std::sync::Arc::clone(&gate));
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord, LintProfile::Default).errors.is_empty());
        assert!(session.try_defer_tactic_module(&t_helper, LintProfile::Default, None, None));
        let out = match session.prepare_parallel(
            &mut elab,
            2,
            &user_v1,
            LintProfile::Default,
            Some(&["ord".into(), "t_helper".into()]),
            1,
        ) {
            heather_cli::semantic::ParallelPlan::Done(o) => o,
            heather_cli::semantic::ParallelPlan::Spawn(_) => panic!("expected Done on vouched warm hit, got Spawn"),
            heather_cli::semantic::ParallelPlan::Serial => panic!("expected Done on vouched warm hit, got Serial"),
        };
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(out.replayed);
        assert_eq!(session.deferred_tactic_modules(), 1);
    }

    // 2b. Even without a verdict gate, a warm exact-build hit stays unmaterialized
    //     by falling back to `check_over_tactic_world`'s canon replay.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord, LintProfile::Default).errors.is_empty());
        assert!(session.try_defer_tactic_module(&t_helper, LintProfile::Default, None, None));
        assert!(matches!(
            session.prepare_parallel(
                &mut elab,
                2,
                &user_v1,
                LintProfile::Default,
                Some(&["ord".into(), "t_helper".into()]),
                1,
            ),
            heather_cli::semantic::ParallelPlan::Serial
        ));
        let out = session.check_with_imports(
            &mut elab,
            &user_v1,
            LintProfile::Default,
            Some(&["ord".into(), "t_helper".into()]),
        );
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert!(out.replayed);
        assert_eq!(session.deferred_tactic_modules(), 1);
    }

    // 3. Edit `user_v1` -> `user_v2` with deferred `t_helper`: `prepare_parallel`
    //    materializes `t_helper`, spawns `user_v2` on a worker thread, and
    //    slice-replays unchanged declarations (`2 imports + t1`).
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord, LintProfile::Default).errors.is_empty());
        assert!(session.try_defer_tactic_module(&t_helper, LintProfile::Default, None, None));
        let prepared = match session.prepare_parallel(
            &mut elab,
            2,
            &user_v2,
            LintProfile::Default,
            Some(&["ord".into(), "t_helper".into()]),
            1,
        ) {
            heather_cli::semantic::ParallelPlan::Spawn(p) => p,
            heather_cli::semantic::ParallelPlan::Done(_) => panic!("expected Spawn on edit, got Done"),
            heather_cli::semantic::ParallelPlan::Serial => panic!("expected Spawn on edit, got Serial"),
        };
        let completed = std::thread::spawn(move || prepared.execute(false)).join().unwrap();
        let out = session.commit_parallel(completed);
        assert!(out.errors.is_empty(), "{:?}", out.errors);
        assert_eq!(out.replayed_items, 3, "2 imports + t1 should slice-replay on worker thread");
    }

    // 4. Parallel worker also refuses a tactic-only module that leaks a tactic binding.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        assert!(session.check(&mut elab, &ord, LintProfile::Default).errors.is_empty());
        assert!(session.check(&mut elab, &t_helper, LintProfile::Default).errors.is_empty());
        let prepared = match session.prepare_parallel(
            &mut elab,
            2,
            &leaky,
            LintProfile::Default,
            Some(&["ord".into(), "t_helper".into()]),
            1,
        ) {
            heather_cli::semantic::ParallelPlan::Spawn(p) => p,
            _ => panic!("expected Spawn for leaky tactic module"),
        };
        let completed = std::thread::spawn(move || prepared.execute(false)).join().unwrap();
        let out = session.commit_parallel(completed);
        assert!(!out.errors.is_empty(), "expected error on leaked tactic-only binding");
    }

    let _ = std::fs::remove_dir_all(cache);
}

/// Lever 2 (`issues/warm-replay-relocate-cost.md`): when multiple modules share
/// the same spine and load the same off-spine module at the same `(MoveMap,
/// new_base)`, the session reuses the cached relocated `ModuleDelta` instead
/// of relocating it again, and produces bit-identical Ψ.
#[test]
fn moved_delta_cache_reuses_relocations_across_shared_diamond_branches() {
    let cache = temp("moved-delta-cache");
    let base = module("base", "fn base_val() -> Nat { 3 }\ntheorem base_ok(): base_val() = 3 { refl }\n");
    let pad = module("pad", "import base;\nfn pad_val() -> Nat { base::base_val() }\n");
    // Larger closure than `off`, so `spine` is the spine import of every downstream user.
    let spine = module("spine", "import base;\nimport pad;\nfn spine_val() -> Nat { pad::pad_val() }\ntheorem spine_ok(): spine_val() = 3 { refl }\n");
    let off = module("off", "import base;\nfn off_val() -> Nat { base::base_val() }\ntheorem off_ok(): off_val() = 3 { refl }\n");
    let user_a = module("user_a", "import spine;\nimport off;\ntheorem ua(): spine::spine_val() = off::off_val() { refl }\n");
    let user_b = module("user_b", "import spine;\nimport off;\ntheorem ub(): off::off_val() = spine::spine_val() { refl }\n");
    let user_c = module("user_c", "import spine;\nimport off;\nfn uc() -> Nat { off::off_val() }\ntheorem uc_ok(): uc() = 3 { refl }\n");

    // 1. Without process world: `user_a`, `user_b`, and `user_c` all build
    //    `world_before` from `spine` and load `off` off-spine at the exact same
    //    `(MoveMap, new_base)`. `off` is relocated once and reused twice.
    {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut session = SemanticSession::new(Some(cache.clone())).without_process_world();
        for m in [&base, &pad, &spine, &off] {
            let out = session.check(&mut elab, m, LintProfile::Default);
            assert!(out.errors.is_empty(), "{}: {:?}", m.name, out.errors);
        }
        assert_eq!(session.composition_relocations(), 0);
        assert_eq!(session.moved_delta_hits(), 0);

        let out_a = session.check(&mut elab, &user_a, LintProfile::Default);
        assert!(out_a.errors.is_empty(), "user_a: {:?}", out_a.errors);
        assert_eq!(session.composition_relocations(), 1, "first off-spine load relocates `off` once");
        assert_eq!(session.moved_delta_hits(), 0);

        let out_b = session.check(&mut elab, &user_b, LintProfile::Default);
        assert!(out_b.errors.is_empty(), "user_b: {:?}", out_b.errors);
        assert_eq!(session.composition_relocations(), 1, "second off-spine load reuses cached moved `off`");
        assert_eq!(session.moved_delta_hits(), 1);

        let out_c = session.check(&mut elab, &user_c, LintProfile::Default);
        assert!(out_c.errors.is_empty(), "user_c: {:?}", out_c.errors);
        assert_eq!(session.composition_relocations(), 1, "third off-spine load reuses cached moved `off`");
        assert_eq!(session.moved_delta_hits(), 2);
    }

    // 2. With process world: warm replay + fresh leaf produces bit-identical Ψ
    //    to an uncached elaboration of the same closure.
    let mut cached_elab = Elaborator::with_prelude().unwrap();
    let mut cached_session = SemanticSession::new(Some(cache.clone()));
    for m in [&base, &pad, &spine, &off, &user_a, &user_b, &user_c] {
        let out = cached_session.check(&mut cached_elab, m, LintProfile::Default);
        assert!(out.errors.is_empty(), "cached {}: {:?}", m.name, out.errors);
    }

    let mut fresh_elab = Elaborator::with_prelude().unwrap();
    let mut fresh_session = SemanticSession::new(None);
    for m in [&base, &pad, &spine, &off, &user_a, &user_b, &user_c] {
        let out = fresh_session.check(&mut fresh_elab, m, LintProfile::Default);
        assert!(out.errors.is_empty(), "fresh {}: {:?}", m.name, out.errors);
    }
    assert_eq!(cached_elab.psi(), fresh_elab.psi(), "cached moved-delta replay must produce bit-identical Ψ");

    let _ = std::fs::remove_dir_all(cache);
}

/// When `MoveMap` maps every non-empty module to its exact original start and
/// the destination prefix has the same length (`new_base == old_base`), e.g.
/// when an extra 0-binding reexport facade sits in `process`, `into_process`
/// and `hit_into_process` take the O(1) `over_prefix` shortcut with zero
/// relocations and preserve bit-identical Ψ.
#[test]
fn identity_move_shortcut_skips_relocation_over_empty_facades() {
    let cache = temp("identity-move-shortcut");
    let base = module("base", "fn base_val() -> Nat { 7 }\n");
    let facade = module("facade", "export base::{base_val};\n");
    let client = module("client", "import base;\ntheorem ok(): base::base_val() = 7 { refl }\n");

    // Cold pass: `process` is `[base, facade]` while `client.canon.order` is `[base]`.
    // `facade` adds 0 bindings, so `into_process` sees `in_place == false` yet
    // `MoveMap::is_identity(new_base) == true` and avoids relocating `client`.
    let mut cold_elab = Elaborator::with_prelude().unwrap();
    let mut cold = SemanticSession::new(Some(cache.clone()));
    for m in [&base, &facade, &client] {
        let out = cold.check(&mut cold_elab, m, LintProfile::Default);
        assert!(out.errors.is_empty(), "cold {}: {:?}", m.name, out.errors);
    }
    assert_eq!(cold.composition_relocations(), 0, "identity move over empty facade must not relocate");
    assert!(cold.moved_delta_hits() >= 1, "expected identity-move shortcut hit");

    // Warm pass: `hit_into_process` takes the same identity shortcut for `client`.
    let mut warm_elab = Elaborator::with_prelude().unwrap();
    let mut warm = SemanticSession::new(Some(cache.clone()));
    for m in [&base, &facade, &client] {
        let out = warm.check(&mut warm_elab, m, LintProfile::Default);
        assert!(out.errors.is_empty(), "warm {}: {:?}", m.name, out.errors);
        assert!(out.replayed, "warm {} should replay from cache", m.name);
    }
    assert_eq!(warm.composition_relocations(), 0, "warm hit_into_process identity move must not relocate");
    assert!(warm.moved_delta_hits() >= 1, "expected warm identity-move shortcut hit");
    assert_eq!(warm_elab.psi(), cold_elab.psi(), "identity-move shortcut must preserve bit-identical Ψ");

    let _ = std::fs::remove_dir_all(cache);
}
