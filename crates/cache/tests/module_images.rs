use heather_cache::module_image::{
    ImageFreshness, ImageRefusal, ModuleCacheError, ModuleCacheKey, ModuleImageCache,
    SemanticsIdentity,
};
use heather_elab::{Elaborator, LintProfile, ModuleDependencyIdentity};

fn temp(tag: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("heather-module-image-{tag}-{}", std::process::id()))
}

#[test]
fn source_dependencies_and_options_select_a_content_addressed_artifact() {
    let none = ModuleDependencyIdentity::default();
    let dependency = ModuleDependencyIdentity::new(vec![[7; 32]]);
    let key = |module, source, dependencies, profile| {
        ModuleCacheKey::for_source(module, source, dependencies, profile)
    };
    let a = key("m", "fn x() -> Nat { 0 }", &none, LintProfile::Default);
    assert_eq!(
        a,
        key("m", "fn x() -> Nat { 0 }", &none, LintProfile::Default)
    );
    assert_ne!(
        a,
        key("n", "fn x() -> Nat { 0 }", &none, LintProfile::Default)
    );
    assert_ne!(
        a,
        key("m", "fn x() -> Nat { 1 }", &none, LintProfile::Default)
    );
    assert_ne!(
        a,
        key("m", "fn x() -> Nat { 0 }", &dependency, LintProfile::Default)
    );
    assert_ne!(a, key("m", "fn x() -> Nat { 0 }", &none, LintProfile::Stdlib));
    // The producing build is not part of the key: it lives in the artifact,
    // where a reader's freshness policy decides what to do with it.
    assert_ne!(SemanticsIdentity::current(), SemanticsIdentity::of("other", "build"));
}

/// An image another build wrote is a miss under the exact policy and a
/// reported, kernel-rechecked replay under the stale-accepting one — with
/// the interface identity recomputed by the reader, so downstream keys chain
/// from this build's projection rather than the writer's.
#[test]
fn an_image_from_another_build_is_a_miss_or_a_reported_replay_by_policy() {
    let dir = temp("stale");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = ModuleImageCache::new(dir.clone());
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn value() -> Nat { 0 }";
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Default);

    let mut source = Elaborator::with_prelude().unwrap();
    let prefix = source.psi().clone();
    let delta = source
        .elab_module_delta("sample", src, dependencies.clone())
        .unwrap();
    let other = SemanticsIdentity::of("an earlier elaborator", "and its kernel");
    let written_interface = cache.publish_as(key, &delta, &[], other).unwrap();

    assert!(
        cache
            .load(key, prefix.clone(), src.len(), ImageFreshness::Exact)
            .unwrap()
            .is_none(),
        "the exact policy treats another build's image as a miss"
    );
    let loaded = cache
        .load(key, prefix.clone(), src.len(), ImageFreshness::AcceptStale)
        .unwrap()
        .expect("the stale-accepting policy loads it");
    assert_eq!(loaded.stale, Some(other));
    assert_eq!(loaded.interface_hash, written_interface);

    let mut target = Elaborator::with_prelude().unwrap();
    target
        .replay_module_delta(&loaded.delta, &dependencies)
        .unwrap();
    assert_eq!(target.psi(), source.psi());

    // Rebuilding under this build overwrites the artifact at the same key,
    // and the exact policy then hits.
    cache.publish(key, &delta, &[]).unwrap();
    let fresh = cache
        .load(key, prefix, src.len(), ImageFreshness::Exact)
        .unwrap()
        .expect("this build's image");
    assert_eq!(fresh.stale, None);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn module_interface_is_proof_and_span_insensitive_but_definition_sensitive() {
    fn delta(src: &str) -> heather_elab::ModuleDelta {
        Elaborator::with_prelude()
            .unwrap()
            .elab_module_delta("sample", src, ModuleDependencyIdentity::default())
            .unwrap()
    }

    let short_proof = delta("theorem stable(n: Nat): n = n { refl }");
    let longer_proof = delta(
        "theorem stable(n: Nat): n = n { let p: (n = n) = refl; p }",
    );
    assert_ne!(short_proof.to_image_bytes(), longer_proof.to_image_bytes());
    assert_eq!(
        ModuleImageCache::interface_hash(&short_proof),
        ModuleImageCache::interface_hash(&longer_proof),
        "opaque proof edits do not change what dependents observe"
    );

    let compact = delta("fn value() -> Nat { 0 }");
    let respanned = delta("\nfn value() -> Nat {\n    0\n}\n");
    assert_ne!(compact.to_image_bytes(), respanned.to_image_bytes());
    assert_eq!(
        ModuleImageCache::interface_hash(&compact),
        ModuleImageCache::interface_hash(&respanned),
        "source layout is not a semantic interface fact"
    );

    let changed_body = delta("fn value() -> Nat { 1 }");
    assert_ne!(
        ModuleImageCache::interface_hash(&compact),
        ModuleImageCache::interface_hash(&changed_body),
        "transparent bodies remain part of the interface"
    );
    let changed_statement = delta("theorem stable(n: Nat): Succ(n) = Succ(n) { refl }");
    assert_ne!(
        ModuleImageCache::interface_hash(&short_proof),
        ModuleImageCache::interface_hash(&changed_statement),
        "opaque statements remain part of the interface"
    );
}

#[test]
fn published_image_round_trips_and_replays_against_the_supplied_prefix() {
    let dir = temp("round-trip");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = ModuleImageCache::new(dir.clone());
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn value() -> Nat { 0 }";
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Default);

    let mut source = Elaborator::with_prelude().unwrap();
    let prefix = source.psi().clone();
    let delta = source
        .elab_module_delta("sample", src, dependencies.clone())
        .unwrap();
    let written_interface = cache.publish(key, &delta, &[]).unwrap();
    let loaded = cache
        .load(key, prefix, src.len(), ImageFreshness::Exact)
        .unwrap()
        .expect("published image exists");
    assert_eq!(loaded.interface_hash, written_interface);

    let mut target = Elaborator::with_prelude().unwrap();
    target
        .replay_module_delta(&loaded.delta, &dependencies)
        .unwrap();
    target
        .elab_module_source("consumer", "import sample;\nfn use() -> Nat { value() }")
        .unwrap();
    let _ = std::fs::remove_dir_all(dir);
}

/// A format bump is a clean miss. The key covers both encodings' versions,
/// and an image whose semantic section is of another version, found at its
/// key anyway, is not counted as built by the planner's header read, so the
/// planner and the load agree. Before, under the stale-accepting policy the
/// planner counted such an image (its header still answered for the key)
/// while every load rejected it, and the gate's build step left that
/// module's whole upper closure to the one folder process that loaded it
/// (`issues/library-gate-native-tests-fresh-box-rail.md`).
#[test]
fn an_image_of_another_format_is_never_counted_as_built() {
    let format = heather_elab::image_format();
    assert_eq!(&format[..6], b"HTHMOD");
    assert_eq!(&format[8..14], b"HTHIFC");

    let dir = temp("format");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = ModuleImageCache::new(dir.clone());
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn value() -> Nat { 0 }";
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Default);
    let mut source = Elaborator::with_prelude().unwrap();
    let prefix = source.psi().clone();
    let delta = source.elab_module_delta("sample", src, dependencies).unwrap();
    let other = SemanticsIdentity::of("an earlier elaborator", "and its kernel");
    let interface = cache.publish_as(key, &delta, &[], other).unwrap();
    assert_eq!(cache.recorded_interface(key, ImageFreshness::AcceptStale), Some(interface));

    // The image an earlier encoding's writer left: the section's version
    // byte one back, the checksum made whole again.
    let path = cache.path(key);
    let mut bytes = std::fs::read(&path).unwrap();
    let section = bytes.windows(8).position(|w| w == &format[..8]).expect("the semantic section");
    bytes[section + 7] -= 1;
    let body = bytes.len() - 32;
    let sum = heather_cache::sha256::sha256(&bytes[..body]);
    bytes[body..].copy_from_slice(&sum);
    std::fs::write(&path, bytes).unwrap();

    assert!(matches!(
        cache.load(key, prefix, src.len(), ImageFreshness::AcceptStale),
        Err(ModuleCacheError::Decode(_))
    ));
    for freshness in [ImageFreshness::AcceptStale, ImageFreshness::Exact] {
        assert_eq!(cache.recorded_interface(key, freshness), None);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn corruption_is_rejected_before_semantic_replay() {
    let dir = temp("corrupt");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = ModuleImageCache::new(dir.clone());
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn value() -> Nat { 0 }";
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Default);
    let mut source = Elaborator::with_prelude().unwrap();
    let prefix = source.psi().clone();
    let delta = source
        .elab_module_delta("sample", src, dependencies)
        .unwrap();
    cache.publish(key, &delta, &[]).unwrap();

    let path = cache.path(key);
    let mut bytes = std::fs::read(&path).unwrap();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    std::fs::write(path, bytes).unwrap();
    assert!(matches!(
        cache.load(key, prefix, src.len(), ImageFreshness::Exact),
        Err(ModuleCacheError::Corrupt(_))
    ));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn warnings_round_trip_with_lint_fixes_and_source_bounded_spans() {
    let dir = temp("warnings");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = ModuleImageCache::new(dir.clone());
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn identity(x: Nat) -> Nat { x }";
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Stdlib);
    let mut source = Elaborator::with_prelude().unwrap();
    source.set_lint_profile(LintProfile::Stdlib);
    let prefix = source.psi().clone();
    let delta = source
        .check_module_delta("sample", src, dependencies)
        .expect("warning does not fail the module");
    let warnings = source.take_warnings();
    assert!(!warnings.is_empty());
    assert!(warnings[0].fix.is_some());
    cache.publish(key, &delta, &warnings).unwrap();

    let loaded = cache.load(key, prefix.clone(), src.len(), ImageFreshness::Exact).unwrap().unwrap();
    assert_eq!(loaded.warnings.len(), warnings.len());
    assert_eq!(loaded.warnings[0].lint, warnings[0].lint);
    assert_eq!(loaded.warnings[0].msg, warnings[0].msg);
    assert_eq!(loaded.warnings[0].span, warnings[0].span);
    assert_eq!(
        loaded.warnings[0].fix.as_ref().map(|fix| (&fix.replacement, fix.span)),
        warnings[0].fix.as_ref().map(|fix| (&fix.replacement, fix.span))
    );

    assert!(matches!(
        cache.load(key, prefix, 0, ImageFreshness::Exact),
        Err(ModuleCacheError::Corrupt(_))
    ));
    let _ = std::fs::remove_dir_all(dir);
}

/// An image the reader would refuse is not written. Storing it anyway is what
/// made an unchanged showcase module cost a full re-elaboration on every warm
/// run: decoded up to the budget, rejected, rebuilt, re-published
/// (`issues/semantic-image-over-budget-republished-every-run.md`).
#[test]
fn an_image_past_the_node_budget_is_refused_at_publication_not_at_every_load() {
    let dir = temp("over-budget");
    let _ = std::fs::remove_dir_all(&dir);
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn value() -> Nat { 0 }";
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Default);
    let mut source = Elaborator::with_prelude().unwrap();
    let prefix = source.psi().clone();
    let delta = source
        .elab_module_delta("sample", src, dependencies.clone())
        .unwrap();

    let tight = heather_elab::ModuleImageLimits { max_nodes: 1, ..Default::default() };
    let cache = ModuleImageCache::with_limits(dir.clone(), tight);
    match cache.publish(key, &delta, &[]) {
        Err(ModuleCacheError::OverBudget { nodes, limit: 1 }) => assert!(nodes > 1, "{nodes}"),
        Err(other) => panic!("expected an over-budget refusal, got: {other}"),
        Ok(_) => panic!("an over-budget image was published"),
    }
    // Nothing was stored: the next run misses cleanly instead of decoding
    // and rejecting.
    assert!(
        cache
            .load(key, prefix.clone(), src.len(), ImageFreshness::Exact)
            .unwrap()
            .is_none(),
        "a refused image must leave no artifact"
    );
    // ...except the advisory marker, which is what lets a later `--only` say
    // *why* there is no image instead of advising a re-run that cannot work
    // (`issues/check-only-no-stored-image.md`). It carries the node count.
    match cache.refusal("sample", &dependencies) {
        Some(ImageRefusal::Nodes { nodes, limit: 1 }) => assert!(nodes > 1, "{nodes}"),
        other => panic!("expected a recorded node-budget refusal, got: {other:?}"),
    }
    // The same delta under the default budget publishes and loads — and
    // clears the marker, so a world that now has a pointer never reports a
    // stale refusal.
    let cache = ModuleImageCache::new(dir.clone());
    cache.publish(key, &delta, &[]).unwrap();
    assert!(cache.load(key, prefix, src.len(), ImageFreshness::Exact).unwrap().is_some());
    assert_eq!(cache.refusal("sample", &dependencies), None, "a publish must clear the marker");
    let _ = std::fs::remove_dir_all(dir);
}

/// The declaration slices ride in the image, the newest image of a module
/// over a dependency world is found again whatever its source, and its
/// warnings are attached so the slices can replay
/// (`docs/infrastructure/declaration-slice-replay-design.md` §7).
#[test]
fn the_previous_image_of_a_module_replays_its_unchanged_declarations() {
    let dir = temp("previous");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = ModuleImageCache::new(dir.clone());
    let dependencies = ModuleDependencyIdentity::default();
    let src = "fn value() -> Nat { 0 }\nfn twice(n: Nat) -> Nat { n }\ntheorem t(): value() = 0 { refl }";
    let mut source = Elaborator::with_prelude().unwrap();
    let prefix = source.psi().clone();
    let delta = source
        .check_module_delta("sample", src, dependencies.clone())
        .unwrap_or_else(|errs| panic!("{}", errs[0].render(src)));
    assert_eq!(delta.items().len(), 3);
    let key = ModuleCacheKey::for_source("sample", src, &dependencies, LintProfile::Default);
    cache.publish(key, &delta, delta.warnings()).unwrap();

    // Nothing was published for another module or another world.
    assert!(cache.load_previous("other", &dependencies, prefix.clone(), ImageFreshness::Exact).unwrap().is_none());

    // The image carries the slices, and the pointer finds it from the
    // module name alone: an edited source has a different key.
    let previous = cache
        .load_previous("sample", &dependencies, prefix.clone(), ImageFreshness::Exact)
        .unwrap()
        .expect("the newest image of `sample`");
    assert_eq!(previous.delta.items(), delta.items());
    assert_eq!(previous.delta.warnings().len(), delta.warnings().len());

    // An edit replays through it: only the appended declaration elaborates.
    let edited = format!("{src}\nfn more() -> Nat {{ 1 }}");
    let mut target = Elaborator::with_prelude().unwrap();
    let (replayed, report) = target
        .check_module_delta_from("sample", &edited, dependencies.clone(), &previous.delta)
        .unwrap_or_else(|errs| panic!("{}", errs[0].render(&edited)));
    assert_eq!((report.replayed, report.elaborated), (3, 1));
    let mut fresh = Elaborator::with_prelude().unwrap();
    let fresh_delta = fresh.check_module_delta("sample", &edited, dependencies.clone()).unwrap();
    assert_eq!(replayed.to_image_bytes(), fresh_delta.to_image_bytes());

    // Publishing the edited module moves the pointer to it.
    let key2 = ModuleCacheKey::for_source("sample", &edited, &dependencies, LintProfile::Default);
    cache.publish(key2, &replayed, replayed.warnings()).unwrap();
    let newest = cache
        .load_previous("sample", &dependencies, prefix.clone(), ImageFreshness::Exact)
        .unwrap()
        .expect("the newest image");
    assert_eq!(newest.delta.items().len(), 4);

    // A previous image another build wrote is not consulted under `Exact`
    // and is under `AcceptStale`, like any image.
    let stale = SemanticsIdentity::of("an earlier elaborator", "and its kernel");
    let key3 = ModuleCacheKey::for_source("stale", src, &dependencies, LintProfile::Default);
    let mut other = Elaborator::with_prelude().unwrap();
    let stale_delta = other.check_module_delta("stale", src, dependencies.clone()).unwrap();
    cache.publish_as(key3, &stale_delta, &[], stale).unwrap();
    assert!(cache.load_previous("stale", &dependencies, prefix.clone(), ImageFreshness::Exact).unwrap().is_none());
    let accepted = cache
        .load_previous("stale", &dependencies, prefix, ImageFreshness::AcceptStale)
        .unwrap()
        .expect("accepted as stale");
    assert_eq!(accepted.stale, Some(stale));
    let _ = std::fs::remove_dir_all(dir);
}

/// The store keeps its replay set and evicts old history once it is over
/// budget.
///
/// Before there was any retention, this repo's own image store held 3,625
/// images over 9.2 GiB, of which 116 (0.33 GiB) were named by a `.latest`
/// pointer and 3,509 (8.85 GiB) by nothing at all — every dependency world
/// any tree had ever had, kept for ever, on a filesystem that has filled
/// before (`issues/showcase-harness.md`). What must survive a sweep is the
/// pointer set: an unreferenced image is a content-addressed hit for some
/// older tree, but a pointer's target is what an edited module replays its
/// unchanged declarations from, and losing one costs a full re-elaboration.
#[test]
fn the_sweep_evicts_old_images_and_never_the_ones_a_pointer_names() {
    let dir = temp("retention");
    let _ = std::fs::remove_dir_all(&dir);
    let dependencies = ModuleDependencyIdentity::default();
    // A fresh elaborator per module: they all declare the same name, which is
    // the point — the images differ, the sources differ, the world does not.
    let elab = |module: &str, src: &str, deps: ModuleDependencyIdentity| {
        Elaborator::with_prelude().unwrap().elab_module_delta(module, src, deps).unwrap()
    };

    // Ten modules, each published over the same (empty) dependency world, so
    // each leaves one image and one pointer of its own.
    let published: Vec<(String, ModuleCacheKey)> = (0..10)
        .map(|n| {
            let module = format!("m{n}");
            let src = format!("fn value() -> Nat {{ {n} }}");
            let key = ModuleCacheKey::for_source(&module, &src, &dependencies, LintProfile::Default);
            let delta = elab(&module, &src, dependencies.clone());
            // A generous budget first: nothing is evicted while we set up.
            ModuleImageCache::new(dir.clone()).publish(key, &delta, &[]).unwrap();
            (module, key)
        })
        .collect();

    let images = dir.join("modules-v1");
    let count = |ext: &str| {
        std::fs::read_dir(&images)
            .unwrap()
            .flatten()
            .filter(|e| e.path().extension().and_then(|x| x.to_str()) == Some(ext))
            .count()
    };
    assert_eq!(count("hmi"), 10, "ten modules, ten images");
    assert_eq!(count("latest"), 10, "ten modules, ten pointers");

    // Re-publish one module from *different* sources, which leaves its old
    // images behind unreferenced: its pointer moves to the newest each time.
    let (module, _) = &published[0];
    let mut newest = None;
    for n in 100..106 {
        let src = format!("fn value() -> Nat {{ {n} }}");
        let key = ModuleCacheKey::for_source(module, &src, &dependencies, LintProfile::Default);
        let delta = elab(module, &src, dependencies.clone());
        ModuleImageCache::new(dir.clone()).publish(key, &delta, &[]).unwrap();
        newest = Some(key);
    }
    assert_eq!(count("hmi"), 16, "six more images, all but one unreferenced");

    // Now publish under a budget that only a few images fit. The sweep runs
    // at publication.
    let src = "fn value() -> Nat { 7 }";
    let key = ModuleCacheKey::for_source("last", src, &dependencies, LintProfile::Default);
    let delta = elab("last", src, dependencies.clone());
    let one_image = std::fs::metadata(ModuleImageCache::new(dir.clone()).path(published[1].1))
        .unwrap()
        .len();
    ModuleImageCache::new(dir.clone())
        .with_retention(one_image * 12)
        .publish(key, &delta, &[])
        .unwrap();

    let after = count("hmi");
    assert!(after < 17, "the sweep evicted nothing: {after} images");
    assert_eq!(count("latest"), 11, "a sweep must not touch pointers");

    // Every pointer's target still loads: the replay set is intact.
    let prefix = Elaborator::with_prelude().unwrap().psi().clone();
    let cache = ModuleImageCache::new(dir.clone());
    for key in published.iter().skip(1).map(|(_, k)| *k).chain(newest).chain([key]) {
        assert!(
            cache.load(key, prefix.clone(), usize::MAX, ImageFreshness::Exact).unwrap().is_some(),
            "the sweep evicted an image a pointer names"
        );
    }
    let _ = std::fs::remove_dir_all(dir);
}

/// The sweep evicts the least recently *used* images, not the least recently
/// written: reading an image renews it
/// (`issues/image-sweep-removes-planned-image.md`). An image every run
/// replays and no run rewrites, like the library's `char`, was otherwise
/// among the oldest in a store at its budget, so it went first and the runs
/// that had planned on it lost it.
#[test]
fn the_sweep_spares_an_old_image_that_was_read_since() {
    let dir = temp("recently-read");
    let _ = std::fs::remove_dir_all(&dir);
    let dependencies = ModuleDependencyIdentity::default();
    let elab = |module: &str, src: &str| {
        Elaborator::with_prelude().unwrap().elab_module_delta(module, src, dependencies.clone()).unwrap()
    };
    // One module from four sources: its pointer names the last, so the first
    // three are unreferenced and the sweep may take any of them.
    let keys: Vec<ModuleCacheKey> = (100..104)
        .map(|n| {
            let src = format!("fn value() -> Nat {{ {n} }}");
            let key = ModuleCacheKey::for_source("m", &src, &dependencies, LintProfile::Default);
            ModuleImageCache::new(dir.clone()).publish(key, &elab("m", &src), &[]).unwrap();
            key
        })
        .collect();
    // Written hours apart, oldest first, without sleeping.
    let cache = ModuleImageCache::new(dir.clone());
    let now = std::time::SystemTime::now();
    for (i, key) in keys.iter().take(3).enumerate() {
        let file = std::fs::OpenOptions::new().write(true).open(cache.path(*key)).unwrap();
        file.set_modified(now - std::time::Duration::from_secs(3600 * (4 - i as u64))).unwrap();
    }
    // The oldest is read: a run planned on it.
    let prefix = Elaborator::with_prelude().unwrap().psi().clone();
    assert!(cache.load(keys[0], prefix.clone(), usize::MAX, ImageFreshness::Exact).unwrap().is_some());

    // A publication over a budget of about four images: two of the five go.
    let one_image = std::fs::metadata(cache.path(keys[1])).unwrap().len();
    let src = "fn value() -> Nat { 777 }";
    let last = ModuleCacheKey::for_source("last", src, &dependencies, LintProfile::Default);
    ModuleImageCache::new(dir.clone())
        .with_retention(one_image * 3 + one_image / 2)
        .publish(last, &elab("last", src), &[])
        .unwrap();
    let present = |key: ModuleCacheKey| cache.path(key).exists();
    assert!(present(keys[0]), "the sweep evicted the image read most recently, for being written first");
    assert!(!present(keys[1]) && !present(keys[2]), "the sweep kept images nothing read");
    assert!(present(keys[3]) && present(last), "the sweep evicted an image a pointer names");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn vouched_lookup_summary_distinguishes_methods_and_ambient_registries() {
    let dir = temp("demand-summary");
    let cache = ModuleImageCache::new(dir.clone());
    let deps = ModuleDependencyIdentity::default();
    let summary = |src: &str| {
        let mut elab = Elaborator::with_prelude().unwrap();
        let delta = elab.elab_module_delta("sample", src, deps.clone()).unwrap();
        let key = ModuleCacheKey::for_source("sample", src, &deps, LintProfile::Default);
        cache.publish(key, &delta, &[]).unwrap();
        cache.peek_vouched(key, src.len()).unwrap().unwrap().demand
    };
    let index = summary("fn Nat::doubled(self n: Nat) -> Nat { n }").unwrap();
    let mut omitted = std::collections::BTreeSet::new();
    assert!(index.skip("sample", &["doubled".into()].into(), &mut omitted).is_none());
    assert!(omitted.is_empty());
    assert!(index.skip("sample", &Default::default(), &mut omitted).is_some());
    assert!(omitted.contains("doubled"));
    assert!(summary("inductive Flag { Yes, No }").is_none());
    std::fs::remove_dir_all(dir).unwrap();
}
