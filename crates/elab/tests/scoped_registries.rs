//! Acceptance tests for Wave C2: Scoped / Non-Transitive Ambient Registries
//! (`docs/language/modules-design.md` §3.11):
//! - `import M hiding instances;` / `import M hiding designations;` /
//!   `import M hiding (instances, designations);`
//! - `priv instance` / `pkg instance` and `priv designation` / `pkg designation`
//! - Rival disambiguation, transitive hiding, diamond override, `DerivedInst`
//!   cache isolation, cyclic SCCs, `DeclRecord` / `ModuleDelta` replay,
//!   Stage 3 parallel theorem workers, and `UnusedImport` lint accuracy.

use heather_elab::{
    Elaborator, LintProfile, ModuleDelta, ModuleDependencyIdentity, ModuleImageLimits,
    decode_decl_records, decode_scopes, encode_decl_records, encode_scopes,
};
use heather_syntax::{HiddenRegistries, Visibility, format_source, leading_imports, parse_file};

const PLUS_HELPER: &str = r#"
fn plus(a: Nat, b: Nat) -> Nat {
    match a {
        Zero => b,
        Succ(k, ih) => Succ(ih),
    }
}
"#;

#[test]
fn parser_and_formatter_hiding_and_scoped_visibility() {
    let src = "\
import m1 hiding instances;
import m2 hiding designations;
import m3 hiding (instances, designations);
import m4::{Foo, bar} hiding instances;
import pkg::sub as alias hiding designations;
import pkg::other::{Baz} as oth hiding (instances, designations);
fn hiding(instances: Nat, designations: Nat) -> Nat { Succ(instances) }
";
    let file = parse_file(src).expect("valid hiding imports parse");
    let imps = leading_imports(src);
    assert_eq!(imps.len(), 6);
    assert_eq!(
        imps[0].hidden_registries,
        HiddenRegistries { instances: true, designations: false }
    );
    assert_eq!(
        imps[1].hidden_registries,
        HiddenRegistries { instances: false, designations: true }
    );
    assert_eq!(
        imps[2].hidden_registries,
        HiddenRegistries { instances: true, designations: true }
    );
    assert_eq!(imps[3].listed.len(), 2);
    assert!(imps[3].hidden_registries.instances && !imps[3].hidden_registries.designations);
    assert_eq!(imps[4].alias.as_ref().map(|(a, _)| a.as_str()), Some("alias"));
    assert!(!imps[4].hidden_registries.instances && imps[4].hidden_registries.designations);
    assert_eq!(imps[5].alias.as_ref().map(|(a, _)| a.as_str()), Some("oth"));
    assert_eq!(imps[5].listed.len(), 1);
    assert!(imps[5].hidden_registries.instances && imps[5].hidden_registries.designations);
    assert_eq!(file.items.len(), 7);

    // Contextual identifiers still elaborate cleanly as ordinary fn/param names.
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source(
        "contextual",
        &format!(
            "{PLUS_HELPER}\n\
             fn hiding(instances: Nat, designations: Nat) -> Nat {{ plus(instances, designations) }}\n\
             theorem check_ctx(): hiding(2, 3) = 5 {{ refl }}\n"
        ),
    )
    .expect("contextual identifiers elaborate");

    // Formatter round-trips cleanly and idempotently.
    let formatted = format_source(src);
    assert_eq!(format_source(&formatted), formatted);
    assert!(formatted.contains("import m1 hiding instances;"));
    assert!(formatted.contains("import m2 hiding designations;"));
    assert!(formatted.contains("import m3 hiding (instances, designations);"));

    // Scoped `priv` / `pkg` instances & designations.
    let vis_src = "\
priv instance Show<Nat> { }
pkg instance Eq<Nat> { }
priv designation + at Nat := plus
pkg designation * at Nat := mul
";
    let vfile = parse_file(vis_src).expect("scoped instances and designations parse");
    let vis: Vec<_> = vfile.items.iter().map(|i| i.visibility()).collect();
    assert_eq!(
        vis,
        vec![
            Visibility::Private,
            Visibility::Package,
            Visibility::Private,
            Visibility::Package,
        ]
    );
    let vfmt = format_source(vis_src);
    assert_eq!(format_source(&vfmt), vfmt);

    // Invalid `hiding` syntax is refused with helpful messages.
    for (bad, needle) in [
        ("import m hiding bogus;", "instances"),
        ("import m hiding ();", "cannot be empty"),
        ("import m hiding (instances, instances);", "listed twice"),
        ("import m for tactics hiding instances;", "tactic-only"),
        ("import m hiding instances for tactics;", "tactic-only"),
        ("export import m hiding instances;", "export"),
        ("export m::{x} hiding designations;", "export"),
    ] {
        let err = parse_file(bad).expect_err(&format!("expected parse error for `{bad}`"));
        let msg = &err.msg;
        assert!(
            msg.contains(needle),
            "expected error for `{bad}` to mention `{needle}`, got: {msg}"
        );
    }
}

#[test]
fn hiding_instances_direct_and_rival_disambiguation() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n"
    );
    let m1 = r#"
import base;
fn tag_m1() -> Nat { 10 }
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 10) }
}
"#;
    let m2 = r#"
import base;
fn tag_m2() -> Nat { 20 }
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 20) }
}
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("m1", m1).expect("m1");
    e.elab_module_source("m2", m2).expect("m2 (independent sibling rival)");

    // 1. Direct hiding: functions from `m1` still work, instance from `m1` is hidden.
    e.elab_module_source(
        "c_fn_ok",
        "import base;\nimport m1 hiding instances;\ntheorem ok(): tag_m1() = 10 { refl }\n",
    )
    .expect("functions remain usable when hiding instances");

    let hidden_err = e
        .elab_module_source(
            "c_inst_hidden",
            "import base;\nimport m1 hiding instances;\nfn bad(f: Foo) -> Nat { render(f) }\n",
        )
        .expect_err("instance from m1 must be hidden");
    assert!(
        format!("{hidden_err}").contains("Show"),
        "expected Show resolution failure, got: {hidden_err}"
    );

    // 2. Both rivals visible without hiding -> ambiguity error.
    let ambig_err = e
        .elab_module_source(
            "c_ambig",
            "import base;\nimport m1;\nimport m2;\nfn bad(f: Foo) -> Nat { render(f) }\n",
        )
        .expect_err("rival visible instances must be refused as ambiguous");
    let ambig_msg = format!("{ambig_err}");
    assert!(
        ambig_msg.contains("ambiguous") && ambig_msg.contains("hiding instances"),
        "expected ambiguity diagnostic suggesting `hiding instances`, got: {ambig_msg}"
    );

    // 3. Hide m1 -> m2's instance wins cleanly while m1's functions stay usable.
    e.elab_module_source(
        "c_pick_m2",
        "import base;\nimport m1 hiding instances;\nimport m2;\n\
         theorem ok_fn(): tag_m1() = 10 { refl }\n\
         theorem ok_inst(): render(Foo(x := 1)) = 21 { refl }\n",
    )
    .expect("hiding m1 selects m2");

    // 4. Hide m2 -> m1's instance wins cleanly while m2's functions stay usable.
    e.elab_module_source(
        "c_pick_m1",
        "import base;\nimport m1;\nimport m2 hiding instances;\n\
         theorem ok_fn(): tag_m2() = 20 { refl }\n\
         theorem ok_inst(): render(Foo(x := 1)) = 11 { refl }\n",
    )
    .expect("hiding m2 selects m1");
}

#[test]
fn hiding_instances_transitive_and_reimport() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Tag<A> {{ tag: A -> Nat }}\n\
         record Alpha {{ v: Nat }}\n\
         record Beta {{ v: Nat }}\n\
         fn get_tag<T>(x: T, t: Tag<T> := infer) -> Nat {{ t.tag(x) }}\n"
    );
    let sub = r#"
import base;
instance Tag<Alpha> {
    fn tag(a: Alpha) -> Nat { plus(a.v, 1) }
}
"#;
    let mid = r#"
import base;
import sub;
fn mid_val() -> Nat { 9 }
instance Tag<Beta> {
    fn tag(b: Beta) -> Nat { plus(b.v, 2) }
}
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("sub", sub).expect("sub");
    e.elab_module_source("mid", mid).expect("mid");

    // `import mid hiding instances;` hides both `mid`'s and `sub`'s instances.
    e.elab_module_source(
        "c_hide_both_a",
        "import base;\nimport mid hiding instances;\nfn bad(a: Alpha) -> Nat { get_tag(a) }\n",
    )
    .expect_err("transitive instance from sub must be hidden");
    e.elab_module_source(
        "c_hide_both_b",
        "import base;\nimport mid hiding instances;\nfn bad(b: Beta) -> Nat { get_tag(b) }\n",
    )
    .expect_err("direct instance from mid must be hidden");

    // Explicitly importing `sub` unhides `sub` while keeping `mid` hidden.
    e.elab_module_source(
        "c_reimport_sub_ok",
        "import base;\nimport mid hiding instances;\nimport sub;\n\
         theorem ok_mid_fn(): mid_val() = 9 { refl }\n\
         theorem ok_sub_inst(): get_tag(Alpha(v := 5)) = 6 { refl }\n",
    )
    .expect("direct import of sub restores sub's instance");

    e.elab_module_source(
        "c_reimport_sub_mid_still_hidden",
        "import base;\nimport mid hiding instances;\nimport sub;\n\
         fn bad(b: Beta) -> Nat { get_tag(b) }\n",
    )
    .expect_err("mid's own instance stays hidden even when sub is imported");
}

#[test]
fn hiding_instances_diamond_override() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n"
    );
    let a = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 100) }
}
"#;
    let b = r#"
import base;
import a;
fn helper_b() -> Nat { 7 }
"#;
    let alt = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 200) }
}
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("a", a).expect("a");
    e.elab_module_source("b", b).expect("b");
    e.elab_module_source("alt", alt).expect("alt");

    // Diamond: `b` imports `a`, but client writes `import b; import a hiding instances;`.
    // `a`'s own instance MUST be suppressed!
    e.elab_module_source(
        "c_diamond_suppressed",
        "import base;\nimport b;\nimport a hiding instances;\nfn bad(f: Foo) -> Nat { render(f) }\n",
    )
    .expect_err("explicit `import a hiding instances;` must override transitive visibility via `b`");

    // Replacing `a`'s suppressed instance with `alt`'s works unambiguously.
    e.elab_module_source(
        "c_diamond_alt",
        "import base;\nimport b;\nimport a hiding instances;\nimport alt;\n\
         theorem ok_b(): helper_b() = 7 { refl }\n\
         theorem ok_alt(): render(Foo(x := 1)) = 201 { refl }\n",
    )
    .expect("diamond override allows alt instance cleanly");
}

#[test]
fn hiding_designations_suppress_and_disambiguate() {
    let base = format!("{PLUS_HELPER}\nrecord Box {{ v: Nat }}\n");
    let d1 = r#"
import base;
fn box_cat1(a: Box, b: Box) -> Nat { plus(a.v, b.v) }
designation ++ at Box := box_cat1
"#;
    let d2 = r#"
import base;
fn box_cat2(a: Box, b: Box) -> Nat { plus(plus(a.v, b.v), 10) }
designation ++ at Box := box_cat2
"#;
    let wrap = r#"
import base;
import d1;
fn wrap_ok() -> Nat { 1 }
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("d1", d1).expect("d1");
    e.elab_module_source("d2", d2).expect("d2 (independent sibling rival designation)");
    e.elab_module_source("wrap", wrap).expect("wrap");

    // 1. Suppressing designation keeps functions usable while hiding `++`.
    e.elab_module_source(
        "c_fn_ok",
        "import base;\nimport d1 hiding designations;\n\
         theorem ok(): box_cat1(Box(v := 2), Box(v := 3)) = 5 { refl }\n",
    )
    .expect("functions remain usable when hiding designations");

    e.elab_module_source(
        "c_desig_hidden",
        "import base;\nimport d1 hiding designations;\n\
         fn bad(a: Box, b: Box) -> Nat { a ++ b }\n",
    )
    .expect_err("designation from d1 must be suppressed");

    // 2. Rival visible designations without hiding -> ambiguity error.
    let ambig = e
        .elab_module_source(
            "c_ambig",
            "import base;\nimport d1;\nimport d2;\nfn bad(a: Box, b: Box) -> Nat { a ++ b }\n",
        )
        .expect_err("rival visible designations must be refused as ambiguous");
    let ambig_msg = format!("{ambig}");
    assert!(
        ambig_msg.contains("ambiguous designation") && ambig_msg.contains("hiding designations"),
        "expected ambiguity diagnostic suggesting `hiding designations`, got: {ambig_msg}"
    );

    // 3. Hide d1 -> d2's designation wins cleanly.
    e.elab_module_source(
        "c_pick_d2",
        "import base;\nimport d1 hiding designations;\nimport d2;\n\
         theorem ok_op(): (Box(v := 2) ++ Box(v := 3)) = 15 { refl }\n\
         theorem ok_fn(): box_cat1(Box(v := 2), Box(v := 3)) = 5 { refl }\n",
    )
    .expect("hiding d1 selects d2's designation");

    // 4. Diamond override for designations: `wrap` imports `d1`, client hides `d1` and picks `d2`.
    e.elab_module_source(
        "c_diamond_desig",
        "import base;\nimport wrap;\nimport d1 hiding designations;\nimport d2;\n\
         theorem ok(): (Box(v := 2) ++ Box(v := 3)) = 15 { refl }\n",
    )
    .expect("diamond override suppresses d1's designation");
}

#[test]
fn priv_and_pkg_instances_and_designations() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n"
    );
    let pkg_priv = r#"
import base;
priv instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 1) }
}
fn local_cat(a: Foo, b: Foo) -> Nat { plus(a.x, b.x) }
priv designation ++ at Foo := local_cat
fn public_uses_priv(f: Foo) -> Nat { plus(render(f), f ++ f) }
theorem local_ok(): public_uses_priv(Foo(x := 4)) = 13 { refl }
"#;
    let pkg_shared = r#"
import base;
pkg instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 7) }
}
fn pkg_cat(a: Foo, b: Foo) -> Nat { plus(plus(a.x, b.x), 1) }
pkg designation ++ at Foo := pkg_cat
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("mypkg/priv_mod", pkg_priv).expect("mypkg/priv_mod");
    // Sibling in the same package can declare its own `pkg instance` / `pkg designation`
    // because `priv_mod`'s private ones are invisible to it!
    e.elab_module_source("mypkg/shared", pkg_shared).expect("mypkg/shared");

    // Same package: cannot see `priv_mod`'s `priv instance` or `priv designation`,
    // even while calling `public_uses_priv`!
    e.elab_module_source(
        "mypkg/sib_call_pub",
        "import base;\nimport mypkg::priv_mod;\n\
         theorem ok(): public_uses_priv(Foo(x := 4)) = 13 { refl }\n",
    )
    .expect("public fn using priv instance/designation is callable from importers");

    e.elab_module_source(
        "mypkg/sib_no_priv_inst",
        "import base;\nimport mypkg::priv_mod;\nfn bad(f: Foo) -> Nat { render(f) }\n",
    )
    .expect_err("priv instance must not be visible in sibling module");

    e.elab_module_source(
        "mypkg/sib_no_priv_desig",
        "import base;\nimport mypkg::priv_mod;\nfn bad(a: Foo, b: Foo) -> Nat { a ++ b }\n",
    )
    .expect_err("priv designation must not be visible in sibling module");

    // Same package: CAN see `mypkg/shared`'s `pkg instance` and `pkg designation`!
    e.elab_module_source(
        "mypkg/sib_uses_pkg",
        "import base;\nimport mypkg::shared;\n\
         theorem ok_inst(): render(Foo(x := 3)) = 10 { refl }\n\
         theorem ok_op(): (Foo(x := 2) ++ Foo(x := 3)) = 6 { refl }\n",
    )
    .expect("pkg instance and designation must be visible inside declaring package");

    // Outside package: CANNOT see `pkg instance` or `pkg designation`!
    e.elab_module_source(
        "otherpkg/no_pkg_inst",
        "import base;\nimport mypkg::shared;\nfn bad(f: Foo) -> Nat { render(f) }\n",
    )
    .expect_err("pkg instance must not be visible outside its package");

    e.elab_module_source(
        "otherpkg/no_pkg_desig",
        "import base;\nimport mypkg::shared;\nfn bad(a: Foo, b: Foo) -> Nat { a ++ b }\n",
    )
    .expect_err("pkg designation must not be visible outside its package");

    // Non-transitive: importing a module that imports `priv_mod` still never sees priv registries.
    e.elab_module_source(
        "otherpkg/mid",
        "import base;\nimport mypkg::priv_mod;\nfn fwd(f: Foo) -> Nat { public_uses_priv(f) }\n",
    )
    .expect("mid");
    e.elab_module_source(
        "otherpkg/transitive_no_priv",
        "import base;\nimport otherpkg::mid;\nfn bad(f: Foo) -> Nat { render(f) }\n",
    )
    .expect_err("priv instance must remain non-transitive");
}

#[test]
fn derived_instance_cache_respects_hiding_and_privacy() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         record Wrap<A> {{ inner: A }}\n\
         record Foo {{ x: Nat }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n\
         instance<A> Show<Wrap<A>> requires s: Show<A> {{\n\
             fn show(w: Wrap<A>) -> Nat {{ plus(s.show(w.inner), 1) }}\n\
         }}\n"
    );
    // m1 derives `Show<Wrap<Foo>>` into `Traits::derived` using its own `Show<Foo>`.
    let m1 = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 10) }
}
theorem m1_derives(): render(Wrap(inner := Foo(x := 1))) = 12 { refl }
"#;
    let m2 = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 50) }
}
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("m1", m1).expect("m1");
    e.elab_module_source("m2", m2).expect("m2");

    // Hiding m1's instances must NOT reuse m1's cached derived `Show<Wrap<Foo>>`!
    e.elab_module_source(
        "c_no_leak",
        "import base;\nimport m1 hiding instances;\n\
         fn bad(w: Wrap<Foo>) -> Nat { render(w) }\n",
    )
    .expect_err("cached DerivedInst depending on hidden instance must not leak");

    // Hiding m1 and importing m2 must derive using m2's instance (`50 + 1 + 1 = 52`),
    // NOT m1's cached `12`!
    e.elab_module_source(
        "c_uses_m2",
        "import base;\nimport m1 hiding instances;\nimport m2;\n\
         theorem ok(): render(Wrap(inner := Foo(x := 1))) = 52 { refl }\n",
    )
    .expect("must re-derive using visible m2 instance instead of m1's cached derivation");
}

#[test]
fn cyclic_scc_decl_record_replay_and_stage3_workers() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n"
    );
    // Cyclic SCC: `cyc_a` and `cyc_b` mutually import each other.
    // `cyc_a` declares a public `Show<Foo>` returning `x + 10` and a `priv designation ++`.
    // `cyc_b` does `import cyc_a hiding instances;` and declares its own `Show<Foo>` returning `x + 30`!
    let cyc_a = r#"
import base;
import cyc_b hiding instances;
fn from_a() -> Nat { plus(from_b(), 1) }
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 10) }
}
fn cat_a(x: Foo, y: Foo) -> Nat { plus(x.x, y.x) }
priv designation ++ at Foo := cat_a
theorem a_uses_own(): render(Foo(x := 2)) = 12 { refl }
theorem a_uses_priv_op(): (Foo(x := 2) ++ Foo(x := 3)) = 5 { refl }
"#;
    let cyc_b = r#"
import base;
import cyc_a hiding instances;
fn from_b() -> Nat { 4 }
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 30) }
}
theorem b_uses_own(): render(Foo(x := 2)) = 32 { refl }
theorem b_calls_a(): from_a() = 5 { refl }
"#;

    // 1. Run cyclic SCC under Stage 3 (`theorem_workers = 4`) and capture DeclRecords.
    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_theorem_workers(4);
    let base_id = ModuleDependencyIdentity::new(vec![[1; 32]]);
    let base_delta = e
        .elab_module_delta("base", &base, base_id.clone())
        .expect("base delta");
    let outcome = e
        .elab_cyclic_modules_cached(
            &[
                ("cyc_a", cyc_a, LintProfile::Default),
                ("cyc_b", cyc_b, LintProfile::Default),
            ],
            None,
            true,
        )
        .unwrap_or_else(|(i, err)| panic!("cyclic SCC failed at mod {i}: {err}"));

    // 2. Round-trip ModuleDelta + Scopes + DeclRecords through binary encoding
    //    and replay onto a fresh Elaborator!
    let base_bytes = base_delta.to_image_bytes();
    let scopes_bytes = encode_scopes(&outcome.scopes);
    let records_bytes = encode_decl_records(&outcome.records);

    let mut fresh = Elaborator::with_prelude().expect("fresh prelude");
    fresh.set_theorem_workers(4);
    let prefix = fresh.psi().clone();
    let decoded_base =
        ModuleDelta::from_image_bytes(&base_bytes, prefix, ModuleImageLimits::default())
            .expect("decode base delta");
    fresh
        .replay_module_delta(&decoded_base, &base_id)
        .expect("replay base delta");

    let decoded_scopes =
        decode_scopes(&scopes_bytes, ModuleImageLimits::default()).expect("decode scopes");
    let decoded_records =
        decode_decl_records(&records_bytes, ModuleImageLimits::default()).expect("decode records");

    // In this fresh elaborator with identical prefix, old_abs == new_abs.
    fresh
        .replay_scc_records(
            &decoded_scopes,
            &decoded_records,
            &outcome.reexport_aliases,
            |_rec_idx, old_abs, _elab| Some(old_abs),
        )
        .expect("replay cyclic SCC DeclRecords with rival instances and hiding scopes");

    // 3. Verify downstream clients on the replayed elaborator observe the exact same scoping!
    fresh
        .elab_module_source(
            "after_pick_b",
            "import base;\nimport cyc_a hiding instances;\nimport cyc_b;\n\
             theorem ok_b(): render(Foo(x := 2)) = 32 { refl }\n\
             theorem ok_a_fn(): from_a() = 5 { refl }\n",
        )
        .expect("replayed SCC respects hiding instances");

    fresh
        .elab_module_source(
            "after_no_priv_op",
            "import base;\nimport cyc_a;\nfn bad(x: Foo, y: Foo) -> Nat { x ++ y }\n",
        )
        .expect_err("replayed SCC preserves priv designation invisibility");
}

#[test]
fn import_usage_does_not_flag_hiding_import_as_unused() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n"
    );
    let a = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 10) }
}
"#;
    let b = r#"
import base;
import a;
fn b_val() -> Nat { 3 }
"#;
    let alt = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 40) }
}
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.set_lint_profile(LintProfile::Default);
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("a", a).expect("a");
    e.elab_module_source("b", b).expect("b");
    e.elab_module_source("alt", alt).expect("alt");
    let _ = e.take_warnings();

    // `a` is imported ONLY to hide its instances in the diamond (`b` imports `a`).
    let client = "\
import base;
import b;
import a hiding instances;
import alt;
theorem ok(): plus(b_val(), render(Foo(x := 1))) = 44 { refl }
";
    e.elab_module_source("client", client).expect("client");
    let unused_warnings: Vec<_> = e
        .take_warnings()
        .into_iter()
        .filter(|w| w.lint == heather_elab::Lint::UnusedImport)
        .collect();
    assert!(
        unused_warnings.is_empty(),
        "expected no UnusedImport warnings for `import a hiding instances;`, got: {unused_warnings:?}"
    );
}
