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
        HiddenRegistries { instances: true, ..HiddenRegistries::default() }
    );
    assert_eq!(
        imps[1].hidden_registries,
        HiddenRegistries { designations: true, ..HiddenRegistries::default() }
    );
    assert_eq!(
        imps[2].hidden_registries,
        HiddenRegistries { instances: true, designations: true, ..HiddenRegistries::default() }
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

#[test]
fn use_instance_module_scoped_shadowing_upcast_and_replay() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         class Rich<A> extends Show<A> {{ bonus: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         record Wrap<A> {{ inner: A }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n\
         instance Show<Foo> {{\n\
             fn show(f: Foo) -> Nat {{ plus(f.x, 10) }}\n\
         }}\n\
         instance <A> Show<Wrap<A>> requires s: Show<A> {{\n\
             fn show(w: Wrap<A>) -> Nat {{ plus(s.show(w.inner), 1) }}\n\
         }}\n\
         def alt_show: Show<Foo> = Show(show := fun (f: Foo) => plus(f.x, 200));\n\
         def alt_show_2: Show<Foo> = Show(show := fun (f: Foo) => plus(f.x, 300));\n\
         def rich_foo: Rich<Foo> = Rich(show := fun (f: Foo) => plus(f.x, 400), bonus := fun (f: Foo) => f.x);\n\
         def not_a_class: Nat = 42;\n"
    );

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");

    // Prime `DerivedInst` cache for `Show<Wrap<Foo>>` with the ambient instance (10 + 1).
    e.elab_module_source(
        "primer",
        "import base;\n\
         theorem ambient_wrap(): render(Wrap(inner := Foo(x := 5))) = 16 { refl }\n",
    )
    .expect("primer uses ambient Show<Foo>");

    // 1. `use instance` shadows ambient instance AND overrides parameterized `DerivedInst` lookup!
    let mod_using = "\
import base;
use instance alt_show;
theorem uses_alt(): render(Foo(x := 5)) = 205 { refl }
theorem uses_alt_wrapped(): render(Wrap(inner := Foo(x := 5))) = 206 { refl }
fn exported_render(f: Foo) -> Nat { render(f) }
";
    let id = ModuleDependencyIdentity::default();
    let delta = e
        .elab_module_delta("mod_using", mod_using, id.clone())
        .expect("use instance shadows ambient and parameterized subgoal");

    // 2. Non-transitivity: downstream module importing `mod_using` still gets the ambient instance!
    e.elab_module_source(
        "downstream",
        "import base;\nimport mod_using;\n\
         theorem still_ambient(): render(Foo(x := 5)) = 15 { refl }\n\
         theorem callee_kept_alt(): exported_render(Foo(x := 5)) = 205 { refl }\n",
    )
    .expect("use instance is strictly module-scoped and non-transitive");

    // 3. Most-recent `use instance` wins cleanly (no ambiguity).
    e.elab_module_source(
        "most_recent",
        "import base;\n\
         use instance alt_show;\n\
         use instance alt_show_2;\n\
         theorem latest_wins(): render(Foo(x := 5)) = 305 { refl }\n",
    )
    .expect("most recent use instance wins");

    // 4. Child-to-parent upcast from `use instance`.
    e.elab_module_source(
        "upcast_use",
        "import base;\n\
         use instance rich_foo;\n\
         theorem upcast_wins(): render(Foo(x := 5)) = 405 { refl }\n",
    )
    .expect("use instance upcasts from child class Rich to parent Show");

    // 5. Non-class declaration refused with helpful error.
    let bad = e
        .elab_module_source("bad_use", "import base;\nuse instance not_a_class;\n")
        .expect_err("non-class declaration in use instance must be refused");
    assert!(
        format!("{bad}").contains("class dictionary"),
        "expected class dictionary error, got: {bad}"
    );

    // 6. Semantic image round-trip preserves `DeltaEvent::UseInstance` cleanly.
    let bytes = delta.to_image_bytes();
    let mut fresh = Elaborator::with_prelude().expect("fresh prelude");
    fresh.elab_module_source("base", &base).expect("fresh base");
    fresh
        .elab_module_source(
            "primer",
            "import base;\ntheorem ambient_wrap(): render(Wrap(inner := Foo(x := 5))) = 16 { refl }\n",
        )
        .expect("fresh primer");
    let decoded =
        ModuleDelta::from_image_bytes(&bytes, fresh.psi().clone(), ModuleImageLimits::default())
            .expect("decode delta with UseInstance");
    fresh
        .replay_module_delta(&decoded, &id)
        .expect("replay delta with UseInstance");
    fresh
        .elab_module_source(
            "after_replay",
            "import base;\nimport mod_using;\n\
             theorem ok(): exported_render(Foo(x := 2)) = 202 { refl }\n\
             theorem ambient(): render(Foo(x := 2)) = 12 { refl }\n",
        )
        .expect("replayed UseInstance module stays non-transitive");
}

#[test]
fn let_instance_block_scoped_forms_shadowing_and_contextual_binding() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         class Rich<A> extends Show<A> {{ bonus: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         record Wrap<A> {{ inner: A }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n\
         instance Show<Foo> {{\n\
             fn show(f: Foo) -> Nat {{ plus(f.x, 10) }}\n\
         }}\n\
         instance <A> Show<Wrap<A>> requires s: Show<A> {{\n\
             fn show(w: Wrap<A>) -> Nat {{ plus(s.show(w.inner), 1) }}\n\
         }}\n\
         def alt1: Show<Foo> = Show(show := fun (f: Foo) => plus(f.x, 50));\n\
         def alt2: Show<Foo> = Show(show := fun (f: Foo) => plus(f.x, 80));\n\
         def rich: Rich<Foo> = Rich(show := fun (f: Foo) => plus(f.x, 90), bonus := fun (f: Foo) => f.x);\n"
    );

    let client = r#"
import base;
use instance alt1;

fn check_forms(f: Foo) -> Nat {
    let before = render(f);
    let named = {
        let instance m = alt2;
        plus(render(f), m.show(f))
    };
    let typed_named = {
        let instance m: Show<Foo> = alt2;
        render(f)
    };
    let wildcard = {
        let instance _ = alt2;
        render(f)
    };
    let anon_typed = {
        let instance Show<Foo> = alt2;
        render(f)
    };
    let shorthand = {
        let instance alt2;
        render(Wrap(inner := f))
    };
    let upcasted = {
        let instance rich;
        render(f)
    };
    // Contextual `let instance = ...` and `let instance: T = ...` stay plain bindings!
    let plain_untyped = {
        let instance = 3;
        instance
    };
    let plain_typed = {
        let instance: Nat = 4;
        instance
    };
    // After inner blocks, module-level `use instance alt1` is active again.
    let after = render(f);
    plus(
        plus(plus(before, named), plus(typed_named, wildcard)),
        plus(plus(anon_typed, shorthand), plus(upcasted, plus(plain_untyped, plus(plain_typed, after)))),
    )
}

// For f = Foo(x := 1):
// before=51, named=81+81=162, typed_named=81, wildcard=81, anon_typed=81,
// shorthand=82, upcasted=91, plain_untyped=3, plain_typed=4, after=51
// total = 51 + 162 + 81 + 81 + 81 + 82 + 91 + 3 + 4 + 51 = 687
theorem forms_work(): check_forms(Foo(x := 1)) = 687 { refl }
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("client", client)
        .expect("all let instance forms and plain `let instance` bindings elaborate");

    // Non-class RHS in `let instance` is refused clearly.
    let bad = e
        .elab_module_source(
            "bad_let_inst",
            "import base;\nfn f() -> Nat { let instance x = 5; x }\n",
        )
        .expect_err("non-class let instance must be refused");
    assert!(
        format!("{bad}").contains("`let instance` requires a class dictionary"),
        "expected let instance class error, got: {bad}"
    );
}

#[test]
fn hiding_evidence_and_per_class_instances() {
    let base = format!(
        "{PLUS_HELPER}\n\
         class Show<A> {{ show: A -> Nat }}\n\
         class Tag<A> {{ tag: A -> Nat }}\n\
         record Foo {{ x: Nat }}\n\
         inductive Good(n: Nat) {{ IsGood(eq: n = n) }}\n\
         fn render<A>(a: A, s: Show<A> := infer) -> Nat {{ s.show(a) }}\n\
         fn tagged<A>(a: A, t: Tag<A> := infer) -> Nat {{ t.tag(a) }}\n\
         fn need_good(n: Nat, g: Good(n) := infer) -> Nat {{ n }}\n"
    );
    let m1 = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 10) }
}
instance Tag<Foo> {
    fn tag(f: Foo) -> Nat { plus(f.x, 20) }
}
evidence theorem good_all({n: Nat}): Good(n) { IsGood(refl) }
"#;
    let m2 = r#"
import base;
instance Show<Foo> {
    fn show(f: Foo) -> Nat { plus(f.x, 99) }
}
"#;
    let wrap = r#"
import base;
import m1;
fn wrap_v() -> Nat { 1 }
"#;

    // Parser checks for per-class hiding and evidence hiding.
    let src = "\
import m1 hiding instances::Show;
import m2 hiding instances::{Show, Tag};
import m3 hiding (instances::Show, designations, evidence);
import m4 hiding evidence;
";
    let parsed = parse_file(src).expect("per-class and evidence hiding parse");
    assert_eq!(parsed.items.len(), 4);
    let imps = leading_imports(src);
    assert_eq!(imps[0].hidden_registries.hidden_classes, vec!["Show".to_string()]);
    assert!(!imps[0].hidden_registries.instances);
    assert_eq!(
        imps[1].hidden_registries.hidden_classes,
        vec!["Show".to_string(), "Tag".to_string()]
    );
    assert!(imps[2].hidden_registries.designations && imps[2].hidden_registries.evidence);
    assert_eq!(imps[2].hidden_registries.hidden_classes, vec!["Show".to_string()]);
    assert!(imps[3].hidden_registries.evidence && !imps[3].hidden_registries.instances);

    // Mixing `instances` and `instances::Show` is refused.
    let mix_err = parse_file("import m1 hiding (instances, instances::Show);")
        .expect_err("mixing instances and instances::Class must be refused");
    assert!(mix_err.msg.contains("cannot combine"));

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", &base).expect("base");
    e.elab_module_source("m1", m1).expect("m1");
    e.elab_module_source("m2", m2).expect("m2");
    e.elab_module_source("wrap", wrap).expect("wrap");

    // 1. Per-class hiding: hide ONLY `Show` from `m1` -> `Tag<Foo>` from `m1` stays visible,
    //    `Show<Foo>` from `m2` wins cleanly!
    let per_class_src = "\
import base;
import m1 hiding instances::Show;
import m2;
theorem ok_show(): render(Foo(x := 1)) = 100 { refl }
theorem ok_tag(): tagged(Foo(x := 1)) = 21 { refl }
theorem ok_ev(): need_good(5) = 5 { refl }
";
    e.elab_module_source("per_class_ok", per_class_src)
        .expect("per-class hiding hides Show while keeping Tag and evidence");

    // 4. `last_import_explanation` exposes `hidden_registries` cleanly.
    let exp = e.last_import_explanation("per_class_ok", per_class_src);
    let m1_entry = exp
        .imports
        .iter()
        .find(|i| i.module == "m1")
        .expect("m1 import entry");
    assert_eq!(m1_entry.hidden_registries, vec!["instances::Show".to_string()]);
    assert!(m1_entry.required);

    // 2. Diamond override for per-class hiding (`wrap` imports `m1`, client hides `instances::Show` on `m1`).
    e.elab_module_source(
        "per_class_diamond",
        "import base;\nimport wrap;\nimport m1 hiding instances::Show;\nimport m2;\n\
         theorem ok_show(): render(Foo(x := 1)) = 100 { refl }\n\
         theorem ok_tag(): tagged(Foo(x := 1)) = 21 { refl }\n",
    )
    .expect("diamond override works for per-class hiding");

    // 3. `hiding evidence` suppresses `good_all` while keeping `Show<Foo>` and `Tag<Foo>` visible.
    e.elab_module_source(
        "hide_ev_ok",
        "import base;\nimport m1 hiding evidence;\n\
         theorem ok_show(): render(Foo(x := 1)) = 11 { refl }\n\
         theorem ok_tag(): tagged(Foo(x := 1)) = 21 { refl }\n",
    )
    .expect("hiding evidence keeps instances visible");

    e.elab_module_source(
        "hide_ev_blocked",
        "import base;\nimport m1 hiding evidence;\n\
         fn bad() -> Nat { need_good(5) }\n",
    )
    .expect_err("evidence theorem from m1 must be suppressed by `hiding evidence`");
}

#[test]
fn field_and_param_defaults_use_caller_ambient_scope_for_evidence_and_hiding() {
    let base = r#"
inductive Good(n: Nat) {
    IsGood(h: n = n),
}
record Guarded {
    n: Nat,
    ok: Good(n) := positivity,
}
fn take_guarded(n: Nat, ok: Good(n) := positivity) -> Nat { n }
"#;
    let ev_mod = r#"
import base;
evidence theorem good_any({n: Nat}): Good(n) { IsGood(refl) }
"#;

    let mut e = Elaborator::with_prelude().expect("prelude");
    e.elab_module_source("base", base).expect("base");
    e.elab_module_source("ev_mod", ev_mod).expect("ev_mod");

    // 1. Caller declares its own `evidence theorem` (unknown to `base`), both
    //    before and after constructing `Guarded(...)` / calling `take_guarded(...)`.
    let caller_ok = r#"
import base;
fn special(x: Nat) -> Nat { x }
fn before_ev(x: Nat) -> Guarded { Guarded(special(x)) }
fn before_param(x: Nat) -> Nat { take_guarded(special(x)) }
evidence theorem special_good({x: Nat}): Good(special(x)) { IsGood(refl) }
fn after_ev(x: Nat) -> Guarded { Guarded(special(x)) }
"#;
    e.elab_module_source("caller_ok", caller_ok)
        .expect("record field and param defaults must see caller's own evidence rules");

    // 2. Caller's `import ev_mod hiding evidence;` is respected inside `base`'s
    //    field default even though `base` itself did not hide `ev_mod`.
    e.elab_module_source(
        "caller_hides",
        "import base;\nimport ev_mod hiding evidence;\nfn bad() -> Guarded { Guarded(5) }\n",
    )
    .expect_err("caller's `hiding evidence` must apply inside defaulted record fields");
}
