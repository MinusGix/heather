//! Both generators emit literals. Their output terms alone cannot tell us
//! that one used an imported definition and the other looked up a sibling.

use super::*;
use heather_elab::SemanticImage;
use std::sync::OnceLock;

fn base() -> Elaborator {
    static BASE: OnceLock<SemanticImage> = OnceLock::new();
    BASE.get_or_init(|| {
        let mut e = Elaborator::with_prelude().unwrap();
        for (name, src) in [
            ("logic", include_str!("../../../../lib/std/core/logic.hthr")),
            ("bool", include_str!("../../../../lib/std/core/bool.hthr")),
            ("nat", include_str!("../../../../lib/std/num/nat.hthr")),
            ("option", include_str!("../../../../lib/std/core/option.hthr")),
            ("pair", include_str!("../../../../lib/std/core/pair.hthr")),
            ("list", include_str!("../../../../lib/std/data/list.hthr")),
            ("char", include_str!("../../../../lib/std/text/char.hthr")),
            ("string", include_str!("../../../../lib/std/text/string.hthr")),
            ("tactic", include_str!("../../../../lib/std/tactic/tactic.hthr")),
        ] {
            e.elab_module_source(name, src).unwrap_or_else(|e| panic!("{name}: {e}"));
        }
        e.semantic_image()
    }).elaborator()
}

const UPSTREAM: &str = r#"
import nat;
fn observed() → Nat { 12 }
fn extra() → Nat { 8 }
"#;

const SOURCE: &str = r#"
import bool;
import nat;
import list;
import string;
import tactic;
import upstream;

fn unrelated() → Nat { 0 }
fn marker(x: Nat) → Nat { 1 }
fn emit_value(name: String, n: Nat) → Tac<List<Decl>> {
    let ty <- infer(NatLit(0)).or_fail("no Nat");
    pure([Decl(AsValue, name, [], Hd(ty), NatLit(n))])
}
fn observe(name: String) → Tac<List<Decl>> {
    let seen <- lookup("marker");
    match seen {
        Refused(_) => emit_value(name ++ "::seen", 0),
        Accepted(g) => {
            let one <- defeq(Expr::App(Global(g), NatLit(0)), NatLit(1));
            emit_value(name ++ "::seen", match one { True => 1, False => 2 })
        },
    }
}
observe fn user(n: Nat) → Nat { n }
generate emit_value("literal", observed());
"#;

fn check(
    mut e: Elaborator, prev: Option<&LoadedSccBundle>, upstream: &str, source: &str, literal: u32, seen: u32,
) -> (LoadedSccBundle, bool, bool) {
    e.elab_module_source("upstream", upstream).unwrap();
    let mut index = PsiHashIndex::new();
    let mut provider = prev.map(|bundle| IncrementalDeclProvider::new(bundle, &mut index));
    let specs = [("observations", source, LintProfile::Default)];
    let result = e.elab_cyclic_modules_cached(
        &specs, provider.as_mut().map(|p| p as &mut dyn DeclReplayProvider), true,
    ).unwrap_or_else(|(_, err)| panic!("{}", err.render(source)));
    let replayed = |text: &str| {
        result.records.iter().find(|r| r.source.contains(text)).expect("generator record").was_replayed()
    };
    index.sync(&e);
    let slots = compute_dep_slots(&result.records, &e, &index).unwrap();
    let limits = ModuleImageLimits::default();
    let bytes = encode_bundle(
        SemanticsIdentity::current(), &result.scopes, &result.reexport_aliases, &result.warnings,
        &result.records, &slots, None, limits,
    ).unwrap();
    // Check values in a new client, without any replay of the assertions.
    let client = format!(
        "import observations;\ntheorem explicit(): literal = {literal} {{ refl }}\n\
         theorem prefix(): user::seen = {seen} {{ refl }}\n",
    );
    e.elab_module_source("client", &client).unwrap_or_else(|err| panic!("{}", err.render(&client)));
    (decode_bundle(&bytes, limits).unwrap(), replayed("emit_value(\"literal\""), replayed("observe "))
}

#[test]
fn generator_reads_survive_replay_and_reject_a_changed_definition() {
    let (cold, _, _) = check(base(), None, UPSTREAM, SOURCE, 12, 1);
    let edited = UPSTREAM.replace("{ 8 }", "{ 9 }");
    let (warm, explicit, prefix) = check(base(), Some(&cold), &edited, SOURCE, 12, 1);
    assert!(explicit && prefix, "unrelated imported definition forced new generators");
    // Recapturing after a hit must preserve the original observations.
    let (_, explicit, _) = check(base(), Some(&warm), &edited.replace("{ 12 }", "{ 13 }"), SOURCE, 13, 1);
    assert!(!explicit, "discarded the generator argument read");
    let (_, _, prefix) = check(base(), Some(&warm), &edited, &SOURCE.replace("{ 1 }", "{ 2 }"), 12, 2);
    assert!(!prefix, "discarded the definition compared by defeq");
}

#[test]
fn a_missing_generator_lookup_becomes_a_hit() {
    let missing = SOURCE.replace("fn marker(x: Nat) → Nat { 1 }", "");
    let (cold, _, _) = check(base(), None, UPSTREAM, &missing, 12, 0);
    let (_, _, prefix) = check(base(), Some(&cold), UPSTREAM, &missing, 12, 0);
    assert!(prefix, "an unchanged negative lookup should be reusable");
    let (_, _, prefix) = check(base(), Some(&cold), UPSTREAM, SOURCE, 12, 1);
    assert!(!prefix, "reused the result of a failed lookup");
    let forward = format!("{missing}\nfn marker(x: Nat) → Nat {{ 1 }}\n");
    let (_, _, prefix) = check(base(), Some(&cold), UPSTREAM, &forward, 12, 1);
    assert!(!prefix, "a new demand target is still unpublished at the replay point");
}

#[test]
fn changing_a_helper_invalidates_only_its_generator() {
    let upstream = UPSTREAM.replace("fn observed() → Nat { 12 }",
        "fn indirect() → Nat { 12 }\nfn observed() → Nat { indirect() }");
    let (cold, _, _) = check(base(), None, &upstream, SOURCE, 12, 1);
    let (_, explicit, prefix) = check(base(), Some(&cold), &upstream.replace("{ 12 }", "{ 14 }"), SOURCE, 14, 1);
    assert!(!explicit && prefix, "only the explicit generator reads indirect()");
}

#[test]
fn generator_observes_empty_registries_and_registered_values() {
    let source = SOURCE.replace("observed()", "match registered(Row) { Nil => 0, Cons(x, _) => x.code }");
    let empty = format!("{UPSTREAM}record Row {{ code: Nat }}\n");
    let (cold, _, _) = check(base(), None, &empty, &source, 0, 1);
    let added = format!("{empty}register def entry: Row = Row(3);\n");
    let (warm, explicit, _) = check(base(), Some(&cold), &added, &source, 3, 1);
    assert!(!explicit, "reused an empty registration list");
    let (_, explicit, _) = check(base(), Some(&warm), &added.replace("Row(3)", "Row(4)"), &source, 4, 1);
    assert!(!explicit, "same registration name, different registered value");
}

#[test]
fn unrelated_sibling_edit_and_new_prefix_relocate_the_generator_reads() {
    let (cold, _, _) = check(base(), None, UPSTREAM, SOURCE, 12, 1);
    let mut moved = base();
    moved.elab_module_source("shim", "fn shift() → Nat { 5 }").unwrap();
    let edited = SOURCE.replace("fn unrelated() → Nat { 0 }", "fn unrelated() → Nat { 1000 }");
    let (warm, explicit, prefix) = check(moved, Some(&cold), UPSTREAM, &edited, 12, 1);
    assert!(explicit && prefix, "expected replay across changes in both binding positions and spans");
    let (_, explicit, _) = check(base(), Some(&warm), &UPSTREAM.replace("{ 12 }", "{ 13 }"), &edited, 13, 1);
    assert!(!explicit, "a relocated generator lost its dependency on the imported definition");
}

#[test]
fn untracked_generators_do_not_replay_as_if_they_read_nothing() {
    // The kernel-only interpreter does not track reads. Its records take the
    // same wire path as bundles written before read tracking was available.
    let mut e = base();
    e.run_tactics_on_kernel();
    let (old, _, _) = check(e, None, UPSTREAM, SOURCE, 12, 1);
    assert!(encode_decl_records(&old.records).starts_with(b"HTHDCL\0\x06"));
    let (_, explicit, prefix) = check(base(), Some(&old), UPSTREAM, SOURCE, 12, 1);
    assert!(!explicit && !prefix, "legacy records cannot authorize incremental generator reuse");
}

#[test]
fn generator_can_read_a_type_declared_by_its_own_item() {
    // Lifted loop state records have the same ordering: the type exists
    // during the generator call, but does not yet exist at replay entry.
    let start = SOURCE.find("    let seen").unwrap();
    let end = SOURCE.find("generate emit_value").unwrap();
    let source = format!("{}{}{}", &SOURCE[..start], r#"
    let _ <- lookup(name).or_fail("missing local type");
    emit_value(name ++ "::seen", 1)
}
observe record user { code: Nat }
"#, &SOURCE[end..]);
    let (cold, _, _) = check(base(), None, UPSTREAM, &source, 12, 1);
    let (_, _, prefix) = check(base(), Some(&cold), &UPSTREAM.replace("{ 8 }", "{ 9 }"), &source, 12, 1);
    assert!(prefix, "an item-local type was treated as an external dependency");
}

#[test]
fn qualified_generator_lookup_loses_its_import_route() {
    // The module stays loaded in both worlds and its definition is unchanged.
    let with_leaf = || {
        let mut e = base();
        e.elab_module_source("leaf", "fn marker(x: Nat) → Nat { 1 }").unwrap();
        e
    };
    let source = SOURCE.replace("fn marker(x: Nat) → Nat { 1 }", "")
        .replace("lookup(\"marker\")", "lookup(\"leaf::marker\")");
    let routed = format!("import leaf;\n{UPSTREAM}");
    let (cold, _, _) = check(with_leaf(), None, &routed, &source, 12, 1);
    let (_, _, prefix) = check(with_leaf(), Some(&cold), UPSTREAM, &source, 12, 0);
    assert!(!prefix, "reused a qualified lookup after dropping the transitive import");
}
