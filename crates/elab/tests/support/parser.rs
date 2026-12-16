//! Dependency-ordered parser modules, shared by library and calculator checks.
use heather_elab::Elaborator;

/// The standard-library prefix of the parser and calculator fixtures.
// lib-closure: grind result transition
pub const STD: &[(&str, &str)] = &[
    ("logic", include_str!("../../../../lib/std/core/logic.hthr")),
    ("bool", include_str!("../../../../lib/std/core/bool.hthr")),
    ("nat", include_str!("../../../../lib/std/num/nat.hthr")),
    ("option", include_str!("../../../../lib/std/core/option.hthr")),
    ("pair", include_str!("../../../../lib/std/core/pair.hthr")),
    ("list", include_str!("../../../../lib/std/data/list.hthr")),
    ("relation", include_str!("../../../../lib/std/relation/relation.hthr")),
    ("relation_props", include_str!("../../../../lib/std/relation/relation_props.hthr")),
    ("algebra_rel", include_str!("../../../../lib/std/algebra/algebra_rel.hthr")),
    ("algebra", include_str!("../../../../lib/std/algebra/algebra.hthr")),
    ("morphism", include_str!("../../../../lib/std/algebra/morphism.hthr")),
    ("int", include_str!("../../../../lib/std/num/int.hthr")),
    ("semiring", include_str!("../../../../lib/std/algebra/semiring.hthr")),
    ("omega", include_str!("../../../../lib/std/tactic/omega.hthr")),
    ("order", include_str!("../../../../lib/std/algebra/order.hthr")),
    ("char", include_str!("../../../../lib/std/text/char.hthr")),
    ("string", include_str!("../../../../lib/std/text/string.hthr")),
    ("mono_laws", include_str!("../../../../lib/std/tactic/mono_laws.hthr")),
    ("ring", include_str!("../../../../lib/std/tactic/ring.hthr")),
    ("linarith", include_str!("../../../../lib/std/tactic/linarith.hthr")),
    ("ordered_field", include_str!("../../../../lib/std/algebra/ordered_field.hthr")),
    ("common", include_str!("../../../../lib/std/core/common.hthr")),
    ("tactic", include_str!("../../../../lib/std/tactic/tactic.hthr")),
    ("solver_laws", include_str!("../../../../lib/std/tactic/solver_laws.hthr")),
    ("reflect_kit", include_str!("../../../../lib/std/tactic/reflect_kit.hthr")),
    ("when", include_str!("../../../../lib/std/core/when.hthr")),
    ("collection_api", include_str!("../../../../lib/std/data/collection_api.hthr")),
    ("nat_map", include_str!("../../../../lib/std/data/nat_map.hthr")),
    ("bitvec", include_str!("../../../../lib/std/bitvec/bitvec.hthr")),
    ("bitvec_nat", include_str!("../../../../lib/std/bitvec/bitvec_nat.hthr")),
    ("bitvec_resize", include_str!("../../../../lib/std/bitvec/bitvec_resize.hthr")),
    ("bitvec_shift_nat", include_str!("../../../../lib/std/bitvec/bitvec_shift_nat.hthr")),
    ("cutsat_cert", include_str!("../../../../lib/std/tactic/cutsat_cert.hthr")),
    ("cutsat_solver", include_str!("../../../../lib/std/tactic/cutsat_solver.hthr")),
    ("cutsat_refs", include_str!("../../../../lib/std/tactic/cutsat_refs.hthr")),
    ("cutsat_reify", include_str!("../../../../lib/std/tactic/cutsat_reify.hthr")),
    ("cutsat_diag", include_str!("../../../../lib/std/tactic/cutsat_diag.hthr")),
    ("cutsat", include_str!("../../../../lib/std/tactic/cutsat.hthr")),
    ("hgrind_core", include_str!("../../../../lib/std/tactic/hgrind_core.hthr")),
    ("hgrind_arith", include_str!("../../../../lib/std/tactic/hgrind_arith.hthr")),
    ("hgrind_ematch", include_str!("../../../../lib/std/tactic/hgrind_ematch.hthr")),
    ("hgrind_split", include_str!("../../../../lib/std/tactic/hgrind_split.hthr")),
    ("grind", include_str!("../../../../lib/std/tactic/grind.hthr")),
    ("result", include_str!("../../../../lib/std/core/result.hthr")),
    ("transition", include_str!("../../../../lib/std/relation/transition.hthr")),
];

/// The checked showcase modules, the manifest's `suite` tier
/// (`showcase_calculator`'s first test holds the two lists equal).
pub const SHOWCASE: &[(&str, &str)] = &[
    ("calc", include_str!("../../../../docs/showcase/calc.hthr")),
    ("calc_parser", include_str!("../../../../docs/showcase/calc_parser.hthr")),
];

/// The parser library's dependency-first closure, in the order a test used to
/// elaborate it by hand. Targets that replay it as checked semantic images
/// append it to their standard-library list for `support::semantic_test_base`
/// (issues/integration-test-prefix-reelaboration.md: until 2026-09-17 the
/// showcase and parser-library binaries re-elaborated these modules from
/// source under the debug profile on every run — 19 s of the parser library's
/// 19 s alone at width one, 10 s of the showcase's 22 s).
pub const MODULES: &[(&str, &str)] = &[
    ("parser/core", include_str!("../../../../lib/std/parser/core.hthr")),
    ("parser/contracts", include_str!("../../../../lib/std/parser/contracts.hthr")),
    ("parser/diagnostics", include_str!("../../../../lib/std/parser/diagnostics.hthr")),
    ("parser/combinators", include_str!("../../../../lib/std/parser/combinators.hthr")),
    ("parser/primitives", include_str!("../../../../lib/std/parser/primitives.hthr")),
    ("parser/recursion", include_str!("../../../../lib/std/parser/recursion.hthr")),
    ("parser/repetition", include_str!("../../../../lib/std/parser/repetition.hthr")),
    ("parser/chunks", include_str!("../../../../lib/std/parser/chunks.hthr")),
    ("parser/chunk_choice", include_str!("../../../../lib/std/parser/chunk_choice.hthr")),
    ("parser/chunk_simulation", include_str!("../../../../lib/std/parser/chunk_simulation.hthr")),
    ("parser/separated", include_str!("../../../../lib/std/parser/separated.hthr")),
    ("parser", include_str!("../../../../lib/std/parser.hthr")),
];

pub fn load(e: &mut Elaborator) {
    for &(name, source) in MODULES {
        e.elab_module_source(name, source).unwrap_or_else(|err| panic!("{}", err.render(source)));
    }
}

/// `STD` up to and including `last`.
pub fn std_through(last: &str) -> &'static [(&'static str, &'static str)] {
    let end = STD.iter().position(|(name, _)| *name == last).expect("a module of STD");
    &STD[..=end]
}

/// What `parser_library` replays: `STD`, then the parser library.
pub fn library_prefix() -> Vec<(&'static str, &'static str)> {
    STD.iter().chain(MODULES).copied().collect()
}

/// What `showcase_calculator` replays: the library prefix, then `SHOWCASE`.
pub fn showcase_prefix() -> Vec<(&'static str, &'static str)> {
    STD.iter().chain(MODULES).chain(SHOWCASE).copied().collect()
}
