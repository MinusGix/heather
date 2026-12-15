//! The x86 prefix the native tests stand on: the core library, the ISA model
//! and its blocks, and FunctionIR, as one ordered module list.
//!
//! Generated from the imports: edit the roots on the marker, then run
//! `scripts/lib-closures --fix`.

// lib-closure: x86_64_block function_ir
pub(crate) const MODULES: &[(&str, &str)] = &[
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
    ("bitvec", include_str!("../../../../lib/std/bitvec/bitvec.hthr")),
    ("location", include_str!("../../../../lib/std/machine/location.hthr")),
    ("certified_lookup", include_str!("../../../../lib/std/data/certified_lookup.hthr")),
    ("bitvec_rotate", include_str!("../../../../lib/std/bitvec/bitvec_rotate.hthr")),
    ("bitvec_nat", include_str!("../../../../lib/std/bitvec/bitvec_nat.hthr")),
    ("bitvec_resize", include_str!("../../../../lib/std/bitvec/bitvec_resize.hthr")),
    ("bitvec_count", include_str!("../../../../lib/std/bitvec/bitvec_count.hthr")),
    ("x86_64", include_str!("../../../../lib/std/arch/x86_64/x86_64.hthr")),
    ("x86_64_block", include_str!("../../../../lib/std/arch/x86_64/x86_64_block.hthr")),
    ("bitvec_signed", include_str!("../../../../lib/std/bitvec/bitvec_signed.hthr")),
    ("bitvec_div", include_str!("../../../../lib/std/bitvec/bitvec_div.hthr")),
    ("function_ir_operation", include_str!("../../../../lib/native/function_ir/function_ir_operation.hthr")),
    ("vector", include_str!("../../../../lib/std/data/vector.hthr")),
    ("bitvec_bytes", include_str!("../../../../lib/std/bitvec/bitvec_bytes.hthr")),
    ("list_window", include_str!("../../../../lib/std/data/list_window.hthr")),
    ("function_ir", include_str!("../../../../lib/native/function_ir/function_ir.hthr")),
];

/// The warmup and the ISA tests share the same prefix as the lowering tests.
pub(crate) fn through_isa() -> &'static [(&'static str, &'static str)] {
    let end = MODULES.iter().position(|(name, _)| *name == "x86_64").expect("ISA dependency");
    &MODULES[..=end]
}
