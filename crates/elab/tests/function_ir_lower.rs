use crate::read_loop_fixture::reference_checker;

// FunctionIR's straight-line regions lowered by a Heather function proved
// correct once (issues/function-ir-verified-lowering.md, round 1). The
// module holds the lowering and its theorem; the fixture lowers add64, sum4,
// mix and a comparison by evaluation, instantiates the theorem for each, and
// keeps the refusal controls (a clobbering placement, a narrow port, a narrow
// signed comparison) beside a comparison placed over its own operand and a
// region that computes at 32 bits between 64-bit ports.
const EXAMPLES: &str = include_str!("fixtures/function_ir_lower_examples.hthr");

#[test]
fn verified_lowering_checks_and_lowers_the_examples() {
    let mut elaborator = reference_checker("function_ir_reference_flat");
    if let Err(error) = elaborator.elab_module_source("function_ir_lower_examples", EXAMPLES) {
        panic!("the lowered examples did not check: {}", error.render(EXAMPLES));
    }
}
