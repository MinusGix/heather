use crate::{common, support};

// Shared by the native fixtures after the x86 prefix. FunctionIR evaluation
// depends on set reasoning and simp laws. The stack and call proofs depend
// on the memory model. READ_LOOP also supplies loops, fetched execution,
// stores and Linux I/O. Regenerate the list from its roots with
// `scripts/lib-closures --fix`.
// lib-closure: x86_64_data_read function_ir_loop x86_64_fetch x86_64_layout elf64 linux_x86_64_io set_ops simp_laws set_solve memory minus x86_64_block function_ir
pub const READ_LOOP: &[(&str, &str)] = &[
    ("x86_64_data_read", include_str!("../../../../lib/std/arch/x86_64/x86_64_data_read.hthr")),
    ("function_ir_loop", include_str!("../../../../lib/native/function_ir/function_ir_loop.hthr")),
    ("x86_64_fetch", include_str!("../../../../lib/std/arch/x86_64/x86_64_fetch.hthr")),
    ("x86_64_memory_operand", include_str!("../../../../lib/std/arch/x86_64/x86_64_memory_operand.hthr")),
    ("transition", include_str!("../../../../lib/std/relation/transition.hthr")),
    ("x86_64_fetched_code", include_str!("../../../../lib/std/arch/x86_64/x86_64_fetched_code.hthr")),
    ("x86_64_layout", include_str!("../../../../lib/std/arch/x86_64/x86_64_layout.hthr")),
    ("elf64", include_str!("../../../../lib/std/os/linux/elf64.hthr")),
    ("linux_calls", include_str!("../../../../lib/std/os/linux/linux_calls.hthr")),
    ("linux_x86_64_entry", include_str!("../../../../lib/std/os/linux/linux_x86_64_entry.hthr")),
    ("x86_64_store", include_str!("../../../../lib/std/arch/x86_64/x86_64_store.hthr")),
    ("bitvec_concat", include_str!("../../../../lib/std/bitvec/bitvec_concat.hthr")),
    ("x86_64_stack", include_str!("../../../../lib/std/arch/x86_64/x86_64_stack.hthr")),
    ("linux_x86_64_io", include_str!("../../../../lib/std/os/linux/linux_x86_64_io.hthr")),
    ("set_ops", include_str!("../../../../lib/std/data/set/set_ops.hthr")),
    ("bitvec_shift_nat", include_str!("../../../../lib/std/bitvec/bitvec_shift_nat.hthr")),
    ("simp_laws", include_str!("../../../../lib/std/tactic/simp_laws.hthr")),
    ("dec_set", include_str!("../../../../lib/std/data/set/dec_set.hthr")),
    ("set_solve", include_str!("../../../../lib/std/data/set/set_solve.hthr")),
    ("result", include_str!("../../../../lib/std/core/result.hthr")),
    ("span_set", include_str!("../../../../lib/std/data/set/span_set.hthr")),
    ("memory", include_str!("../../../../lib/std/machine/memory.hthr")),
];

pub fn checker() -> heather_elab::Elaborator { checker_with(&[]) }

// Direct lowering tests use progressively larger parts of the reference
// compiler. List the roots in order so each fixture can stop at its own
// module and the earlier modules form a common replayable prefix.
// lib-closure: function_ir_reference_flat function_ir_reference_regions function_ir_eval function_ir_reference function_ir_reference_compile minus x86_64_block function_ir
const REFERENCE: &[(&str, &str)] = &[
    ("bitvec_ring", include_str!("../../../../lib/std/bitvec/bitvec_ring.hthr")),
    ("bitvec_shift_nat", include_str!("../../../../lib/std/bitvec/bitvec_shift_nat.hthr")),
    ("bitvec_reciprocal", include_str!("../../../../lib/std/bitvec/bitvec_reciprocal.hthr")),
    ("function_ir_operation_x86", include_str!("../../../../lib/native/function_ir/function_ir_operation_x86.hthr")),
    ("x86_64_kept", include_str!("../../../../lib/std/arch/x86_64/x86_64_kept.hthr")),
    ("backend_words", include_str!("../../../../lib/native/backend/backend_words.hthr")),
    ("function_ir_lower", include_str!("../../../../lib/native/function_ir/function_ir_lower.hthr")),
    ("function_ir_reference_flat", include_str!("../../../../lib/native/function_ir/reference/function_ir_reference_flat.hthr")),
    ("x86_64_fetch", include_str!("../../../../lib/std/arch/x86_64/x86_64_fetch.hthr")),
    ("x86_64_data_read", include_str!("../../../../lib/std/arch/x86_64/x86_64_data_read.hthr")),
    ("x86_64_memory_operand", include_str!("../../../../lib/std/arch/x86_64/x86_64_memory_operand.hthr")),
    ("transition", include_str!("../../../../lib/std/relation/transition.hthr")),
    ("x86_64_fetched_code", include_str!("../../../../lib/std/arch/x86_64/x86_64_fetched_code.hthr")),
    ("x86_64_layout", include_str!("../../../../lib/std/arch/x86_64/x86_64_layout.hthr")),
    ("x86_64_store", include_str!("../../../../lib/std/arch/x86_64/x86_64_store.hthr")),
    ("bitvec_concat", include_str!("../../../../lib/std/bitvec/bitvec_concat.hthr")),
    ("x86_64_stack", include_str!("../../../../lib/std/arch/x86_64/x86_64_stack.hthr")),
    ("x86_64_asm", include_str!("../../../../lib/std/arch/x86_64/x86_64_asm.hthr")),
    ("x86_64_asm_runs", include_str!("../../../../lib/std/arch/x86_64/x86_64_asm_runs.hthr")),
    ("result", include_str!("../../../../lib/std/core/result.hthr")),
    ("dec_set", include_str!("../../../../lib/std/data/set/dec_set.hthr")),
    ("span_set", include_str!("../../../../lib/std/data/set/span_set.hthr")),
    ("memory", include_str!("../../../../lib/std/machine/memory.hthr")),
    ("x86_64_memory_contract", include_str!("../../../../lib/std/arch/x86_64/x86_64_memory_contract.hthr")),
    ("solver_laws", include_str!("../../../../lib/std/tactic/solver_laws.hthr")),
    ("when", include_str!("../../../../lib/std/core/when.hthr")),
    ("collection_api", include_str!("../../../../lib/std/data/collection_api.hthr")),
    ("nat_map", include_str!("../../../../lib/std/data/nat_map.hthr")),
    ("function_ir_lower_structured", include_str!("../../../../lib/native/function_ir/function_ir_lower_structured.hthr")),
    ("function_ir_reference_regions", include_str!("../../../../lib/native/function_ir/reference/function_ir_reference_regions.hthr")),
    ("set_solve", include_str!("../../../../lib/std/data/set/set_solve.hthr")),
    ("set_ops", include_str!("../../../../lib/std/data/set/set_ops.hthr")),
    ("simp_laws", include_str!("../../../../lib/std/tactic/simp_laws.hthr")),
    ("function_ir_eval", include_str!("../../../../lib/native/function_ir/function_ir_eval.hthr")),
    ("function_ir_state", include_str!("../../../../lib/native/function_ir/function_ir_state.hthr")),
    ("function_ir_writes", include_str!("../../../../lib/native/function_ir/function_ir_writes.hthr")),
    ("function_ir_lower_reads", include_str!("../../../../lib/native/function_ir/function_ir_lower_reads.hthr")),
    ("x86_64_memory_tiers", include_str!("../../../../lib/std/arch/x86_64/x86_64_memory_tiers.hthr")),
    ("function_ir_lower_views", include_str!("../../../../lib/native/function_ir/function_ir_lower_views.hthr")),
    ("x86_64_stack_runs", include_str!("../../../../lib/std/arch/x86_64/x86_64_stack_runs.hthr")),
    ("x86_64_frame", include_str!("../../../../lib/std/arch/x86_64/x86_64_frame.hthr")),
    ("function_ir_lower_calls", include_str!("../../../../lib/native/function_ir/function_ir_lower_calls.hthr")),
    ("function_ir_reference", include_str!("../../../../lib/native/function_ir/reference/function_ir_reference.hthr")),
    ("function_ir_views", include_str!("../../../../lib/native/function_ir/function_ir_views.hthr")),
    ("function_ir_run", include_str!("../../../../lib/native/function_ir/function_ir_run.hthr")),
    ("function_ir_stage", include_str!("../../../../lib/native/function_ir/function_ir_stage.hthr")),
    ("function_ir_compile", include_str!("../../../../lib/native/function_ir/function_ir_compile.hthr")),
    ("function_ir_reference_compile", include_str!("../../../../lib/native/function_ir/reference/function_ir_reference_compile.hthr")),
];

pub fn reference_checker(last: &str) -> heather_elab::Elaborator {
    let end = REFERENCE.iter().position(|(name, _)| *name == last).expect("reference compiler root");
    let modules: Vec<_> = common::MODULES.iter().chain(&REFERENCE[..=end]).copied().collect();
    support::semantic_test_base(&modules)
}

// Shared native and Linux fixtures. The semantic base replays checked
// library modules while the example and its mutants reach the kernel on
// every invocation (issues/suite-tests-reelaborate-library-modules.md).
pub fn checker_with(extra: &[(&str, &str)]) -> heather_elab::Elaborator {
    let modules: Vec<_> = common::MODULES.iter().chain(READ_LOOP).chain(extra).copied().collect();
    support::semantic_test_base(&modules)
}
