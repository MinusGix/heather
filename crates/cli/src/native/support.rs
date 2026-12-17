//! Native proof support library manifest and runtime discovery
//! (`docs/native/support-library-discovery.md`).
//!
//! `compile-x86`, `reflect`, and `warm-native` load this coherent corpus from
//! disk at run time rather than embedding the `.hthr` bytes with `include_str!`,
//! so editing `lib/` files does not recompile or relink `heather`.

use std::path::{Path, PathBuf};

use heather_cli::loader;

use super::resolve_in;

pub(super) const ENV_LIB_DIR: &str = "HEATHER_LIB_DIR";

/// Files whose presence under `<cwd>/lib` identifies a Heather library tree
/// (as opposed to an unrelated project's `lib/` directory).
const CWD_SENTINELS: &[&str] = &[
    "native/function_ir/function_ir_compile.hthr",
    "std/core/logic.hthr",
];

// The proof library loaded by `compile-x86`, `reflect`, and `warm-native`:
// source agreement, translation, machine contracts, and the shared lowering.
// The direct FunctionIR compiler is an optional reference for comparisons.
// Generated from the imports: edit the roots on the marker, then run
// `scripts/lib-closures --fix` (issues/grind-closure-cost.md).
// lib-closure: as-loaded function_ir_compile function_ir_correct function_ir_export function_ir_borrows x86_64_asm_table function_ir_refusal function_ir_optimize function_ir_explain function_ir_identities bytes_level_from_function_ir_entry function_ir_sysv bytes_level_refusal bytes_level_shared_plan bytes_level_from_function_ir_read function_ir_sysv_spans bytes_level_placed_staged function_ir_sysv_results bytes_level_word_complete bytes_level_from_function_ir_write bytes_level_descending bytes_level_translation_staged bytes_level_unlent bytes_level_indexed_valid function_ir_determinate_program bytes_level_shared_candidate bytes_level_scope_staged bytes_level_guarded_complete bytes_level_indirect bytes_level_levels_plan bytes_level_levels_entry bytes_level_words_lower bytes_level_pipeline bytes_level_explain
pub(super) const SUPPORT: &[(&str, &str)] = &[
    ("logic", "lib/std/core/logic.hthr"),
    ("bool", "lib/std/core/bool.hthr"),
    ("nat", "lib/std/num/nat.hthr"),
    ("option", "lib/std/core/option.hthr"),
    ("pair", "lib/std/core/pair.hthr"),
    ("list", "lib/std/data/list.hthr"),
    ("relation", "lib/std/relation/relation.hthr"),
    ("relation_props", "lib/std/relation/relation_props.hthr"),
    ("algebra_rel", "lib/std/algebra/algebra_rel.hthr"),
    ("algebra", "lib/std/algebra/algebra.hthr"),
    ("morphism", "lib/std/algebra/morphism.hthr"),
    ("int", "lib/std/num/int.hthr"),
    ("semiring", "lib/std/algebra/semiring.hthr"),
    ("omega", "lib/std/tactic/omega.hthr"),
    ("order", "lib/std/algebra/order.hthr"),
    ("char", "lib/std/text/char.hthr"),
    ("string", "lib/std/text/string.hthr"),
    ("mono_laws", "lib/std/tactic/mono_laws.hthr"),
    ("ring", "lib/std/tactic/ring.hthr"),
    ("linarith", "lib/std/tactic/linarith.hthr"),
    ("ordered_field", "lib/std/algebra/ordered_field.hthr"),
    ("common", "lib/std/core/common.hthr"),
    ("bitvec", "lib/std/bitvec/bitvec.hthr"),
    ("bitvec_nat", "lib/std/bitvec/bitvec_nat.hthr"),
    ("bitvec_signed", "lib/std/bitvec/bitvec_signed.hthr"),
    ("bitvec_div", "lib/std/bitvec/bitvec_div.hthr"),
    ("bitvec_resize", "lib/std/bitvec/bitvec_resize.hthr"),
    ("bitvec_count", "lib/std/bitvec/bitvec_count.hthr"),
    ("function_ir_operation", "lib/native/function_ir/function_ir_operation.hthr"),
    ("vector", "lib/std/data/vector.hthr"),
    ("bitvec_bytes", "lib/std/bitvec/bitvec_bytes.hthr"),
    ("bitvec_rotate", "lib/std/bitvec/bitvec_rotate.hthr"),
    ("list_window", "lib/std/data/list_window.hthr"),
    ("function_ir", "lib/native/function_ir/function_ir.hthr"),
    ("dec_set", "lib/std/data/set/dec_set.hthr"),
    ("set_solve", "lib/std/data/set/set_solve.hthr"),
    ("set_ops", "lib/std/data/set/set_ops.hthr"),
    ("bitvec_concat", "lib/std/bitvec/bitvec_concat.hthr"),
    ("bitvec_shift_nat", "lib/std/bitvec/bitvec_shift_nat.hthr"),
    ("simp_laws", "lib/std/tactic/simp_laws.hthr"),
    ("function_ir_eval", "lib/native/function_ir/function_ir_eval.hthr"),
    ("solver_laws", "lib/std/tactic/solver_laws.hthr"),
    ("when", "lib/std/core/when.hthr"),
    ("collection_api", "lib/std/data/collection_api.hthr"),
    ("nat_map", "lib/std/data/nat_map.hthr"),
    ("function_ir_state", "lib/native/function_ir/function_ir_state.hthr"),
    ("function_ir_writes", "lib/native/function_ir/function_ir_writes.hthr"),
    ("location", "lib/std/machine/location.hthr"),
    ("certified_lookup", "lib/std/data/certified_lookup.hthr"),
    ("x86_64", "lib/std/arch/x86_64/x86_64.hthr"),
    ("x86_64_block", "lib/std/arch/x86_64/x86_64_block.hthr"),
    ("bitvec_ring", "lib/std/bitvec/bitvec_ring.hthr"),
    ("bitvec_reciprocal", "lib/std/bitvec/bitvec_reciprocal.hthr"),
    ("function_ir_operation_x86", "lib/native/function_ir/function_ir_operation_x86.hthr"),
    ("x86_64_kept", "lib/std/arch/x86_64/x86_64_kept.hthr"),
    ("backend_words", "lib/native/backend/backend_words.hthr"),
    ("x86_64_fetch", "lib/std/arch/x86_64/x86_64_fetch.hthr"),
    ("x86_64_data_read", "lib/std/arch/x86_64/x86_64_data_read.hthr"),
    ("x86_64_memory_operand", "lib/std/arch/x86_64/x86_64_memory_operand.hthr"),
    ("transition", "lib/std/relation/transition.hthr"),
    ("x86_64_fetched_code", "lib/std/arch/x86_64/x86_64_fetched_code.hthr"),
    ("x86_64_layout", "lib/std/arch/x86_64/x86_64_layout.hthr"),
    ("x86_64_store", "lib/std/arch/x86_64/x86_64_store.hthr"),
    ("x86_64_stack", "lib/std/arch/x86_64/x86_64_stack.hthr"),
    ("x86_64_asm", "lib/std/arch/x86_64/x86_64_asm.hthr"),
    ("result", "lib/std/core/result.hthr"),
    ("span_set", "lib/std/data/set/span_set.hthr"),
    ("memory", "lib/std/machine/memory.hthr"),
    ("x86_64_memory_contract", "lib/std/arch/x86_64/x86_64_memory_contract.hthr"),
    ("function_ir_lower_structured", "lib/native/function_ir/function_ir_lower_structured.hthr"),
    ("function_ir_compile", "lib/native/function_ir/function_ir_compile.hthr"),
    ("function_ir_lower_reads", "lib/native/function_ir/function_ir_lower_reads.hthr"),
    ("x86_64_memory_tiers", "lib/std/arch/x86_64/x86_64_memory_tiers.hthr"),
    ("function_ir_lower_views", "lib/native/function_ir/function_ir_lower_views.hthr"),
    ("x86_64_asm_runs", "lib/std/arch/x86_64/x86_64_asm_runs.hthr"),
    ("x86_64_stack_runs", "lib/std/arch/x86_64/x86_64_stack_runs.hthr"),
    ("x86_64_frame", "lib/std/arch/x86_64/x86_64_frame.hthr"),
    ("function_ir_lower_calls", "lib/native/function_ir/function_ir_lower_calls.hthr"),
    ("function_ir_correct", "lib/native/function_ir/function_ir_correct.hthr"),
    ("function_ir_views", "lib/native/function_ir/function_ir_views.hthr"),
    ("function_ir_run", "lib/native/function_ir/function_ir_run.hthr"),
    ("function_ir_export", "lib/native/function_ir/function_ir_export.hthr"),
    ("function_ir_borrows", "lib/native/function_ir/function_ir_borrows.hthr"),
    ("x86_64_asm_table", "lib/std/arch/x86_64/x86_64_asm_table.hthr"),
    ("function_ir_spelled", "lib/native/function_ir/function_ir_spelled.hthr"),
    ("tactic", "lib/std/tactic/tactic.hthr"),
    ("derive", "lib/std/tactic/derive.hthr"),
    ("utf8", "lib/std/text/utf8.hthr"),
    ("function_ir_refusal", "lib/native/function_ir/function_ir_refusal.hthr"),
    ("function_ir_stage", "lib/native/function_ir/function_ir_stage.hthr"),
    ("function_ir_fresh", "lib/native/function_ir/function_ir_fresh.hthr"),
    ("function_ir_inline", "lib/native/function_ir/function_ir_inline.hthr"),
    ("function_ir_replay", "lib/native/function_ir/function_ir_replay.hthr"),
    ("function_ir_rule_sound", "lib/native/function_ir/function_ir_rule_sound.hthr"),
    ("function_ir_rule", "lib/native/function_ir/function_ir_rule.hthr"),
    ("function_ir_match", "lib/native/function_ir/function_ir_match.hthr"),
    ("function_ir_rules", "lib/native/function_ir/function_ir_rules.hthr"),
    ("function_ir_tidy", "lib/native/function_ir/function_ir_tidy.hthr"),
    ("function_ir_guard", "lib/native/function_ir/function_ir_guard.hthr"),
    ("function_ir_learn", "lib/native/function_ir/function_ir_learn.hthr"),
    ("function_ir_prune", "lib/native/function_ir/function_ir_prune.hthr"),
    ("function_ir_optimize", "lib/native/function_ir/function_ir_optimize.hthr"),
    ("function_ir_explain", "lib/native/function_ir/function_ir_explain.hthr"),
    ("function_ir_identities", "lib/native/function_ir/function_ir_identities.hthr"),
    ("proof_context", "lib/std/tactic/proof_context.hthr"),
    ("solver_frame", "lib/std/tactic/solver_frame.hthr"),
    ("quotation", "lib/std/tactic/quotation.hthr"),
    ("snapshot_query", "lib/std/tactic/snapshot_query.hthr"),
    ("solver_write", "lib/std/tactic/solver_write.hthr"),
    ("solver_transition", "lib/std/tactic/solver_transition.hthr"),
    ("solver_mem", "lib/std/tactic/solver_mem.hthr"),
    ("reflect_kit", "lib/std/tactic/reflect_kit.hthr"),
    ("cutsat_cert", "lib/std/tactic/cutsat_cert.hthr"),
    ("cutsat_solver", "lib/std/tactic/cutsat_solver.hthr"),
    ("cutsat_refs", "lib/std/tactic/cutsat_refs.hthr"),
    ("cutsat_reify", "lib/std/tactic/cutsat_reify.hthr"),
    ("cutsat_diag", "lib/std/tactic/cutsat_diag.hthr"),
    ("cutsat", "lib/std/tactic/cutsat.hthr"),
    ("hgrind_core", "lib/std/tactic/hgrind_core.hthr"),
    ("hgrind_arith", "lib/std/tactic/hgrind_arith.hthr"),
    ("hgrind_ematch", "lib/std/tactic/hgrind_ematch.hthr"),
    ("hgrind_split", "lib/std/tactic/hgrind_split.hthr"),
    ("solver_push_inv", "lib/std/tactic/solver_push_inv.hthr"),
    ("solver_induct", "lib/std/tactic/solver_induct.hthr"),
    ("bytes_memory", "lib/native/bytes_level/bytes_memory.hthr"),
    ("linux_calls", "lib/std/os/linux/linux_calls.hthr"),
    ("itree", "lib/std/itree/itree.hthr"),
    ("itree_trace", "lib/std/itree/itree_trace.hthr"),
    ("linux_trees", "lib/std/os/linux/linux_trees.hthr"),
    ("linux_world", "lib/std/os/linux/linux_world.hthr"),
    ("linux_x86_64_entry", "lib/std/os/linux/linux_x86_64_entry.hthr"),
    ("linux_x86_64_io", "lib/std/os/linux/linux_x86_64_io.hthr"),
    ("x86_64_step_forms", "lib/std/arch/x86_64/x86_64_step_forms.hthr"),
    ("linux_x86_64_determinism", "lib/std/os/linux/linux_x86_64_determinism.hthr"),
    ("x86_64_call_contract", "lib/std/arch/x86_64/x86_64_call_contract.hthr"),
    ("bytes_level_views", "lib/native/bytes_level/bytes_level_views.hthr"),
    ("bytes_level_words", "lib/native/bytes_level/bytes_level_words.hthr"),
    ("bytes_level_renames", "lib/native/bytes_level/bytes_level_renames.hthr"),
    ("bytes_level_agree", "lib/native/bytes_level/bytes_level_agree.hthr"),
    ("bytes_level_packed", "lib/native/bytes_level/bytes_level_packed.hthr"),
    ("bytes_level_words_sound", "lib/native/bytes_level/bytes_level_words_sound.hthr"),
    ("bytes_level_widths", "lib/native/bytes_level/bytes_level_widths.hthr"),
    ("bytes_level_words_peak", "lib/native/bytes_level/bytes_level_words_peak.hthr"),
    ("bytes_level_demands", "lib/native/bytes_level/bytes_level_demands.hthr"),
    ("bytes_level_slots", "lib/native/bytes_level/bytes_level_slots.hthr"),
    ("bytes_level_resolve", "lib/native/bytes_level/bytes_level_resolve.hthr"),
    ("bytes_level_words_peak_sound", "lib/native/bytes_level/bytes_level_words_peak_sound.hthr"),
    ("perm", "lib/std/data/perm.hthr"),
    ("bytes_level_demands_sound", "lib/native/bytes_level/bytes_level_demands_sound.hthr"),
    ("bytes_level_slots_check", "lib/native/bytes_level/bytes_level_slots_check.hthr"),
    ("bytes_level_slots_sound", "lib/native/bytes_level/bytes_level_slots_sound.hthr"),
    ("bytes_level_resolve_sound", "lib/native/bytes_level/bytes_level_resolve_sound.hthr"),
    ("bytes_level", "lib/native/bytes_level/bytes_level.hthr"),
    ("bytes_level_canonical", "lib/native/bytes_level/bytes_level_canonical.hthr"),
    ("bytes_level_grows", "lib/native/bytes_level/bytes_level_grows.hthr"),
    ("bytes_level_arena", "lib/native/bytes_level/bytes_level_arena.hthr"),
    ("bitvec_omega", "lib/std/tactic/bitvec_omega.hthr"),
    ("bytes_level_lower", "lib/native/bytes_level/bytes_level_lower.hthr"),
    ("bytes_level_update", "lib/native/bytes_level/bytes_level_update.hthr"),
    ("bytes_level_prefetch", "lib/native/bytes_level/bytes_level_prefetch.hthr"),
    ("bytes_level_cmov", "lib/native/bytes_level/bytes_level_cmov.hthr"),
    ("bytes_level_refinement", "lib/native/bytes_level/bytes_level_refinement.hthr"),
    ("bytes_level_scope", "lib/native/bytes_level/bytes_level_scope.hthr"),
    ("bytes_level_fill", "lib/native/bytes_level/bytes_level_fill.hthr"),
    ("bytes_level_alloc", "lib/native/bytes_level/bytes_level_alloc.hthr"),
    ("bytes_level_frame", "lib/native/bytes_level/bytes_level_frame.hthr"),
    ("bytes_level_incoming_copy", "lib/native/bytes_level/bytes_level_incoming_copy.hthr"),
    ("bytes_level_incoming_entry", "lib/native/bytes_level/bytes_level_incoming_entry.hthr"),
    ("bytes_level_incoming_body", "lib/native/bytes_level/bytes_level_incoming_body.hthr"),
    ("bytes_level_emission", "lib/native/bytes_level/bytes_level_emission.hthr"),
    ("bytes_level_words_leaf", "lib/native/bytes_level/bytes_level_words_leaf.hthr"),
    ("bytes_level_words_body", "lib/native/bytes_level/bytes_level_words_body.hthr"),
    ("bytes_level_words_stop", "lib/native/bytes_level/bytes_level_words_stop.hthr"),
    ("bytes_level_slots_frame", "lib/native/bytes_level/bytes_level_slots_frame.hthr"),
    ("bytes_level_native_frame", "lib/native/bytes_level/bytes_level_native_frame.hthr"),
    ("bytes_level_words_return", "lib/native/bytes_level/bytes_level_words_return.hthr"),
    ("bytes_level_placed", "lib/native/bytes_level/bytes_level_placed.hthr"),
    ("bytes_level_words_lower", "lib/native/bytes_level/bytes_level_words_lower.hthr"),
    ("bytes_level_routines", "lib/native/bytes_level/bytes_level_routines.hthr"),
    ("bytes_level_fuel", "lib/native/bytes_level/bytes_level_fuel.hthr"),
    ("bytes_level_move", "lib/native/bytes_level/bytes_level_move.hthr"),
    ("bytes_level_from_function_ir", "lib/native/bytes_level/bytes_level_from_function_ir.hthr"),
    ("set_tactic", "lib/std/tactic/set_tactic.hthr"),
    ("function_ir_pass", "lib/native/function_ir/function_ir_pass.hthr"),
    ("bytes_level_from_function_ir_shift", "lib/native/bytes_level/bytes_level_from_function_ir_shift.hthr"),
    ("bytes_level_from_function_ir_mem", "lib/native/bytes_level/bytes_level_from_function_ir_mem.hthr"),
    ("bytes_level_from_function_ir_copies", "lib/native/bytes_level/bytes_level_from_function_ir_copies.hthr"),
    ("bytes_level_from_function_ir_sound", "lib/native/bytes_level/bytes_level_from_function_ir_sound.hthr"),
    ("bytes_level_from_function_ir_fits", "lib/native/bytes_level/bytes_level_from_function_ir_fits.hthr"),
    ("bytes_level_from_function_ir_export", "lib/native/bytes_level/bytes_level_from_function_ir_export.hthr"),
    ("bytes_level_from_function_ir_complete", "lib/native/bytes_level/bytes_level_from_function_ir_complete.hthr"),
    ("bytes_level_word_complete", "lib/native/bytes_level/bytes_level_word_complete.hthr"),
    ("bytes_level_completion", "lib/native/bytes_level/bytes_level_completion.hthr"),
    ("bytes_level_from_function_ir_entry", "lib/native/bytes_level/bytes_level_from_function_ir_entry.hthr"),
    ("function_ir_sysv", "lib/native/function_ir/function_ir_sysv.hthr"),
    ("bytes_level_plan", "lib/native/bytes_level/bytes_level_plan.hthr"),
    ("bytes_level_refusal", "lib/native/bytes_level/bytes_level_refusal.hthr"),
    ("bytes_level_shared_plan", "lib/native/bytes_level/bytes_level_shared_plan.hthr"),
    ("bytes_level_from_function_ir_read", "lib/native/bytes_level/bytes_level_from_function_ir_read.hthr"),
    ("function_ir_sysv_spans", "lib/native/function_ir/function_ir_sysv_spans.hthr"),
    ("call_system", "lib/std/itree/call_system.hthr"),
    ("linux_x86_64_sim", "lib/std/os/linux/linux_x86_64_sim.hthr"),
    ("bytes_level_whole", "lib/native/bytes_level/bytes_level_whole.hthr"),
    ("bytes_level_start", "lib/native/bytes_level/bytes_level_start.hthr"),
    ("bytes_level_rels", "lib/native/bytes_level/bytes_level_rels.hthr"),
    ("lrat", "lib/std/tactic/lrat.hthr"),
    ("bitblast", "lib/std/tactic/bitblast.hthr"),
    ("bv_normalize", "lib/std/tactic/bv_normalize.hthr"),
    ("bv_decide", "lib/std/tactic/bv_decide.hthr"),
    ("bytes_level_replay", "lib/native/bytes_level/bytes_level_replay.hthr"),
    ("bytes_level_search", "lib/native/bytes_level/bytes_level_search.hthr"),
    ("bytes_level_patch", "lib/native/bytes_level/bytes_level_patch.hthr"),
    ("bytes_level_staged", "lib/native/bytes_level/bytes_level_staged.hthr"),
    ("bytes_level_placed_staged", "lib/native/bytes_level/bytes_level_placed_staged.hthr"),
    ("function_ir_sysv_results", "lib/native/function_ir/function_ir_sysv_results.hthr"),
    ("bytes_level_from_function_ir_write", "lib/native/bytes_level/bytes_level_from_function_ir_write.hthr"),
    ("bytes_level_descending", "lib/native/bytes_level/bytes_level_descending.hthr"),
    ("bytes_level_from_function_ir_staged", "lib/native/bytes_level/bytes_level_from_function_ir_staged.hthr"),
    ("bytes_level_translation_staged", "lib/native/bytes_level/bytes_level_translation_staged.hthr"),
    ("bytes_level_unlent", "lib/native/bytes_level/bytes_level_unlent.hthr"),
    ("bytes_level_indexed_valid", "lib/native/bytes_level/bytes_level_indexed_valid.hthr"),
    ("function_ir_initialized", "lib/native/function_ir/function_ir_initialized.hthr"),
    ("function_ir_initialized_values", "lib/native/function_ir/function_ir_initialized_values.hthr"),
    ("function_ir_determinate_nodes", "lib/native/function_ir/function_ir_determinate_nodes.hthr"),
    ("function_ir_determinate_loop", "lib/native/function_ir/function_ir_determinate_loop.hthr"),
    ("function_ir_determinate", "lib/native/function_ir/function_ir_determinate.hthr"),
    ("function_ir_determinate_program", "lib/native/function_ir/function_ir_determinate_program.hthr"),
    ("bytes_level_guarded", "lib/native/bytes_level/bytes_level_guarded.hthr"),
    ("bytes_level_writer", "lib/native/bytes_level/bytes_level_writer.hthr"),
    ("bytes_level_guarded_step", "lib/native/bytes_level/bytes_level_guarded_step.hthr"),
    ("bytes_level_guarded_contract", "lib/native/bytes_level/bytes_level_guarded_contract.hthr"),
    ("bytes_level_guarded_values", "lib/native/bytes_level/bytes_level_guarded_values.hthr"),
    ("bytes_level_guarded_calls", "lib/native/bytes_level/bytes_level_guarded_calls.hthr"),
    ("bytes_level_guarded_windows", "lib/native/bytes_level/bytes_level_guarded_windows.hthr"),
    ("bytes_level_guarded_lend", "lib/native/bytes_level/bytes_level_guarded_lend.hthr"),
    ("bytes_level_guarded_body", "lib/native/bytes_level/bytes_level_guarded_body.hthr"),
    ("bytes_level_guarded_routine", "lib/native/bytes_level/bytes_level_guarded_routine.hthr"),
    ("bytes_level_guarded_program", "lib/native/bytes_level/bytes_level_guarded_program.hthr"),
    ("bytes_level_counted", "lib/native/bytes_level/bytes_level_counted.hthr"),
    ("bytes_level_counted_ready", "lib/native/bytes_level/bytes_level_counted_ready.hthr"),
    ("bytes_level_guarded_pass", "lib/native/bytes_level/bytes_level_guarded_pass.hthr"),
    ("bytes_level_counted_tail", "lib/native/bytes_level/bytes_level_counted_tail.hthr"),
    ("bytes_level_guarded_loop", "lib/native/bytes_level/bytes_level_guarded_loop.hthr"),
    ("bytes_level_guarded_counted", "lib/native/bytes_level/bytes_level_guarded_counted.hthr"),
    ("bytes_level_shared_candidate", "lib/native/bytes_level/bytes_level_shared_candidate.hthr"),
    ("bytes_level_scope_staged", "lib/native/bytes_level/bytes_level_scope_staged.hthr"),
    ("bytes_level_guarded_complete", "lib/native/bytes_level/bytes_level_guarded_complete.hthr"),
    ("bytes_level_indirect", "lib/native/bytes_level/bytes_level_indirect.hthr"),
    ("bytes_level_levels_loop", "lib/native/bytes_level/bytes_level_levels_loop.hthr"),
    ("bytes_level_levels", "lib/native/bytes_level/bytes_level_levels.hthr"),
    ("bytes_level_levels_cost", "lib/native/bytes_level/bytes_level_levels_cost.hthr"),
    ("bytes_level_levels_plan", "lib/native/bytes_level/bytes_level_levels_plan.hthr"),
    ("bytes_level_levels_emit", "lib/native/bytes_level/bytes_level_levels_emit.hthr"),
    ("bytes_level_levels_return", "lib/native/bytes_level/bytes_level_levels_return.hthr"),
    ("bytes_level_levels_entry", "lib/native/bytes_level/bytes_level_levels_entry.hthr"),
    ("bytes_level_version", "lib/native/bytes_level/bytes_level_version.hthr"),
    ("bytes_level_guards", "lib/native/bytes_level/bytes_level_guards.hthr"),
    ("bytes_level_polarity", "lib/native/bytes_level/bytes_level_polarity.hthr"),
    ("bytes_level_branchless", "lib/native/bytes_level/bytes_level_branchless.hthr"),
    ("bytes_level_loop_dead", "lib/native/bytes_level/bytes_level_loop_dead.hthr"),
    ("bytes_level_licm", "lib/native/bytes_level/bytes_level_licm.hthr"),
    ("bytes_level_unroll", "lib/native/bytes_level/bytes_level_unroll.hthr"),
    ("bytes_level_pipeline", "lib/native/bytes_level/bytes_level_pipeline.hthr"),
    ("bytes_level_explain", "lib/native/bytes_level/bytes_level_explain.hthr"),
];

pub(super) struct LoadedSupport {
    pub(super) root: PathBuf,
    pub(super) modules: Vec<loader::Module>,
    pub(super) hashes: Vec<[u8; 32]>,
}

impl LoadedSupport {
    pub(super) fn names(&self) -> Vec<&str> {
        self.modules.iter().map(|m| m.name.as_str()).collect()
    }

    pub(super) fn find(&self, name: &str) -> Option<&loader::Module> {
        self.modules.iter().find(|m| m.name == name)
    }
}

/// Locate and load the native support library using the 4-step discovery order
/// (`docs/native/support-library-discovery.md`):
/// 1. Explicit `--support-dir <dir>`
/// 2. `HEATHER_LIB_DIR` environment variable (when `read_env` is true)
/// 3. Installed sibling layout `<exe>/../share/heather/lib`
/// 4. Working-directory `<cwd>/lib`
pub(super) fn load_support(
    cwd: &Path,
    explicit: Option<&Path>,
    read_env: bool,
) -> Result<LoadedSupport, String> {
    let env_dir = if read_env {
        std::env::var_os(ENV_LIB_DIR)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    } else {
        None
    };
    let exe = std::env::current_exe().ok();
    resolve_and_load(cwd, explicit, env_dir.as_deref(), exe.as_deref())
}

pub(super) fn resolve_and_load(
    cwd: &Path,
    explicit: Option<&Path>,
    env_dir: Option<&Path>,
    exe: Option<&Path>,
) -> Result<LoadedSupport, String> {
    if let Some(dir) = explicit {
        let root = resolve_in(cwd, dir);
        return load_from_root(&root, "--support-dir");
    }
    if let Some(dir) = env_dir.filter(|p| !p.as_os_str().is_empty()) {
        let root = resolve_in(cwd, dir);
        return load_from_root(&root, ENV_LIB_DIR);
    }
    let installed = exe
        .and_then(|p| p.parent())
        .and_then(|bin| bin.parent())
        .map(|prefix| prefix.join("share").join("heather").join("lib"));
    if let Some(dir) = &installed
        && dir.is_dir()
    {
        return load_from_root(dir, "installed layout (<exe>/../share/heather/lib)");
    }
    let cwd_lib = cwd.join("lib");
    if cwd_lib.is_dir() && CWD_SENTINELS.iter().any(|sub| cwd_lib.join(sub).exists()) {
        return load_from_root(&cwd_lib, "working-directory lib/");
    }
    let mut checked = Vec::new();
    if let Some(dir) = installed {
        checked.push(dir.display().to_string());
    }
    checked.push(cwd_lib.display().to_string());
    Err(format!(
        "native support library not found (pass --support-dir <lib-dir> or set {ENV_LIB_DIR}; checked: {})",
        checked.join(", ")
    ))
}

fn load_from_root(root: &Path, origin: &str) -> Result<LoadedSupport, String> {
    if !root.is_dir() {
        return Err(format!(
            "native support library from {origin} is not a directory: {} (pass --support-dir <lib-dir> or set {ENV_LIB_DIR})",
            root.display()
        ));
    }
    let mut modules = Vec::with_capacity(SUPPORT.len());
    let mut hashes = Vec::with_capacity(SUPPORT.len());
    for &(name, repo_rel) in SUPPORT {
        let sub = repo_rel.strip_prefix("lib/").unwrap_or(repo_rel);
        let disk_path = root.join(sub);
        let src = std::fs::read_to_string(&disk_path).map_err(|e| {
            format!(
                "native support library from {origin} at {} is missing `{sub}`: {e} (pass --support-dir <lib-dir> or set {ENV_LIB_DIR})",
                root.display()
            )
        })?;
        let hash = heather_cache::sha256::sha256(src.as_bytes());
        // Preserve the canonical logical `lib/...` path so lint profiles and
        // semantic-image keys match the library gate's store regardless of cwd
        // or installation prefix.
        modules.push(loader::Module {
            name: name.into(),
            path: PathBuf::from(repo_rel),
            src,
        });
        hashes.push(hash);
    }
    Ok(LoadedSupport { root: root.to_path_buf(), modules, hashes })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write_stub_corpus(root: &Path, marker: &str) {
        for &(name, repo_rel) in SUPPORT {
            let sub = repo_rel.strip_prefix("lib/").unwrap_or(repo_rel);
            let p = root.join(sub);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, format!("// {marker} {name}\n")).unwrap();
        }
    }

    fn temp_dir(tag: &str) -> PathBuf {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-support-test-{tag}-{}-{nonce}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn production_support_excludes_the_reference_compiler() {
        assert!(SUPPORT.iter().any(|&(name, _)| name == "backend_words"));
        for &(name, path) in SUPPORT {
            assert!(!name.starts_with("function_ir_reference")
                && !matches!(name, "function_ir_lower" | "bytes_level_compare" | "rt_file_returns"),
                "production proof support includes {path}");
        }
    }

    #[test]
    fn discovery_precedence_and_errors() {
        let base = temp_dir("prec");
        let explicit = base.join("explicit-lib");
        let env_lib = base.join("env-lib");
        let prefix = base.join("prefix");
        let installed = prefix.join("share/heather/lib");
        let fake_exe = prefix.join("bin/heather");
        let cwd = base.join("work");
        let cwd_lib = cwd.join("lib");
        std::fs::create_dir_all(fake_exe.parent().unwrap()).unwrap();
        write_stub_corpus(&explicit, "explicit");
        write_stub_corpus(&env_lib, "env");
        write_stub_corpus(&installed, "installed");
        write_stub_corpus(&cwd_lib, "cwd");

        // 1. Explicit --support-dir wins over everything.
        let s1 = resolve_and_load(&cwd, Some(&explicit), Some(&env_lib), Some(&fake_exe)).unwrap();
        assert_eq!(s1.root, explicit);
        assert!(s1.find("logic").unwrap().src.contains("explicit"));

        // 2. HEATHER_LIB_DIR wins over installed and cwd/lib.
        let s2 = resolve_and_load(&cwd, None, Some(&env_lib), Some(&fake_exe)).unwrap();
        assert_eq!(s2.root, env_lib);
        assert!(s2.find("logic").unwrap().src.contains("env"));

        // 3. Installed sibling <exe>/../share/heather/lib wins over cwd/lib.
        let s3 = resolve_and_load(&cwd, None, None, Some(&fake_exe)).unwrap();
        assert_eq!(s3.root, installed);
        assert!(s3.find("logic").unwrap().src.contains("installed"));

        // 4. Working-directory cwd/lib used when no installed sibling exists.
        let bare_exe = base.join("bare/bin/heather");
        let s4 = resolve_and_load(&cwd, None, None, Some(&bare_exe)).unwrap();
        assert_eq!(s4.root, cwd_lib);
        assert!(s4.find("logic").unwrap().src.contains("cwd"));

        // 5. Missing everywhere (including unrelated cwd/lib without sentinels) errors cleanly.
        let empty_cwd = base.join("empty");
        std::fs::create_dir_all(empty_cwd.join("lib")).unwrap();
        let err = resolve_and_load(&empty_cwd, None, None, Some(&bare_exe)).err().unwrap();
        assert!(err.contains("native support library not found"), "{err}");
        assert!(err.contains("--support-dir"), "{err}");
        assert!(err.contains("HEATHER_LIB_DIR"), "{err}");

        // 6. Explicit --support-dir pointing to a partial corpus fails loudly instead of falling through.
        let partial = base.join("partial-lib");
        write_stub_corpus(&partial, "partial");
        std::fs::remove_file(partial.join("native/function_ir/function_ir_compile.hthr")).unwrap();
        let err = resolve_and_load(&cwd, Some(&partial), Some(&env_lib), Some(&fake_exe)).err().unwrap();
        assert!(err.contains("--support-dir"), "{err}");
        assert!(err.contains("function_ir_compile.hthr"), "{err}");

        std::fs::remove_dir_all(&base).unwrap();
    }
}
