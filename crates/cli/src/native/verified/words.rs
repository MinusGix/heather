//! Straight-line word programs use the same Routine::emit and Program::lower
//! as compile-owned. Function::plan is just a proposal for the placement.
//! Neither the choice of backend nor the extracted placement is trusted.

use super::{Reading, Shape, arguments, binders, curried, typed};

pub(super) const IMPORTS: &str = "import bytes_level_from_function_ir_entry;
import bytes_level_from_function_ir_export;
import bytes_level_from_function_ir;
import bytes_level_from_function_ir_fits;
import bytes_level_placed;
import bytes_level_routines;
import bytes_level::{Program};
import linux_world;
";

/// Select by the translated instructions, before emitting any routine.
/// Once selected, a failed emission or proof is a hard error.
pub(super) fn select(fork: &mut Reading, probe: &str, p: &str, program: &Shape) -> Result<bool, String> {
    if program.lent.is_some() || program.rest.is_some() || program.sret.is_some() || program.optimize ||
        program.leveled || program.flat || !program.entries.is_empty() || !program.enums.is_empty() {
        return Ok(false);
    }
    let module = format!("{probe}_selection");
    fork.define(&module, &format!("import {probe};
import bytes_level_from_function_ir_entry;
import bool;
import list;
import nat;
fn {p}_candidate() → List<Nat> {{ match word_candidate({p}_program()) {{ True => [1], False => [0] }} }}
"));
    match fork.read(&format!("{module}::{p}_candidate"))?.as_slice() {
        [1] => Ok(true),
        [0] => Ok(false),
        _ => Err("malformed word-program selection".into()),
    }
}

pub(super) fn translated(p: &str) -> String {
    format!("
fn {p}_translated() → Program {{ translate_program({p}_program()).unwrap_or(Program([])) }}
")
}

pub(super) fn emit(p: &str, m: usize, prog: &str, k: usize, places: &str, names: u64) -> String {
    format!("(match {p}_translated().routines.nth({k}) as λ _ => Option<Emitted> {{
        None => None, Some(r) => r.emit({prog}, {k}, {m}, {places}, {names})
    }})")
}

pub(super) fn lowering(p: &str, m: usize) -> String {
    // A comparison per emitted frame. The last equality pins the end of
    // the placement walk to the literal used for layout and assembly.
    let frames = format!("{}refl{}", "⟨trivial, ".repeat(m), "⟩".repeat(m));
    format!("
theorem {p}_translation(): translate_program({p}_program()) = Some({p}_translated()) {{ refl }}

theorem {p}_fits(): program_fits({p}_program(), program_counts({p}_program())) = True {{ refl }}

theorem {p}_lowers(): {p}_translated().lower({p}_placement()) = Some({p}_code()) {{ refl }}

theorem {p}_placed(): {p}_translated().Placed({p}_placement(), {p}_code(), {p}_rooms()) {{
    ⟨refl, ⟨refl, ⟨eq_true_of_is_true({p}_code().laid_out(), {p}_laid()), {frames}⟩⟩⟩
}}
")
}

pub(super) fn returns(p: &str, program: &Shape, room: u64) -> String {
    let params = arguments(program.params);
    let args = params.join(", ");
    let typed = typed(&params);
    let comma = if params.is_empty() { "" } else { ", " };
    let f = program.root;
    let call = &program.answer;
    // Calls strictly descend in function number. The kernel checks that
    // this fuel actually suffices on symbolic arguments and every world.
    let fuel = f + 1;
    format!("
// Termination, one returned word and an unchanged heap and I/O world.
theorem {p}_completes({typed}{comma}io: Io): WordComplete({p}_translated(), {fuel}, {f}, [{args}], io) {{ refl }}

// The assembled program returns the source result and preserves the
// callee-saved registers and all memory above its own frame.
theorem {p}_returns<M>(machine: Machine<M>{comma}{typed}): {p}_code().Computes(machine, {f}, {room}, [{args}], {call}) {{
    placed_word_computes<M>({p}_program(), {p}_translated(), {p}_translation(), {p}_fits(), trivial,
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, {fuel}, {f}, trivial, trivial, refl,
        [{args}], {call}, {p}_agrees({args}), λ io => {p}_completes({args}{comma}io))
}}

theorem {p}_implements<M>(machine: Machine<M>): {p}_code().Implements(machine, {f}, {room}, {arity}, {spec}) {{
    {binders}{p}_returns<M>(machine{comma}{args})
}}
", arity = params.len(), spec = curried(call, &params), binders = binders(&params))
}
