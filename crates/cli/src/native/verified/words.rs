//! Translated word and slice programs use the same Routine::emit and Program::lower
//! as compile-owned. The shared planner proposes a frame and placement.
//! Neither the choice of backend nor the extracted placement is trusted.

use super::{Reading, Shape, arguments, binders, curried, typed};

pub(super) const IMPORTS: &str = "import bytes_level_from_function_ir_entry;
import bytes_level_from_function_ir_export;
import bytes_level_from_function_ir;
import bytes_level_from_function_ir_fits;
import bytes_level_placed;
import bytes_level_placed_staged;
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

pub(super) fn translated(p: &str, stem: &str) -> String {
    format!("
fn {p}_translated() → Program {{ translate_program({stem}_program()).unwrap_or(Program([])) }}
")
}

pub(super) fn emit(p: &str, m: usize, prog: &str, k: usize, places: &str, names: u64) -> String {
    format!("(match {p}_translated().routines.nth({k}) as λ _ => Option<Emitted> {{
        None => None, Some(r) => r.emit({prog}, {k}, {m}, {places}, {names})
    }})")
}

pub(super) fn lowering(p: &str, stem: &str, after: &[(usize, usize, u64)]) -> String {
    // Each proof checks one emission and its frame. Name the already
    // proved tail so the next statement need not reduce it again.
    let m = after.len();
    let mut more = "refl".to_string();
    let mut steps = String::new();
    for (k, &(_, _, names)) in after.iter().enumerate().rev() {
        let (prog, ps, labels) = if k == 0 {
            ("Start".to_string(), format!("{p}_placement()"), m as u64)
        } else {
            (format!("{p}_code_{}()", k - 1), format!("{p}_rest_{}()", k - 1), after[k - 1].2)
        };
        steps.push_str(&format!("
theorem {p}_placed_{k}(): PlacedFor({p}_rooms(), {p}_code(), {m}, {p}_translated().routines.drop({k}),
    {prog}, {k}, {ps}, {labels}) {{
    placed_step_as({p}_rooms(), {p}_code(), {m}, {p}_translated().routines.at_below({k}, trivial), {p}_translated().routines.drop({next}),
        {prog}, {k}, {ps}, {labels}, {p}_code_{k}(), {p}_rest_{k}(), {names}, {p}_emits_{k}(), trivial, {more})
}}
", next = k + 1));
        more = format!("{p}_placed_{k}()");
    }
    format!("
theorem {p}_translation(): translate_program({stem}_program()) = Some({p}_translated()) {{ refl }}

theorem {p}_fits(): program_fits({stem}_program(), program_counts({stem}_program())) = True {{ refl }}
{steps}
theorem {p}_placed(): {p}_translated().Placed({p}_placement(), {p}_code(), {p}_rooms()) {{
    ⟨refl, ⟨refl, ⟨eq_true_of_is_true({p}_code().laid_out(), {p}_laid()), {more}⟩⟩⟩
}}

theorem {p}_lowers(): {p}_translated().lower({p}_placement()) = Some({p}_code()) {{
    {p}_translated().lower_placed({p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), refl, refl)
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

// Each routine contributes one checked room and one length-prefixed
// row of tagged places. This is the same place encoding as compile-owned.
// Jump relaxation happens after reading the row, before certification.
pub(super) fn plan(fork: &mut Reading, probe: &str, p: &str, imports: &str, translated: &str, count: usize)
    -> Result<(Vec<String>, Vec<usize>, Vec<u64>), String> {
    let module = format!("{probe}_plan");
    fork.define(&module, &format!("{imports}import {probe};
import bytes_level_shared_plan;
{translated}
fn {p}_plan() → List<Nat> {{ planned_placement({p}_translated()) }}
"));
    let raw = fork.read(&format!("{module}::{p}_plan"))?;
    if raw.is_empty() { return Err("the shared planner refused the translated routines".into()); }
    let malformed = "the shared planner returned a malformed frame or placement row";
    let (rooms, mut rows) = raw.split_at_checked(count).ok_or(malformed)?;
    let mut starts = Vec::with_capacity(count);
    let mut placement = Vec::new();
    for _ in 0..count {
        let (&len, tail) = rows.split_first().ok_or(malformed)?;
        let (row, rest) = tail.split_at_checked(usize::try_from(len).map_err(|_| malformed)?).ok_or(malformed)?;
        starts.push(placement.len());
        placement.extend(super::places_literal(row)?);
        rows = rest;
    }
    if !rows.is_empty() { return Err(malformed.into()); }
    Ok((placement, starts, rooms.to_vec()))
}
