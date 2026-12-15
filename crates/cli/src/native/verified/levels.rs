//! Cyclic word programs use the shared emitter with a depth-indexed
//! stack proof. Source definedness supplies a call derivation down to
//! the last permitted level. The code contains one copy of each row.

use super::{Reading, Shape, arguments, shared, typed_enums, words_enums};

pub(super) const IMPORTS: &str = "import bytes_level_levels;
import bytes_level_levels_emit;
import bytes_level_levels_return;
import bytes_level_levels_entry;
";

pub(super) fn check(fork: &mut Reading, probe: &str, p: &str) -> Result<(), String> {
    let module = format!("{probe}_level_selection");
    fork.define(&module, &format!("import {probe};
import bytes_level_levels_plan;
import list;
import nat;
import bool;
fn {p}_level_candidate() → List<Nat> {{ match level_candidate({p}_program()) {{ True => [1], False => [0] }} }}
"));
    match fork.read(&format!("{module}::{p}_level_candidate"))?.as_slice() {
        [1] => Ok(()),
        [0] => Err("the verified lowering refused this program: unsupported recursive function body".into()),
        _ => Err("malformed recursive word-program selection".into()),
    }
}

pub(super) struct Proposal {
    pub frames: Vec<u64>,
    pub placement: Vec<String>,
    pub starts: Vec<usize>,
    pub rooms: Vec<u64>,
}

/// Use the very same unguarded planner for sizing and final emission.
/// Each frame and every room in this proposal must check independently.
pub(super) fn plan(fork: &mut Reading, probe: &str, p: &str, count: usize) -> Result<Proposal, String> {
    let module = format!("{probe}_level_plan");
    fork.define(&module, &format!("import {probe};
import bytes_level_levels_plan;
import list;
import nat;
fn {p}_proposal() → List<Nat> {{ level_proposal({p}_program()) }}
"));
    let raw = fork.read(&format!("{module}::{p}_proposal"))?;
    if raw.is_empty() { return Err("the shared planner refused the recursive program during register planning".into()); }
    let (frames, rest) = raw.split_at_checked(count).ok_or("the recursive planner returned an incomplete frame table")?;
    let (placement, starts, rooms) = shared::placement(rest, count)?;
    Ok(Proposal { frames: frames.to_vec(), placement, starts, rooms })
}

pub(super) fn lowering(p: &str, m: usize, steps: &str, more: &str) -> String {
    format!("{steps}
// Check each recursive row at its selected depth, including its calls
// into lower rows. The entry and every recursive call share one label.
theorem {p}_placed(): LevelPlaced({p}_program(), {p}_placement(), {p}_code(), {p}_frames(), {p}_rooms()) {{
    ⟨refl, ⟨eq_true_of_is_true({p}_code().laid_out(), {p}_laid()),
        level_start({p}_translated(), {p}_placement(), {p}_code(), {p}_frames(), {m}, refl, {more})⟩⟩
}}

theorem {p}_lowers(): {p}_translated().lower_plain({p}_placement()) = Some({p}_code()) {{
    level_lowers({p}_program(), {p}_placement(), {p}_code(), {p}_frames(), {p}_rooms(), {p}_placed(), refl)
}}
")
}

pub(super) fn returns(p: &str, program: &Shape, room: u64, premise: &str, witness: &str) -> String {
    let params = arguments(program.params);
    let typed = typed_enums(&params, &program.enums, &program.table);
    let words = words_enums(&params, &program.enums, &program.table);
    let comma = if params.is_empty() { "" } else { ", " };
    let f = program.root;
    let call = &program.answer;
    let args = format!("{}{comma}{witness}", params.join(", "));
    let defined = if program.within.is_some() { format!("{p}_defined({args})") } else { witness.to_string() };
    format!("
// The source depth premise gives the recursive call derivation. Every
// call receives its checked share of the caller's available stack.
theorem {p}_returns<M>(machine: Machine<M>{comma}{typed}, {premise}): {p}_code().Computes(machine, {f}, {room}, {words}, {call}) {{
    level_word_computes<M>({p}_program(), {p}_placement(), {p}_code(), {p}_frames(), {p}_rooms(), {p}_placed(),
        machine, {f}, {words}, {call}, {p}_evaluable(), trivial, refl, {defined}, {p}_agrees({args}))
}}
")
}
