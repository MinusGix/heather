//! Split a long translated routine at the same body boundaries as the
//! owned compiler. Relaxation may have inserted short labels, so take
//! the trace at the final placement, including its entire suffix.

use std::collections::BTreeSet;

use super::Reading;
use crate::native::routine::{self, Parts};

pub(super) struct Stages {
    pub suffixes: String,
    pub parts: Vec<Option<Parts>>,
}

const IMPORTS: &str = "import bytes_level_staged;
import bytes_level_scope;
import bytes_level_scope_staged;
import bytes_level_incoming_entry;
import bytes_level_frame;
import bytes_level_lower;
import function_ir_operation;
";

// Routine::staged_parts measures body instructions. Very short emitted
// code can be checked directly without reading a second trace.
const DIRECT_ITEMS: usize = 64;

#[allow(clippy::too_many_arguments)]
pub(super) fn propose(fork: &mut Reading, probe: &str, p: &str, imports: &str, table: &str,
    after: &[(usize, usize, u64)], placement: &[String], cuts: &mut BTreeSet<usize>) -> Result<Stages, String> {
    let m = after.len();
    let mut parts = Vec::with_capacity(m);
    let mut lengths = BTreeSet::from([placement.len()]);
    let (mut start, mut left, mut names) = (0, placement.len(), m as u64);
    for (k, &(end, rest, next)) in after.iter().enumerate() {
        lengths.insert(rest);
        let part = if end - start <= DIRECT_ITEMS {
            None
        } else {
            let module = format!("{probe}_stage_{k}");
            let places = placement[placement.len() - left..].join(", ");
            fork.define(&module, &format!("{imports}{IMPORTS}import {probe};
import {table};
fn {p}_stages() → List<Nat> {{
    let r = {p}_proposed_{k}();
    let trace = r.staged_parts(CallGuards::none(), {m}, {k}, [{places}], {names}, {limit});
    Cons(trace.len(), trace)
}}
", limit = routine::PART));
            let raw = fork.read(&format!("{module}::{p}_stages"))?;
            routine::parts(&raw, 1)?.pop().flatten()
        };
        if let Some(row) = &part {
            let mut states = Vec::new();
            routine::stage_states(&row.stage, &mut states);
            for state in states {
                if state.items > end - start || state.rest > left || state.rest < rest {
                    return Err(format!("routine {k} has a staged emission outside its code or placement"));
                }
                lengths.insert(state.rest);
                cuts.insert(start + state.items);
            }
        }
        parts.push(part);
        (start, left, names) = (end, rest, next);
    }
    let mut suffixes = String::new();
    routine::placement_suffixes(&mut suffixes, p, placement, &lengths);
    Ok(Stages { suffixes, parts })
}

pub(super) fn imports(stages: &Stages) -> &'static str {
    if stages.parts.iter().any(Option::is_some) { IMPORTS } else { "" }
}

pub(super) fn proof(text: &mut String, p: &str, k: usize, after: &[(usize, usize, u64)],
    before: &(String, String, u64), parts: &Parts) -> Result<String, String> {
    let (prog, ps, names) = before;
    let bound = after.len();
    let last = after[k].2;
    let start = if k == 0 { 0 } else { after[k - 1].0 };
    let at = |n: usize| if n == 0 { "Start".to_string() } else { format!("{p}_at_{n}()") };
    let pl = |n: usize| format!("{p}_pl_{n}()");
    let (whole, defs) = routine::define_body(bound, p, k, &parts.whole, Some(&parts.stage));
    let (body, _) = routine::children(&defs, &whole)?;
    let out = format!("Emitted({p}_code_{k}(), File::empty(), {p}_rest_{k}(), {last})");
    let (steps, proof) = routine::parts_text(p, k, parts, &whole, "CallGuards::none()", false,
        prog, start, &at, &pl, ps, *names, bound, &out)?;
    text.push_str(&format!("
{defs}
fn {p}_r{k}() → bytes_level::Routine {{
    let row = {p}_translated().routines.at_below({k}, trivial);
    bytes_level::Routine(row.parameters, {body}(), row.results)
}}
theorem {p}_routine_{k}(): {p}_translated().routines.nth({k}) = Some({p}_r{k}()) {{ refl }}
{steps}
theorem {p}_emission_{k}(): {p}_r{k}().emit({prog}, {k}, {bound}, {ps}, {names}) = Some({out}) {{
    {proof}
}}
"));
    Ok(format!("staged_emits({p}_translated(), {k}, {p}_r{k}(), {p}_routine_{k}(),
        {prog}, {bound}, {ps}, {names}, {p}_code_{k}(), {p}_rest_{k}(), {last}, {p}_emission_{k}())"))
}
