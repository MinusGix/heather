//! Translated word and slice programs use the same Routine::emit and Program::lower
//! as compile-owned. The shared planner proposes a frame and placement.
//! Neither the choice of backend nor the extracted placement is trusted.

use super::{Reading, Shape, arguments, typed_enums, words_enums};

pub(super) const IMPORTS: &str = "import bytes_level_from_function_ir_entry;
import bytes_level_from_function_ir_export;
import bytes_level_word_complete;
import bytes_level_from_function_ir;
import bytes_level_from_function_ir_fits;
import bytes_level_placed;
import bytes_level_placed_staged;
import bytes_level_descending;
import bytes_level_routines;
import bytes_level::{Program, Routine, Typed, ValueKind, program_signatures};
import linux_world;
";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Backend { Legacy, Dag, Counted, Spans, Indirect { counted: bool }, Levels }

/// Select by the translated instructions, before emitting any routine.
/// Once selected, a failed emission or proof is a hard error.
pub(super) fn select(fork: &mut Reading, probe: &str, p: &str, program: &Shape) -> Result<Backend, String> {
    if (program.lent.is_some() && program.sret.is_none()) || program.optimize {
        return Ok(Backend::Legacy);
    }
    if program.leveled {
        return Ok(if super::levels::selected(fork, probe, p)? { Backend::Levels } else { Backend::Legacy });
    }
    let module = format!("{probe}_selection");
    // A fixed-size return slot has no public length word. In this case
    // check only the pure callee table and append the checked adapter.
    let (callee, entry, count) = if let Some((more, _)) = &program.sret {
        (format!("{p}_first_{}()", program.root - 1), program.root - 1, more + 1)
    } else {
        (format!("{p}_program()"), program.root, if program.rest.is_some() { 2 } else { 1 })
    };
    let fallback = format!("match guarded_results_candidate({callee}, {entry}, {}, {count}) {{ True => [2], False => [0] }}", program.arity);
    fork.define(&module, &format!("import {probe};
import bytes_level_word_complete;
import bytes_level_shared_candidate;
import bool;
import list;
import nat;
fn {p}_candidate() → List<Nat> {{ match word_dag_candidate({callee}) {{ True => [1], False => {fallback} }} }}
"));
    match fork.read(&format!("{module}::{p}_candidate"))?.as_slice() {
        [1] if program.sret.is_some() => Ok(Backend::Indirect { counted: false }),
        [2] if program.sret.is_some() => Ok(Backend::Indirect { counted: true }),
        [1] => Ok(Backend::Dag),
        [2] => Ok(Backend::Counted),
        [0] => Ok(Backend::Legacy),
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

pub(super) fn lowering(p: &str, stem: &str, after: &[(usize, usize, u64)], backend: Backend) -> String {
    // Each proof checks one emission and its frame. Name the already
    // proved tail so the next statement need not reduce it again.
    let m = after.len();
    let (predicate, table, step, cost) = if backend == Backend::Levels {
        ("LevelCode", "frames", "level_step_as", "refl")
    } else { ("PlacedFor", "rooms", "placed_step_as", "trivial") };
    let mut more = "refl".to_string();
    let mut steps = String::new();
    for (k, &(_, _, names)) in after.iter().enumerate().rev() {
        let (prog, ps, labels) = if k == 0 {
            ("Start".to_string(), format!("{p}_placement()"), m as u64)
        } else {
            (format!("{p}_code_{}()", k - 1), format!("{p}_rest_{}()", k - 1), after[k - 1].2)
        };
        steps.push_str(&format!("
theorem {p}_placed_{k}(): {predicate}({p}_{table}(), {p}_code(), {m}, {p}_translated().routines.drop({k}),
    {prog}, {k}, {ps}, {labels}) {{
    {step}({p}_{table}(), {p}_code(), {m}, {p}_translated().routines.at_below({k}, trivial), {p}_translated().routines.drop({next}),
        {prog}, {k}, {ps}, {labels}, {p}_code_{k}(), {p}_rest_{k}(), {names}, {p}_emits_{k}(), {cost}, {more})
}}
", next = k + 1));
        more = format!("{p}_placed_{k}()");
    }
    if backend == Backend::Levels {
        return super::levels::lowering(p, m, &steps, &more);
    }
    let (checked, valid, plain, descending) = if backend == Backend::Spans {
        (String::new(), format!("{p}_rows_checked_0().valid"), format!("{p}_rows_checked_0().plain"), format!("{p}_rows_checked_0().descending"))
    } else if let Backend::Indirect { counted } = backend {
        (super::indirect::checked(p, m - 2, counted), "refl".into(), "refl".into(), "refl".into())
    } else {
        (format!("
theorem {p}_translation(): translate_program({stem}_program()) = Some({p}_translated()) {{ refl }}

theorem {p}_fits(): program_fits({stem}_program(), program_counts({stem}_program())) = True {{ refl }}
"), "refl".into(), "refl".into(), "refl".into())
    };
    format!("{checked}{steps}
theorem {p}_placed(): {p}_translated().Placed({p}_placement(), {p}_code(), {p}_rooms()) {{
    ⟨{valid}, ⟨{plain}, ⟨eq_true_of_is_true({p}_code().laid_out(), {p}_laid()),
        placed_start({p}_translated(), {p}_placement(), {p}_code(), {p}_rooms(), {m}, refl, {more})⟩⟩⟩
}}

theorem {p}_lowers(): {p}_translated().lower({p}_placement()) = Some({p}_code()) {{
    {p}_translated().lower_descending_placed({p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), {descending})
}}
")
}

// Each exported label uses the checked prefix ending at its own row.
// Its caller and the remaining routines need not be evaluated.
fn completion(p: &str, f: usize, words: &str, counted: bool, dag: &str) -> (String, String) {
    let rows = f + 1;
    if counted {
        (format!("guard_fuel({rows})"),
            format!("guarded_word(counted_policy(), counted_policy_sound(), {p}_translated(), {f}, {words}, io, {p}_guarded_{rows}(), refl)"))
    } else {
        (rows.to_string(), format!("word_dag_complete({p}_translated(), {f}, {words}, io, {dag}, refl)"))
    }
}

fn word_proof(p: &str, f: usize, words: &str, call: &str, agrees: &str, fuel: &str, complete: &str) -> String {
    format!("    placed_word_computes<M>({p}_program(), {p}_translated(), {p}_translation(), {p}_fits(), trivial,
        {p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), machine, {fuel}, {f}, trivial, trivial, refl,
        {words}, {call}, {agrees}, λ io => {complete})")
}

pub(super) fn entry_proof(p: &str, entry: &super::Entry, args: &str, counted: bool) -> String {
    let words = format!("[{args}]");
    let (fuel, complete) = completion(p, entry.index, &words, counted, "refl");
    word_proof(p, entry.index, &words, &format!("{}({args})", entry.source),
        &format!("{}_native_agrees({args})", entry.symbol), &fuel, &complete)
}

pub(super) fn returns(p: &str, program: &Shape, room: u64, counted: bool) -> String {
    let params = arguments(program.params);
    let args = params.join(", ");
    let typed = typed_enums(&params, &program.enums, &program.table);
    let words = words_enums(&params, &program.enums, &program.table);
    let comma = if params.is_empty() { "" } else { ", " };
    let f = program.root;
    let call = &program.answer;
    let (fuel, complete) = completion(p, f, &words, counted, &format!("{p}_dag()"));
    let proof = word_proof(p, f, &words, call, &format!("{p}_agrees({args})"), &fuel, &format!("{p}_completes({args}{comma}io)"));
    let check = if counted { String::new() } else {
        format!("
// All paths use total word operations and call only earlier routines.
theorem {p}_dag(): word_dag({p}_translated()) = True {{ refl }}
")
    };
    format!("{check}
// Termination, one returned word and an unchanged heap and I/O world.
theorem {p}_completes({typed}{comma}io: Io): WordComplete({p}_translated(), {fuel}, {f}, {words}, io) {{
    {complete}
}}

// The assembled program returns the source result and preserves the
// callee-saved registers and all memory above its own frame.
theorem {p}_returns<M>(machine: Machine<M>{comma}{typed}): {p}_code().Computes(machine, {f}, {room}, {words}, {call}) {{
{proof}
}}
")
}

// Each routine contributes one checked room and one length-prefixed
// row of tagged places. This is the same place encoding as compile-owned.
// Jump relaxation happens after reading the row, before certification.
pub(super) fn plan(fork: &mut Reading, probe: &str, p: &str, stem: &str, imports: &str, translated: &str, count: usize)
    -> Result<(Vec<String>, Vec<usize>, Vec<u64>), String> {
    let module = format!("{probe}_plan");
    fork.define(&module, &format!("{imports}import {probe};
import bytes_level_shared_plan;
import bytes_level_plan;
{translated}
fn {p}_plan() → List<Nat> {{ planned_placement({p}_translated()) }}
fn {p}_failure() → List<Nat> {{ {p}_translated().plan_fail() }}
"));
    let raw = fork.read(&format!("{module}::{p}_plan"))?;
    if raw.is_empty() {
        // Identify the failed row using the actual guarded plan. The
        // FunctionIR report locates unsupported operations in source order.
        let mut diagnostic = String::from("the verified lowering refused this program during register planning");
        let failed = fork.read(&format!("{module}::{p}_failure"))?;
        if let [k] = failed.as_slice() {
            let why = format!("{probe}_planning_refusal");
            let text = format!("{imports}import {probe};
import {module};
import function_ir_refusal;
import bytes_level_refusal;
import utf8;
fn {p}_reason() → List<Nat> {{ bytes_numbers(utf8::encode({p}_translated().plan_refusal())) }}
fn {p}_location() → List<Nat> {{ {stem}_fn{k}().refusal_bytes({k}, {count}, program_counts({stem}_program()), program_room_planned({stem}_program())) }}
fn {p}_nodes() → List<Nat> {{ {stem}_fn{k}().shown_bytes() }}
");
            fork.define(&why, &text);
            let mut said = |item: &str| fork.read(&format!("{why}::{p}_{item}")).ok()
                .map(|raw| String::from_utf8_lossy(&raw.iter().map(|&b| b as u8).collect::<Vec<_>>()).into_owned());
            diagnostic.push_str(&format!(": its function {k} of {count}, callees first"));
            if let Some(s) = said("reason") { diagnostic.push_str(&format!("\nProgram::plan: {s}")); }
            if let Some(s) = said("location").filter(|s| !s.starts_with("nothing")) {
                diagnostic.push_str(&format!("\nFunctionIR placement: {s}"));
            }
            if let Some(s) = said("nodes") { diagnostic.push_str(&format!("\n  the function's nodes, values by their ids: {s}")); }
        }
        return Err(diagnostic);
    }
    placement(&raw, count)
}

pub(super) fn placement(raw: &[u64], count: usize) -> Result<(Vec<String>, Vec<usize>, Vec<u64>), String> {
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
