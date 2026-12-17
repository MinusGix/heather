//! Translated word and slice programs use the same Routine::emit and Program::lower
//! as compile-owned. The shared planner proposes a frame and placement.
//! The kernel checks the placement and the selected completion proof.

use super::{Reading, Shape, arguments, typed_enums, words_enums};

pub(super) const IMPORTS: &str = "import bytes_level_completion;
import bytes_level_from_function_ir_entry;
import function_ir_operation;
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
pub(super) enum ProofKind { Dag, Counted, Spans, Indirect { counted: bool }, Levels }

/// Select by the translated instructions, before emitting any routine.
/// Once selected, a failed emission or proof is a hard error.
pub(super) fn select(fork: &mut Reading, probe: &str, p: &str, program: &Shape) -> Result<ProofKind, String> {
    if program.leveled {
        super::levels::check(fork, probe, p)?;
        return Ok(ProofKind::Levels);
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
        [1] if program.sret.is_some() => Ok(ProofKind::Indirect { counted: false }),
        [2] if program.sret.is_some() => Ok(ProofKind::Indirect { counted: true }),
        [1] => Ok(ProofKind::Dag),
        [2] => Ok(ProofKind::Counted),
        [0] => Err("the verified lowering refused this program: unable to prove completion of its translated word entry".into()),
        _ => Err("malformed word-program selection".into()),
    }
}

pub(super) fn translated(p: &str, stem: &str) -> String {
    format!("
fn {p}_translated() → Program {{ translate_program({stem}_program()).unwrap_or(Program([])) }}
")
}

pub(super) fn emit(p: &str, m: usize, prog: &str, k: usize, places: &str, names: u64) -> String {
    format!("(match {p}_backend().routines.nth({k}) as λ _ => Option<Emitted> {{
        None => None, Some(r) => r.emit({prog}, {k}, {m}, {places}, {names})
    }})")
}

pub(super) fn lowering(p: &str, stem: &str, after: &[(usize, usize, u64)], proof_kind: ProofKind, optimized: bool) -> String {
    // Each proof checks one emission and its frame. Name the already
    // proved tail so the next statement need not reduce it again.
    let m = after.len();
    let (predicate, table, step, cost) = if proof_kind == ProofKind::Levels {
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
theorem {p}_placed_{k}(): {predicate}({p}_{table}(), {p}_code(), {m}, {p}_backend().routines.drop({k}),
    {prog}, {k}, {ps}, {labels}) {{
    {step}({p}_{table}(), {p}_code(), {m}, {p}_backend().routines.at_below({k}, trivial), {p}_backend().routines.drop({next}),
        {prog}, {k}, {ps}, {labels}, {p}_code_{k}(), {p}_rest_{k}(), {names}, {p}_emits_{k}(), {cost}, {more})
}}
", next = k + 1));
        more = format!("{p}_placed_{k}()");
    }
    if proof_kind == ProofKind::Levels {
        return super::levels::lowering(p, m, &steps, &more);
    }
    let (checked, valid, plain, descending) = if proof_kind == ProofKind::Spans {
        let (prefix, checked) = if optimized {
            let name = format!("{p}_backend");
            let proof = super::translation::checked_rows(&name, &format!("{name}()"), "(λ _ => False)", m, |k| format!("{p}_optimized_{k}()"));
            (name, proof)
        } else { (p.to_string(), String::new()) };
        (checked, format!("{prefix}_rows_checked_0().valid"), format!("{prefix}_rows_checked_0().plain"), format!("{prefix}_rows_checked_0().descending"))
    } else if let ProofKind::Indirect { counted } = proof_kind {
        (super::indirect::checked(p, m - 2, counted), "refl".into(), "refl".into(), "refl".into())
    } else {
        (format!("
theorem {p}_translation(): translate_program({stem}_program()) = Some({p}_translated()) {{ refl }}

theorem {p}_fits(): program_fits({stem}_program(), program_counts({stem}_program())) = True {{ refl }}
"), "refl".into(), "refl".into(), "refl".into())
    };
    format!("{checked}{steps}
theorem {p}_placed(): {p}_backend().Placed({p}_placement(), {p}_code(), {p}_rooms()) {{
    ⟨{valid}, ⟨{plain}, ⟨eq_true_of_is_true({p}_code().laid_out(), {p}_laid()),
        placed_start({p}_backend(), {p}_placement(), {p}_code(), {p}_rooms(), {m}, refl, {more})⟩⟩⟩
}}

theorem {p}_lowers(): {p}_backend().lower({p}_placement()) = Some({p}_code()) {{
    {p}_backend().lower_descending_placed({p}_placement(), {p}_code(), {p}_rooms(), {p}_placed(), {descending})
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
        {p}_code(), {p}_rooms(), {p}_completed_tracks<M>(), machine, {fuel}, {f}, trivial, trivial, refl,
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

// Ask the shared planner why it found no row, or the shared emitter
// why it rejected the exact placement we passed it. FunctionIR only
// supplies the source-order dump, never a second proposed placement.
pub(super) fn explain_refusal(fork: &mut Reading, module: &str, imports: &str, p: &str, source: &str, placement: Option<&str>) -> String {
    let (stage, why) = match placement {
        None => ("plan", "plan_refusal()".to_string()),
        Some(ps) => ("lower", format!("refusal({ps})")),
    };
    let text = format!("{imports}
import function_ir_refusal;
import bytes_level_refusal;
import utf8;
fn {p}_reason() → List<Nat> {{ bytes_numbers(utf8::encode({p}_backend().{why})) }}
fn {p}_nodes() → List<Nat> {{ {source}.shown_bytes() }}
");
    if fork.define_now(module, &text).is_err() { return String::new(); }
    let mut said = |item: &str| fork.read(&format!("{module}::{p}_{item}")).ok()
        .map(|raw| String::from_utf8_lossy(&raw.iter().map(|&b| b as u8).collect::<Vec<_>>()).into_owned());
    let mut detail = String::new();
    if let Some(s) = said("reason") { detail.push_str(&format!("\nProgram::{stage}: {s}")); }
    if let Some(s) = said("nodes") { detail.push_str(&format!("\n  the function's nodes, values by their ids: {s}")); }
    detail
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
fn {p}_plan() → List<Nat> {{ planned_placement({p}_backend()) }}
fn {p}_failure() → List<Nat> {{ {p}_backend().plan_fail() }}
"));
    let raw = fork.read(&format!("{module}::{p}_plan"))?;
    if raw.is_empty() {
        // Report the failing row and node from the actual guarded plan.
        // Keep the source-order dump for context.
        let mut diagnostic = String::from("the verified lowering refused this program during register planning");
        let failed = fork.read(&format!("{module}::{p}_failure"))?;
        if let [k] = failed.as_slice() {
            diagnostic.push_str(&format!(": its function {k} of {count}, callees first"));
            diagnostic.push_str(&explain_refusal(fork, &format!("{probe}_planning_refusal"), &format!("{imports}import {probe};\nimport {module};"),
                p, &format!("{stem}_fn{k}()"), None));
        }
        return Err(diagnostic);
    }
    placement(&raw, count)
}

pub(crate) fn placement(raw: &[u64], count: usize) -> Result<(Vec<String>, Vec<usize>, Vec<u64>), String> {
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

// Both proofs check the actual translation and placement. The compact
// specialization additionally checks each width row in source order.
pub(super) fn scalar_lowering(p: &str, m: usize, spans: bool, compact: bool) -> String {
    if !compact {
        return format!("
theorem {p}_word_tracks<M>(): {p}_backend().PlacedTracks<M>({p}_code(), {p}_rooms()) {{
    {p}_backend().placed_scalar_tracks<M>({p}_placement(), {p}_code(), {p}_rooms(), {p}_placed())
}}
");
    }
    let mut proof = String::new();
    let mut more = "refl".to_string();
    for k in (0..m).rev() {
        let row = if spans { format!("{p}_row{k}()") }
            else { format!("{p}_backend().routines.at_below({k}, trivial)") };
        proof.push_str(&format!("
theorem {p}_widths_{k}(): Program({p}_backend().routines.drop({k})).explicit_widths() = True {{
    width_cons({row}, {p}_backend().routines.drop({next}), refl, {more})
}}
", next = k + 1));
        more = format!("{p}_widths_{k}()");
    }
    proof.push_str(&format!("
fn {p}_words() → WordProgram {{ WordProgram({p}_backend(), {more}) }}

theorem {p}_word_tracks<M>(): {p}_words().PlacedTracks<M>({p}_code(), {p}_rooms()) {{
    {p}_words().placed_tracks<M>({p}_placement(), {p}_code(), {p}_rooms(), {p}_placed())
}}
"));
    proof
}

#[test]
fn mixed_certificate_uses_the_resolved_translation() {
    let proof = scalar_lowering("sample", 2, false, false);
    assert!(proof.contains("sample_backend().PlacedTracks<M>(sample_code(), sample_rooms())"));
    assert!(proof.contains("sample_backend().placed_scalar_tracks<M>(sample_placement(), sample_code(), sample_rooms(), sample_placed())"));
    assert!(!proof.contains("WordProgram"));
    assert!(!proof.contains("width_cons("));
}
