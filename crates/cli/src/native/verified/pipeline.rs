//! Search on the translation, then certify the chosen program independently
//! of search. Completion and source agreement still use the translation.
//! Everything from placement onwards uses the checked output literal.

use super::{Explain, Reading, shared, spelled_text};
use crate::native::{plans, replay, routine};

pub(super) const IMPORTS: &str = "import bytes_level_pipeline;
import bytes_level_views::{routines_allocate};
import bytes_level_agree::{Live, ViewTable};
import bytes_level_replay::{Edit, RoutinePlan};
import bytes_level_guards;
import bytes_level_polarity;
";

pub(super) struct Candidate {
    pub definitions: String,
    pub proof: String,
    pub placement: (Vec<String>, Vec<usize>, Vec<u64>),
}

// A plan may be semantically sound but unsuitable for the available
// register placements. Decline it before committing to emission. Malformed
// probe output and failures of the selected certificate are hard errors.
pub(super) fn propose(fork: &mut Reading, probe: &str, p: &str, imports: &str, translated: &str, m: usize,
    explain: Explain, out: &mut dyn std::io::Write)
    -> Result<Option<Candidate>, String> {
    let module = format!("{probe}_pipeline");
    let stages = replay::probe();
    fork.define(&module, &format!("{imports}{IMPORTS}import {probe};
import bytes_level_shared_plan;
import bytes_level_staged;
import bytes_level_frame;
import nat_map::{{shared}};
{translated}
fn oc_merge() → Bool {{ True }}
fn oc_pack(xs, rest: List<Nat>) → List<Nat> {{ Cons(xs.len(), xs ++ rest) }}
{stages}
fn {p}_pipeline() → List<Nat> {{
    let src = Some({p}_translated());
    let edits = owned_plans(src, True);
    match placed_replayed(src, True, edits) {{
        None => [],
        Some(q) => match q.valid() && calls_descend(q.routines) && !q.allocates() {{
            False => [],
            True => match planned_placement(q) {{
                Nil => [],
                Cons(head, tail) => {{
                    let ps = plans_numbers(edits);
                    let rows = oc_routines_of(q.routines);
                    let rp = oc_replay_pack(src, edits);
                    oc_pack(ps, oc_pack(rows, oc_pack(rp.inputs, oc_pack(rp.preps, oc_pack(rp.mids,
                        oc_pack(rp.post1s, oc_pack(rp.post2s, oc_pack(rp.post2_starts, oc_pack(rp.post_as,
                            oc_pack(rp.steps, Cons(head, tail)))))))))))
                }},
            }},
        }},
    }}
}}
"));
    let raw = fork.read(&format!("{module}::{p}_pipeline"))?;
    if raw.is_empty() { return Ok(None); }
    fn take(raw: &[u64]) -> Result<(&[u64], &[u64]), String> {
        let bad = "malformed optimizer proposal";
        let (&n, rest) = raw.split_first().ok_or(bad)?;
        rest.split_at_checked(usize::try_from(n).map_err(|_| bad)?).ok_or_else(|| bad.into())
    }
    let (edits, rest) = take(&raw)?;
    let (rows, mut rest) = take(rest)?;
    let mut next = || {
        let (xs, tail) = take(rest)?;
        rest = tail;
        Ok::<_, String>(xs)
    };
    let stages = replay::ReplayData {
        inputs: replay::replay_inputs(next()?, m)?,
        preps: replay::replay_inputs(next()?, m)?,
        mids: replay::replay_inputs(next()?, m)?,
        post1s: replay::replay_inputs(next()?, m)?,
        post2s: replay::replay_inputs(next()?, m)?,
        post2_starts: next()?.to_vec(),
        post_chains: replay::post_chains(next()?, m)?,
        replay_steps: replay::replay_steps(next()?, m)?,
    };
    let plans = plans::plans_literal(edits)?;
    let rows = routine::read_lists(rows, "optimized routines", routine::routine)?;
    if plans.len() != m || rows.len() != m { return Err("optimizer changed the number of routines".into()); }
    let placement = shared::placement(rest, m)?;
    let mut definitions = String::new();
    let mut names = Vec::new();
    for (k, (params, body, results)) in rows.iter().enumerate() {
        let name = format!("{p}_optimized_{k}()");
        definitions.push_str(&format!("fn {name} → Routine {{ Routine({params}, {}, {results}) }}\n", body.literal()));
        names.push(name);
    }
    definitions.push_str(&format!("fn {p}_backend() → Program {{ Program([{}]) }}\n", names.join(", ")));
    let stage = format!("{p}_bytes");
    let mut proof = String::new();
    replay::emit_hoisted_plans(&mut proof, &stage, &plans, &stages.replay_steps)?;
    // Read the exact plans about to enter the certificate. Search is not
    // rerun for the report, and the proof never imports the reporter.
    if explain != Explain::No {
        let report = format!("{module}_report");
        let detail = if explain == Explain::All { "True" } else { "False" };
        fork.define(&report, &format!("{imports}{IMPORTS}import {module};
import bytes_level_explain;
{proof}
fn {p}_report() → List<Nat> {{
    bytes_level_explain::explanation(Some({p}_translated()), {stage}_plans(), {detail})
}}
"));
        let words = fork.read(&format!("{report}::{p}_report"))?;
        let text = spelled_text(&words).ok_or("bytes-level explanation did not read back")?;
        write!(out, "bytes-level optimization\n{text}").map_err(|e| e.to_string())?;
    }
    proof.push_str(&format!("
fn {stage}_merge() → Bool {{ True }}
fn {stage}_rules() → bytes_level_staged::StagedRules() {{ owned_rules() }}
fn {stage}_patches() → bytes_level_staged::StagedWordPasses() {{ bytes_level_staged::staged_word_passes() }}
fn {p}_edits() → List<RoutinePlan> {{ {stage}_plans() }}
"));
    let (prep, mid) = stages.literals(&mut proof, &stage);
    // Give each routine its own conversion budget, as in the owned
    // certificate. The suffix proof checks order and exact plan coverage.
    let src = format!("{p}_translated().routines");
    let dst = format!("{p}_backend().routines");
    let mut tail = "refl".to_string();
    let mut plain = "refl".to_string();
    for k in (0..m).rev() {
        let input = format!("{src}.at_below({k}, trivial)");
        let plan = format!("{stage}_plan_{k}()");
        let out = &names[k];
        let step = if stages.inputs[k].is_some() {
            proof.push_str(&format!("fn {stage}_r{k}() → Routine {{ {out} }}\n"));
            stages.prove(&mut proof, &stage, k, &plan, true, Some((&prep, &mid)))?;
            proof.push_str(&format!("theorem {stage}_input_eq_{k}(): owned_merged({input}) = {stage}_input_{k}() {{ refl }}\n"));
            format!("rewrite({stage}_input_eq_{k}(), {stage}_replay_{k}())")
        } else { "refl".into() };
        // Certify allocation freedom at the same granularity as replay.
        // Reducing all translated bodies in one conversion exhausts fuel
        // on large span programs.
        proof.push_str(&format!("
theorem {stage}_noalloc_{k}(): routines_allocate({src}.drop({k})) = False {{
    routines_allocate_cons_false({input}, {src}.drop({next}), refl, {plain})
}}

theorem {p}_replay_{k}(): replay_words(owned_merged({input}), True, {plan}) = Some({out}) {{ {step} }}

theorem {p}_replay_rows_{k}(): ReplayedRows(True, {src}.drop({k}), {p}_edits().drop({k}), {dst}.drop({k})) {{
    replay_rows_cons(True, {input}, {src}.drop({next}), {plan}, {p}_edits().drop({next}),
        {out}, {dst}.drop({next}), {p}_replay_{k}(), {tail})
}}
", next = k + 1));
        tail = format!("{p}_replay_rows_{k}()");
        plain = format!("{stage}_noalloc_{k}()");
    }
    proof.push_str(&format!("
theorem {p}_replayed(): placed_replayed(Some({p}_translated()), True, {p}_edits()) = Some({p}_backend()) {{
    placed_replayed_of_rows(Some({p}_translated()), True, {src}, {p}_edits(), {dst}, refl, {plain}, {tail})
}}
"));
    Ok(Some(Candidate { definitions, proof, placement }))
}

pub(super) fn completion(p: &str, optimized: bool) -> String {
    let code = format!("{p}_code(), {p}_rooms(), {p}_word_tracks<M>()");
    let proof = if optimized {
        format!("{p}_translated().placed_completion<M>({p}_backend(),\n        placed_replayed_runs_below({p}_translated(), True, {p}_edits(), {p}_backend(), {p}_replayed()), {code})")
    } else { format!("{p}_translated().direct_completion<M>({code})") };
    format!("
theorem {p}_completed_tracks<M>(): {p}_translated().PlacedCompletion<M>({p}_code(), {p}_rooms()) {{
    {proof}
}}
")
}
