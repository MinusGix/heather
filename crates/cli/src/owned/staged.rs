//! `compile-owned`'s certificate stated a piece at a time
//! (lib/native/bytes_level/bytes_level_staged.hthr), so no declaration
//! evaluates more than one piece of the lowering whatever the program's
//! size (issues/compile-owned-certificate-fuel.md):
//!
//! - the placed program as a literal, a routine a definition
//!   (`{p}_r{k}`), checked against placement once (`{p}_placed`);
//!   long routines also give the merged input (`{p}_input_{k}`) so
//!   one replay proof serves both the executable and specification schemas;
//! - each routine's emission at the literal code before it
//!   (`{p}_emits_{k}`), its body a `Seq` part at a time where the routine is
//!   long (`{p}_e{k}_s{i}`, `Body::emit_by_seq_of`), joined from the
//!   back (`emit_routines_cons_of`) into the whole emission (`{p}_emitted_0`);
//! - validity a routine at a time (`routines_valid_cons_of`);
//! - the code's layout by a label table checked a stretch at a time, and its
//!   bytes a piece at a time (`native::labels`, as `compile-x86` states its
//!   code);
//! - `Program::lower` and `Program::lower_started` from those
//!   (`Program::lower_plain_emitted`, `Program::lower_guarded_emitted`,
//!   `Program::lower_started_of_lower`).
//!
//! Every literal is the untrusted evaluator's reading (the probe's
//! `oc_routines`, `oc_emits`, `oc_parts`); a wrong one is a statement the
//! kernel refuses.

use std::collections::BTreeSet;
use crate::native::routine::{routine, read_lists, Parts, St, children, define_body,
    parts_text, stage_states};
pub(super) use crate::native::routine::{parts, PART};

use crate::native::{emission, labels, lowered::bv_literal, verified};

/// Items between the literal's cuts at most, so the label table's pass is
/// a stretch at a time (as `compile-x86` cuts it).
const STRETCH: usize = 32;

/// What the probe read of each routine's emission: its items (name, item
/// literal) and their lengths, its placement's rest's length after it, and
/// the label counter after it.
pub(super) struct Emit { pub items: Vec<(u64, String)>, pub lens: Vec<u64>, pub rest: usize, pub names: u64 }

use crate::native::plans::RoutinePlanLit;
use crate::native::replay::{ReplayData, emit_hoisted_plans};
pub(super) use crate::native::replay::{post_chains, replay_inputs, replay_steps};

/// A placed routine as literals, retaining the flattened parameter count
/// for the caller's stack room calculation.
pub(super) struct RoutineLit {
    params: String,
    body: String,
    results: String,
    arity: u64,
}

/// Everything the staged certificate states.
pub(super) struct Staging {
    pub routines: Vec<RoutineLit>,
    pub replay: ReplayData,
    pub emits: Vec<Emit>,
    pub parts: Vec<Option<Parts>>,
    pub cyclic: Option<Cyclic>,
    pub places: Vec<String>,
    pub plans: Vec<RoutinePlanLit>,
    pub callees: Vec<Vec<u64>>,
    /// Worst-case frames used by the process start and guard checks.
    pub frames: Vec<u64>,
    /// Selected frames before accounting for callees.
    pub actual: Vec<u64>,
}

/// A program with a cycle: its guards and room table as literals, and the
/// stop's two items after the routines.
pub(super) struct Cyclic { pub guards: Vec<Vec<u64>>, pub rooms: Vec<u64>, pub stop: Vec<(u64, String)>, pub stop_lens: Vec<u64> }

fn bad(what: &str) -> String { format!("the probe's {what} did not read back (a defect of `compile-owned`)") }

fn join(numbers: &[u64]) -> String { numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(", ") }

fn sim_add_new(mut set: Vec<u64>, more: &[u64]) -> Vec<u64> {
    for &x in more {
        if !set.contains(&x) { set.insert(0, x); }
    }
    set
}

fn sim_reach_round(callees: &[Vec<u64>], set: &[u64]) -> Vec<u64> {
    let mut acc = set.to_vec();
    for &g in set {
        if let Some(cs) = callees.get(g as usize) {
            acc = sim_add_new(acc, cs);
        }
    }
    acc
}

fn sim_rooms_round(routines: &[RoutineLit], frames: &[u64], callees: &[Vec<u64>], guards: &[Vec<u64>], prev: &[u64]) -> Vec<u64> {
    (0..frames.len()).map(|f| {
        let stop = callees[f].iter()
            .filter(|g| !guards[f].contains(g))
            .map(|&g| {
                // Match Body::stop_room and call_extra. Valid calls pass
                // exactly the callee's parameter count, including repeats.
                let arity = routines.get(g as usize).map_or(0, |r| r.arity);
                let extra = arity.min(super::image::MAX_WORDS as u64).saturating_sub(8);
                prev.get(g as usize).copied().unwrap_or(0).saturating_add(24 + 8 * extra)
            })
            .max().unwrap_or(0);
        frames[f].saturating_add(stop)
    }).collect()
}

// ---------------------------------------------------------------------------
// Reading the probe

pub(super) fn routines(numbers: &[u64]) -> Result<Vec<RoutineLit>, String> {
    read_lists(numbers, "routines", |ns| {
        let (params, b, results) = routine(ns)?;
        // The first counted list read by routine is the parameters.
        Ok(RoutineLit { params, body: b.literal(), results, arity: ns[0] })
    })
}

fn items(numbers: &[u64]) -> Result<Vec<(u64, String)>, String> {
    verified::read_items_with(numbers, &bv_literal)
}

/// Each routine's emission (`oc_emits`): its items' count, its rest's
/// length, the counter after it, its numbers' count, the lengths, the
/// numbers.
pub(super) fn emits(numbers: &[u64], routines: usize) -> Result<Vec<Emit>, String> {
    let mut out = Vec::new();
    let mut at = numbers;
    for _ in 0..routines {
        let [count, rest, names, len, tail @ ..] = at else { return Err(bad("emission")) };
        let (count, len) = (*count as usize, *len as usize);
        if tail.len() < count + len { return Err(bad("emission")); }
        let lens = tail[..count].to_vec();
        let read = items(&tail[count..count + len])?;
        if read.len() != count { return Err(bad("emission")); }
        out.push(Emit { items: read, lens, rest: *rest as usize, names: *names });
        at = &tail[count + len..];
    }
    if !at.is_empty() { return Err(bad("emission")); }
    Ok(out)
}

/// The stop's items (`oc_stop`: count, lengths, numbers).
pub(super) fn stop(numbers: &[u64]) -> Result<(Vec<(u64, String)>, Vec<u64>), String> {
    let [count, tail @ ..] = numbers else { return Err(bad("stop")) };
    let count = *count as usize;
    let lens = tail.get(..count).ok_or_else(|| bad("stop"))?.to_vec();
    let read = items(&tail[count..])?;
    if read.len() != count { return Err(bad("stop")); }
    Ok((read, lens))
}

pub(super) fn lists(numbers: &[u64]) -> Result<Vec<Vec<u64>>, String> {
    read_lists(numbers, "guards", |ns| Ok(ns.to_vec()))
}

// ---------------------------------------------------------------------------
// The statements

impl Staging {
    /// Evaluate the same call graph as the conservative room proposal,
    /// seeded by the selected frames. The kernel independently checks
    /// each frame and every outgoing call with PlacedFor.
    pub(super) fn placed_rooms(&self) -> Result<Vec<u64>, String> {
        let n = self.routines.len();
        if self.cyclic.is_some() || n == 0 || self.actual.len() != n || self.frames.len() != n || self.callees.len() != n
            || self.actual.iter().zip(&self.frames).any(|(chosen, cap)| chosen > cap)
            || self.callees.iter().flatten().any(|&g| g >= n as u64)
        {
            return Err(bad("public frames"));
        }
        let guards = vec![Vec::new(); n];
        let mut rooms = self.actual.clone();
        for _ in 0..n {
            let next = sim_rooms_round(&self.routines, &self.actual, &self.callees, &guards, &rooms);
            if next == rooms { return Ok(rooms); }
            rooms = next;
        }
        Err(bad("public room table"))
    }

    pub(super) fn compact_placement(&self) -> bool {
        self.routines.len() <= 4 && self.replay.inputs.iter().all(Option::is_none)
    }

    /// For a shared routine the kernel checks that each placement gives
    /// the same input, then uses one common replay equality. A wrong input
    /// or replay fails in the corresponding equality.
    pub(super) fn placement_proofs(&self, text: &mut String, p: &str, spec: bool) {
        let _ = self.placement_proofs_with(text, p, spec, None);
    }

    fn placement_proofs_with(
        &self,
        text: &mut String,
        p: &str,
        spec: bool,
        meta: Option<(&[Option<(String, String)>], &[Option<(String, String)>])>,
    ) -> Result<(), String> {
        let (prefix, tys) = if spec {
            (format!("{p}_spec"), format!("spec_tys({p}_ds())"))
        } else {
            (p.to_string(), "owned::schema_tys()".to_string())
        };
        let rules = format!("{p}_rules()");
        let patches = format!("{p}_patches()");
        let passes = format!("{p}_passes()");
        let opts_all = format!("passes := {passes}, patches := {patches}, table := {rules}");
        for (k, input) in self.replay.inputs.iter().enumerate() {
            let arguments = format!("{tys}, {prefix}_cx(), {p}_merge(), func_at({p}_pf(), {k})");
            let plan = if k < self.plans.len() {
                format!("{p}_plan_{k}()")
            } else {
                format!("replay_plan_at({p}_plans(), {k})")
            };
            let proof = if input.is_some() {
                if !spec {
                    self.replay.prove(text, p, k, &plan, k < self.plans.len(), meta)?;
                }
                text.push_str(&format!("theorem {prefix}_input_eq_{k}(): place_replay_input({arguments}, passes := {passes}) = Some({p}_input_{k}()) {{ refl }}\n"));
                format!("place_replay_one_of({arguments}, {plan}, {p}_input_{k}(), {p}_r{k}(), {prefix}_input_eq_{k}(), {p}_replay_{k}(), {opts_all})")
            } else { "refl".to_string() };
            text.push_str(&format!("theorem {prefix}_place_one_{k}(): place_replay_one({arguments}, {plan}, {opts_all}) = Some({p}_r{k}()) {{ {proof} }}\n"));
        }
        Ok(())
    }
}

/// Staged literals for an allocating (`Fresh`) program: the placed+replayed
/// routines and the lowered `x86_64_asm::Prog` items + byte lengths.
pub(super) struct ArenaStaging {
    pub routines: Vec<RoutineLit>,
    pub items: Vec<(u64, String)>,
    pub lens: Vec<u64>,
}

/// Emit literal `{p}_r{k}()`, `{p}_q()`, chunked `{p}_prog_code()` with a
/// `LabelTable` and capped byte pieces, plus staged `{p}_placed`, `{p}_lowers`,
/// `{p}_fits`, `{p}_lowered`, `{p}_code_bytes`, and `{p}_bytes`.
pub(super) fn arena_state(
    p: &str,
    s: &ArenaStaging,
    bytes: &[u8],
    program_len: usize,
) -> Result<String, String> {
    let n = s.routines.len();
    let count = s.items.len();
    let offsets = labels::offsets(&s.lens);
    if offsets[count] as usize != program_len || bytes.len() < program_len {
        return Err(bad("arena lengths"));
    }
    let mut t = String::new();
    for (k, RoutineLit { params, body, results, .. }) in s.routines.iter().enumerate() {
        t.push_str(&format!(
            "fn {p}_r{k}() → bytes_level::Routine {{\n    bytes_level::Routine({params}, {body}, {results})\n}}\n"
        ));
    }
    t.push_str(&format!("fn {p}_rs_{n}() → List<bytes_level::Routine> {{ Nil }}\n"));
    for k in (0..n).rev() {
        t.push_str(&format!(
            "fn {p}_rs_{k}() → List<bytes_level::Routine> {{ Cons({p}_r{k}(), {p}_rs_{}()) }}\n",
            k + 1
        ));
    }
    t.push_str(&format!("fn {p}_q() → bytes_level::Program {{ bytes_level::Program({p}_rs_0()) }}\n"));

    let mp = format!("{p}_prog");
    let pieces = verified::cut_pieces_capped(&s.lens, verified::PIECE, 16);
    let mut cuts: BTreeSet<usize> = BTreeSet::new();
    cuts.insert(count);
    for k in (0..count).step_by(STRETCH) {
        cuts.insert(k);
    }
    cuts.extend(labels::piece_cuts(&pieces, count));
    cuts.remove(&0);
    t.push_str(&emission::code(&mp, &s.items, &cuts).replace("() → Prog {", "() → x86_64_asm::Prog {"));
    t.push_str(&labels::table(&mp, &s.items, &offsets));
    t.push_str(&labels::layout(&mp, &offsets, &cuts));
    let byte_proofs = labels::byte_pieces(&mp, &pieces, &bytes[..program_len], count, &offsets)
        .replace(&format!("theorem {mp}_bytes():"), &format!("theorem {p}_code_bytes():"));
    t.push_str(&byte_proofs);

    let all: Vec<String> = bytes.iter().map(u8::to_string).collect();
    let length = offsets[count];
    t.push_str(&format!(
        "fn {p}_started() → Started {{ Started({mp}_code(), start_code({mp}_code(), 0, {p}_budget())) }}\n\
theorem {p}_placed(): owned_plans::placed_replayed(owned::place_program({p}_ds(), {p}_fs()), {p}_merge(), {p}_plans()) = Some({p}_q()) {{ refl }}\n\
theorem {p}_holes(): {mp}_code().no_holes().IsTrue() {{ trivial }}\n\
theorem {p}_reads(): {mp}_code().blocks_read_own().IsTrue() {{ trivial }}\n\
theorem {p}_laid(): {mp}_code().laid_out() = True {{\n\
    eq_true_of_is_true({mp}_code().laid_out(), {mp}_table().laid_out_of({mp}_code(), {length}, {mp}_checked_{count}(), {p}_holes(), {p}_reads()))\n\
}}\n\
theorem {p}_settled(): settled_from(rooms_round({p}_q().routines, 0, program_guards({p}_q().routines), routine_rooms({p}_q().routines)), 0, routine_rooms({p}_q().routines)) = True {{ refl }}\n\
theorem {p}_valid(): {p}_q().valid() = True {{ refl }}\n\
theorem {p}_emitted(): emit_routines_guarded_at(Start, {p}_q().routines, program_guards({p}_q().routines), routine_rooms({p}_q().routines), {p}_q().routines.len() + 1, Some({p}_code()), 0, {p}_q().routines.len(), {p}_ps(), {p}_q().routines.len() + 1).map(λ (out: Emitted) => out.prog.stopped_at({p}_q().routines.len() + 1)) = Some({mp}_code()) {{ refl }}\n\
theorem {p}_lowers(): {p}_q().lower_arena({p}_code(), {p}_ps()) = Some({mp}_code()) {{\n\
    {p}_q().lower_arena_of_emitted({p}_code(), {p}_ps(), {mp}_code(), {p}_settled(), {p}_valid(), {p}_emitted(), {p}_laid())\n\
}}\n\
theorem {p}_fits(): start_fits({p}_q(), {mp}_code(), 0, {p}_budget()) = True {{ refl }}\n\
theorem {p}_lowered(): {p}_q().lower_started_arena({p}_code(), {p}_ps(), 0, {p}_budget()) = Some({p}_started()) {{\n\
    {p}_q().lower_started_arena_of_lower({p}_code(), {p}_ps(), 0, {p}_budget(), {mp}_code(), {p}_lowers(), {p}_fits())\n\
}}\n\
theorem {p}_bytes(): assemble(no_fills(), {p}_started().program, {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()) = [{}] {{\n\
    trans(cong_fn<List<BitVec(8)>, List<Nat>>(λ c => (c ++ {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()), {mp}_upto_0_is()), refl)\n\
}}\n",
        all.join(", ")
    ));
    Ok(t)
}

/// The staged definitions and theorems, replacing the one-`refl` lowering:
/// `{p}_q`, `{p}_ps`, `{p}_code`, `{p}_started`, and the theorems
/// `{p}_placed`, `{p}_lowers`, `{p}_lowered` and `{p}_bytes` the rest of the
/// certificate names. `bytes` are the program's and the start's, as
/// written; `program_len` where the start begins.
pub(super) fn state(p: &str, s: &Staging, bytes: &[u8], program_len: usize, budget: u64, public: Option<&[u64]>) -> Result<String, String> {
    let n = s.routines.len();
    let mut t = String::new();
    // Hoist plans and registry tables once for non-compact certificates so
    // `registered(...)` is elaborated once and replay leaves are chained.
    if !s.compact_placement() {
        emit_hoisted_plans(&mut t, p, &s.plans, &s.replay.replay_steps)?;
        t.push_str(&format!("fn {p}_rules() → bytes_level_staged::StagedRules() {{ owned_plans::owned_rules() }}\n"));
        t.push_str(&format!("fn {p}_patches() → bytes_level_staged::StagedWordPasses() {{ bytes_level_staged::staged_word_passes() }}\n"));
        t.push_str(&format!("fn {p}_passes() → List<bytes_level_agree::LoopPass> {{ bytes_level_staged::staged_loop_passes() }}\n"));
    }
    // The states the long routines' parts leave, for their code cuts and
    // placement rests. Chain placement suffixes bottom-up so every `Place`
    // literal is emitted once (O(N) total instead of O(N^2)).
    let mut states: Vec<Vec<&St>> = vec![Vec::new(); n];
    for (k, parts) in s.parts.iter().enumerate() {
        if let Some(parts) = parts { stage_states(&parts.stage, &mut states[k]); }
    }
    let total_places = s.places.len();
    for e in &s.emits {
        if e.rest > total_places { return Err(bad("emission")); }
    }
    let mut rest_lens: BTreeSet<usize> = states.iter().flatten().map(|st| st.rest).collect();
    rest_lens.extend(s.emits.iter().map(|e| e.rest));
    rest_lens.insert(total_places);
    rest_lens.retain(|&len| len <= total_places);
    crate::native::routine::placement_suffixes(&mut t, p, &s.places, &rest_lens);
    let pl = |len: usize| format!("{p}_pl_{len}()");
    // The long routines' bodies as definitions of their parts, then the
    // placed program.
    let mut bodies: Vec<Option<String>> = Vec::new();
    let mut defs_by_routine: Vec<Option<(String, String)>> = vec![None; n];
    for (k, parts) in s.parts.iter().enumerate() {
        if let Some(parts) = parts {
            let (whole, defs) = define_body(n, p, k, &parts.whole, Some(&parts.stage));
            let (body, _) = children(&defs, &whole)?;
            t.push_str(&defs);
            defs_by_routine[k] = Some((whole, body));
        }
    }
    let (prep_meta, mid_meta) = s.replay.literals(&mut t, p);
    for (k, RoutineLit { params, body: b, results, .. }) in s.routines.iter().enumerate() {
        let b = match &defs_by_routine[k] { Some((_, body)) => format!("{body}()"), None => b.clone() };
        bodies.push(defs_by_routine[k].as_ref().map(|(whole, _)| whole.clone()));
        t.push_str(&format!("fn {p}_r{k}() → bytes_level::Routine {{\n    bytes_level::Routine({params}, {b}, {results})\n}}\n"));
    }
    for k in (0..=n).rev() {
        let list = if k == n { "Nil".to_string() } else { format!("Cons({p}_r{k}(), {p}_rs_{}())", k + 1) };
        t.push_str(&format!("fn {p}_rs_{k}() → List<bytes_level::Routine> {{ {list} }}\n"));
    }
    t.push_str(&format!("fn {p}_q() → bytes_level::Program {{ bytes_level::Program({p}_rs_0()) }}\n"));
    t.push_str(&format!("fn {p}_ps() → List<backend_words::Place> {{ {p}_pl_{total_places}() }}\n"));
    // The placement's rest before each routine, reusing the chained `{p}_pl_*` suffixes.
    let mut rests = vec![format!("{p}_ps()")];
    for e in &s.emits {
        rests.push(format!("{p}_pl_{}()", e.rest));
    }

    // The code: each routine's items, then the stop's.
    let mut items: Vec<(u64, String)> = Vec::new();
    let mut lens: Vec<u64> = Vec::new();
    let mut ends = Vec::new();
    for e in &s.emits {
        items.extend(e.items.iter().cloned());
        lens.extend(&e.lens);
        ends.push(items.len());
    }
    let emitted = items.len();
    if let Some(c) = &s.cyclic {
        items.extend(c.stop.iter().cloned());
        lens.extend(&c.stop_lens);
    }
    let count = items.len();
    let offsets = labels::offsets(&lens);
    if offsets[count] as usize != program_len || bytes.len() < program_len { return Err(bad("lengths")); }
    let pieces = verified::cut_pieces_capped(&lens, verified::PIECE, 16);
    let mut cuts: BTreeSet<usize> = ends.iter().copied().collect();
    cuts.insert(emitted);
    cuts.insert(count);
    for k in (0..count).step_by(STRETCH) { cuts.insert(k); }
    cuts.extend(labels::piece_cuts(&pieces, count));
    // A long routine's parts end where the literal is cut too.
    let starts: Vec<usize> = std::iter::once(0).chain(ends.iter().copied()).collect();
    for (k, sts) in states.iter().enumerate() { for st in sts { cuts.insert(starts[k] + st.items); } }
    cuts.remove(&0);
    let at = |c: usize| if c == 0 { "Start".to_string() } else { format!("{p}_at_{c}()") };
    // `verdict` (imported for the end-to-end theorems) declares its own `Prog`.
    t.push_str(&emission::code(p, &items, &cuts).replace("() → Prog {", "() → x86_64_asm::Prog {"));
    t.push_str(&format!("fn {p}_budget() → Nat {{ {budget} }}\n"));

    // The emission, a routine at a time, joined from the back.
    let first_names = if s.cyclic.is_some() { n as u64 + 1 } else { n as u64 };
    let names_before = |k: usize| if k == 0 { first_names } else { s.emits[k - 1].names };
    let guards_of = |k: usize| format!("CallGuards(guards_at({p}_guards(), {k}), room_table({p}_rooms()), {}, None)", n + 1);
    if let Some(c) = &s.cyclic {
        let guards: Vec<String> = c.guards.iter().map(|g| format!("[{}]", join(g))).collect();
        t.push_str(&format!("fn {p}_guards() → List<List<Nat>> {{ [{}] }}\nfn {p}_rooms() → List<Nat> {{ [{}] }}\n", guards.join(", "), join(&c.rooms)));
    }
    if s.compact_placement() {
        t.push_str(&format!("\ntheorem {p}_placed(): owned_plans::placed_replayed(owned::place_program({p}_ds(), {p}_fs()), {p}_merge(), {p}_plans()) = Some({p}_q()) {{ refl }}\n"));
    } else {
        let opts_all = format!("passes := {p}_passes(), patches := {p}_patches(), table := {p}_rules()");
        t.push_str(&format!("\nfn {p}_cx() → PCx(owned::schema_tys()) {{ place_cx(owned::schema_tys(), owned::schema_strs({p}_ds()), λ _ => False, {p}_pf()) }}\n"));
        s.placement_proofs_with(&mut t, p, false, Some((&prep_meta, &mid_meta)))?;
        t.push_str(&format!("theorem {p}_place_all_{n}(): PlaceReplayAll(owned::schema_tys(), {p}_cx(), {p}_merge(), {p}_pf().drop({n}), {p}_plans().drop({n}), {p}_rs_{n}(), {opts_all}) {{\n    place_replay_tail_nil(owned::schema_tys(), {p}_cx(), {p}_merge(), {p}_pf(), {p}_plans(), {n}, refl, refl, {opts_all})\n}}\n"));
        for k in (0..n).rev() {
            t.push_str(&format!("theorem {p}_place_all_{k}(): PlaceReplayAll(owned::schema_tys(), {p}_cx(), {p}_merge(), {p}_pf().drop({k}), {p}_plans().drop({k}), {p}_rs_{k}(), {opts_all}) {{\n    place_replay_tail_step(owned::schema_tys(), {p}_cx(), {p}_merge(), {p}_pf(), {p}_plans(), {k}, {p}_r{k}(), {p}_rs_{}(), refl, refl, {p}_place_one_{k}(), {p}_place_all_{}(), {opts_all})\n}}\n", k + 1, k + 1));
        }
        t.push_str(&format!("theorem {p}_placed(): owned_plans::placed_replayed(owned::place_program({p}_ds(), {p}_fs()), {p}_merge(), {p}_plans(), {opts_all}) = Some({p}_q()) {{\n    placed_replayed_of_all(owned::schema_tys(), owned::schema_strs({p}_ds()), λ _ => False, {p}_merge(), {p}_pf(), {p}_plans(), {p}_rs_0(), {p}_place_all_0(), {opts_all})\n}}\n"));
    }
    for k in 0..n {
        let e = &s.emits[k];
        let (before, after) = (at(starts[k]), at(ends[k]));
        let out = format!("Emitted({after}, File::empty(), {}, {})", rests[k + 1], e.names);
        let emit = match &s.cyclic {
            None => format!("{p}_r{k}().emit({before}, {k}, {n}, {}, {})", rests[k], names_before(k)),
            Some(_) => format!("{p}_r{k}().emit_by({}, {before}, {k}, {n}, {}, {})", guards_of(k), rests[k], names_before(k)),
        };
        let proof = match &s.parts[k] {
            None => "refl".to_string(),
            Some(parts) => {
                let g = match &s.cyclic { None => "CallGuards::none()".to_string(), Some(_) => guards_of(k) };
                let whole = bodies[k].clone().ok_or_else(|| bad("parts"))?;
                let (text, proof) = parts_text(p, k, parts, &whole, &g, s.cyclic.is_some(), &before, starts[k], &at, &pl, &rests[k], names_before(k), n,
                    &out)?;
                t.push_str(&text);
                proof
            }
        };
        t.push_str(&format!("theorem {p}_emits_{k}(): {emit} = Some({out}) {{ {proof} }}\n"));
    }
    let last = at(emitted);
    let final_out = format!("Some(Emitted({last}, File::empty(), {}, {}))", rests[n], names_before(n));
    for k in (0..=n).rev() {
        let (call, lemma) = match &s.cyclic {
            None => (format!("emit_routines({}, {p}_rs_{k}(), {k}, {n}, {}, {})", at(if k == 0 { 0 } else { ends[k - 1] }), rests[k], names_before(k)),
                "emit_routines_cons_of".to_string()),
            Some(_) => (format!("emit_routines_guarded({}, {p}_rs_{k}(), {p}_guards(), room_table({p}_rooms()), {}, {k}, {n}, {}, {})",
                at(if k == 0 { 0 } else { ends[k - 1] }), n + 1, rests[k], names_before(k)), "emit_routines_guarded_cons_of".to_string()),
        };
        let proof = if k == n { "refl".to_string() } else {
            let before = at(if k == 0 { 0 } else { ends[k - 1] });
            let mid = format!("Emitted({}, File::empty(), {}, {})", at(ends[k]), rests[k + 1], names_before(k + 1));
            match &s.cyclic {
                None => format!("{lemma}({before}, {p}_r{k}(), {p}_rs_{}(), {k}, {n}, {}, {}, {mid}, {p}_emits_{k}(), {final_out}, {p}_emitted_{}())",
                    k + 1, rests[k], names_before(k), k + 1),
                Some(_) => format!("{lemma}({before}, {p}_r{k}(), {p}_rs_{}(), {p}_guards(), room_table({p}_rooms()), {}, {k}, {n}, {}, {}, {mid}, {p}_emits_{k}(), {final_out}, {p}_emitted_{}())",
                    k + 1, n + 1, rests[k], names_before(k), k + 1),
            }
        };
        t.push_str(&format!("theorem {p}_emitted_{k}(): {call} = {final_out} {{ {proof} }}\n"));
    }

    // Validity, a routine at a time.
    let sigs = format!("program_signatures({p}_rs_0())");
    for k in 0..n { t.push_str(&format!("theorem {p}_valid_{k}(): {p}_r{k}().valid({sigs}) = True {{ refl }}\n")); }
    for k in (0..=n).rev() {
        let proof = if k == n { "refl".to_string() } else {
            format!("routines_valid_cons_of({sigs}, {p}_r{k}(), {p}_rs_{}(), {p}_valid_{k}(), {p}_valids_{}())", k + 1, k + 1)
        };
        t.push_str(&format!("theorem {p}_valids_{k}(): routines_valid({sigs}, {p}_rs_{k}()) = True {{ {proof} }}\n"));
    }

    // The layout, by a table of the labels checked a stretch at a time.
    let length = offsets[count];
    t.push_str(&labels::table(p, &items, &offsets));
    t.push_str(&labels::layout(p, &offsets, &cuts));
    t.push_str(&format!("theorem {p}_holes(): {p}_code().no_holes().IsTrue() {{ trivial }}
theorem {p}_reads(): {p}_code().blocks_read_own().IsTrue() {{ trivial }}
theorem {p}_laid(): {p}_code().laid_out() = True {{
    eq_true_of_is_true({p}_code().laid_out(), {p}_table().laid_out_of({p}_code(), {length}, {p}_checked_{count}(), {p}_holes(), {p}_reads()))
}}
"));
    let names_after = names_before(n);
    let mut staged_rooms_final: Option<String> = None;
    let mut staged_code_len_off: Option<(u64, u64)> = None;
    if n <= 4 {
        t.push_str(&format!("theorem {p}_settled(): rooms_settled({p}_q().routines, program_guards({p}_q().routines), routine_rooms({p}_q().routines)) = True {{ refl }}\n"));
        match &s.cyclic {
            None => t.push_str(&format!("theorem {p}_acyclic(): any_guard(program_guards({p}_q().routines)) = False {{ refl }}
theorem {p}_lowers(): {p}_q().lower({p}_ps()) = Some({p}_code()) {{
    {p}_q().lower_of_plain({p}_ps(), {p}_code(), {p}_settled(), {p}_acyclic(),
        {p}_q().lower_plain_emitted({p}_ps(), {p}_code(), {rest}, {names_after}, {p}_valids_0(), {p}_emitted_0(), {p}_laid()))
}}
", rest = rests[n])),
            Some(_) => t.push_str(&format!("theorem {p}_cyclic(): any_guard(program_guards({p}_q().routines)) = True {{ refl }}
theorem {p}_guards_is(): program_guards({p}_q().routines) = {p}_guards() {{ refl }}
theorem {p}_rooms_is(): rooms_rounds({p}_q().routines, program_guards({p}_q().routines), {p}_q().routines.len() + 1) = {p}_rooms() {{ refl }}
theorem {p}_stopped(): {last}.stopped_at({stop}) = {p}_code() {{ refl }}
theorem {p}_lowers(): {p}_q().lower({p}_ps()) = Some({p}_code()) {{
    j({p}_stopped(), λ c _ => {p}_q().lower({p}_ps()) = Some(c),
        {p}_q().lower_of_guarded({p}_ps(), {last}.stopped_at({stop}), {p}_settled(), {p}_cyclic(), {p}_valids_0(),
            {p}_q().lower_guarded_emitted({p}_ps(), {p}_guards(), {p}_rooms(), {last}, {rest}, {names_after}, {p}_guards_is(), {p}_rooms_is(),
                {p}_emitted_0(), j(sym({p}_stopped()), λ c _ => c.laid_out() = True, {p}_laid()))))
}}
", stop = n + 1, rest = rests[n])),
        }
    } else {
        if s.callees.len() != n || s.frames.len() != n { return Err(bad("callees/frames")); }
        // Reachability per routine, stepped to its fixed point.
        let mut reaches: Vec<Vec<u64>> = Vec::with_capacity(n);
        for g in 0..n {
            let mut trace: Vec<Vec<u64>> = Vec::new();
            let mut cur = vec![g as u64];
            for _ in 0..n {
                let next = sim_reach_round(&s.callees, &cur);
                if next == cur { break; }
                trace.push(cur);
                cur = next;
            }
            let d = trace.len();
            let fixed = join(&cur);
            let mut proof = format!("reach_rounds_fixed({p}_rs_0(), [{fixed}], refl, {})", n - d);
            for step in (0..d).rev() {
                let before = join(&trace[step]);
                let after = if step + 1 < d { join(&trace[step + 1]) } else { fixed.clone() };
                proof = format!("reach_rounds_step({p}_rs_0(), {}, [{before}], [{after}], [{fixed}], refl, {proof})", n - step - 1);
            }
            t.push_str(&format!("theorem {p}_reach_{g}(): reaching({p}_rs_0(), {g}) = [{fixed}] {{ {proof} }}\n"));
            reaches.push(cur);
        }
        // Guards per routine from precomputed reachability sets.
        let mut guards_vec: Vec<Vec<u64>> = Vec::with_capacity(n);
        for f in 0..n {
            let cs = &s.callees[f];
            let mut accs: Vec<Vec<u64>> = Vec::with_capacity(cs.len() + 1);
            accs.push(Vec::new());
            for &g in cs {
                let mut next = accs.last().unwrap().clone();
                if reaches.get(g as usize).is_some_and(|r| r.contains(&(f as u64))) {
                    next = sim_add_new(next, &[g]);
                }
                accs.push(next);
            }
            let out = accs.last().unwrap().clone();
            let out_s = join(&out);
            let mut fold_proof = "refl".to_string();
            for i in (0..cs.len()).rev() {
                let g = cs[i];
                let more_s = join(&cs[i + 1..]);
                let acc_s = join(&accs[i]);
                let rg_s = join(&reaches[g as usize]);
                fold_proof = format!("guards_fold_cons({p}_rs_0(), {f}, {g}, [{more_s}], [{acc_s}], [{rg_s}], [{out_s}], {p}_reach_{g}(), {fold_proof})");
            }
            t.push_str(&format!("theorem {p}_guard_{f}(): guards_of({p}_rs_0(), {f}) = [{out_s}] {{\n    guards_of_of({p}_rs_0(), {f}, [{}], [{out_s}], refl, {fold_proof})\n}}\n", join(cs)));
            guards_vec.push(out);
        }
        for k in (0..=n).rev() {
            let list = if k == n { "Nil".to_string() } else { format!("Cons([{}], {p}_gs_{}())", join(&guards_vec[k]), k + 1) };
            t.push_str(&format!("fn {p}_gs_{k}() → List<List<Nat>> {{ {list} }}\n"));
        }
        if s.cyclic.is_none() {
            t.push_str(&format!("fn {p}_guards() → List<List<Nat>> {{ {p}_gs_0() }}\n"));
        }
        t.push_str(&format!("theorem {p}_gfrom_{n}(): guards_from({p}_rs_0(), {n}, {p}_rs_{n}()) = {p}_gs_{n}() {{ refl }}\n"));
        for k in (0..n).rev() {
            t.push_str(&format!("theorem {p}_gfrom_{k}(): guards_from({p}_rs_0(), {k}, {p}_rs_{k}()) = {p}_gs_{k}() {{\n    guards_from_cons({p}_rs_0(), {k}, {p}_r{k}(), {p}_rs_{}(), [{}], {p}_gs_{}(), {p}_guard_{k}(), {p}_gfrom_{}())\n}}\n",
                k + 1, join(&guards_vec[k]), k + 1, k + 1));
        }
        t.push_str(&format!("theorem {p}_guards_is(): program_guards({p}_q().routines) = {p}_guards() {{ {p}_gfrom_0() }}\n"));

        // Non-allocation per routine.
        t.push_str(&format!("theorem {p}_noalloc_{n}(): routines_allocate({p}_rs_{n}()) = False {{ refl }}\n"));
        for k in (0..n).rev() {
            t.push_str(&format!("theorem {p}_noalloc_{k}(): routines_allocate({p}_rs_{k}()) = False {{ routines_allocate_cons_false({p}_r{k}(), {p}_rs_{}(), refl, {p}_noalloc_{}()) }}\n", k + 1, k + 1));
        }

        // Stack room rounds, staged per round and per routine up to fixed point.
        // Chain each round's list tails (`{p}_rm_{j}_{k}`) so `rooms_round_cons`
        // theorems stay O(1) each instead of repeating O(N) suffix literals.
        let mut rounds: Vec<Vec<u64>> = vec![Vec::new()];
        for _ in 0..=n {
            let next = sim_rooms_round(&s.routines, &s.frames, &s.callees, &guards_vec, rounds.last().unwrap());
            if next == *rounds.last().unwrap() { break; }
            rounds.push(next);
        }
        let m = rounds.len() - 1;
        t.push_str(&format!("fn {p}_rm_0() → List<Nat> {{ [] }}\n"));
        for (j, r) in rounds.iter().enumerate().skip(1) {
            t.push_str(&format!("fn {p}_rm_{j}_{n}() → List<Nat> {{ Nil }}\n"));
            for k in (0..n).rev() {
                t.push_str(&format!("fn {p}_rm_{j}_{k}() → List<Nat> {{ Cons({}, {p}_rm_{j}_{}()) }}\n", r[k], k + 1));
            }
            t.push_str(&format!("fn {p}_rm_{j}() → List<Nat> {{ {p}_rm_{j}_0() }}\n"));
        }
        let emit_round = |t: &mut String, tag: &str, prev_fn: &str, next: &[u64], next_round: usize| {
            t.push_str(&format!("theorem {p}_rr_{tag}_{n}(): rooms_round({p}_rs_{n}(), {n}, {p}_guards(), room_table({prev_fn})) = {p}_rm_{next_round}_{n}() {{ refl }}\n"));
            for k in (0..n).rev() {
                t.push_str(&format!("theorem {p}_rr_{tag}_{k}(): rooms_round({p}_rs_{k}(), {k}, {p}_guards(), room_table({prev_fn})) = {p}_rm_{next_round}_{k}() {{\n    rooms_round_cons({p}_r{k}(), {p}_rs_{}(), {k}, {p}_guards(), room_table({prev_fn}), {}, {p}_rm_{next_round}_{}(), refl, {p}_rr_{tag}_{}())\n}}\n",
                    k + 1, next[k], k + 1, k + 1));
            }
        };
        t.push_str(&format!("theorem {p}_rms_0(): rooms_rounds({p}_rs_0(), {p}_guards(), 0) = {p}_rm_0() {{ refl }}\n"));
        for j in 0..m {
            emit_round(&mut t, &j.to_string(), &format!("{p}_rm_{j}()"), &rounds[j + 1], j + 1);
            t.push_str(&format!("theorem {p}_rms_{}(): rooms_rounds({p}_rs_0(), {p}_guards(), {}) = {p}_rm_{}() {{\n    rooms_rounds_step({p}_rs_0(), {p}_guards(), {j}, {p}_rm_{j}(), {p}_rm_{}(), {p}_rms_{j}(), {p}_rr_{j}_0())\n}}\n",
                j + 1, j + 1, j + 1, j + 1));
        }
        emit_round(&mut t, "fix", &format!("{p}_rm_{m}()"), &rounds[m], m);
        t.push_str(&format!("theorem {p}_rooms_is_g(): rooms_rounds({p}_q().routines, {p}_guards(), {p}_q().routines.len() + 1) = {p}_rm_{m}() {{\n    rooms_rounds_fixed({p}_q().routines, {p}_guards(), {p}_rm_{m}(), {m}, {p}_rms_{m}(), {p}_rr_fix_0(), {})\n}}\n", n + 1 - m));
        t.push_str(&format!("theorem {p}_settled(): rooms_settled({p}_q().routines, program_guards({p}_q().routines), routine_rooms({p}_q().routines)) = True {{\n    rooms_settled_of({p}_rs_0(), {p}_guards(), {p}_rm_{m}(), {p}_guards_is(), {p}_rooms_is_g(), {p}_noalloc_0(), {p}_rr_fix_0(), refl)\n}}\n"));
        staged_rooms_final = Some(format!("{p}_rm_{m}()"));

        match &s.cyclic {
            None => t.push_str(&format!("theorem {p}_acyclic(): any_guard(program_guards({p}_q().routines)) = False {{ trans(cong_fn(any_guard, {p}_guards_is()), refl) }}
theorem {p}_lowers(): {p}_q().lower({p}_ps()) = Some({p}_code()) {{
    {p}_q().lower_of_plain({p}_ps(), {p}_code(), {p}_settled(), {p}_acyclic(),
        {p}_q().lower_plain_emitted({p}_ps(), {p}_code(), {rest}, {names_after}, {p}_valids_0(), {p}_emitted_0(), {p}_laid()))
}}
", rest = rests[n])),
            Some(_) => t.push_str(&format!("theorem {p}_cyclic(): any_guard(program_guards({p}_q().routines)) = True {{ trans(cong_fn(any_guard, {p}_guards_is()), refl) }}
theorem {p}_rooms_is(): rooms_rounds({p}_q().routines, program_guards({p}_q().routines), {p}_q().routines.len() + 1) = {p}_rooms() {{
    j(sym({p}_guards_is()), λ g0 _ => rooms_rounds({p}_q().routines, g0, {p}_q().routines.len() + 1) = {p}_rooms(), {p}_rooms_is_g())
}}
theorem {p}_stopped(): {last}.stopped_at({stop}) = {p}_code() {{ refl }}
theorem {p}_lowers(): {p}_q().lower({p}_ps()) = Some({p}_code()) {{
    j({p}_stopped(), λ c _ => {p}_q().lower({p}_ps()) = Some(c),
        {p}_q().lower_of_guarded({p}_ps(), {last}.stopped_at({stop}), {p}_settled(), {p}_cyclic(), {p}_valids_0(),
            {p}_q().lower_guarded_emitted({p}_ps(), {p}_guards(), {p}_rooms(), {last}, {rest}, {names_after}, {p}_guards_is(), {p}_rooms_is(),
                {p}_emitted_0(), j(sym({p}_stopped()), λ c _ => c.laid_out() = True, {p}_laid()))))
}}
", stop = n + 1, rest = rests[n])),
        }
        let entry_idx = items.iter().position(|(name, _)| *name == 1).ok_or_else(|| bad("entry label"))?;
        let eoff = offsets[entry_idx];
        t.push_str(&format!("theorem {p}_code_len(): prog_len({p}_code()) = {length} {{ {p}_table().checked_len({p}_code(), {count}, {length}, {p}_checked_{count}()) }}\n"));
        t.push_str(&format!("theorem {p}_entry_off(): asm_target({p}_code(), 0 + 1) = {eoff} {{ trans({p}_table().target_of({p}_code(), {length}, {p}_checked_{count}(), 0, trivial), refl) }}\n"));
        staged_code_len_off = Some((length, eoff));
    }
    // Use the very same routine emissions as the main lowering proof.
    // The tail is named so a large routine is never unfolded again.
    if let Some(rooms) = public {
        if rooms.len() != n || s.cyclic.is_some() { return Err(bad("placed room table")); }
        t.push_str(&format!("fn {p}_entry_rooms(k: Nat) → Nat {{ room_table([{}])(k) }}\n", join(rooms)));
        let mut more = "refl".to_string();
        let table = format!("{p}_entry_rooms");
        for k in (0..n).rev() {
            let before = at(starts[k]);
            let after = at(ends[k]);
            let (ps, next_ps) = (&rests[k], &rests[k + 1]);
            let (names, next_names) = (names_before(k), names_before(k + 1));
            let next = k + 1;
            let room = rooms[k];
            t.push_str(&format!("
theorem {p}_paid_{k}(): PlacedFor({table}, {p}_code(), {n}, {p}_rs_{k}(), {before}, {k}, {ps}, {names}) {{
    placed_step_as({table}, {p}_code(), {n}, {p}_r{k}(), {p}_rs_{next}(), {before}, {k}, {ps}, {names},
        {after}, {next_ps}, {next_names},
        staged_emits({p}_q(), {k}, {p}_r{k}(), refl, {before}, {n}, {ps}, {names},
            {after}, {next_ps}, {next_names}, {p}_emits_{k}()),
        Nat::le_refl({room}), {more})
}}
"));
            more = format!("{p}_paid_{k}()");
        }
        let no_alloc = if n <= 4 { "refl".to_string() } else { format!("{p}_noalloc_0()") };
        t.push_str(&format!("
theorem {p}_checked_placement(): {p}_q().Placed({p}_ps(), {p}_code(), {table}) {{
    ⟨{p}_valids_0(), ⟨{no_alloc}, ⟨{p}_laid(), {more}⟩⟩⟩
}}
"));
    }
    t.push_str(&format!("fn {p}_started() → Started {{ Started({p}_code(), start_code({p}_code(), 0, {p}_budget())) }}\n"));
    if let (Some(rm_final), Some((plen, eoff))) = (staged_rooms_final, staged_code_len_off) {
        t.push_str(&format!("theorem {p}_fits(): start_fits({p}_q(), {p}_code(), 0, {p}_budget()) = True {{
    start_fits_of({p}_q(), {p}_code(), 0, {p}_budget(), {plen}, {eoff}, room_table({rm_final}),
        {p}_code_len(), {p}_entry_off(), routine_rooms_eq({p}_rs_0(), {p}_guards(), {rm_final}, {p}_guards_is(), {p}_rooms_is_g()),
        eq_true_of_is_true({p}_code().no_holes(), {p}_holes()), refl)
}}
theorem {p}_lowered(): {p}_q().lower_started({p}_ps(), 0, {p}_budget()) = Some({p}_started()) {{
    {p}_q().lower_started_of_lower({p}_ps(), 0, {p}_budget(), {p}_code(), {p}_lowers(), {p}_fits())
}}
"));
        let pieces_text = labels::byte_pieces(p, &pieces, &bytes[..program_len], count, &offsets)
            .replace(&format!("theorem {p}_bytes():"), &format!("theorem {p}_code_bytes():"));
        t.push_str(&pieces_text);
        let m = pieces.len();
        let start_lit = bytes[program_len..].iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
        t.push_str(&format!("fn {p}_n_0() → List<Nat> {{ [{start_lit}] }}\n"));
        t.push_str(&format!("theorem {p}_nstart(): start_code_at({plen}, {eoff}, {p}_budget()).map(λ (b: BitVec(8)) => b.toNat()) = {p}_n_0() {{ refl }}\n"));
        let mut end = program_len;
        for (c, piece) in pieces.iter().enumerate() {
            let plit = bytes[piece.start..end].iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
            end = piece.start;
            t.push_str(&format!("fn {p}_np_{c}() → List<Nat> {{ [{plit}] }}\n"));
            t.push_str(&format!("theorem {p}_np_{c}_is(): {p}_piece_{c}().map(λ (b: BitVec(8)) => b.toNat()) = {p}_np_{c}() {{ refl }}\n"));
            t.push_str(&format!("fn {p}_n_{}() → List<Nat> {{ {p}_np_{c}() ++ {p}_n_{c}() }}\n", c + 1));
        }
        t.push_str(&format!("theorem {p}_nb_{m}(): {p}_upto_{m}().map(λ (b: BitVec(8)) => b.toNat()) ++ {p}_n_{m}() = {p}_n_{m}() {{ refl }}\n"));
        for c in (0..m).rev() {
            t.push_str(&format!("theorem {p}_nb_{c}(): {p}_upto_{c}().map(λ (b: BitVec(8)) => b.toNat()) ++ {p}_n_{c}() = {p}_n_{m}() {{\n    bytes_nat_acc_snoc({p}_upto_{}(), {p}_piece_{c}(), {p}_n_{c}(), {p}_np_{c}(), {p}_n_{m}(), {p}_np_{c}_is(), {p}_nb_{}())\n}}\n", c + 1, c + 1));
        }
        if bytes.len() > 256 {
            t.push_str(&format!("theorem {p}_bytes(): assemble(no_fills(), {p}_started().program, {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()) = {p}_n_{m}() {{
    trans(cong_fn<List<BitVec(8)>, List<Nat>>(λ c => (c ++ {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()), {p}_upto_0_is()),
        trans(cong_fn<List<BitVec(8)>, List<Nat>>(λ s => ({p}_upto_0() ++ s).map(λ (b: BitVec(8)) => b.toNat()),
            start_code_of({p}_code(), 0, {p}_budget(), {plen}, {eoff}, {p}_code_len(), {p}_entry_off())),
            bytes_nat_finish({p}_upto_0(), start_code_at({plen}, {eoff}, {p}_budget()), {p}_n_0(), {p}_n_{m}(), {p}_nstart(), {p}_nb_0())))
}}
"));
        } else {
            let literal = bytes.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
            t.push_str(&format!("theorem {p}_bytes(): assemble(no_fills(), {p}_started().program, {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()) = [{literal}] {{
    trans(cong_fn<List<BitVec(8)>, List<Nat>>(λ c => (c ++ {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()), {p}_upto_0_is()),
        trans(cong_fn<List<BitVec(8)>, List<Nat>>(λ s => ({p}_upto_0() ++ s).map(λ (b: BitVec(8)) => b.toNat()),
            start_code_of({p}_code(), 0, {p}_budget(), {plen}, {eoff}, {p}_code_len(), {p}_entry_off())),
            trans(bytes_nat_finish({p}_upto_0(), start_code_at({plen}, {eoff}, {p}_budget()), {p}_n_0(), {p}_n_{m}(), {p}_nstart(), {p}_nb_0()), refl)))
}}
"));
        }
    } else {
        t.push_str(&format!("theorem {p}_fits(): start_fits({p}_q(), {p}_code(), 0, {p}_budget()) = True {{ refl }}
theorem {p}_lowered(): {p}_q().lower_started({p}_ps(), 0, {p}_budget()) = Some({p}_started()) {{
    {p}_q().lower_started_of_lower({p}_ps(), 0, {p}_budget(), {p}_code(), {p}_lowers(), {p}_fits())
}}
"));
        // The bytes, a piece at a time, then the start's after them.
        let pieces_text = labels::byte_pieces(p, &pieces, &bytes[..program_len], count, &offsets)
            .replace(&format!("theorem {p}_bytes():"), &format!("theorem {p}_code_bytes():"));
        t.push_str(&pieces_text);
        let literal = bytes.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
        t.push_str(&format!("theorem {p}_bytes(): assemble(no_fills(), {p}_started().program, {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()) = [{literal}] {{
    trans(cong_fn<List<BitVec(8)>, List<Nat>>(λ c => (c ++ {p}_started().start).map(λ (b: BitVec(8)) => b.toNat()), {p}_upto_0_is()), refl)
}}
"));
    }
    Ok(t)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rooms_charge_stack_words_only_for_unguarded_calls() {
        let mut words = Vec::new();
        for arity in [8, 9, 22] {
            words.extend([4 + 2 * arity, arity]);
            for id in 0..arity { words.extend([id, 0]); }
            words.extend([0, 0, 0]); // empty leaf, empty results
        }
        let rs = routines(&words).unwrap();
        let frames = [8, 16, 32];
        let calls = [vec![1, 2], vec![2], vec![0]];
        let guards = [vec![2], vec![], vec![]];
        assert_eq!(sim_rooms_round(&rs, &frames, &calls, &guards, &frames),
            [8 + 32 + 16, 16 + 136 + 32, 32 + 24 + 8]);
    }
}
