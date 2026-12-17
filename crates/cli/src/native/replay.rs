//! Shared untrusted probes and staged proofs for bytes-level replay.
//! The two drivers supply the input routines and prove how they got them.
//! Everything from word preparation through loop hoisting is common.

use std::collections::BTreeSet;
use super::lowered::Reader;
use super::plans::RoutinePlanLit;
use super::routine::{Bd, NodeReader, body, children, define_body, definition, leaf_list, only_child, read_lists, routine, split_list};

fn bad(what: &str) -> String { format!("the optimizer's {what} did not read back") }

/// Beyond this many instructions, stage placement separately from replay.
/// Heather can also request sharing for a shorter word patch.
pub(crate) const REPLAY_LIMIT: usize = 96;

/// Chunked replay data for a long `Leaf` (> 16 instructions), aligned with
/// `Gen::list`'s `PART = 16` splits.
pub(crate) struct LeafChunksData {
    pub chunks: Vec<(Vec<String>, String)>,
    pub final_ys: Vec<String>,
}

/// Untrusted loop-header witnesses, in the order spelled by oc_replay_tree_res.
/// Discovery and each pass over the loop get separate conversion budgets.
pub(crate) struct HeaderRounds {
    base: String,
    step: String,
    first: String,
    second: String,
    facts: String,
    known: String,
}

/// Recursive staging tree for `replay_routine` (`Seq`, non-pruned `Branch`,
/// `Loop`, and long `Leaf`s split down to `<= 20`-leaf / `<= 16`-instr chunks
/// and individual loops, lazy on discarded `Known`).
pub(crate) enum ReplayTree {
    Leaf { end_pos: u64 },
    LeafChunks { end_pos: u64, data: LeafChunksData },
    Seq { first: Box<ReplayTree>, mid_pos: u64, mid_known: String, rest: Box<ReplayTree> },
    Branch { cond: u64, yes: Box<ReplayTree>, no: Box<ReplayTree> },
    BranchShaped { cond: u64, yes_pos: u64, yes_known: String, yes: Box<ReplayTree>, no_pos: u64, no_known: String, no: Box<ReplayTree> },
    Loop { header: Box<HeaderRounds>, inner: Box<ReplayTree> },
}

pub(crate) struct ReplayData {
    pub inputs: Vec<Option<(String, Bd, String)>>,
    pub preps: Vec<Option<(String, Bd, String)>>,
    pub mids: Vec<Option<(String, Bd, String)>>,
    pub post1s: Vec<Option<(String, Bd, String)>>,
    pub post2s: Vec<Option<(String, Bd, String)>>,
    pub post2_starts: Vec<u64>,
    pub post_chains: Vec<Vec<(String, Bd, String)>>,
    pub replay_steps: Vec<Option<ReplayTree>>,
}

pub(crate) fn replay_inputs(numbers: &[u64], count: usize) -> Result<Vec<Option<(String, Bd, String)>>, String> {
    let inputs = read_lists(numbers, "replay inputs", |ns| {
        if ns.is_empty() { Ok(None) } else { routine(ns).map(Some) }
    })?;
    if inputs.len() != count { return Err(bad("replay inputs")); }
    Ok(inputs)
}

pub(crate) fn post_chains(numbers: &[u64], count: usize) -> Result<Vec<Vec<(String, Bd, String)>>, String> {
    let chains = read_lists(numbers, "post chains", |ns| {
        if ns.is_empty() { Ok(Vec::new()) } else { read_lists(ns, "post chain", routine) }
    })?;
    if chains.len() != count { return Err(bad("post chains")); }
    Ok(chains)
}

fn rel_val(r: &mut Reader<'_>) -> Result<String, String> {
    match r.next()? {
        0 => Ok(format!(
            "bytes_level_replay::ScaleLe({}, {}, {}, {})",
            r.next()?,
            r.next()?,
            r.next()?,
            r.next()?
        )),
        1 => Ok(format!("bytes_level_replay::AtMost({}, {})", r.next()?, r.next()?)),
        _ => Err(bad("replay steps")),
    }
}

fn rels_val(r: &mut Reader<'_>) -> Result<String, String> {
    let count = r.next()? as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(rel_val(r)?);
    }
    Ok(format!("[{}]", out.join(", ")))
}

fn guards_val(r: &mut Reader<'_>) -> Result<String, String> {
    let count = r.next()? as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let id = r.next()?;
        let excluded = r.next()?;
        let rels = rels_val(r)?;
        out.push(format!("bytes_level_replay::Guard({id}, {excluded}, {rels})"));
    }
    Ok(format!("[{}]", out.join(", ")))
}

fn known_val(r: &mut Reader<'_>) -> Result<String, String> {
    let count = r.next()? as usize;
    let mut facts = Vec::with_capacity(count);
    for _ in 0..count {
        facts.push(r.next_node()?);
    }
    let stored = match r.next()? {
        0 => "None".to_string(),
        1 => format!("Some(bytes_level_replay::Stored({}, {}, {}))", r.next()?, r.next()?, r.next()?),
        _ => return Err(bad("replay steps")),
    };
    let guards = guards_val(r)?;
    let rels = rels_val(r)?;
    Ok(format!("bytes_level_replay::Known([{}], {stored}, {guards}, {rels})", facts.join(", ")))
}

fn header_fact_val(r: &mut Reader<'_>) -> Result<String, String> {
    match r.next()? {
        0 => Ok(format!("bytes_level_replay::HEqual({}, {})", r.next()?, r.next()?)),
        1 => Ok(format!("bytes_level_replay::HConst({}, {})", r.next()?, r.next()?)),
        2 => Ok(format!("bytes_level_replay::HShr({}, {}, {})", r.next()?, r.next()?, r.next()?)),
        3 => Ok(format!("bytes_level_replay::HNonZero({}, {}, {})", r.next()?, r.next()?, r.next()?)),
        4 => Ok(format!("bytes_level_replay::HBelow({}, {}, {}, {})", r.next()?, r.next()?, r.next()?, r.next()?)),
        5 => Ok(format!("bytes_level_replay::HRel({})", rel_val(r)?)),
        _ => Err(bad("replay steps")),
    }
}

fn header_facts_val(r: &mut Reader<'_>) -> Result<String, String> {
    let count = r.next()? as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(header_fact_val(r)?);
    }
    Ok(format!("[{}]", out.join(", ")))
}

fn read_leaf_chunks(r: &mut Reader<'_>) -> Result<LeafChunksData, String> {
    let count = r.next()? as usize;
    let mut chunks = Vec::with_capacity(count);
    for _ in 0..count {
        let Bd::Leaf(y1) = body(r)? else { return Err(bad("replay steps")) };
        let k1 = known_val(r)?;
        chunks.push((y1, k1));
    }
    let Bd::Leaf(final_ys) = body(r)? else { return Err(bad("replay steps")) };
    Ok(LeafChunksData { chunks, final_ys })
}

fn read_replay_tree(r: &mut Reader<'_>, total: u64) -> Result<ReplayTree, String> {
    match r.next()? {
        0 => {
            let rem = r.next()?;
            let end_pos = total.checked_sub(rem).ok_or_else(|| bad("replay steps"))?;
            Ok(ReplayTree::Leaf { end_pos })
        }
        1 => {
            let first = Box::new(read_replay_tree(r, total)?);
            let rem = r.next()?;
            let mid_pos = total.checked_sub(rem).ok_or_else(|| bad("replay steps"))?;
            let mid_known = known_val(r)?;
            let rest = Box::new(read_replay_tree(r, total)?);
            Ok(ReplayTree::Seq { first, mid_pos, mid_known, rest })
        }
        2 => {
            let cond = r.next()?;
            let yes = Box::new(read_replay_tree(r, total)?);
            let no = Box::new(read_replay_tree(r, total)?);
            Ok(ReplayTree::Branch { cond, yes, no })
        }
        3 => {
            let header = Box::new(HeaderRounds {
                base: header_facts_val(r)?,
                step: header_facts_val(r)?,
                first: header_facts_val(r)?,
                second: header_facts_val(r)?,
                facts: header_facts_val(r)?,
                known: known_val(r)?,
            });
            let inner = Box::new(read_replay_tree(r, total)?);
            Ok(ReplayTree::Loop { header, inner })
        }
        4 => {
            let cond = r.next()?;
            let yes_rem = r.next()?;
            let yes_pos = total.checked_sub(yes_rem).ok_or_else(|| bad("replay steps"))?;
            let yes_known = known_val(r)?;
            let yes = Box::new(read_replay_tree(r, total)?);
            let no_rem = r.next()?;
            let no_pos = total.checked_sub(no_rem).ok_or_else(|| bad("replay steps"))?;
            let no_known = known_val(r)?;
            let no = Box::new(read_replay_tree(r, total)?);
            Ok(ReplayTree::BranchShaped { cond, yes_pos, yes_known, yes, no_pos, no_known, no })
        }
        5 => {
            let rem = r.next()?;
            let end_pos = total.checked_sub(rem).ok_or_else(|| bad("replay steps"))?;
            let data = read_leaf_chunks(r)?;
            Ok(ReplayTree::LeafChunks { end_pos, data })
        }
        _ => Err(bad("replay steps")),
    }
}

pub(crate) fn replay_steps(numbers: &[u64], count: usize) -> Result<Vec<Option<ReplayTree>>, String> {
    let steps = read_lists(numbers, "replay steps", |ns| {
        if ns.is_empty() { return Ok(None); }
        let mut r = Reader { numbers: ns, at: 0 };
        let total = r.next()?;
        let tree = read_replay_tree(&mut r, total)?;
        if r.at != ns.len() { return Err(bad("replay steps")); }
        Ok(match tree {
            ReplayTree::Leaf { .. } => None,
            other => Some(other),
        })
    })?;
    if steps.len() != count { return Err(bad("replay steps")); }
    Ok(steps)
}

/// Collect all leaf-list cut positions referenced by `tree` (always including 0).
fn collect_replay_cuts(tree: &ReplayTree, cuts: &mut BTreeSet<usize>) {
    match tree {
        ReplayTree::Leaf { end_pos } | ReplayTree::LeafChunks { end_pos, .. } => { cuts.insert(*end_pos as usize); }
        ReplayTree::Seq { first, mid_pos, rest, .. } => {
            cuts.insert(*mid_pos as usize);
            collect_replay_cuts(first, cuts);
            collect_replay_cuts(rest, cuts);
        }
        ReplayTree::Branch { yes, no, .. } => {
            collect_replay_cuts(yes, cuts);
            collect_replay_cuts(no, cuts);
        }
        ReplayTree::BranchShaped { yes_pos, yes, no_pos, no, .. } => {
            cuts.insert(*yes_pos as usize);
            cuts.insert(*no_pos as usize);
            collect_replay_cuts(yes, cuts);
            collect_replay_cuts(no, cuts);
        }
        ReplayTree::Loop { inner, .. } => collect_replay_cuts(inner, cuts),
    }
}

/// Emit `{p}_plan_{k}()`, `{p}_plans_{k}()`, `{p}_plans()`, and (for routines
/// with staged replay trees) `{p}_live_{k}()` plus bottom-up chained leaf
/// suffixes `{p}_lf_{k}_{pos}()` so every `Edit::*` appears once and replay
/// theorems never re-traverse `({plan}).leaves.drop(pos)`.
pub(crate) fn emit_hoisted_plans(text: &mut String, p: &str, plans: &[RoutinePlanLit], replay_steps: &[Option<ReplayTree>]) -> Result<(), String> {
    let m = plans.len();
    for (k, plan) in plans.iter().enumerate() {
        if let Some(Some(tree)) = replay_steps.get(k) {
            let mut cuts: BTreeSet<usize> = BTreeSet::new();
            cuts.insert(0);
            collect_replay_cuts(tree, &mut cuts);
            let total = plan.leaves.len();
            if cuts.iter().any(|&c| c > total) { return Err(bad("replay steps")); }
            let cuts_vec: Vec<usize> = cuts.into_iter().collect();
            text.push_str(&format!("fn {p}_live_{k}() → bytes_level_agree::Live {{ {} }}\n", plan.live));
            let last = *cuts_vec.last().unwrap();
            let last_body = if last == total { "[]".to_string() } else { format!("[{}]", plan.leaves[last..].join(", ")) };
            text.push_str(&format!("fn {p}_lf_{k}_{last}() → List<List<bytes_level_replay::Edit>> {{ {last_body} }}\n"));
            for win in cuts_vec.windows(2).rev() {
                let (pos, next) = (win[0], win[1]);
                let chunk = plan.leaves[pos..next].join(", ");
                text.push_str(&format!("fn {p}_lf_{k}_{pos}() → List<List<bytes_level_replay::Edit>> {{ [{chunk}] ++ {p}_lf_{k}_{next}() }}\n"));
            }
            text.push_str(&format!("fn {p}_plan_{k}() → bytes_level_replay::RoutinePlan {{ bytes_level_replay::RoutinePlan({p}_live_{k}(), {p}_lf_{k}_0()) }}\n"));
        } else {
            text.push_str(&format!("fn {p}_plan_{k}() → bytes_level_replay::RoutinePlan {{ bytes_level_replay::{} }}\n", plan.literal()));
        }
    }
    text.push_str(&format!("fn {p}_plans_{m}() → List<bytes_level_replay::RoutinePlan> {{ Nil }}\n"));
    for k in (0..m).rev() {
        text.push_str(&format!("fn {p}_plans_{k}() → List<bytes_level_replay::RoutinePlan> {{ Cons({p}_plan_{k}(), {p}_plans_{}()) }}\n", k + 1));
    }
    text.push_str(&format!("fn {p}_plans() → List<bytes_level_replay::RoutinePlan> {{ {p}_plans_0() }}\n"));
    Ok(())
}

/// Emit recursive `Seq`/`Branch`/`Loop` staged theorems proving `{p}_replay_run_{k}`
/// so large routines of any control-flow shape stay well within a single
/// declaration's kernel fuel budget.
#[allow(clippy::too_many_arguments)]
fn emit_staged_replay_run(
    text: &mut String,
    p: &str,
    k: usize,
    plan: &str,
    rules: &str,
    hoisted_leaves: bool,
    p_root: &str,
    p_defs: &str,
    p_bd: &Bd,
    m_root: &str,
    m_defs: &str,
    tree: &ReplayTree,
) -> Result<(), String> {
    struct Ctx<'a> {
        text: &'a mut String,
        p: &'a str,
        k: usize,
        plan: &'a str,
        rules: &'a str,
        hoisted_leaves: bool,
        live: String,
        p_defs: &'a str,
        m_defs: &'a str,
        next: usize,
    }
    impl Ctx<'_> {
        fn fresh(&mut self) -> usize { let i = self.next; self.next += 1; i }
        fn leaves_at(&self, pos: u64) -> String {
            if self.hoisted_leaves {
                format!("{}_lf_{}_{pos}()", self.p, self.k)
            } else if pos == 0 {
                format!("({}).leaves", self.plan)
            } else {
                format!("({}).leaves.drop({pos})", self.plan)
            }
        }
        fn emit_loop_header(
            &mut self,
            i: usize,
            k_in: &str,
            inputs: &str,
            parameters: &str,
            pi: &str,
            header: &HeaderRounds,
        ) -> (String, String) {
            let HeaderRounds { base, step, first, second, facts: hdr_facts, known: hdr_known } = header;
            let hfn = format!("{}_rhf_{}_{i}", self.p, self.k);
            let hkn = format!("{}_rhk_{}_{i}", self.p, self.k);
            let hcthm = format!("{}_rhc_{}_{i}", self.p, self.k);
            let huthm = format!("{}_rhu_{}_{i}", self.p, self.k);
            let hthm = format!("{}_rh_{}_{i}", self.p, self.k);
            self.text.push_str(&format!("fn {hfn}() → List<bytes_level_replay::HeaderFact> {{ {hdr_facts} }}\n"));
            self.text.push_str(&format!("fn {hkn}() → bytes_level_replay::Known {{ {hdr_known} }}\n"));
            self.text.push_str(&format!(
                "fn {hcthm}_cs() → bytes_level_replay::HeaderCandidates {{ bytes_level_replay::HeaderCandidates({base}, {step}) }}
fn {hcthm}_first() → List<bytes_level_replay::HeaderFact> {{ {first} }}
fn {hcthm}_second() → List<bytes_level_replay::HeaderFact> {{ {second} }}
theorem {hcthm}_found(): bytes_level_replay::header_candidates({k_in}, {inputs}, {parameters}, {pi}()) = {hcthm}_cs() {{ refl }}
theorem {hcthm}_one(): bytes_level_replay::header_filter({parameters}, {pi}(), {hcthm}_cs().base, {hcthm}_cs().step) = {hcthm}_first() {{ refl }}
theorem {hcthm}_two(): bytes_level_replay::header_second({parameters}, {pi}(), {hcthm}_cs(), {hcthm}_first()) = {hcthm}_second() {{ refl }}
theorem {hcthm}_done(): bytes_level_replay::header_finish({parameters}, {pi}(), {hcthm}_cs(), {hcthm}_first(), {hcthm}_second()) = {hfn}() {{ refl }}
theorem {hcthm}(): bytes_level_replay::conjecture_header({k_in}, {inputs}, {parameters}, {pi}()) = {hfn}() {{
    bytes_level_replay::conjecture_header_of_rounds({k_in}, {inputs}, {parameters}, {pi}(), {hcthm}_cs(), {hcthm}_first(), {hcthm}_second(), {hfn}(),
        {hcthm}_found(), {hcthm}_one(), {hcthm}_two(), {hcthm}_done())
}}
"
            ));
            self.text.push_str(&format!(
                "theorem {huthm}(): bytes_level_replay::header_use({k_in}, {inputs}, {parameters}, {pi}(), {hfn}()) = {hkn}() {{ refl }}\n"
            ));
            self.text.push_str(&format!(
                "theorem {hthm}(): ({k_in}).header({inputs}, {parameters}, {pi}()) = {hkn}() {{\n    bytes_level_replay::header_of_parts({k_in}, {inputs}, {parameters}, {pi}(), {hfn}(), {hkn}(), {hcthm}(), {huthm}())\n}}\n"
            ));
            (hkn, hthm)
        }
        fn emit_shaped(
            &mut self,
            p_node: &str,
            p_bd: &Bd,
            m_node: &str,
            pos: u64,
            k_in: &str,
            tree: &ReplayTree,
            out_pos: u64,
            out_k: &str,
        ) -> Result<String, String> {
            match tree {
                ReplayTree::Leaf { end_pos } => {
                    if *end_pos != out_pos { return Err(bad("replay steps")); }
                    let i = self.fresh();
                    let thm = format!("{}_rb_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_out = self.leaves_at(out_pos);
                    self.text.push_str(&format!(
                        "theorem {thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}) = Some(bytes_level_replay::Shaped({m_node}(), {l_out}, {out_k})) {{ refl }}\n",
                        self.rules, self.live,
                    ));
                    Ok(thm)
                }
                ReplayTree::Seq { first, mid_pos, mid_known, rest } => {
                    let Bd::Seq(bd_first, bd_rest) = p_bd else { return Err(bad("replay steps")) };
                    let (pf, pr) = children(self.p_defs, p_node)?;
                    let (mf, mr) = children(self.m_defs, m_node)?;
                    let i = self.fresh();
                    let kn = format!("{}_rk_{}_{i}", self.p, self.k);
                    self.text.push_str(&format!("fn {kn}() → bytes_level_replay::Known {{ {mid_known} }}\n"));
                    let first_thm = self.emit_shaped(&pf, bd_first, &mf, pos, k_in, first, *mid_pos, &format!("{kn}()"))?;
                    let rest_thm = self.emit_shaped(&pr, bd_rest, &mr, *mid_pos, &format!("{kn}()"), rest, out_pos, out_k)?;
                    let cur_thm = format!("{}_rsqs_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_mid = self.leaves_at(*mid_pos);
                    let l_out = self.leaves_at(out_pos);
                    self.text.push_str(&format!(
                        "theorem {cur_thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}) = Some(bytes_level_replay::Shaped({m_node}(), {l_out}, {out_k})) {{\n    bytes_level_replay::replay_seq_of({}, {}, {k_in}, {pf}(), {pr}(), {l_in}, {mf}(), {mr}(), {l_mid}, {l_out}, {kn}(), {out_k}, {first_thm}(), {rest_thm}())\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok(cur_thm)
                }
                ReplayTree::BranchShaped { cond, yes_pos, yes_known, yes, no_pos, no_known, no } => {
                    if *no_pos != out_pos { return Err(bad("replay steps")); }
                    let Bd::Branch(_, bd_y, bd_n) = p_bd else { return Err(bad("replay steps")) };
                    let (py, pn) = children(self.p_defs, p_node)?;
                    let (my, mn) = children(self.m_defs, m_node)?;
                    let i = self.fresh();
                    let ky = format!("{}_rky_{}_{i}", self.p, self.k);
                    let kn = format!("{}_rkn_{}_{i}", self.p, self.k);
                    let kwy = format!("{}_rkw_{}_{i}y", self.p, self.k);
                    let kwn = format!("{}_rkw_{}_{i}n", self.p, self.k);
                    self.text.push_str(&format!("fn {ky}() → bytes_level_replay::Known {{ {yes_known} }}\n"));
                    self.text.push_str(&format!("fn {kn}() → bytes_level_replay::Known {{ {no_known} }}\n"));
                    self.text.push_str(&format!("fn {kwy}() → bytes_level_replay::Known {{ ({k_in}).when({cond}, True) }}\n"));
                    self.text.push_str(&format!("fn {kwn}() → bytes_level_replay::Known {{ ({k_in}).when({cond}, False) }}\n"));
                    let yes_thm = self.emit_shaped(&py, bd_y, &my, pos, &format!("{kwy}()"), yes, *yes_pos, &format!("{ky}()"))?;
                    let no_thm = self.emit_shaped(&pn, bd_n, &mn, *yes_pos, &format!("{kwn}()"), no, *no_pos, &format!("{kn}()"))?;
                    let cur_thm = format!("{}_rbrs_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_yes = self.leaves_at(*yes_pos);
                    let l_out = self.leaves_at(out_pos);
                    self.text.push_str(&format!(
                        "theorem {cur_thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}) = Some(bytes_level_replay::Shaped({m_node}(), {l_out}, {out_k})) {{\n    bytes_level_replay::replay_branch_of({}, {}, {k_in}, {cond}, {py}(), {pn}(), {l_in}, {my}(), {mn}(), {l_yes}, {l_out}, {ky}(), {kn}(), {out_k}, refl, refl, {yes_thm}(), {no_thm}(), refl)\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok(cur_thm)
                }
                ReplayTree::Loop { header, inner } => {
                    let Bd::Loop { inputs, parameters, inner: bd_inner, outputs } = p_bd else {
                        return Err(bad("replay steps"));
                    };
                    let pi = only_child(self.p_defs, p_node)?;
                    let mi = only_child(self.m_defs, m_node)?;
                    let i = self.fresh();
                    let (hkn, hthm) = self.emit_loop_header(i, k_in, inputs, parameters, &pi, header);
                    let (inner_end, inner_thm) = self.emit(&pi, bd_inner, &mi, pos, &format!("{hkn}()"), inner)?;
                    if inner_end != out_pos { return Err(bad("replay steps")); }
                    let cur_thm = format!("{}_rlps_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_iend = self.leaves_at(inner_end);
                    self.text.push_str(&format!(
                        "theorem {cur_thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}) = Some(bytes_level_replay::Shaped({m_node}(), {l_iend}, {out_k})) {{\n    bytes_level_replay::replay_loop_of({}, {}, {k_in}, {inputs}, {parameters}, {pi}(), {outputs}, {l_in}, {hkn}(), {mi}(), {l_iend}, {out_k}, refl, {hthm}(), {inner_thm}(), refl)\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok(cur_thm)
                }
                ReplayTree::LeafChunks { end_pos, data } => {
                    if *end_pos != out_pos { return Err(bad("replay steps")); }
                    let i = self.fresh();
                    let thm = format!("{}_rb_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_out = self.leaves_at(out_pos);
                    let (p_list_expr, m_list_expr, instrs_thm, Some(through_thm)) =
                        self.emit_leaf_chunks(p_node, m_node, &l_in, k_in, data, Some(out_k))? else { unreachable!() };
                    self.text.push_str(&format!(
                        "theorem {thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}) = Some(bytes_level_replay::Shaped({m_node}(), {l_out}, {out_k})) {{\n    bytes_level_replay::replay_leaf_of({}, {}, {k_in}, {p_list_expr}, {m_list_expr}, {l_in}, bytes_level_replay::next_edits({l_in}), {out_k}, refl, {instrs_thm}(), {through_thm}())\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok(thm)
                }
                ReplayTree::Branch { .. } => Err(bad("replay steps")),
            }
        }
        fn emit_leaf_chunks(&mut self, p_node: &str, m_node: &str, l_in: &str, k_in: &str, data: &LeafChunksData, k_out: Option<&str>) -> Result<(String, String, String, Option<String>), String> {
            let p_list = leaf_list(self.p_defs, p_node);
            if p_list.is_empty() { return Err(bad("replay steps (leaf list)")); }
            let m_list_name = leaf_list(self.m_defs, m_node);
            let m_list_expr = if !m_list_name.is_empty() {
                format!("{m_list_name}()")
            } else {
                let def = definition(self.m_defs, m_node)?;
                def.strip_prefix("bytes_level::Leaf(").and_then(|s| s.strip_suffix(')'))
                    .ok_or_else(|| bad("replay steps (mid leaf)"))?.to_string()
            };
            let n = data.chunks.len();
            let mut splits: Vec<(String, String, String)> = Vec::with_capacity(n);
            let mut cur_list = p_list.clone();
            for _ in 0..n {
                let (h, t) = split_list(self.p_defs, &cur_list)?;
                splits.push((cur_list, h, t.clone()));
                cur_list = t;
            }
            let tail_last = cur_list;
            let uid = self.fresh();
            let es_at = |c: usize| -> String {
                if c == 0 {
                    format!("bytes_level_replay::next_edits({l_in})")
                } else {
                    format!("bytes_level_replay::next_edits({l_in}).drop({})", 16 * c)
                }
            };
            for (c, (y1, k1)) in data.chunks.iter().enumerate() {
                let k_cur = if c == 0 { k_in.to_string() } else { format!("{}_rck_{}_{uid}_{}()", self.p, self.k, c - 1) };
                let rck = format!("{}_rck_{}_{uid}_{c}", self.p, self.k);
                let ry = format!("{}_ry_{}_{uid}_{c}", self.p, self.k);
                let rch = format!("{}_rch_{}_{uid}_{c}", self.p, self.k);
                let rth = format!("{}_rth_{}_{uid}_{c}", self.p, self.k);
                let (_, head_c, _) = &splits[c];
                let es_c = es_at(c);
                self.text.push_str(&format!("fn {ry}() → List<bytes_level::Instr> {{ [{}] }}\n", y1.join(", ")));
                self.text.push_str(&format!("fn {rck}() → bytes_level_replay::Known {{ {k1} }}\n"));
                self.text.push_str(&format!(
                    "theorem {rch}(): bytes_level_replay::replay_instrs({}, {}, {k_cur}, {head_c}(), ({es_c}).take(16)) = Some({ry}()) {{ refl }}\n",
                    self.rules, self.live,
                ));
                self.text.push_str(&format!(
                    "theorem {rth}(): ({k_cur}).through({head_c}()) = {rck}() {{ refl }}\n",
                ));
            }
            let k_last = format!("{}_rck_{}_{uid}_{}()", self.p, self.k, n - 1);
            let ryf = format!("{}_ryf_{}_{uid}", self.p, self.k);
            let rcf = format!("{}_rcf_{}_{uid}", self.p, self.k);
            let es_n = es_at(n);
            self.text.push_str(&format!("fn {ryf}() → List<bytes_level::Instr> {{ [{}] }}\n", data.final_ys.join(", ")));
            self.text.push_str(&format!(
                "theorem {rcf}(): bytes_level_replay::replay_instrs({}, {}, {k_last}, {tail_last}(), {es_n}) = Some({ryf}()) {{ refl }}\n",
                self.rules, self.live,
            ));
            let mut cur_y_expr = format!("{ryf}()");
            let mut cur_thm = rcf;
            for c in (0..n).rev() {
                let k_cur = if c == 0 { k_in.to_string() } else { format!("{}_rck_{}_{uid}_{}()", self.p, self.k, c - 1) };
                let rck = format!("{}_rck_{}_{uid}_{c}()", self.p, self.k);
                let ry = format!("{}_ry_{}_{uid}_{c}()", self.p, self.k);
                let rch = format!("{}_rch_{}_{uid}_{c}", self.p, self.k);
                let rth = format!("{}_rth_{}_{uid}_{c}", self.p, self.k);
                let (list_c, head_c, tail_c) = &splits[c];
                let es_c = es_at(c);
                let es_next = es_at(c + 1);
                let out_expr = if c == 0 {
                    m_list_expr.clone()
                } else {
                    let rya = format!("{}_rya_{}_{uid}_{c}", self.p, self.k);
                    self.text.push_str(&format!("fn {rya}() → List<bytes_level::Instr> {{ {ry} ++ {cur_y_expr} }}\n"));
                    format!("{rya}()")
                };
                let cat_thm = format!("{}_rca_{}_{uid}_{c}", self.p, self.k);
                self.text.push_str(&format!(
                    "theorem {cat_thm}(): bytes_level_replay::replay_instrs({}, {}, {k_cur}, {list_c}(), {es_c}) = Some({out_expr}) {{\n    bytes_level_replay::replay_instrs_append_eq({}, {}, ({es_c}).take(16), {es_next}, {es_c}, {k_cur}, {rck}, {head_c}(), {tail_c}(), {ry}, {cur_y_expr}, {out_expr}, refl, refl, refl, {rch}(), {rth}(), {cur_thm}(), refl)\n}}\n",
                    self.rules, self.live, self.rules, self.live,
                ));
                cur_y_expr = out_expr;
                cur_thm = cat_thm;
            }
            let through_thm = if let Some(ko) = k_out {
                let rtf = format!("{}_rtf_{}_{uid}", self.p, self.k);
                self.text.push_str(&format!("theorem {rtf}(): ({k_last}).through({tail_last}()) = {ko} {{ refl }}\n"));
                let mut cur_th = rtf;
                for c in (0..n).rev() {
                    let k_cur = if c == 0 { k_in.to_string() } else { format!("{}_rck_{}_{uid}_{}()", self.p, self.k, c - 1) };
                    let rck = format!("{}_rck_{}_{uid}_{c}()", self.p, self.k);
                    let rth = format!("{}_rth_{}_{uid}_{c}", self.p, self.k);
                    let (list_c, head_c, tail_c) = &splits[c];
                    let tcat = format!("{}_rta_{}_{uid}_{c}", self.p, self.k);
                    self.text.push_str(&format!(
                        "theorem {tcat}(): ({k_cur}).through({list_c}()) = {ko} {{\n    ({k_cur}).through_append_of({head_c}(), {tail_c}(), {rck}, {ko}, {rth}(), {cur_th}())\n}}\n",
                    ));
                    cur_th = tcat;
                }
                Some(cur_th)
            } else {
                None
            };
            Ok((format!("{p_list}()"), m_list_expr, cur_thm, through_thm))
        }

        fn emit(&mut self, p_node: &str, p_bd: &Bd, m_node: &str, pos: u64, k_in: &str, tree: &ReplayTree) -> Result<(u64, String), String> {
            match tree {
                ReplayTree::Leaf { end_pos } => {
                    let i = self.fresh();
                    let thm = format!("{}_rb_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_out = self.leaves_at(*end_pos);
                    self.text.push_str(&format!(
                        "theorem {thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}).map(bytes_level_replay::shaped_bl) = Some(bytes_level_replay::BodyLeaves({m_node}(), {l_out})) {{ refl }}\n",
                        self.rules, self.live,
                    ));
                    Ok((*end_pos, thm))
                }
                ReplayTree::LeafChunks { end_pos, data } => {
                    let i = self.fresh();
                    let thm = format!("{}_rb_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_out = self.leaves_at(*end_pos);
                    let (p_list_expr, m_list_expr, instrs_thm, _) = self.emit_leaf_chunks(p_node, m_node, &l_in, k_in, data, None)?;
                    self.text.push_str(&format!(
                        "theorem {thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}).map(bytes_level_replay::shaped_bl) = Some(bytes_level_replay::BodyLeaves({m_node}(), {l_out})) {{\n    bytes_level_replay::replay_leaf_bl_of({}, {}, {k_in}, {p_list_expr}, {m_list_expr}, {l_in}, bytes_level_replay::next_edits({l_in}), refl, {instrs_thm}())\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok((*end_pos, thm))
                }
                ReplayTree::Seq { first, mid_pos, mid_known, rest } => {
                    let Bd::Seq(bd_first, bd_rest) = p_bd else { return Err(bad("replay steps")) };
                    let (pf, pr) = children(self.p_defs, p_node)?;
                    let (mf, mr) = children(self.m_defs, m_node)?;
                    let i = self.fresh();
                    let kn = format!("{}_rk_{}_{i}", self.p, self.k);
                    self.text.push_str(&format!("fn {kn}() → bytes_level_replay::Known {{ {mid_known} }}\n"));
                    let first_thm = self.emit_shaped(&pf, bd_first, &mf, pos, k_in, first, *mid_pos, &format!("{kn}()"))?;
                    let (end_pos, rest_thm) = self.emit(&pr, bd_rest, &mr, *mid_pos, &format!("{kn}()"), rest)?;
                    let cur_thm = format!("{}_rsq_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_mid = self.leaves_at(*mid_pos);
                    let l_end = self.leaves_at(end_pos);
                    self.text.push_str(&format!(
                        "theorem {cur_thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}).map(bytes_level_replay::shaped_bl) = Some(bytes_level_replay::BodyLeaves({m_node}(), {l_end})) {{\n    bytes_level_replay::replay_seq_bl_of({}, {}, {k_in}, {pf}(), {pr}(), {l_in}, {mf}(), {mr}(), {l_mid}, {l_end}, {kn}(), {first_thm}(), {rest_thm}())\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok((end_pos, cur_thm))
                }
                ReplayTree::Branch { cond, yes, no } => {
                    let Bd::Branch(_, bd_y, bd_n) = p_bd else { return Err(bad("replay steps")) };
                    let (py, pn) = children(self.p_defs, p_node)?;
                    let (my, mn) = children(self.m_defs, m_node)?;
                    let i = self.fresh();
                    let kwy = format!("{}_rkw_{}_{i}y", self.p, self.k);
                    let kwn = format!("{}_rkw_{}_{i}n", self.p, self.k);
                    self.text.push_str(&format!("fn {kwy}() → bytes_level_replay::Known {{ ({k_in}).when({cond}, True) }}\n"));
                    self.text.push_str(&format!("fn {kwn}() → bytes_level_replay::Known {{ ({k_in}).when({cond}, False) }}\n"));
                    let (yes_end, yes_thm) = self.emit(&py, bd_y, &my, pos, &format!("{kwy}()"), yes)?;
                    let (no_end, no_thm) = self.emit(&pn, bd_n, &mn, yes_end, &format!("{kwn}()"), no)?;
                    let cur_thm = format!("{}_rbr_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_yes = self.leaves_at(yes_end);
                    let l_no = self.leaves_at(no_end);
                    self.text.push_str(&format!(
                        "theorem {cur_thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}).map(bytes_level_replay::shaped_bl) = Some(bytes_level_replay::BodyLeaves({m_node}(), {l_no})) {{\n    bytes_level_replay::replay_branch_bl_of({}, {}, {k_in}, {cond}, {py}(), {pn}(), {l_in}, {my}(), {mn}(), {l_yes}, {l_no}, refl, refl, {yes_thm}(), {no_thm}())\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok((no_end, cur_thm))
                }
                ReplayTree::Loop { header, inner } => {
                    let Bd::Loop { inputs, parameters, inner: bd_inner, outputs } = p_bd else {
                        return Err(bad("replay steps"));
                    };
                    let pi = only_child(self.p_defs, p_node)?;
                    let mi = only_child(self.m_defs, m_node)?;
                    let i = self.fresh();
                    let (hkn, hthm) = self.emit_loop_header(i, k_in, inputs, parameters, &pi, header);
                    let (end_pos, inner_thm) = self.emit(&pi, bd_inner, &mi, pos, &format!("{hkn}()"), inner)?;
                    let cur_thm = format!("{}_rlp_{}_{i}", self.p, self.k);
                    let l_in = self.leaves_at(pos);
                    let l_end = self.leaves_at(end_pos);
                    self.text.push_str(&format!(
                        "theorem {cur_thm}(): bytes_level_replay::replay_body({}, {}, {k_in}, {p_node}(), {l_in}).map(bytes_level_replay::shaped_bl) = Some(bytes_level_replay::BodyLeaves({m_node}(), {l_end})) {{\n    bytes_level_replay::replay_loop_bl_of({}, {}, {k_in}, {inputs}, {parameters}, {pi}(), {outputs}, {l_in}, {hkn}(), {mi}(), {l_end}, refl, {hthm}(), {inner_thm}())\n}}\n",
                        self.rules, self.live, self.rules, self.live,
                    ));
                    Ok((end_pos, cur_thm))
                }
                ReplayTree::BranchShaped { .. } => Err(bad("replay steps")),
            }
        }
    }
    let live = if hoisted_leaves { format!("{p}_live_{k}()") } else { format!("({plan}).live") };
    let mut ctx = Ctx { text, p, k, plan, rules, hoisted_leaves, live, p_defs, m_defs, next: 0 };
    let (end_pos, root_thm) = ctx.emit(p_root, p_bd, m_root, 0, "bytes_level_replay::Known::none()", tree)?;
    let end_leaves = ctx.leaves_at(end_pos);
    ctx.text.push_str(&format!(
        "theorem {p}_replay_run_{k}(): bytes_level_replay::replay_routine({rules}, {p}_prep_{k}(), {plan}) = Some({p}_mid_{k}()) {{\n    bytes_level_replay::replay_routine_bl_of({rules}, {p}_prep_{k}(), {plan}, {m_root}(), {end_leaves}, refl, {root_thm}())\n}}\n",
    ));
    Ok(())
}

pub(crate) type BodyDefs = Vec<Option<(String, String)>>;

impl ReplayData {
    pub(crate) fn literals(&self, t: &mut String, p: &str) -> (BodyDefs, BodyDefs) {
        let n = self.inputs.len();
        let input_prefix = format!("{p}_input");
        for (k, input) in self.inputs.iter().enumerate() {
            if let Some((params, tree, results)) = input {
                let (body, defs) = define_body(n, &input_prefix, k, tree, None);
                t.push_str(&defs);
                t.push_str(&format!("fn {p}_input_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
            }
        }
        let prep_prefix = format!("{p}_prep");
        let mut prep_meta: Vec<Option<(String, String)>> = vec![None; n];
        for (k, prep) in self.preps.iter().enumerate() {
            if let Some((params, tree, results)) = prep {
                let (body, defs) = define_body(n, &prep_prefix, k, tree, None);
                t.push_str(&defs);
                t.push_str(&format!("fn {p}_prep_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
                prep_meta[k] = Some((body, defs));
            }
        }
        let mid_prefix = format!("{p}_mid");
        let mut mid_meta: Vec<Option<(String, String)>> = vec![None; n];
        for (k, mid) in self.mids.iter().enumerate() {
            if let Some((params, tree, results)) = mid {
                let (body, defs) = define_body(n, &mid_prefix, k, tree, None);
                t.push_str(&defs);
                t.push_str(&format!("fn {p}_mid_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
                mid_meta[k] = Some((body, defs));
            }
        }
        let post1_prefix = format!("{p}_post1");
        for (k, post1) in self.post1s.iter().enumerate() {
            if let Some((params, tree, results)) = post1 {
                let (body, defs) = define_body(n, &post1_prefix, k, tree, None);
                t.push_str(&defs);
                t.push_str(&format!("fn {p}_post1_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
            }
        }
        let post2_prefix = format!("{p}_post2");
        for (k, post2) in self.post2s.iter().enumerate() {
            if let Some((params, tree, results)) = post2 {
                let (body, defs) = define_body(n, &post2_prefix, k, tree, None);
                t.push_str(&defs);
                t.push_str(&format!("fn {p}_post2_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
            }
        }
        for (k, chain) in self.post_chains.iter().enumerate() {
            for (idx, (params, tree, results)) in chain.iter().enumerate() {
                let pfx = format!("{p}_post_{idx}");
                let (body, defs) = define_body(n, &pfx, k, tree, None);
                t.push_str(&defs);
                t.push_str(&format!("fn {p}_post_{k}_{idx}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
            }
        }
        (prep_meta, mid_meta)
    }

    pub(crate) fn prove(&self, text: &mut String, p: &str, k: usize, plan: &str, hoisted_leaves: bool,
        meta: Option<(&[Option<(String, String)>], &[Option<(String, String)>])>) -> Result<(), String> {
        let patches = format!("{p}_patches()");
        let rules = format!("{p}_rules()");
        let opts_replay = format!("patches := {patches}, table := {rules}");
        if self.mids[k].is_some() {
            if self.preps[k].is_some() {
                text.push_str(&format!("theorem {p}_replay_prep_{k}(): bytes_level_pipeline::prep_words({p}_input_{k}(), {p}_merge(), patches := {patches}) = {p}_prep_{k}() {{ refl }}\n"));
                if let Some(tree) = &self.replay_steps[k] {
                    let Some((p_meta, m_meta)) = meta else { return Err(bad("replay steps")) };
                    let (Some((p_root, p_defs)), Some((m_root, m_defs)), Some((_, p_bd, _))) = (&p_meta[k], &m_meta[k], &self.preps[k]) else {
                        return Err(bad("replay steps"));
                    };
                    emit_staged_replay_run(text, p, k, plan, &rules, hoisted_leaves, p_root, p_defs, p_bd, m_root, m_defs, tree)?;
                } else {
                    text.push_str(&format!("theorem {p}_replay_run_{k}(): bytes_level_replay::replay_routine({rules}, {p}_prep_{k}(), {plan}) = Some({p}_mid_{k}()) {{ refl }}\n"));
                }
                text.push_str(&format!("theorem {p}_replay_core_{k}(): bytes_level_pipeline::replay_core({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_mid_{k}()) {{ replay_core_of({p}_input_{k}(), {p}_merge(), {plan}, {p}_prep_{k}(), {p}_mid_{k}(), {p}_replay_prep_{k}(), {p}_replay_run_{k}(), {opts_replay}) }}\n"));
            } else {
                text.push_str(&format!("theorem {p}_replay_core_{k}(): bytes_level_pipeline::replay_core({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_mid_{k}()) {{ refl }}\n"));
            }
            if self.post1s[k].is_some() && self.post2s[k].is_some() {
                text.push_str(&format!("theorem {p}_replay_post_b_{k}(): bytes_level_pipeline::post_branchless({p}_mid_{k}()) = {p}_post1_{k}() {{ refl }}\n"));
                text.push_str(&format!("theorem {p}_replay_post_p_{k}(): bytes_level_pipeline::post_prune({p}_post1_{k}()) = {p}_post2_{k}() {{ refl }}\n"));
                let m = self.post_chains[k].len();
                let h_last = if m == 0 {
                    let start = self.post2_starts.get(k).copied().unwrap_or(0);
                    text.push_str(&format!("theorem {p}_replay_post_hs_{k}(): bytes_level_pipeline::post_hoist_start({p}_post2_{k}()) = {start} {{ refl }}\n"));
                    text.push_str(&format!("theorem {p}_replay_post_hf_{k}(): bytes_level_pipeline::post_hoist_from({p}_post2_{k}(), {start}) = {p}_post2_{k}() {{ refl }}\n"));
                    text.push_str(&format!("theorem {p}_replay_post_h_{k}(): bytes_level_pipeline::post_hoist({p}_post2_{k}()) = {p}_post2_{k}() {{ bytes_level_pipeline::post_hoist_of({p}_post2_{k}(), {p}_post2_{k}(), {start}, {p}_replay_post_hs_{k}(), {p}_replay_post_hf_{k}()) }}\n"));
                    format!("{p}_post2_{k}()")
                } else {
                    let node = |i: usize| if i == 0 { format!("{p}_post2_{k}()") } else { format!("{p}_post_{k}_{}()", i - 1) };
                    for i in 0..m {
                        text.push_str(&format!("theorem {p}_replay_hl_{k}_{i}(): {}.hoist_once_with(None) = {} {{ refl }}\n", node(i), node(i + 1)));
                    }
                    let mut hl_proof = if m >= 4 {
                        "refl".to_string()
                    } else {
                        text.push_str(&format!("theorem {p}_replay_hfix_{k}(): {}.hoist_once_with(None) = {} {{ refl }}\n", node(m), node(m)));
                        format!("{}.hoist_rounds_fix({}, {p}_replay_hfix_{k}())", node(m), 4 - m)
                    };
                    for i in (0..m).rev() {
                        hl_proof = format!("{}.hoist_rounds_step({}, {}, {}, {p}_replay_hl_{k}_{i}(), {hl_proof})", node(i), 3 - i, node(i + 1), node(m));
                    }
                    text.push_str(&format!("theorem {p}_replay_post_h_{k}(): bytes_level_pipeline::post_hoist({p}_post2_{k}()) = {} {{ {hl_proof} }}\n", node(m)));
                    node(m)
                };
                text.push_str(&format!("theorem {p}_replay_post_u_{k}(): bytes_level_pipeline::post_unroll({h_last}) = {p}_r{k}() {{ refl }}\n"));
                text.push_str(&format!("theorem {p}_replay_post_{k}(): bytes_level_pipeline::post_words({p}_mid_{k}(), {p}_merge()) = {p}_r{k}() {{ bytes_level_pipeline::post_words_of({p}_mid_{k}(), {p}_post1_{k}(), {p}_post2_{k}(), {h_last}, {p}_r{k}(), {p}_replay_post_b_{k}(), {p}_replay_post_p_{k}(), {p}_replay_post_h_{k}(), {p}_replay_post_u_{k}()) }}\n"));
            } else {
                text.push_str(&format!("theorem {p}_replay_post_{k}(): bytes_level_pipeline::post_words({p}_mid_{k}(), {p}_merge()) = {p}_r{k}() {{ refl }}\n"));
            }
            text.push_str(&format!("theorem {p}_replay_{k}(): bytes_level_pipeline::replay_words({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_r{k}()) {{ replay_words_of({p}_input_{k}(), {p}_merge(), {plan}, {p}_mid_{k}(), {p}_r{k}(), {p}_replay_core_{k}(), {p}_replay_post_{k}(), {opts_replay}) }}\n"));
        } else {
            text.push_str(&format!("theorem {p}_replay_{k}(): bytes_level_pipeline::replay_words({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_r{k}()) {{ refl }}\n"));
        }
        Ok(())
    }
}

// Both probes define oc_merge and oc_pack before this fragment.
pub(crate) fn probe() -> String {
    r#"fn oc_body_leaves(b: bytes_level::Body) → Nat {
    match b {
        Leaf(_) => 1,
        Seq(a, c) => oc_body_leaves(a) + oc_body_leaves(c),
        Branch(_, y, n) => oc_body_leaves(y) + oc_body_leaves(n),
        Loop(_, _, inner, _) => oc_body_leaves(inner),
        _ => 0,
    }
}

fn oc_body_has_big_leaf(b: bytes_level::Body) → Bool {
    match b {
        Leaf(xs) => !xs.len().leb(16),
        Seq(a, c) => oc_body_has_big_leaf(a) || oc_body_has_big_leaf(c),
        Branch(_, y, n) => oc_body_has_big_leaf(y) || oc_body_has_big_leaf(n),
        Loop(_, _, inner, _) => oc_body_has_big_leaf(inner),
        _ => False,
    }
}

fn oc_has_big_loop(b: bytes_level::Body) → Bool {
    match b {
        Seq(a, c) => oc_has_big_loop(a) || oc_has_big_loop(c),
        Branch(_, y, n) => oc_has_big_loop(y) || oc_has_big_loop(n),
        Loop(_, _, inner, _) => !oc_body_leaves(inner).leb(12),
        _ => False,
    }
}

fn oc_has_loop(b: bytes_level::Body) → Bool {
    match b {
        Seq(a, c) => oc_has_loop(a) || oc_has_loop(c),
        Branch(_, y, n) => oc_has_loop(y) || oc_has_loop(n),
        Loop(_, _, _, _) => True,
        _ => False,
    }
}

fn oc_needs_stage_with(r: bytes_level::Routine, passes: List<bytes_level_agree::LoopPass>) → Bool {
    let mb = match oc_merge() { True => r.merged_with(passes), False => r }.body;
    !r.body.size().leb(REPLAY_LIMIT) || (oc_has_big_loop(mb) || oc_body_has_big_leaf(mb))
}

record OcReplayRes { tree: List<Nat>, out: bytes_level_replay::Shaped }

record OcChunkRes { count: Nat, spelled: List<Nat>, out_ys: List<bytes_level::Instr>, out_known: bytes_level_replay::Known }

record OcReplayPack {
    inputs: List<Nat>,
    preps: List<Nat>,
    mids: List<Nat>,
    post1s: List<Nat>,
    post2s: List<Nat>,
    post2_starts: List<Nat>,
    post_as: List<Nat>,
    steps: List<Nat>,
}

fn oc_spell_rel(r: bytes_level_replay::Rel) → List<Nat> {
    match r {
        ScaleLe(s, l, a, b) => [0, s, l, a, b],
        AtMost(x, hi) => [1, x, hi],
    }
}

fn oc_spell_header_fact(f: bytes_level_replay::HeaderFact) → List<Nat> {
    match f {
        HEqual(x, y) => [0, x, y],
        HConst(x, c) => [1, x, c],
        HShr(x, y, sh) => [2, x, y, sh],
        HNonZero(x, b, z) => [3, x, b, z],
        HBelow(x, y, lb, nb) => [4, x, y, lb, nb],
        HRel(r) => Cons(5, oc_spell_rel(r)),
    }
}

fn oc_spell_header_facts(fs: List<bytes_level_replay::HeaderFact>, tail: List<Nat>) → List<Nat> {
    Cons(fs.len(), fs.foldr(λ (f: bytes_level_replay::HeaderFact) (acc: List<Nat>) => oc_spell_header_fact(f) ++ acc, tail))
}

fn oc_spell_rels(rs: List<bytes_level_replay::Rel>, tail: List<Nat>) → List<Nat> {
    Cons(rs.len(), rs.foldr(λ (r: bytes_level_replay::Rel) (acc: List<Nat>) => oc_spell_rel(r) ++ acc, tail))
}

fn oc_spell_guard(g: bytes_level_replay::Guard, tail: List<Nat>) → List<Nat> {
    Cons(g.id, Cons(g.excluded, oc_spell_rels(g.rels, tail)))
}

fn oc_spell_guards(gs: List<bytes_level_replay::Guard>, tail: List<Nat>) → List<Nat> {
    Cons(gs.len(), gs.foldr(λ (g: bytes_level_replay::Guard) (acc: List<Nat>) => oc_spell_guard(g, acc), tail))
}

fn oc_spell_known(k: bytes_level_replay::Known) → List<Nat> {
    let tail = oc_spell_guards(k.guards, oc_spell_rels(k.rels, Nil));
    Cons(k.facts.len(), k.facts.foldr(λ (n: function_ir::Node) (acc: List<Nat>) => n.spelled_node() ++ acc,
        match k.stored { None => Cons(0, tail), Some(s) => Cons(1, Cons(s.place, Cons(s.value, Cons(s.bytes, tail)))) }))
}

fn oc_replay_leaf_res(table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    b: bytes_level::Body, leaves: List<List<bytes_level_replay::Edit>>) → Option<OcReplayRes> {
    match bytes_level_replay::replay_body(table, live, known, b, leaves) {
        None => None,
        Some(s) => Some(OcReplayRes([0, s.leaves.len()], s)),
    }
}

fn oc_leaf_chunks_go(fuel: Nat, table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    xs: List<bytes_level::Instr>, edits: List<bytes_level_replay::Edit>) → Option<OcChunkRes> {
    match fuel {
        Zero => match bytes_level_replay::replay_instrs(table, live, known, xs, edits) {
            None => None,
            Some(ys) => Some(OcChunkRes(0, bytes_level::Leaf(ys).spelled(), ys, known.through(xs))),
        },
        Succ(more) => match !xs.len().leb(16) && (!edits.len().leb(16) && bytes_level_replay::edits_plain(edits.take(16))) {
            False => match bytes_level_replay::replay_instrs(table, live, known, xs, edits) {
                None => None,
                Some(ys) => Some(OcChunkRes(0, bytes_level::Leaf(ys).spelled(), ys, known.through(xs))),
            },
            True => {
                let xs1 = xs.take(16);
                let e1 = edits.take(16);
                match bytes_level_replay::replay_instrs(table, live, known, xs1, e1) {
                    None => None,
                    Some(y1) => {
                        let k1 = known.through(xs1);
                        match oc_leaf_chunks_go(more, table, live, k1, xs.drop(16), edits.drop(16)) {
                            None => None,
                            Some(p) => Some(OcChunkRes(Succ(p.count),
                                bytes_level::Leaf(y1).spelled() ++ (oc_spell_known(k1) ++ p.spelled),
                                y1 ++ p.out_ys, p.out_known)),
                        }
                    },
                }
            },
        },
    }
}

fn oc_replay_leaf_chunked_res(table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    xs: List<bytes_level::Instr>, leaves: List<List<bytes_level_replay::Edit>>) → Option<OcReplayRes> {
    let edits = bytes_level_replay::next_edits(leaves);
    match !xs.len().leb(16) && (!edits.len().leb(16) && bytes_level_replay::edits_plain(edits.take(16))) {
        False => oc_replay_leaf_res(table, live, known, bytes_level::Leaf(xs), leaves),
        True => match oc_leaf_chunks_go(xs.len(), table, live, known, xs, edits) {
            None => None,
            Some(p) => {
                let rest = bytes_level_replay::rest_edits(leaves);
                Some(OcReplayRes(
                    Cons(5, Cons(rest.len(), Cons(p.count, p.spelled))),
                    bytes_level_replay::Shaped(bytes_level::Leaf(p.out_ys), rest, p.out_known)))
            },
        },
    }
}

// Single-pass staged replay tree + final `Shaped` output: each leaf runs
// `replay_body` once instead of O(depth) times. A loop (tag 3) records the
// candidate lists, both intermediate rounds and the final header facts,
// then the checked knowledge and subtree. See HeaderRounds.
fn oc_replay_tree_res(shaped: Bool, table: List<function_ir_replay::Rule>, live: bytes_level_agree::Live, known: bytes_level_replay::Known,
    body: bytes_level::Body, leaves: List<List<bytes_level_replay::Edit>>) → Option<OcReplayRes> {
    match body {
        Seq(first, rest) => match (oc_body_leaves(first) + oc_body_leaves(rest)).leb(20) && (!oc_has_loop(Seq(first, rest)) && !oc_body_has_big_leaf(Seq(first, rest))) {
            True => oc_replay_leaf_res(table, live, known, Seq(first, rest), leaves),
            False => match oc_replay_tree_res(True, table, live, known, first, leaves) {
                None => None,
                Some(rf) => match oc_replay_tree_res(shaped, table, live, rf.out.known, rest, rf.out.leaves) {
                    None => None,
                    Some(rr) => Some(OcReplayRes(
                        Cons(1, rf.tree ++ (Cons(rf.out.leaves.len(), oc_spell_known(rf.out.known)) ++ rr.tree)),
                        bytes_level_replay::Shaped(bytes_level::Seq(rf.out.body, rr.out.body), rr.out.leaves, rr.out.known))),
                },
            },
        },
        Branch(cond, yes, no) => match ((oc_body_leaves(yes) + oc_body_leaves(no)).leb(20) && (!oc_has_loop(Branch(cond, yes, no)) && !oc_body_has_big_leaf(Branch(cond, yes, no)))) || (bytes_level_replay::is_prune(bytes_level_replay::next_edits(leaves)) || !bytes_level_agree::Live::has(live, 1, cond)) {
            True => oc_replay_leaf_res(table, live, known, Branch(cond, yes, no), leaves),
            False => match oc_replay_tree_res(shaped, table, live, known.when(cond, True), yes, leaves) {
                None => None,
                Some(ry) => match oc_replay_tree_res(shaped, table, live, known.when(cond, False), no, ry.out.leaves) {
                    None => None,
                    Some(rn) => match shaped {
                        False => Some(OcReplayRes(
                            Cons(2, Cons(cond, ry.tree ++ rn.tree)),
                            bytes_level_replay::Shaped(bytes_level::Branch(cond, ry.out.body, rn.out.body), rn.out.leaves, bytes_level_replay::Known::none()))),
                        True => Some(OcReplayRes(
                            Cons(4, Cons(cond, Cons(ry.out.leaves.len(), oc_spell_known(ry.out.known) ++ (ry.tree ++ (Cons(rn.out.leaves.len(), oc_spell_known(rn.out.known) ++ rn.tree)))))),
                            bytes_level_replay::Shaped(bytes_level::Branch(cond, ry.out.body, rn.out.body), rn.out.leaves, ry.out.known.meet(rn.out.known)))),
                    },
                },
            },
        },
        Loop(ins, ps, inner, outs) => match live.covers(bytes_level_agree::word_views(ins)) && live.covers(inner.turn_views()) {
            False => None,
            True => {
                let cs = bytes_level_replay::header_candidates(known, ins, ps, inner);
                let first = bytes_level_replay::header_filter(ps, inner, cs.base, cs.step);
                let second = bytes_level_replay::header_second(ps, inner, cs, first);
                let hfs = bytes_level_replay::header_finish(ps, inner, cs, first, second);
                let hk = bytes_level_replay::header_use(known, ins, ps, inner, hfs);
                match oc_replay_tree_res(False, table, live, hk, inner, leaves) {
                    None => None,
                    Some(ri) => Some(OcReplayRes(
                        Cons(3, oc_spell_header_facts(cs.base, oc_spell_header_facts(cs.step,
                            oc_spell_header_facts(first, oc_spell_header_facts(second,
                            oc_spell_header_facts(hfs, oc_spell_known(hk) ++ ri.tree)))))),
                        bytes_level_replay::Shaped(bytes_level::Loop(ins, ps, ri.out.body, outs), ri.out.leaves, known.returned(outs)))),
                }
            },
        },
        Leaf(xs) => oc_replay_leaf_chunked_res(table, live, known, xs, leaves),
        Call(f, a, o) => oc_replay_leaf_res(table, live, known, Call(f, a, o), leaves),
        Sys(c) => oc_replay_leaf_res(table, live, known, Sys(c), leaves),
        Exit(s) => oc_replay_leaf_res(table, live, known, Exit(s), leaves),
        Again(a) => oc_replay_leaf_res(table, live, known, Again(a), leaves),
        Leave(l) => oc_replay_leaf_res(table, live, known, Leave(l), leaves),
    }
}

fn oc_hoist_chain(k: Nat, r: bytes_level::Routine) → List<Nat> {
    match k {
        Zero => Nil,
        Succ(rest) => match r.hoist_once_count() {
            Zero => Nil,
            Succ(_) => shared(r.hoist_once_with(None), λ r1 =>
                shared(r1.spelled(), λ s1 => oc_pack(s1, oc_hoist_chain(rest, r1)))),
        },
    }
}

fn oc_pack_post(ins, prs, mds: List<Nat>, mid_r: bytes_level::Routine, sts_opt: Option<List<Nat>>, tail: OcReplayPack) → OcReplayPack {
    shared(bytes_level_pipeline::post_branchless(mid_r), λ p1 =>
    shared(p1.spelled(), λ sp1 =>
    shared(bytes_level_pipeline::post_prune(p1), λ p2 =>
    shared(p2.spelled(), λ sp2 =>
    shared(bytes_level_pipeline::post_hoist_start(p2), λ p2s =>
    shared(oc_hoist_chain(4, p2), λ pas =>
    OcReplayPack(
        oc_pack(ins, tail.inputs),
        oc_pack(prs, tail.preps),
        oc_pack(mds, tail.mids),
        oc_pack(sp1, tail.post1s),
        oc_pack(sp2, tail.post2s),
        Cons(p2s, tail.post2_starts),
        oc_pack(pas, tail.post_as),
        match sts_opt { None => Cons(0, tail.steps), Some(sts) => oc_pack(sts, tail.steps) })))))))
}

fn oc_pack_no_mid(ins, prs: List<Nat>, tail: OcReplayPack) → OcReplayPack {
    OcReplayPack(oc_pack(ins, tail.inputs), oc_pack(prs, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps))
}

fn oc_replay_pack_of(passes: List<bytes_level_agree::LoopPass>, patches: bytes_level_staged::StagedWordPasses(), rules: bytes_level_staged::StagedRules(),
    rs: List<bytes_level::Routine>, ps: List<bytes_level_replay::RoutinePlan>) → OcReplayPack {
    match rs {
        Nil => OcReplayPack(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil),
        Cons(r, rrest) => match ps {
            Nil => {
                let tail = oc_replay_pack_of(passes, patches, rules, rrest, Nil);
                match bytes_level_pipeline::stage_input(r, oc_merge(), oc_needs_stage_with(r, passes), passes := passes, patches := patches) {
                    None => OcReplayPack(Cons(0, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                    Some(input) => shared(input.spelled(), λ ins => match oc_merge() {
                        False => OcReplayPack(oc_pack(ins, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                        True => shared(bytes_level_pipeline::prep_words(input, True, patches := patches).spelled(), λ prs =>
                            oc_pack_no_mid(ins, prs, tail)),
                    }),
                }
            },
            Cons(plan, prest) => {
                let tail = oc_replay_pack_of(passes, patches, rules, rrest, prest);
                match bytes_level_pipeline::stage_input(r, oc_merge(), oc_needs_stage_with(r, passes), passes := passes, patches := patches) {
                    None => OcReplayPack(Cons(0, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                    Some(input) => shared(input.spelled(), λ ins => match oc_merge() {
                        False => OcReplayPack(oc_pack(ins, tail.inputs), Cons(0, tail.preps), Cons(0, tail.mids), Cons(0, tail.post1s), Cons(0, tail.post2s), Cons(0, tail.post2_starts), Cons(0, tail.post_as), Cons(0, tail.steps)),
                        True => shared(bytes_level_pipeline::prep_words(input, True, patches := patches), λ prep =>
                            shared(prep.spelled(), λ prs =>
                            match oc_body_leaves(prep.body).leb(45) && (!oc_has_big_loop(prep.body) && !oc_body_has_big_leaf(prep.body)) {
                                True => match bytes_level_replay::replay_routine(rules, prep, plan) {
                                    None => oc_pack_no_mid(ins, prs, tail),
                                    Some(mid) => shared(mid.spelled(), λ mds =>
                                        oc_pack_post(ins, prs, mds, mid, None, tail)),
                                },
                                False => match plan.live.covers(bytes_level_agree::word_views(prep.results)) {
                                    False => oc_pack_no_mid(ins, prs, tail),
                                    True => match oc_replay_tree_res(False, rules, plan.live, bytes_level_replay::Known::none(), prep.body, plan.leaves) {
                                        None => oc_pack_no_mid(ins, prs, tail),
                                        Some(res) =>
                                            shared(bytes_level::Routine(prep.parameters, res.out.body, prep.results), λ mid_r =>
                                            shared(mid_r.spelled(), λ mds =>
                                            match res.tree {
                                                Nil => oc_pack_post(ins, prs, mds, mid_r, None, tail),
                                                Cons(h, t) => oc_pack_post(ins, prs, mds, mid_r, Some(Cons(plan.leaves.len(), Cons(h, t))), tail),
                                            })),
                                    },
                                },
                            })),
                    }),
                }
            },
        },
    }
}

fn oc_replay_pack(placed: Option<bytes_level::Program>, plans: List<bytes_level_replay::RoutinePlan>) → OcReplayPack {
    match placed {
        None => OcReplayPack(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil),
        Some(p) => oc_replay_pack_of(bytes_level_staged::staged_loop_passes(), bytes_level_staged::staged_word_passes(), bytes_level_pipeline::owned_rules(), p.routines, plans),
    }
}

fn oc_routines_of(rs: List<bytes_level::Routine>) → List<Nat> {
    rs.foldr(λ (r: bytes_level::Routine) (acc: List<Nat>) => { let s = r.spelled(); Cons(s.len(), s) ++ acc }, Nil)
}
"#.replace("REPLAY_LIMIT", &REPLAY_LIMIT.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loop_replay_keeps_the_five_header_lists_in_probe_order() {
        let mut words = vec![0, 1, 3]; // payload length, one leaf, Loop
        for i in 0..5 {
            words.extend([1, 1, i, 9]); // [HConst(i, 9)]
        }
        words.extend([0, 0, 0, 0, 0, 0]); // Known::none(), Leaf with nothing left
        words[0] = (words.len() - 1) as u64;
        let steps = replay_steps(&words, 1).unwrap();
        let [Some(ReplayTree::Loop { header, inner })] = steps.as_slice() else { panic!("expected loop") };
        for (i, facts) in [&header.base, &header.step, &header.first, &header.second, &header.facts].iter().enumerate() {
            assert_eq!(facts.as_str(), format!("[bytes_level_replay::HConst({i}, 9)]"));
        }
        assert!(matches!(**inner, ReplayTree::Leaf { end_pos: 1 }));
        // An old probe with only the final list cannot supply the rounds.
        words.drain(3..19);
        words[0] = (words.len() - 1) as u64;
        assert!(replay_steps(&words, 1).is_err());
    }

    #[test]
    fn hoisted_plans_chain_leaves_without_duplication() {
        let plans = vec![
            RoutinePlanLit {
                live: "Live::All".into(),
                leaves: (0..6).map(|i| format!("[Edit::Rule({i}, [])]")).collect(),
            },
            RoutinePlanLit {
                live: "Live::All".into(),
                leaves: vec!["[Edit::Keep]".into()],
            },
        ];
        let tree = ReplayTree::Seq {
            first: Box::new(ReplayTree::Leaf { end_pos: 2 }),
            mid_pos: 2,
            mid_known: "bytes_level_replay::Known::none()".into(),
            rest: Box::new(ReplayTree::Seq {
                first: Box::new(ReplayTree::Leaf { end_pos: 4 }),
                mid_pos: 4,
                mid_known: "bytes_level_replay::Known::none()".into(),
                rest: Box::new(ReplayTree::Leaf { end_pos: 6 }),
            }),
        };
        let mut out = String::new();
        emit_hoisted_plans(&mut out, "p", &plans, &[Some(tree), None]).unwrap();
        for i in 0..6 {
            assert_eq!(out.matches(&format!("Edit::Rule({i}, [])")).count(), 1, "rule {i} duplicated:\n{out}");
        }
        assert!(out.contains("fn p_lf_0_6() → List<List<bytes_level_replay::Edit>> { [] }"), "{out}");
        assert!(out.contains("++ p_lf_0_6()"), "{out}");
        assert!(out.contains("++ p_lf_0_4()"), "{out}");
        assert!(out.contains("++ p_lf_0_2()"), "{out}");
        assert!(out.contains("fn p_plan_0() → bytes_level_replay::RoutinePlan { bytes_level_replay::RoutinePlan(p_live_0(), p_lf_0_0()) }"), "{out}");
        assert!(out.contains("fn p_plans() → List<bytes_level_replay::RoutinePlan> { p_plans_0() }"), "{out}");
    }
}
