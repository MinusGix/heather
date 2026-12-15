//! Assembly Performance Heatmap & Optimizer Pass-Impact Presentation system.
//!
//! Builds an instruction-level heat model over decoded x86-64 machine code
//! (`perf_obj::SymbolReport`) with exact backwards critical-path marking per
//! basic block, loop-depth weighting, and three presentation outputs:
//!
//! 1. ANSI / plain terminal heatmap (`render_terminal`, `render_terminal_compare`)
//! 2. Stable parseable JSON (`schema: "heather.perf.heatmap.v1"` and
//!    `"heather.perf.explain.v1"`)
//! 3. Self-contained interactive HTML presentation (`render_html`) with zero
//!    external dependencies, dark presentation styling, KPI cards, optional
//!    optimizer pass waterfall, side-by-side comparison mode, and hover tooltips.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::color;
use crate::perf_obj::{
    self, ControlFlow, CoreProfile, CoreStats, DecodedOp, SymbolReport, ceil_div,
};

pub(crate) const HEATMAP_SCHEMA: &str = "heather.perf.heatmap.v1";
pub(crate) const EXPLAIN_SCHEMA: &str = "heather.perf.explain.v1";

// ---------------------------------------------------------------------------
// Instruction-level heatmap model

#[derive(Clone, Debug)]
pub(crate) struct HeatmapInsn {
    pub(crate) offset: usize,
    pub(crate) len: usize,
    pub(crate) bytes_hex: String,
    pub(crate) mnemonic: &'static str,
    pub(crate) disasm: String,
    pub(crate) block_id: usize,
    pub(crate) loop_depth: usize,
    pub(crate) latency: u64,
    pub(crate) uops: u64,
    pub(crate) ports: Vec<&'static str>,
    pub(crate) on_critical_path: bool,
    pub(crate) start_cyc: u64,
    pub(crate) end_cyc: u64,
    pub(crate) is_spill: bool,
    pub(crate) is_cond_branch: bool,
    pub(crate) branch_target: Option<usize>,
    pub(crate) expected_misp_cyc: f64,
    pub(crate) heat_cyc: f64,
    pub(crate) heat_norm: f64,
}

#[derive(Clone, Debug)]
pub(crate) struct HeatmapBlock {
    pub(crate) id: usize,
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) loop_depth: usize,
    pub(crate) loop_ids: Vec<usize>,
    pub(crate) stats: CoreStats,
    pub(crate) insn_indices: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct SymbolHeatmap {
    pub(crate) report: SymbolReport,
    pub(crate) blocks: Vec<HeatmapBlock>,
    pub(crate) instructions: Vec<HeatmapInsn>,
    pub(crate) max_heat_cyc: f64,
}

// ---------------------------------------------------------------------------
// Optimizer pass-impact waterfall & explain summary

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct StageDelta {
    pub(crate) code_bytes: i64,
    pub(crate) instructions: i64,
    pub(crate) uops: i64,
    pub(crate) spills: i64,
    pub(crate) cond_branches: i64,
    pub(crate) critical_path_cyc: i64,
    pub(crate) throughput_x100: i64,
    pub(crate) predicted_x100: i64,
    pub(crate) expected_x100: i64,
}

impl StageDelta {
    pub(crate) fn between(prev: &CoreStats, next: &CoreStats) -> Self {
        Self {
            code_bytes: next.code_bytes as i64 - prev.code_bytes as i64,
            instructions: next.instr_count as i64 - prev.instr_count as i64,
            uops: next.uop_count as i64 - prev.uop_count as i64,
            spills: next.spills as i64 - prev.spills as i64,
            cond_branches: next.branches as i64 - prev.branches as i64,
            critical_path_cyc: next.critical_path as i64 - prev.critical_path as i64,
            throughput_x100: next.throughput_x100 as i64 - prev.throughput_x100 as i64,
            predicted_x100: next.predicted_x100 as i64 - prev.predicted_x100 as i64,
            expected_x100: next.expected_x100 as i64 - prev.expected_x100 as i64,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct PassStage {
    pub(crate) stage: String,
    pub(crate) label: String,
    pub(crate) measured: bool,
    pub(crate) stats: CoreStats,
    pub(crate) delta_prev: Option<StageDelta>,
}

#[derive(Clone, Debug)]
pub(crate) struct PassWaterfall {
    pub(crate) stages: Vec<PassStage>,
    pub(crate) total_delta: Option<StageDelta>,
    pub(crate) notes: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct EditCounts {
    pub(crate) loop_passes: usize,
    pub(crate) word_passes: usize,
    pub(crate) versionings: usize,
    pub(crate) schedule_decisions: usize,
    pub(crate) rules: usize,
    pub(crate) folds: usize,
    pub(crate) drops: usize,
    pub(crate) forwards: usize,
    pub(crate) drop_stores: usize,
    pub(crate) prunes: usize,
    pub(crate) reuses: usize,
    pub(crate) licm_hoisted: usize,
    pub(crate) rejected: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct BlockedOpportunity {
    pub(crate) routine: usize,
    pub(crate) kind: String,
    pub(crate) loop_depth: usize,
    pub(crate) expr: String,
    pub(crate) blocked_rules: Vec<String>,
    pub(crate) known_facts: String,
    pub(crate) est_cyc_impact: f64,
    pub(crate) suggestion: String,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ExplainSummary {
    pub(crate) loop_passes_applied: Vec<String>,
    pub(crate) word_passes_applied: Vec<String>,
    pub(crate) loop_versionings: Vec<String>,
    pub(crate) schedule_decisions: Vec<String>,
    pub(crate) replay_edits: Vec<String>,
    pub(crate) rejected_candidates: Vec<String>,
    pub(crate) counts: EditCounts,
    pub(crate) raw_lines: Vec<String>,
}

pub(crate) struct ExplainJsonMeta<'a> {
    pub(crate) module: &'a str,
    pub(crate) function: &'a str,
    pub(crate) signature: &'a str,
    pub(crate) routines: usize,
    pub(crate) program_bytes: usize,
    pub(crate) start_bytes: usize,
    pub(crate) stack_budget: u64,
    pub(crate) optimized: bool,
    pub(crate) certified: bool,
    pub(crate) certificate_path: Option<&'a str>,
    pub(crate) asm_path: Option<&'a str>,
    pub(crate) elf_path: Option<&'a str>,
}

// ---------------------------------------------------------------------------
// Core DAG critical-path analysis & heat scoring

fn op_ports(op: &DecodedOp) -> Vec<&'static str> {
    let mut ports = Vec::new();
    if op.alu_work > 0 { ports.push("ALU"); }
    if op.load_work > 0 { ports.push("LD"); }
    if op.store_work > 0 { ports.push("ST"); }
    if op.branch_work > 0 { ports.push("BR"); }
    if op.mul_work > 0 { ports.push("MUL"); }
    if op.div_work > 0 { ports.push("DIV"); }
    ports
}

fn op_port_cyc(op: &DecodedOp, p: &CoreProfile) -> f64 {
    let ratio = |work: u64, pipes: u64| -> f64 {
        if work == 0 || pipes == 0 { 0.0 } else { work as f64 / pipes as f64 }
    };
    ratio(op.uops, p.issue_width)
        .max(ratio(op.alu_work, p.alu_pipes))
        .max(ratio(op.load_work, p.agu_load_pipes))
        .max(ratio(op.store_work, p.store_pipes))
        .max(ratio(op.branch_work, p.branch_pipes))
        .max(ratio(op.mul_work, p.mul_pipes))
        .max(op.div_work as f64)
}

fn bytes_to_hex(slice: &[u8]) -> String {
    let mut out = String::with_capacity(slice.len() * 3);
    for (idx, b) in slice.iter().enumerate() {
        if idx > 0 {
            out.push(' ');
        }
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Compute exact forward ready cycles and backwards critical-path marking
/// through a single basic block's register + flags dependency DAG.
fn block_critical_path(ops: &[&DecodedOp]) -> Vec<(u64, u64, bool)> {
    let n = ops.len();
    if n == 0 {
        return Vec::new();
    }
    let mut ready_reg: [(u64, Option<usize>); 16] = [(0, None); 16];
    let mut ready_flags: (u64, Option<usize>) = (0, None);
    let mut start_cyc = vec![0u64; n];
    let mut end_cyc = vec![0u64; n];
    let mut tight_preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut bb_crit = 0u64;

    for (i, op) in ops.iter().enumerate() {
        let mut cands: Vec<(u64, usize)> = Vec::new();
        let mut in_ready = 0u64;
        for &r in &op.reads {
            if (r as usize) < 16 {
                let (cyc, prod) = ready_reg[r as usize];
                if cyc > in_ready {
                    in_ready = cyc;
                }
                if let Some(p_idx) = prod {
                    cands.push((cyc, p_idx));
                }
            }
        }
        if op.reads_flags {
            let (cyc, prod) = ready_flags;
            if cyc > in_ready {
                in_ready = cyc;
            }
            if let Some(p_idx) = prod {
                cands.push((cyc, p_idx));
            }
        }
        for (cyc, p_idx) in cands {
            if cyc == in_ready && !tight_preds[i].contains(&p_idx) {
                tight_preds[i].push(p_idx);
            }
        }
        let out_ready = in_ready + op.latency;
        start_cyc[i] = in_ready;
        end_cyc[i] = out_ready;
        bb_crit = bb_crit.max(out_ready);
        for &w in &op.writes {
            if (w as usize) < 16 {
                ready_reg[w as usize] = (out_ready, Some(i));
            }
        }
        if op.writes_flags {
            ready_flags = (out_ready, Some(i));
        }
    }

    // Backwards walk from all instructions reaching `bb_crit`.
    let mut on_crit = vec![false; n];
    if bb_crit > 0 {
        let mut stack: Vec<usize> = Vec::new();
        for i in 0..n {
            if end_cyc[i] == bb_crit {
                stack.push(i);
            }
        }
        while let Some(u) = stack.pop() {
            if on_crit[u] {
                continue;
            }
            on_crit[u] = true;
            for &pred in &tight_preds[u] {
                if !on_crit[pred] {
                    stack.push(pred);
                }
            }
        }
    }

    (0..n).map(|i| (start_cyc[i], end_cyc[i], on_crit[i])).collect()
}

pub(crate) fn build_heatmap(report: SymbolReport, profile: &CoreProfile, misp_rate_pct: u64) -> SymbolHeatmap {
    let mut block_loops: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (li, lp) in report.loops.iter().enumerate() {
        for &bb_id in &lp.block_ids {
            block_loops.entry(bb_id).or_default().push(li);
        }
    }

    let mut instructions = Vec::with_capacity(report.ops.len());
    let mut blocks = Vec::with_capacity(report.blocks.len());
    let mut max_heat = 0.0f64;

    for bb in &report.blocks {
        let loop_ids = block_loops.remove(&bb.id).unwrap_or_default();
        let loop_depth = loop_ids.len();
        let loop_weight = 1.0 + loop_depth as f64;
        let bb_ops: Vec<&DecodedOp> = bb.op_indices.iter().map(|&idx| &report.ops[idx]).collect();
        let crit_info = block_critical_path(&bb_ops);
        let mut insn_indices = Vec::with_capacity(bb.op_indices.len());

        for (&op_idx, &(start_cyc, end_cyc, on_critical_path)) in bb.op_indices.iter().zip(crit_info.iter()) {
            let op = &report.ops[op_idx];
            let slice = report.raw_bytes.get(op.offset..op.offset + op.len).unwrap_or(&[]);
            let bytes_hex = bytes_to_hex(slice);
            let ports = op_ports(op);
            let expected_misp_cyc = if op.is_branch {
                (misp_rate_pct as f64 / 100.0) * (profile.branch_mispredict_cost as f64)
            } else {
                0.0
            };
            let port_cyc = op_port_cyc(op, profile);
            let base_cyc = if op.uops == 0 && op.latency == 0 {
                0.0
            } else if on_critical_path {
                (op.latency as f64).max(port_cyc)
            } else {
                0.35 * (op.latency as f64) + port_cyc
            };
            let heat_cyc = (base_cyc + expected_misp_cyc) * loop_weight;
            if heat_cyc > max_heat {
                max_heat = heat_cyc;
            }
            let branch_target = match op.flow {
                ControlFlow::Jcc(t) | ControlFlow::Jmp(t) | ControlFlow::Call(t) => Some(t),
                ControlFlow::Fallthrough | ControlFlow::Ret => None,
            };
            insn_indices.push(instructions.len());
            instructions.push(HeatmapInsn {
                offset: op.offset,
                len: op.len,
                bytes_hex,
                mnemonic: op.mnemonic,
                disasm: op.disasm.clone(),
                block_id: bb.id,
                loop_depth,
                latency: op.latency,
                uops: op.uops,
                ports,
                on_critical_path,
                start_cyc,
                end_cyc,
                is_spill: op.is_spill,
                is_cond_branch: op.is_branch,
                branch_target,
                expected_misp_cyc,
                heat_cyc,
                heat_norm: 0.0,
            });
        }

        blocks.push(HeatmapBlock {
            id: bb.id,
            start: bb.start,
            end: bb.end,
            loop_depth,
            loop_ids,
            stats: bb.stats.clone(),
            insn_indices,
        });
    }

    if max_heat > 0.0 {
        for insn in &mut instructions {
            insn.heat_norm = (insn.heat_cyc / max_heat).clamp(0.0, 1.0);
        }
    }

    SymbolHeatmap {
        report,
        blocks,
        instructions,
        max_heat_cyc: max_heat,
    }
}

/// Analyze raw x86-64 machine code bytes directly into a `SymbolHeatmap`
/// without writing a temporary ELF object file.
pub(crate) fn analyze_bytes(
    object: &str,
    symbol: &str,
    bytes: &[u8],
    profile: &CoreProfile,
    misp_rate_pct: u64,
) -> SymbolHeatmap {
    let report = perf_obj::analyze_bytes(object, symbol, bytes, profile, misp_rate_pct);
    build_heatmap(report, profile, misp_rate_pct)
}

/// Normalize two heatmaps against their shared peak heat so side-by-side
/// comparisons use a single comparable color scale.
pub(crate) fn normalize_pair(a: &mut SymbolHeatmap, b: &mut SymbolHeatmap) {
    let peak = a.max_heat_cyc.max(b.max_heat_cyc);
    if peak > 0.0 {
        for insn in &mut a.instructions {
            insn.heat_norm = (insn.heat_cyc / peak).clamp(0.0, 1.0);
        }
        for insn in &mut b.instructions {
            insn.heat_norm = (insn.heat_cyc / peak).clamp(0.0, 1.0);
        }
    }
}

pub(crate) fn build_waterfall(
    stages_in: Vec<(&str, &str, Option<SymbolReport>)>,
    profile: &CoreProfile,
    misp_rate_pct: u64,
) -> PassWaterfall {
    let mut stages = Vec::with_capacity(stages_in.len());
    let mut prev_measured: Option<CoreStats> = None;
    let mut first_measured: Option<CoreStats> = None;
    let mut last_measured: Option<CoreStats> = None;

    for (slug, label, maybe_rep) in stages_in {
        match maybe_rep {
            Some(rep) => {
                let delta_prev = prev_measured.as_ref().map(|p| StageDelta::between(p, &rep.total));
                if first_measured.is_none() {
                    first_measured = Some(rep.total.clone());
                }
                prev_measured = Some(rep.total.clone());
                last_measured = Some(rep.total.clone());
                stages.push(PassStage {
                    stage: slug.to_string(),
                    label: label.to_string(),
                    measured: true,
                    stats: rep.total,
                    delta_prev,
                });
            }
            None => {
                stages.push(PassStage {
                    stage: slug.to_string(),
                    label: label.to_string(),
                    measured: false,
                    stats: CoreStats::default(),
                    delta_prev: None,
                });
            }
        }
    }

    let total_delta = match (&first_measured, &last_measured) {
        (Some(a), Some(b)) => Some(StageDelta::between(a, b)),
        _ => None,
    };

    let notes = vec![format!(
        "all measured stage metrics scored directly on emitted x86-64 bytes under profile `{}` (misp={misp_rate_pct}%)",
        profile.name
    )];

    PassWaterfall {
        stages,
        total_delta,
        notes,
    }
}

/// Parse `owned_explain::explanation` lines into structured pass/edit counts.
pub(crate) fn parse_explain_report(report: &str) -> ExplainSummary {
    let mut summary = ExplainSummary::default();
    for raw in report.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        summary.raw_lines.push(raw.to_string());
        if line.starts_with("loop  ") {
            if line.contains("  applied") {
                summary.counts.loop_passes += 1;
                summary.loop_passes_applied.push(line.to_string());
            } else if line.contains("versioned on ") {
                summary.counts.versionings += 1;
                summary.loop_versionings.push(line.to_string());
            } else if line.contains("no match") {
                summary.counts.rejected += 1;
                summary.rejected_candidates.push(line.to_string());
            }
        } else if line.starts_with("word  ") {
            if line.contains("  applied") {
                summary.counts.word_passes += 1;
                summary.word_passes_applied.push(line.to_string());
                if line.contains("estimated peak live words:") || line.contains("dependency prevents") {
                    summary.counts.schedule_decisions += 1;
                    summary.schedule_decisions.push(line.to_string());
                }
            } else if line.contains("rejected:") || line.contains("retained original") {
                summary.counts.rejected += 1;
                summary.rejected_candidates.push(line.to_string());
            }
        } else if line.starts_with("replay ") {
            summary.replay_edits.push(line.to_string());
            if line.contains("  rule ") {
                summary.counts.rules += 1;
            } else if line.contains("folded a constant") {
                summary.counts.folds += 1;
            } else if line.contains("removed a dead computation") {
                summary.counts.drops += 1;
            } else if line.contains("forwarded a load") {
                summary.counts.forwards += 1;
            } else if line.contains("removed an overwritten store") {
                summary.counts.drop_stores += 1;
            } else if line.contains("pruned a branch") || line.contains("proved the true branch") || line.contains("proved the false branch") {
                summary.counts.prunes += 1;
            } else if line.contains("reused t") {
                summary.counts.reuses += 1;
            }
        } else if line.starts_with("licm  ") {
            summary.counts.licm_hoisted += 1;
            summary.loop_passes_applied.push(line.to_string());
        } else if line.starts_with("not applied at")
            || line.starts_with("[L") && line.contains("] not applied at")
            || line.starts_with("unpruned branch ")
        {
            summary.counts.rejected += 1;
            summary.rejected_candidates.push(line.to_string());
        }
    }
    summary
}

fn parse_depth_prefix(s: &str) -> (usize, &str) {
    if let Some(rest) = s.strip_prefix("[L")
        && let Some((num, after)) = rest.split_once("] ")
        && let Ok(d) = num.parse::<usize>()
    {
        return (d, after);
    }
    (0, s)
}

fn depth_weight(depth: usize) -> f64 {
    match depth {
        0 => 1.0,
        1 => 8.0,
        2 => 32.0,
        _ => 64.0,
    }
}

/// Extract and rank optimizer opportunities blocked by missing proofs using
/// `M_core(profile)` cycle costs weighted by loop nesting depth.
pub(crate) fn rank_blocked_opportunities(
    explain: &ExplainSummary,
    profile: &CoreProfile,
    misp_rate_pct: u64,
) -> Vec<BlockedOpportunity> {
    let misp_cyc = (misp_rate_pct as f64 / 100.0) * (profile.branch_mispredict_cost as f64);
    let mut routine = 0usize;
    let mut items: Vec<BlockedOpportunity> = Vec::new();
    let mut seen: BTreeMap<(usize, String, usize, String), usize> = BTreeMap::new();

    for raw in &explain.raw_lines {
        let line = raw.trim();
        if let Some(rest) = line.strip_prefix("routine ")
            && let Ok(idx) = rest.trim().parse::<usize>()
        {
            routine = idx;
            continue;
        }

        if let Some(rest) = line.strip_prefix("unpruned branch ") {
            let (depth, after) = parse_depth_prefix(rest);
            let expr = after.strip_prefix("on ").unwrap_or(after).trim().to_string();
            let impact = (profile.alu_lat as f64 + misp_cyc) * depth_weight(depth);
            let suggestion = if expr.contains(" < ") {
                "prove range/header invariant (e.g. HeaderFact HBelow/HShr or rule theorem) to prune branch"
            } else if expr.contains(" == ") {
                "prove non-zero/equality invariant (HeaderFact HNonZero/HEqual) or fold branchless"
            } else {
                "prove branch condition constant or lower to CMOV/setcc"
            };
            let key = (routine, "unpruned_branch".to_string(), depth, expr.clone());
            if let Some(&pos) = seen.get(&key) {
                if impact > items[pos].est_cyc_impact {
                    items[pos].est_cyc_impact = impact;
                }
            } else {
                seen.insert(key, items.len());
                items.push(BlockedOpportunity {
                    routine,
                    kind: "unpruned_branch".to_string(),
                    loop_depth: depth,
                    expr,
                    blocked_rules: vec!["prune_branch".to_string()],
                    known_facts: String::new(),
                    est_cyc_impact: impact,
                    suggestion: suggestion.to_string(),
                });
            }
            continue;
        }

        let (depth, without_depth) = parse_depth_prefix(line);
        if let Some(rest) = without_depth.strip_prefix("not applied at ") {
            let (before_known, known_facts) = match rest.split_once("   (known: ") {
                Some((a, b)) => (a, b.trim_end_matches(')').to_string()),
                None => (rest, String::new()),
            };
            let (expr, rules_str) = match before_known.split_once(": ") {
                Some((e, r)) => (e.trim().to_string(), r.trim()),
                None => (before_known.trim().to_string(), ""),
            };
            let blocked_rules: Vec<String> = rules_str
                .split(',')
                .map(|r| r.trim())
                .filter(|r| !r.is_empty())
                .map(String::from)
                .collect();
            let has_rule = |needle: &str| blocked_rules.iter().any(|r| r.contains(needle));
            let base_cyc = if has_rule("below_yes") || has_rule("below_no") || has_rule("equal") {
                profile.alu_lat as f64 + misp_cyc
            } else if has_rule("within_shift") || has_rule("shl") || has_rule("shr") {
                profile.shift_lat as f64 + 1.0
            } else if has_rule("mul") || has_rule("div") {
                profile.mul_lat as f64
            } else {
                profile.alu_lat as f64 + 0.5
            };
            let impact = base_cyc * depth_weight(depth);
            let suggestion = if has_rule("below_yes") || has_rule("below_no") {
                "supply upper/lower range bound or header invariant so comparison folds to constant"
            } else if has_rule("within_shift") {
                "bound shift operand below 2^(64-sh) to unlock shift/bounds rules"
            } else if has_rule("narrow_back") {
                "prove value fits in narrow width to eliminate resize"
            } else {
                "discharge rule premise via learner, header invariant, or `heather obj superopt --abduce`"
            };
            let key = (routine, "rule_miss".to_string(), depth, expr.clone());
            if let Some(&pos) = seen.get(&key) {
                if impact > items[pos].est_cyc_impact {
                    items[pos].est_cyc_impact = impact;
                }
            } else {
                seen.insert(key, items.len());
                items.push(BlockedOpportunity {
                    routine,
                    kind: "rule_miss".to_string(),
                    loop_depth: depth,
                    expr,
                    blocked_rules,
                    known_facts,
                    est_cyc_impact: impact,
                    suggestion: suggestion.to_string(),
                });
            }
            continue;
        }

        if let Some(rest) = line.strip_prefix("word  ")
            && let Some((head, reason)) = rest.split_once("  rejected: ")
        {
            let impact = 2.0 * (profile.alu_lat as f64);
            let expr = head.trim().to_string();
            let key = (routine, "word_rejected".to_string(), 0, expr.clone());
            if !seen.contains_key(&key) {
                seen.insert(key, items.len());
                items.push(BlockedOpportunity {
                    routine,
                    kind: "word_rejected".to_string(),
                    loop_depth: 0,
                    expr,
                    blocked_rules: vec!["word_pass".to_string()],
                    known_facts: reason.trim().to_string(),
                    est_cyc_impact: impact,
                    suggestion: format!("word pass blocked ({}); widen live/skip window or refactor scratch", reason.trim()),
                });
            }
        }
    }

    items.sort_by(|a, b| {
        b.est_cyc_impact
            .total_cmp(&a.est_cyc_impact)
            .then_with(|| b.loop_depth.cmp(&a.loop_depth))
            .then_with(|| a.routine.cmp(&b.routine))
            .then_with(|| a.expr.cmp(&b.expr))
    });
    items
}

pub(crate) fn render_terminal_blocked(
    blocked: &[BlockedOpportunity],
    profile: &CoreProfile,
    limit: usize,
    use_color: bool,
) -> String {
    if blocked.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    let shown = blocked.len().min(limit);
    let _ = writeln!(
        out,
        "{} {}",
        color::bold("blocked by missing proof", use_color),
        color::dim(
            &format!(
                "(top {shown} of {}, ranked by {} impact):",
                blocked.len(),
                profile.name
            ),
            use_color,
        ),
    );
    let _ = writeln!(
        out,
        "  {}",
        color::bold(
            &format!(
                "{:<4} {:<3} {:>8}  {:<15} {:<32} {}",
                "rt", "lp", "est cyc", "kind", "expression", "blocked rules / hint"
            ),
            use_color,
        ),
    );
    let _ = writeln!(out, "  {}", color::rule(96, use_color));
    for item in blocked.iter().take(limit) {
        let lp = format!("L{}", item.loop_depth);
        let lp_cell = if item.loop_depth > 0 {
            color::yellow(&format!("{lp:<3}"), use_color)
        } else {
            color::dim(&format!("{lp:<3}"), use_color)
        };
        let cyc_raw = format!("{:>8.1}", item.est_cyc_impact);
        let cyc_cell = if item.est_cyc_impact >= 40.0 {
            color::bold_red(&cyc_raw, use_color)
        } else if item.est_cyc_impact >= 10.0 {
            color::yellow(&cyc_raw, use_color)
        } else {
            color::dim(&cyc_raw, use_color)
        };
        let expr_short = if item.expr.len() > 32 {
            format!("{}...", &item.expr[..29])
        } else {
            item.expr.clone()
        };
        let rules = if item.blocked_rules.is_empty() {
            item.suggestion.clone()
        } else if item.known_facts.is_empty() {
            item.blocked_rules.join(", ")
        } else {
            format!("{}  (known: {})", item.blocked_rules.join(", "), item.known_facts)
        };
        let _ = writeln!(
            out,
            "  {} {} {}  {} {:<32} {}",
            color::dim(&format!("r{:<3}", item.routine), use_color),
            lp_cell,
            cyc_cell,
            color::cyan(&format!("{:<15}", item.kind), use_color),
            expr_short,
            color::dim(&rules, use_color),
        );
    }
    out
}

// ---------------------------------------------------------------------------
// Formatting helpers

fn fmt_x100(v: u64) -> String {
    format!("{}.{:02}", v / 100, v % 100)
}

fn fmt_signed_i64(d: i64) -> String {
    if d > 0 { format!("+{d}") } else { format!("{d}") }
}

fn fmt_signed_x100(d: i64) -> String {
    let sign = if d > 0 { "+" } else if d < 0 { "-" } else { "" };
    let mag = d.unsigned_abs();
    format!("{sign}{}.{:02}", mag / 100, mag % 100)
}

fn fmt_f64_2(v: f64) -> String {
    format!("{v:.2}")
}

fn heat_ansi_code(norm: f64) -> &'static str {
    if norm >= 0.80 {
        "1;31" // hot: bold red
    } else if norm >= 0.55 {
        "1;33" // warm-hot: bold amber
    } else if norm >= 0.30 {
        "33" // medium: amber
    } else if norm >= 0.12 {
        "36" // cool: cyan
    } else {
        "2" // cold: dim
    }
}

fn heat_bar(norm: f64, width: usize, use_color: bool) -> String {
    let filled = ((norm.clamp(0.0, 1.0) * width as f64).round() as usize).min(width);
    let empty = width - filled;
    let mut out = String::new();
    if filled > 0 {
        out.push_str(&color::styled(&"█".repeat(filled), heat_ansi_code(norm), use_color));
    }
    if empty > 0 {
        out.push_str(&color::dim(&"░".repeat(empty), use_color));
    }
    out
}

fn insn_flags_plain(insn: &HeatmapInsn) -> String {
    let mut tags = Vec::new();
    if insn.on_critical_path { tags.push("CRIT"); }
    if insn.is_spill { tags.push("SPILL"); }
    if insn.is_cond_branch { tags.push("BR"); }
    for &p in &insn.ports {
        if p == "BR" && insn.is_cond_branch {
            continue;
        }
        tags.push(p);
    }
    tags.join(" ")
}

fn insn_flags_styled(insn: &HeatmapInsn, width: usize, use_color: bool) -> String {
    let plain = insn_flags_plain(insn);
    let pad = width.saturating_sub(plain.len());
    if !use_color {
        return format!("{plain}{}", " ".repeat(pad));
    }
    let mut parts = Vec::new();
    if insn.on_critical_path { parts.push(color::bold_red("CRIT", true)); }
    if insn.is_spill { parts.push(color::bold_magenta("SPILL", true)); }
    if insn.is_cond_branch { parts.push(color::bold_yellow("BR", true)); }
    for &p in &insn.ports {
        if p == "BR" && insn.is_cond_branch {
            continue;
        }
        let styled = match p {
            "LD" | "ST" => color::cyan(p, true),
            "MUL" | "DIV" => color::magenta(p, true),
            _ => color::dim(p, true),
        };
        parts.push(styled);
    }
    format!("{}{}", parts.join(" "), " ".repeat(pad))
}

fn trunc_pad(s: &str, width: usize) -> String {
    let n = s.chars().count();
    if n <= width {
        format!("{s}{}", " ".repeat(width - n))
    } else if width > 1 {
        let mut out: String = s.chars().take(width - 1).collect();
        out.push('…');
        out
    } else {
        s.chars().take(width).collect()
    }
}

fn style_signed_token(text: &str, delta: i64, use_color: bool) -> String {
    if delta < 0 {
        color::bold_green(text, use_color)
    } else if delta > 0 {
        color::bold_red(text, use_color)
    } else {
        color::dim(text, use_color)
    }
}

// ---------------------------------------------------------------------------
// 1. ANSI / Plain Terminal Renderers

pub(crate) fn render_terminal(
    hm: &SymbolHeatmap,
    profile: &CoreProfile,
    misp_rate_pct: u64,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let r = &hm.report;
    let sep = color::vsep(use_color);
    let title = format!("heatmap: {}::{}", r.object, r.symbol);
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold(&title, use_color),
        color::dim(&format!("[profile={}, misp={}%]", profile.name, misp_rate_pct), use_color),
    );
    let cov = if r.gray_offset.is_none() {
        color::green(&format!("full ({} B)", r.total_bytes), use_color)
    } else {
        color::yellow(
            &format!(
                "partial ({}/{} B at {:#x}{})",
                r.decoded_bytes,
                r.total_bytes,
                r.gray_offset.unwrap_or(0),
                r.gray_hint.map(|h| format!(": {h}")).unwrap_or_default()
            ),
            use_color,
        )
    };
    let spills_s = if r.total.spills > 0 {
        color::yellow(&format!("{} spills", r.total.spills), use_color)
    } else {
        format!("{} spills", r.total.spills)
    };
    let jcc_s = if r.total.branches > 0 {
        color::yellow(&format!("{} jcc", r.total.branches), use_color)
    } else {
        format!("{} jcc", r.total.branches)
    };
    let _ = writeln!(
        out,
        "  {} {} insns, {} uops, {} B ({} fetch win, cov: {cov}) {sep} crit={} cyc, thr={} cyc, pred={} cyc ({}), exp@{}%={} cyc {sep} {spills_s}, {jcc_s}, {} loop{}",
        color::dim("summary:", use_color),
        r.total.instr_count,
        r.total.uop_count,
        r.total.code_bytes,
        ceil_div(r.total.code_bytes, profile.fetch_window_bytes),
        color::bold(&r.total.critical_path.to_string(), use_color),
        fmt_x100(r.total.throughput_x100),
        color::bold(&fmt_x100(r.total.predicted_x100), use_color),
        color::cyan(r.total.bottleneck, use_color),
        misp_rate_pct,
        color::bold(&fmt_x100(r.total.expected_x100), use_color),
        r.loops.len(),
        if r.loops.len() == 1 { "" } else { "s" }
    );
    if !r.loops.is_empty() {
        for (li, lp) in r.loops.iter().enumerate() {
            let inner_s = if lp.inner_cond_branches > 0 {
                color::bold_yellow(&format!("{} inner-jcc", lp.inner_cond_branches), use_color)
            } else {
                format!("{} inner-jcc", lp.inner_cond_branches)
            };
            let _ = writeln!(
                out,
                "  {}{} [{:#x}..={:#x}] BBs {:?} {sep} {} insns, {} uops, {} B, {inner_s} {sep} per-iter crit={} thr={} base={} ({}) exp0/25/50={}/{}/{}",
                color::cyan(&format!("loop #{li}"), use_color),
                color::dim(":", use_color),
                lp.header_offset,
                lp.latch_offset,
                lp.block_ids,
                lp.stats.instr_count,
                lp.stats.uop_count,
                lp.stats.code_bytes,
                lp.stats.critical_path,
                fmt_x100(lp.stats.throughput_x100),
                fmt_x100(lp.stats.predicted_x100),
                color::cyan(lp.stats.bottleneck, use_color),
                fmt_x100(lp.exp_0_x100),
                fmt_x100(lp.exp_25_x100),
                fmt_x100(lp.exp_50_x100),
            );
        }
    }
    let _ = writeln!(
        out,
        "  {} {}{}  {}{}  {}{}  {}{}{}{}{}",
        color::dim("legend: ", use_color),
        color::bold_red("CRIT", use_color),
        color::dim("=critical path", use_color),
        color::bold_magenta("SPILL", use_color),
        color::dim("=stack spill/push/pop", use_color),
        color::bold_yellow("BR", use_color),
        color::dim("=cond branch", use_color),
        color::dim("heat=[cool ", use_color),
        color::dim("░░░░░░░░░░", use_color),
        color::dim(" .. hot ", use_color),
        color::bold_red("██████████", use_color),
        color::dim("]", use_color),
    );
    let _ = writeln!(out);
    let header_line = format!(
        "{:<6}  {:<17}  {:<28}  {:>3}  {:>4}  {:>5}  {:<14}  {}",
        "offset", "bytes", "instruction", "lat", "uops", "misp", "flags", "heat (cyc)"
    );
    let _ = writeln!(out, "  {}", color::bold(&header_line, use_color));
    let _ = writeln!(out, "  {}", color::rule(107, use_color));

    for bb in &hm.blocks {
        let loop_tag = if bb.loop_ids.is_empty() {
            String::new()
        } else {
            let ids: Vec<String> = bb.loop_ids.iter().map(|id| format!("#{id}")).collect();
            color::bold_yellow(&format!(" [LOOP {} depth={}]", ids.join(","), bb.loop_depth), use_color)
        };
        let _ = writeln!(
            out,
            "  {}{}{}{}{}",
            color::dim("── ", use_color),
            color::bold_cyan(&format!("BB{}", bb.id), use_color),
            color::dim(&format!(" [{:#x}..{:#x})", bb.start, bb.end), use_color),
            loop_tag,
            color::dim(
                &format!(
                    " ── {} insns, {} uops, {} B · crit={} thr={} pred={} ({})",
                    bb.stats.instr_count,
                    bb.stats.uop_count,
                    bb.stats.code_bytes,
                    bb.stats.critical_path,
                    fmt_x100(bb.stats.throughput_x100),
                    fmt_x100(bb.stats.predicted_x100),
                    bb.stats.bottleneck
                ),
                use_color,
            ),
        );

        for &idx in &bb.insn_indices {
            let insn = &hm.instructions[idx];
            let off_s = format!("{:<6}", format!("0x{:04x}", insn.offset));
            let bytes_s = trunc_pad(&insn.bytes_hex, 17);
            let disasm_s = trunc_pad(&insn.disasm, 28);
            let lat_raw = format!("{:>3}", insn.latency);
            let lat_s = if insn.latency == 0 {
                color::dim(&lat_raw, use_color)
            } else if insn.latency >= 4 {
                color::yellow(&lat_raw, use_color)
            } else {
                lat_raw
            };
            let uops_raw = format!("{:>4}", insn.uops);
            let uops_s = if insn.uops == 0 {
                color::dim(&uops_raw, use_color)
            } else {
                uops_raw
            };
            let misp_s = if insn.expected_misp_cyc > 0.0 {
                color::bold_red(&format!("{:>5.1}", insn.expected_misp_cyc), use_color)
            } else {
                color::dim(&format!("{:>5}", "-"), use_color)
            };
            let flags_s = insn_flags_styled(insn, 14, use_color);
            let bar = heat_bar(insn.heat_norm, 10, use_color);
            let disasm_painted = if insn.heat_norm >= 0.55 {
                color::styled(&disasm_s, heat_ansi_code(insn.heat_norm), use_color)
            } else {
                disasm_s
            };
            let heat_val_raw = format!("{:>5.1}", insn.heat_cyc);
            let heat_val_s = if insn.heat_cyc <= 0.0 {
                color::dim(&heat_val_raw, use_color)
            } else if insn.heat_norm >= 0.55 {
                color::styled(&heat_val_raw, heat_ansi_code(insn.heat_norm), use_color)
            } else {
                heat_val_raw
            };
            let _ = writeln!(
                out,
                "  {}  {}  {}  {}  {}  {}  {}  {} {}",
                color::dim(&off_s, use_color),
                color::dim(&bytes_s, use_color),
                disasm_painted,
                lat_s,
                uops_s,
                misp_s,
                flags_s,
                bar,
                heat_val_s,
            );
        }
    }
    out
}

pub(crate) fn render_terminal_compare(
    a: &SymbolHeatmap,
    b: &SymbolHeatmap,
    profile: &CoreProfile,
    misp_rate_pct: u64,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let ra = &a.report;
    let rb = &b.report;
    let d = StageDelta::between(&rb.total, &ra.total); // A - B
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold("heatmap compare", use_color),
        color::dim(&format!("[profile={}, misp={}%]", profile.name, misp_rate_pct), use_color),
    );
    let _ = writeln!(out, "  {} {} {}::{}", color::bold_cyan("A", use_color), color::dim("=", use_color), ra.object, ra.symbol);
    let _ = writeln!(out, "  {} {} {}::{}", color::bold_cyan("B", use_color), color::dim("=", use_color), rb.object, rb.symbol);
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "  {}",
        color::bold(&format!("{:<22} {:>12} {:>12} {:>12}", "metric", "A", "B", "A - B"), use_color)
    );
    let _ = writeln!(out, "  {}", color::rule(61, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "code_bytes", ra.total.code_bytes, rb.total.code_bytes, color::signed_i64_cell(d.code_bytes, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "instructions", ra.total.instr_count, rb.total.instr_count, color::signed_i64_cell(d.instructions, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "uops", ra.total.uop_count, rb.total.uop_count, color::signed_i64_cell(d.uops, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "spills", ra.total.spills, rb.total.spills, color::signed_i64_cell(d.spills, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "cond_branches", ra.total.branches, rb.total.branches, color::signed_i64_cell(d.cond_branches, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "critical_path_cyc", ra.total.critical_path, rb.total.critical_path, color::signed_i64_cell(d.critical_path_cyc, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "predicted_cyc", fmt_x100(ra.total.predicted_x100), fmt_x100(rb.total.predicted_x100), color::signed_x100_cell(d.predicted_x100, 12, true, use_color));
    let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "expected_misp_cyc", fmt_x100(ra.total.expected_x100), fmt_x100(rb.total.expected_x100), color::signed_x100_cell(d.expected_x100, 12, true, use_color));
    if let (Some(la), Some(lb)) = (ra.loops.first(), rb.loops.first()) {
        let _ = writeln!(out);
        let _ = writeln!(out, "  {}", color::bold_cyan("hot loop #0:", use_color));
        let _ = writeln!(out, "  {}", color::rule(61, use_color));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_uops", la.stats.uop_count, lb.stats.uop_count, color::signed_i64_cell(la.stats.uop_count as i64 - lb.stats.uop_count as i64, 12, true, use_color));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_inner_jcc", la.inner_cond_branches, lb.inner_cond_branches, color::signed_i64_cell(la.inner_cond_branches as i64 - lb.inner_cond_branches as i64, 12, true, use_color));
        let _ = writeln!(out, "  {:<22} {:>12} {:>12} {}", "  loop_exp50_cyc", fmt_x100(la.exp_50_x100), fmt_x100(lb.exp_50_x100), color::signed_x100_cell(la.exp_50_x100 as i64 - lb.exp_50_x100 as i64, 12, true, use_color));
    }
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "{}{}{}",
        color::dim("===", use_color),
        color::bold(&format!(" A: {}::{} ", ra.object, ra.symbol), use_color),
        color::dim("===", use_color),
    );
    out.push_str(&render_terminal(a, profile, misp_rate_pct, use_color));
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "{}{}{}",
        color::dim("===", use_color),
        color::bold(&format!(" B: {}::{} ", rb.object, rb.symbol), use_color),
        color::dim("===", use_color),
    );
    out.push_str(&render_terminal(b, profile, misp_rate_pct, use_color));
    out
}

/// Compact pass-impact waterfall table for `compile-owned --explain-optimizer`.
/// Deliberately avoids repeating pass/rule names or tokens like `rejected:` /
/// `  applied` so existing `--explain-optimizer` report assertions remain exact.
pub(crate) fn render_terminal_waterfall(
    wf: &PassWaterfall,
    profile: &CoreProfile,
    misp_rate_pct: u64,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}{}",
        color::bold("pass impact", use_color),
        color::dim(
            &format!(" ({}, misp={}%, measured on emitted x86-64 bytes):", profile.name, misp_rate_pct),
            use_color,
        ),
    );
    let _ = writeln!(
        out,
        "  {}",
        color::bold(
            &format!(
                "{:<22} {:>6} {:>6} {:>6} {:>6} {:>5} {:>6} {:>9}  {}",
                "stage", "bytes", "insns", "uops", "spills", "jcc", "crit", "exp@misp", "delta vs prev"
            ),
            use_color,
        ),
    );
    let _ = writeln!(out, "  {}", color::rule(86, use_color));

    let last_measured_idx = wf.stages.iter().rposition(|s| s.measured);
    let comma = color::dim(", ", use_color);

    for (idx, st) in wf.stages.iter().enumerate() {
        let label_pad = format!("{:<22}", st.label);
        if !st.measured {
            let _ = writeln!(
                out,
                "  {} {}  {}",
                color::dim(&label_pad, use_color),
                color::dim(&format!("{:>6}", "-"), use_color),
                color::dim("(unavailable: stage did not plan)", use_color),
            );
            continue;
        }
        let is_final = Some(idx) == last_measured_idx;
        let label_s = if is_final {
            color::bold_cyan(&label_pad, use_color)
        } else {
            color::cyan(&label_pad, use_color)
        };
        let delta_str = match st.delta_prev {
            None => color::dim("(baseline)", use_color),
            Some(d) => {
                if d.code_bytes == 0 && d.uops == 0 && d.critical_path_cyc == 0 && d.expected_x100 == 0 && d.spills == 0 && d.cond_branches == 0 {
                    color::dim("no change", use_color)
                } else {
                    let mut parts = Vec::new();
                    if d.code_bytes != 0 {
                        parts.push(style_signed_token(&format!("{} B", fmt_signed_i64(d.code_bytes)), d.code_bytes, use_color));
                    }
                    if d.uops != 0 {
                        parts.push(style_signed_token(&format!("{} uops", fmt_signed_i64(d.uops)), d.uops, use_color));
                    }
                    if d.spills != 0 {
                        parts.push(style_signed_token(&format!("{} spills", fmt_signed_i64(d.spills)), d.spills, use_color));
                    }
                    if d.cond_branches != 0 {
                        parts.push(style_signed_token(&format!("{} jcc", fmt_signed_i64(d.cond_branches)), d.cond_branches, use_color));
                    }
                    if d.critical_path_cyc != 0 {
                        parts.push(style_signed_token(&format!("{} crit cyc", fmt_signed_i64(d.critical_path_cyc)), d.critical_path_cyc, use_color));
                    }
                    if d.expected_x100 != 0 {
                        parts.push(style_signed_token(&format!("{} exp-misp cyc", fmt_signed_x100(d.expected_x100)), d.expected_x100, use_color));
                    }
                    parts.join(&comma)
                }
            }
        };
        let spills_raw = format!("{:>6}", st.stats.spills);
        let spills_s = if st.stats.spills > 0 {
            color::yellow(&spills_raw, use_color)
        } else {
            color::dim(&spills_raw, use_color)
        };
        let jcc_raw = format!("{:>5}", st.stats.branches);
        let jcc_s = if st.stats.branches > 0 {
            color::yellow(&jcc_raw, use_color)
        } else {
            color::dim(&jcc_raw, use_color)
        };
        let exp_raw = format!("{:>9}", fmt_x100(st.stats.expected_x100));
        let exp_s = if is_final { color::bold(&exp_raw, use_color) } else { exp_raw };
        let _ = writeln!(
            out,
            "  {} {:>6} {:>6} {:>6} {} {} {:>6} {}  {}",
            label_s,
            st.stats.code_bytes,
            st.stats.instr_count,
            st.stats.uop_count,
            spills_s,
            jcc_s,
            st.stats.critical_path,
            exp_s,
            delta_str
        );
    }
    if let Some(tot) = wf.total_delta {
        let base_bytes = wf.stages.iter().find(|s| s.measured).map_or(0, |s| s.stats.code_bytes);
        let pct = if base_bytes > 0 {
            format!(" ({:+.1}%)", (tot.code_bytes as f64 / base_bytes as f64) * 100.0)
        } else {
            String::new()
        };
        let _ = writeln!(out, "  {}", color::rule(86, use_color));
        let _ = writeln!(
            out,
            "  {} {}{comma}{}{comma}{}{comma}{}{comma}{}{comma}{}{comma}{}",
            color::bold("total delta:", use_color),
            style_signed_token(&format!("{} B{pct}", fmt_signed_i64(tot.code_bytes)), tot.code_bytes, use_color),
            style_signed_token(&format!("{} insns", fmt_signed_i64(tot.instructions)), tot.instructions, use_color),
            style_signed_token(&format!("{} uops", fmt_signed_i64(tot.uops)), tot.uops, use_color),
            style_signed_token(&format!("{} spills", fmt_signed_i64(tot.spills)), tot.spills, use_color),
            style_signed_token(&format!("{} jcc", fmt_signed_i64(tot.cond_branches)), tot.cond_branches, use_color),
            style_signed_token(&format!("{} crit cyc", fmt_signed_i64(tot.critical_path_cyc)), tot.critical_path_cyc, use_color),
            style_signed_token(&format!("{} exp-misp cyc", fmt_signed_x100(tot.expected_x100)), tot.expected_x100, use_color),
        );
    }
    out
}

/// Compact top-hotspots summary for `compile-owned --explain-optimizer`.
pub(crate) fn render_terminal_hotspots(
    hm: &SymbolHeatmap,
    profile: &CoreProfile,
    misp_rate_pct: u64,
    top_n: usize,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let r = &hm.report;
    let _ = writeln!(
        out,
        "{}{}",
        color::bold("top hotspots", use_color),
        color::dim(
            &format!(
                " ({}, misp={}%, {} insns, {} B, crit={} cyc, exp@{}%={} cyc, {} loop{}):",
                profile.name,
                misp_rate_pct,
                r.total.instr_count,
                r.total.code_bytes,
                r.total.critical_path,
                misp_rate_pct,
                fmt_x100(r.total.expected_x100),
                r.loops.len(),
                if r.loops.len() == 1 { "" } else { "s" }
            ),
            use_color,
        ),
    );
    let _ = writeln!(
        out,
        "  {}",
        color::bold(
            &format!(
                "{:<6}  {:<4}  {:>2}  {:<26}  {:>3}  {:>4}  {:<14}  {}",
                "offset", "bb", "lp", "instruction", "lat", "uops", "flags", "heat (cyc)"
            ),
            use_color,
        ),
    );
    let _ = writeln!(out, "  {}", color::rule(89, use_color));

    let mut order: Vec<usize> = (0..hm.instructions.len()).collect();
    order.sort_by(|&i, &j| {
        hm.instructions[j]
            .heat_cyc
            .partial_cmp(&hm.instructions[i].heat_cyc)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| hm.instructions[i].offset.cmp(&hm.instructions[j].offset))
    });
    for idx in order.into_iter().take(top_n) {
        let insn = &hm.instructions[idx];
        if insn.heat_cyc <= 0.0 {
            continue;
        }
        let off_s = color::dim(&format!("0x{:04x}", insn.offset), use_color);
        let bb_s = color::cyan(&format!("{:<4}", format!("BB{}", insn.block_id)), use_color);
        let lp_s = if insn.loop_depth > 0 {
            color::bold_yellow(&format!("{:>2}", format!("L{}", insn.loop_depth)), use_color)
        } else {
            color::dim(&format!("{:>2}", "-"), use_color)
        };
        let disasm_s = trunc_pad(&insn.disasm, 26);
        let disasm_painted = if insn.heat_norm >= 0.55 {
            color::styled(&disasm_s, heat_ansi_code(insn.heat_norm), use_color)
        } else {
            disasm_s
        };
        let heat_val_raw = format!("{:>5.1}", insn.heat_cyc);
        let heat_val_s = if insn.heat_norm >= 0.55 {
            color::styled(&heat_val_raw, heat_ansi_code(insn.heat_norm), use_color)
        } else {
            heat_val_raw
        };
        let _ = writeln!(
            out,
            "  {}  {}  {}  {}  {:>3}  {:>4}  {}  {} {}",
            off_s,
            bb_s,
            lp_s,
            disasm_painted,
            insn.latency,
            insn.uops,
            insn_flags_styled(insn, 14, use_color),
            heat_bar(insn.heat_norm, 10, use_color),
            heat_val_s,
        );
    }
    out
}

/// Format a rule conclusion + `   by <name>[   (<premises>)]` clause cleanly
/// without altering any plain-text character or spacing.
fn style_rule_clause(clause: &str, use_color: bool) -> String {
    if !use_color {
        return clause.to_string();
    }
    let Some((expr, after_by)) = clause.split_once("   by ") else {
        return clause.to_string();
    };
    let mut out = String::with_capacity(clause.len() + 32);
    out.push_str(expr);
    out.push_str(&color::dim("   by ", true));
    if let Some((name, premises)) = after_by.split_once("   (") {
        out.push_str(&color::bold_cyan(name, true));
        out.push_str(&color::dim(&format!("   ({premises}"), true));
    } else {
        out.push_str(&color::bold_cyan(after_by, true));
    }
    out
}

/// Style the suffix after `  applied` on a `word` pass line while keeping every
/// plain-text character (including double spaces) verbatim.
fn style_word_applied_tail(tail: &str, use_color: bool) -> String {
    if !use_color {
        return tail.to_string();
    }
    let (nodes_part, sched_part) = match tail.split_once("  skipped ") {
        Some((before, after)) => (before, Some(after)),
        None => (tail, None),
    };
    let mut out = String::with_capacity(tail.len() + 48);
    // `  <a> -> <b> nodes`: color green when node count drops, amber when it grows.
    let nodes_styled = if let Some(inner) = nodes_part.strip_prefix("  ").and_then(|s| s.strip_suffix(" nodes"))
        && let Some((a_s, b_s)) = inner.split_once(" -> ")
        && let (Ok(a), Ok(b)) = (a_s.parse::<u64>(), b_s.parse::<u64>())
    {
        if b < a {
            color::green(nodes_part, true)
        } else if b > a {
            color::yellow(nodes_part, true)
        } else {
            color::dim(nodes_part, true)
        }
    } else {
        nodes_part.to_string()
    };
    out.push_str(&nodes_styled);
    if let Some(sched) = sched_part {
        if let Some(prefix) = sched.strip_suffix("  chose early") {
            out.push_str(&color::dim(&format!("  skipped {prefix}"), true));
            out.push_str(&color::bold_green("  chose early", true));
        } else if let Some(prefix) = sched.strip_suffix("  chose late") {
            out.push_str(&color::dim(&format!("  skipped {prefix}"), true));
            out.push_str(&color::yellow("  chose late", true));
        } else if let Some(prefix) = sched.strip_suffix("  kept late (tie)") {
            out.push_str(&color::dim(&format!("  skipped {prefix}"), true));
            out.push_str(&color::dim("  kept late (tie)", true));
        } else {
            out.push_str(&color::dim(&format!("  skipped {sched}"), true));
        }
    }
    out
}

/// Crisp `rustc`-inspired terminal presentation for `compile-owned --explain-optimizer`.
///
/// Groups each routine behind a light horizontal rule and a dimmed `│` left gutter,
/// aligns `loop` / `word` / `replay k.i` tags to a uniform column per routine, and
/// applies restrained semantic color when `use_color` is true while preserving every
/// plain-text token and spacing invariant (`strip_ansi(colored) == plain`).
pub(crate) fn render_explain_report(function: &str, report: &str, use_color: bool) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{} for {}",
        color::bold("optimizer", use_color),
        color::bold_cyan(&format!("`{function}`"), use_color),
    );

    let lines: Vec<&str> = report.trim_end().lines().collect();
    if lines.is_empty() {
        return out;
    }

    // Compute per-routine tag column widths so `loop`, `word`, and `replay k.i`
    // align cleanly within each routine block.
    let mut routine_widths: Vec<usize> = Vec::new();
    let mut cur_width = 6usize;
    let mut saw_routine = false;
    for &raw in &lines {
        if raw.starts_with("routine ") {
            if saw_routine {
                routine_widths.push(cur_width);
            }
            saw_routine = true;
            cur_width = 6;
        } else if let Some(rest) = raw.strip_prefix("  replay ")
            && let Some((id, _)) = rest.split_once("  ")
        {
            cur_width = cur_width.max("replay ".len() + id.len());
        } else if raw.starts_with("  branchless  ") {
            cur_width = cur_width.max("branchless".len());
        } else if raw.starts_with("  loop_outputs  ") {
            cur_width = cur_width.max("loop_outputs".len());
        }
    }
    if saw_routine {
        routine_widths.push(cur_width);
    }

    let gutter = color::vsep(use_color);
    let mut routine_idx = 0usize;
    let mut tag_w = routine_widths.first().copied().unwrap_or(6);

    for &raw in &lines {
        if raw.trim().is_empty() {
            continue;
        }
        if raw.starts_with("routine ") {
            if routine_idx > 0 {
                let _ = writeln!(out);
            }
            tag_w = routine_widths.get(routine_idx).copied().unwrap_or(6);
            routine_idx += 1;
            let label = raw.trim();
            let rule_len = 86usize.saturating_sub(label.len() + 4);
            let _ = writeln!(
                out,
                "  {}{} {}",
                color::dim("── ", use_color),
                color::bold_cyan(label, use_color),
                color::rule(rule_len, use_color),
            );
            continue;
        }
        if let Some(rest) = raw.strip_prefix("  loop  ") {
            let tag = color::cyan(&format!("{:<tag_w$}", "loop"), use_color);
            let body = if let Some(after_ver) = rest.strip_prefix("versioned on ") {
                if let Some((cond, suffix)) = after_ver.split_once("  generic fallback retained") {
                    format!(
                        "{}{}{}",
                        color::bold_magenta("versioned on ", use_color),
                        color::bold(cond, use_color),
                        color::dim(&format!("  generic fallback retained{suffix}"), use_color),
                    )
                } else {
                    format!(
                        "{}{}",
                        color::bold_magenta("versioned on ", use_color),
                        color::bold(after_ver, use_color),
                    )
                }
            } else if let Some(name) = rest.strip_suffix("  applied") {
                format!("{}{}", color::bold(name, use_color), color::bold_green("  applied", use_color))
            } else if let Some(name) = rest.strip_suffix("  no match") {
                color::dim(&format!("{name}  no match"), use_color)
            } else {
                rest.to_string()
            };
            let _ = writeln!(out, "  {gutter} {tag}  {body}");
            continue;
        }
        if let Some(rest) = raw.strip_prefix("  word  ") {
            let tag = color::cyan(&format!("{:<tag_w$}", "word"), use_color);
            let body = if rest == "retained original instructions after checking" {
                color::yellow(rest, use_color)
            } else if let Some((before_rej, reason)) = rest.split_once("  rejected: ") {
                let head = match before_rej.split_once("  at ") {
                    Some((name, at_off)) => format!(
                        "{}{}",
                        color::bold(name, use_color),
                        color::dim(&format!("  at {at_off}"), use_color),
                    ),
                    None => color::bold(before_rej, use_color),
                };
                format!("{head}{}{}", color::bold_red("  rejected: ", use_color), color::red(reason, use_color))
            } else if let Some((before_app, after_app)) = rest.split_once("  applied") {
                let head = match before_app.split_once("  at ") {
                    Some((name, at_off)) => format!(
                        "{}{}",
                        color::bold(name, use_color),
                        color::dim(&format!("  at {at_off}"), use_color),
                    ),
                    None => color::bold(before_app, use_color),
                };
                format!(
                    "{head}{}{}",
                    color::bold_green("  applied", use_color),
                    style_word_applied_tail(after_app, use_color),
                )
            } else {
                rest.to_string()
            };
            let _ = writeln!(out, "  {gutter} {tag}  {body}");
            continue;
        }
        if let Some(rest) = raw.strip_prefix("  branchless  ") {
            let tag = color::cyan(&format!("{:<tag_w$}", "branchless"), use_color);
            let body = color::bold_green(rest, use_color);
            let _ = writeln!(out, "  {gutter} {tag}  {body}");
            continue;
        }
        if let Some(rest) = raw.strip_prefix("  loop_outputs  ") {
            let tag = color::cyan(&format!("{:<tag_w$}", "loop_outputs"), use_color);
            let body = color::bold_green(rest, use_color);
            let _ = writeln!(out, "  {gutter} {tag}  {body}");
            continue;
        }
        if let Some(rest) = raw.strip_prefix("  licm  ") {
            let tag = color::cyan(&format!("{:<tag_w$}", "licm"), use_color);
            let body = color::bold_green(rest, use_color);
            let _ = writeln!(out, "  {gutter} {tag}  {body}");
            continue;
        }
        if let Some(rest) = raw.strip_prefix("  replay ")
            && let Some((id, body_raw)) = rest.split_once("  ")
        {
            let pad = " ".repeat(tag_w.saturating_sub("replay ".len() + id.len()));
            let tag = format!("{} {}{pad}", color::cyan("replay", use_color), color::dim(id, use_color));
            let body = if let Some(clause) = body_raw.strip_prefix("rule  ") {
                format!("{}  {}", color::cyan("rule", use_color), style_rule_clause(clause, use_color))
            } else if body_raw.starts_with("proved the ") {
                color::bold_green(body_raw, use_color)
            } else {
                color::green(body_raw, use_color)
            };
            let _ = writeln!(out, "  {gutter} {tag}  {body}");
            continue;
        }
        if let Some(clause) = raw.strip_prefix("    established  ") {
            let indent = " ".repeat(tag_w);
            let _ = writeln!(
                out,
                "  {gutter} {indent}  {}  {}",
                color::dim("↳ established", use_color),
                style_rule_clause(clause, use_color),
            );
            continue;
        }
        let trimmed = raw.trim();
        if trimmed == "no optimizer edits" {
            let _ = writeln!(out, "  {gutter} {}", color::dim(trimmed, use_color));
        } else if trimmed == "remaining rule patterns after replay" {
            let _ = writeln!(out, "  {gutter} {}", color::bold_yellow(trimmed, use_color));
        } else if let Some(rest) = trimmed.strip_prefix("unpruned branch ") {
            let (depth, after) = parse_depth_prefix(rest);
            let lp = if depth > 0 {
                color::yellow(&format!("[L{depth}] "), use_color)
            } else {
                color::dim("[L0] ", use_color)
            };
            let _ = writeln!(
                out,
                "  {gutter} {}{lp}{}",
                color::dim("unpruned branch ", use_color),
                after,
            );
        } else if let Some(rest) = trimmed.strip_prefix("not applied at ").or_else(|| {
            let (d, after) = parse_depth_prefix(trimmed);
            if d > 0 { after.strip_prefix("not applied at ") } else { None }
        }) {
            let (depth, _) = parse_depth_prefix(trimmed);
            let depth_prefix = if depth > 0 {
                color::yellow(&format!("[L{depth}] "), use_color)
            } else {
                String::new()
            };
            let (before_known, known_suffix) = match rest.split_once("   (known: ") {
                Some((a, b)) => (a, Some(format!("   (known: {b}"))),
                None => (rest, None),
            };
            let main_part = match before_known.split_once(": ") {
                Some((expr, rules)) => format!(
                    "{}{}{}",
                    expr,
                    color::dim(": ", use_color),
                    color::yellow(rules, use_color),
                ),
                None => before_known.to_string(),
            };
            let known_styled = known_suffix
                .as_deref()
                .map(|s| color::dim(s, use_color))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "  {gutter} {depth_prefix}{}{main_part}{known_styled}",
                color::dim("not applied at ", use_color),
            );
        } else {
            let _ = writeln!(out, "  {gutter} {}", color::yellow(trimmed, use_color));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 2. Stable Parseable JSON Renderers

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

fn json_str(s: &str) -> String {
    format!("\"{}\"", json_escape(s))
}

fn write_profile_json(out: &mut String, p: &CoreProfile, indent: &str) {
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "{indent}  \"name\": {},", json_str(&p.name));
    let _ = writeln!(out, "{indent}  \"issue_width\": {},", p.issue_width);
    let _ = writeln!(out, "{indent}  \"alu_pipes\": {},", p.alu_pipes);
    let _ = writeln!(out, "{indent}  \"agu_load_pipes\": {},", p.agu_load_pipes);
    let _ = writeln!(out, "{indent}  \"store_pipes\": {},", p.store_pipes);
    let _ = writeln!(out, "{indent}  \"branch_pipes\": {},", p.branch_pipes);
    let _ = writeln!(out, "{indent}  \"mul_pipes\": {},", p.mul_pipes);
    let _ = writeln!(out, "{indent}  \"fetch_window_bytes\": {},", p.fetch_window_bytes);
    let _ = writeln!(out, "{indent}  \"load_l1_lat\": {},", p.load_l1_lat);
    let _ = writeln!(out, "{indent}  \"branch_mispredict_cost\": {}", p.branch_mispredict_cost);
    let _ = write!(out, "{indent}}}");
}

fn write_delta_json(out: &mut String, d: &StageDelta) {
    let _ = write!(
        out,
        "{{\"code_bytes\": {}, \"instructions\": {}, \"uops\": {}, \"spills\": {}, \"cond_branches\": {}, \"critical_path_cyc\": {}, \"throughput_cyc\": {}, \"predicted_cyc\": {}, \"expected_misp_cyc\": {}}}",
        d.code_bytes,
        d.instructions,
        d.uops,
        d.spills,
        d.cond_branches,
        d.critical_path_cyc,
        fmt_f64_2(d.throughput_x100 as f64 / 100.0),
        fmt_f64_2(d.predicted_x100 as f64 / 100.0),
        fmt_f64_2(d.expected_x100 as f64 / 100.0),
    );
}

fn write_waterfall_json(out: &mut String, wf: &PassWaterfall, indent: &str) {
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "{indent}  \"stages\": [");
    for (idx, st) in wf.stages.iter().enumerate() {
        let comma = if idx + 1 < wf.stages.len() { "," } else { "" };
        let _ = write!(
            out,
            "{indent}    {{\"stage\": {}, \"label\": {}, \"measured\": {}, \"code_bytes\": {}, \"instructions\": {}, \"uops\": {}, \"spills\": {}, \"cond_branches\": {}, \"critical_path_cyc\": {}, \"throughput_cyc\": {}, \"predicted_cyc\": {}, \"expected_misp_cyc\": {}, \"bottleneck\": {}, \"delta_prev\": ",
            json_str(&st.stage),
            json_str(&st.label),
            st.measured,
            st.stats.code_bytes,
            st.stats.instr_count,
            st.stats.uop_count,
            st.stats.spills,
            st.stats.branches,
            st.stats.critical_path,
            fmt_x100(st.stats.throughput_x100),
            fmt_x100(st.stats.predicted_x100),
            fmt_x100(st.stats.expected_x100),
            json_str(st.stats.bottleneck),
        );
        match &st.delta_prev {
            Some(d) => write_delta_json(out, d),
            None => out.push_str("null"),
        }
        let _ = writeln!(out, "}}{comma}");
    }
    let _ = writeln!(out, "{indent}  ],");
    let _ = write!(out, "{indent}  \"total_delta\": ");
    match &wf.total_delta {
        Some(d) => write_delta_json(out, d),
        None => out.push_str("null"),
    }
    let _ = writeln!(out, ",");
    let _ = write!(out, "{indent}  \"notes\": [");
    for (i, n) in wf.notes.iter().enumerate() {
        if i > 0 { out.push_str(", "); }
        out.push_str(&json_str(n));
    }
    let _ = writeln!(out, "]");
    let _ = write!(out, "{indent}}}");
}

fn write_summary_json(out: &mut String, hm: &SymbolHeatmap, p: &CoreProfile, indent: &str) {
    let r = &hm.report;
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "{indent}  \"total_bytes\": {},", r.total_bytes);
    let _ = writeln!(out, "{indent}  \"decoded_bytes\": {},", r.decoded_bytes);
    let _ = writeln!(out, "{indent}  \"full_coverage\": {},", r.gray_offset.is_none());
    let _ = writeln!(out, "{indent}  \"code_bytes\": {},", r.total.code_bytes);
    let _ = writeln!(out, "{indent}  \"instructions\": {},", r.total.instr_count);
    let _ = writeln!(out, "{indent}  \"uops\": {},", r.total.uop_count);
    let _ = writeln!(out, "{indent}  \"mem_loads\": {},", r.total.mem_loads);
    let _ = writeln!(out, "{indent}  \"mem_stores\": {},", r.total.mem_stores);
    let _ = writeln!(out, "{indent}  \"spills\": {},", r.total.spills);
    let _ = writeln!(out, "{indent}  \"cond_branches\": {},", r.total.branches);
    let _ = writeln!(out, "{indent}  \"critical_path_cyc\": {},", r.total.critical_path);
    let _ = writeln!(out, "{indent}  \"throughput_cyc\": {},", fmt_x100(r.total.throughput_x100));
    let _ = writeln!(out, "{indent}  \"predicted_cyc\": {},", fmt_x100(r.total.predicted_x100));
    let _ = writeln!(out, "{indent}  \"expected_misp_cyc\": {},", fmt_x100(r.total.expected_x100));
    let _ = writeln!(out, "{indent}  \"bottleneck\": {},", json_str(r.total.bottleneck));
    let _ = writeln!(out, "{indent}  \"fetch_windows\": {},", ceil_div(r.total.code_bytes, p.fetch_window_bytes));
    let _ = writeln!(out, "{indent}  \"loop_count\": {},", r.loops.len());
    let _ = writeln!(out, "{indent}  \"max_heat_cyc\": {}", fmt_f64_2(hm.max_heat_cyc));
    let _ = write!(out, "{indent}}}");
}

fn write_blocks_json(out: &mut String, hm: &SymbolHeatmap, indent: &str) {
    let _ = writeln!(out, "[");
    for (idx, bb) in hm.blocks.iter().enumerate() {
        let comma = if idx + 1 < hm.blocks.len() { "," } else { "" };
        let loop_ids: Vec<String> = bb.loop_ids.iter().map(|i| i.to_string()).collect();
        let _ = writeln!(
            out,
            "{indent}  {{\"id\": {}, \"start\": {}, \"end\": {}, \"loop_depth\": {}, \"loop_ids\": [{}], \"instructions\": {}, \"uops\": {}, \"code_bytes\": {}, \"spills\": {}, \"cond_branches\": {}, \"critical_path_cyc\": {}, \"throughput_cyc\": {}, \"predicted_cyc\": {}, \"expected_misp_cyc\": {}, \"bottleneck\": {}}}{comma}",
            bb.id,
            bb.start,
            bb.end,
            bb.loop_depth,
            loop_ids.join(", "),
            bb.stats.instr_count,
            bb.stats.uop_count,
            bb.stats.code_bytes,
            bb.stats.spills,
            bb.stats.branches,
            bb.stats.critical_path,
            fmt_x100(bb.stats.throughput_x100),
            fmt_x100(bb.stats.predicted_x100),
            fmt_x100(bb.stats.expected_x100),
            json_str(bb.stats.bottleneck),
        );
    }
    let _ = write!(out, "{indent}]");
}

fn write_loops_json(out: &mut String, hm: &SymbolHeatmap, indent: &str) {
    let _ = writeln!(out, "[");
    for (idx, lp) in hm.report.loops.iter().enumerate() {
        let comma = if idx + 1 < hm.report.loops.len() { "," } else { "" };
        let bbs: Vec<String> = lp.block_ids.iter().map(|i| i.to_string()).collect();
        let _ = writeln!(
            out,
            "{indent}  {{\"id\": {}, \"header_offset\": {}, \"latch_offset\": {}, \"block_ids\": [{}], \"instructions\": {}, \"uops\": {}, \"code_bytes\": {}, \"spills\": {}, \"cond_branches\": {}, \"inner_cond_branches\": {}, \"critical_path_cyc\": {}, \"throughput_cyc\": {}, \"predicted_cyc\": {}, \"exp_0_cyc\": {}, \"exp_25_cyc\": {}, \"exp_50_cyc\": {}, \"bottleneck\": {}}}{comma}",
            idx,
            lp.header_offset,
            lp.latch_offset,
            bbs.join(", "),
            lp.stats.instr_count,
            lp.stats.uop_count,
            lp.stats.code_bytes,
            lp.stats.spills,
            lp.stats.branches,
            lp.inner_cond_branches,
            lp.stats.critical_path,
            fmt_x100(lp.stats.throughput_x100),
            fmt_x100(lp.stats.predicted_x100),
            fmt_x100(lp.exp_0_x100),
            fmt_x100(lp.exp_25_x100),
            fmt_x100(lp.exp_50_x100),
            json_str(lp.stats.bottleneck),
        );
    }
    let _ = write!(out, "{indent}]");
}

fn write_instructions_json(out: &mut String, hm: &SymbolHeatmap, indent: &str) {
    let _ = writeln!(out, "[");
    for (idx, insn) in hm.instructions.iter().enumerate() {
        let comma = if idx + 1 < hm.instructions.len() { "," } else { "" };
        let ports: Vec<String> = insn.ports.iter().map(|p| json_str(p)).collect();
        let target = match insn.branch_target {
            Some(t) => t.to_string(),
            None => "null".to_string(),
        };
        let _ = writeln!(
            out,
            "{indent}  {{\"offset\": {}, \"len\": {}, \"bytes_hex\": {}, \"mnemonic\": {}, \"disasm\": {}, \"block_id\": {}, \"loop_depth\": {}, \"latency\": {}, \"uops\": {}, \"ports\": [{}], \"on_critical_path\": {}, \"start_cyc\": {}, \"end_cyc\": {}, \"is_spill\": {}, \"is_cond_branch\": {}, \"branch_target\": {}, \"expected_misp_cyc\": {}, \"heat_cyc\": {}, \"heat_norm\": {:.4}}}{comma}",
            insn.offset,
            insn.len,
            json_str(&insn.bytes_hex),
            json_str(insn.mnemonic),
            json_str(&insn.disasm),
            insn.block_id,
            insn.loop_depth,
            insn.latency,
            insn.uops,
            ports.join(", "),
            insn.on_critical_path,
            insn.start_cyc,
            insn.end_cyc,
            insn.is_spill,
            insn.is_cond_branch,
            target,
            fmt_f64_2(insn.expected_misp_cyc),
            fmt_f64_2(insn.heat_cyc),
            insn.heat_norm,
        );
    }
    let _ = write!(out, "{indent}]");
}

fn write_symbol_heatmap_json(out: &mut String, hm: &SymbolHeatmap, p: &CoreProfile, indent: &str) {
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "{indent}  \"object\": {},", json_str(&hm.report.object));
    let _ = writeln!(out, "{indent}  \"symbol\": {},", json_str(&hm.report.symbol));
    let _ = write!(out, "{indent}  \"summary\": ");
    write_summary_json(out, hm, p, &format!("{indent}  "));
    let _ = writeln!(out, ",");
    let _ = write!(out, "{indent}  \"blocks\": ");
    write_blocks_json(out, hm, &format!("{indent}  "));
    let _ = writeln!(out, ",");
    let _ = write!(out, "{indent}  \"loops\": ");
    write_loops_json(out, hm, &format!("{indent}  "));
    let _ = writeln!(out, ",");
    let _ = write!(out, "{indent}  \"instructions\": ");
    write_instructions_json(out, hm, &format!("{indent}  "));
    let _ = writeln!(out);
    let _ = write!(out, "{indent}}}");
}

/// Render `schema: "heather.perf.heatmap.v1"` JSON.
/// Top-level exposes `summary`, `blocks`, `loops`, `instructions` for the
/// primary symbol alongside the full `symbols` list and optional `passes` /
/// `comparison` blocks.
pub(crate) fn render_json(
    heatmaps: &[SymbolHeatmap],
    profile: &CoreProfile,
    misp_rate_pct: u64,
    waterfall: Option<&PassWaterfall>,
    is_compare: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"schema\": {},", json_str(HEATMAP_SCHEMA));
    let _ = write!(out, "  \"profile\": ");
    write_profile_json(&mut out, profile, "  ");
    let _ = writeln!(out, ",");
    let _ = writeln!(out, "  \"misp_rate_pct\": {misp_rate_pct},");
    let _ = write!(out, "  \"passes\": ");
    match waterfall {
        Some(wf) => write_waterfall_json(&mut out, wf, "  "),
        None => out.push_str("null"),
    }
    let _ = writeln!(out, ",");
    if let Some(primary) = heatmaps.first() {
        let _ = writeln!(out, "  \"object\": {},", json_str(&primary.report.object));
        let _ = writeln!(out, "  \"symbol\": {},", json_str(&primary.report.symbol));
        let _ = write!(out, "  \"summary\": ");
        write_summary_json(&mut out, primary, profile, "  ");
        let _ = writeln!(out, ",");
        let _ = write!(out, "  \"blocks\": ");
        write_blocks_json(&mut out, primary, "  ");
        let _ = writeln!(out, ",");
        let _ = write!(out, "  \"loops\": ");
        write_loops_json(&mut out, primary, "  ");
        let _ = writeln!(out, ",");
        let _ = write!(out, "  \"instructions\": ");
        write_instructions_json(&mut out, primary, "  ");
        let _ = writeln!(out, ",");
    } else {
        let _ = writeln!(out, "  \"summary\": null,");
        let _ = writeln!(out, "  \"blocks\": [],");
        let _ = writeln!(out, "  \"loops\": [],");
        let _ = writeln!(out, "  \"instructions\": [],");
    }
    let _ = writeln!(out, "  \"symbols\": [");
    for (idx, hm) in heatmaps.iter().enumerate() {
        let comma = if idx + 1 < heatmaps.len() { "," } else { "" };
        out.push_str("    ");
        write_symbol_heatmap_json(&mut out, hm, profile, "    ");
        let _ = writeln!(out, "{comma}");
    }
    let _ = writeln!(out, "  ],");
    let _ = write!(out, "  \"comparison\": ");
    if is_compare && heatmaps.len() >= 2 {
        let d = StageDelta::between(&heatmaps[1].report.total, &heatmaps[0].report.total);
        let _ = write!(
            out,
            "{{\"a\": {}, \"b\": {}, \"delta_a_minus_b\": ",
            json_str(&format!("{}::{}", heatmaps[0].report.object, heatmaps[0].report.symbol)),
            json_str(&format!("{}::{}", heatmaps[1].report.object, heatmaps[1].report.symbol)),
        );
        write_delta_json(&mut out, &d);
        out.push('}');
    } else {
        out.push_str("null");
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "}}");
    out
}

fn write_str_array(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 { out.push_str(", "); }
        out.push_str(&json_str(s));
    }
    out.push(']');
}

/// Render `schema: "heather.perf.explain.v1"` JSON for
/// `heather compile-owned --explain-optimizer=json`.
pub(crate) fn render_explain_json(
    meta: &ExplainJsonMeta<'_>,
    profile: &CoreProfile,
    misp_rate_pct: u64,
    explain: &ExplainSummary,
    waterfall: &PassWaterfall,
    heatmap: &SymbolHeatmap,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"schema\": {},", json_str(EXPLAIN_SCHEMA));
    let _ = writeln!(out, "  \"module\": {},", json_str(meta.module));
    let _ = writeln!(out, "  \"function\": {},", json_str(meta.function));
    let _ = writeln!(out, "  \"signature\": {},", json_str(meta.signature));
    let _ = writeln!(out, "  \"routines\": {},", meta.routines);
    let _ = writeln!(out, "  \"program_bytes\": {},", meta.program_bytes);
    let _ = writeln!(out, "  \"start_bytes\": {},", meta.start_bytes);
    let _ = writeln!(out, "  \"stack_budget\": {},", meta.stack_budget);
    let _ = writeln!(out, "  \"optimized\": {},", meta.optimized);
    let _ = writeln!(out, "  \"certified\": {},", meta.certified);
    let opt_str = |v: Option<&str>| match v { Some(s) => json_str(s), None => "null".to_string() };
    let _ = writeln!(out, "  \"certificate_path\": {},", opt_str(meta.certificate_path));
    let _ = writeln!(out, "  \"asm_path\": {},", opt_str(meta.asm_path));
    let _ = writeln!(out, "  \"elf_path\": {},", opt_str(meta.elf_path));
    let _ = write!(out, "  \"profile\": ");
    write_profile_json(&mut out, profile, "  ");
    let _ = writeln!(out, ",");
    let _ = writeln!(out, "  \"misp_rate_pct\": {misp_rate_pct},");

    let _ = writeln!(out, "  \"optimizer\": {{");
    let _ = writeln!(
        out,
        "    \"counts\": {{\"loop_passes\": {}, \"word_passes\": {}, \"versionings\": {}, \"schedule_decisions\": {}, \"rules\": {}, \"folds\": {}, \"drops\": {}, \"forwards\": {}, \"drop_stores\": {}, \"prunes\": {}, \"reuses\": {}, \"licm_hoisted\": {}, \"rejected\": {}}},",
        explain.counts.loop_passes,
        explain.counts.word_passes,
        explain.counts.versionings,
        explain.counts.schedule_decisions,
        explain.counts.rules,
        explain.counts.folds,
        explain.counts.drops,
        explain.counts.forwards,
        explain.counts.drop_stores,
        explain.counts.prunes,
        explain.counts.reuses,
        explain.counts.licm_hoisted,
        explain.counts.rejected,
    );
    out.push_str("    \"loop_passes_applied\": ");
    write_str_array(&mut out, &explain.loop_passes_applied);
    let _ = writeln!(out, ",");
    out.push_str("    \"word_passes_applied\": ");
    write_str_array(&mut out, &explain.word_passes_applied);
    let _ = writeln!(out, ",");
    out.push_str("    \"loop_versionings\": ");
    write_str_array(&mut out, &explain.loop_versionings);
    let _ = writeln!(out, ",");
    out.push_str("    \"schedule_decisions\": ");
    write_str_array(&mut out, &explain.schedule_decisions);
    let _ = writeln!(out, ",");
    out.push_str("    \"replay_edits\": ");
    write_str_array(&mut out, &explain.replay_edits);
    let _ = writeln!(out, ",");
    out.push_str("    \"rejected_candidates\": ");
    write_str_array(&mut out, &explain.rejected_candidates);
    let _ = writeln!(out, ",");
    let blocked = rank_blocked_opportunities(explain, profile, misp_rate_pct);
    out.push_str("    \"blocked_opportunities\": [");
    if !blocked.is_empty() {
        let _ = writeln!(out);
        for (idx, item) in blocked.iter().enumerate() {
            let comma = if idx + 1 < blocked.len() { "," } else { "" };
            let _ = write!(
                out,
                "      {{\"routine\": {}, \"kind\": {}, \"loop_depth\": {}, \"expr\": {}, \"blocked_rules\": ",
                item.routine,
                json_str(&item.kind),
                item.loop_depth,
                json_str(&item.expr),
            );
            write_str_array(&mut out, &item.blocked_rules);
            let _ = writeln!(
                out,
                ", \"known_facts\": {}, \"est_cyc_impact\": {:.2}, \"suggestion\": {}}}{comma}",
                json_str(&item.known_facts),
                item.est_cyc_impact,
                json_str(&item.suggestion),
            );
        }
        out.push_str("    ]");
    } else {
        out.push(']');
    }
    let _ = writeln!(out, ",");
    out.push_str("    \"raw_lines\": ");
    write_str_array(&mut out, &explain.raw_lines);
    let _ = writeln!(out);
    let _ = writeln!(out, "  }},");

    let _ = write!(out, "  \"passes\": ");
    write_waterfall_json(&mut out, waterfall, "  ");
    let _ = writeln!(out, ",");

    let _ = write!(out, "  \"heatmap\": ");
    write_symbol_heatmap_json(&mut out, heatmap, profile, "  ");
    let _ = writeln!(out);
    let _ = writeln!(out, "}}");
    out
}

// ---------------------------------------------------------------------------
// 3. Self-Contained Interactive HTML Presentation Renderer

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

pub(crate) fn render_html(
    title: &str,
    heatmaps: &[SymbolHeatmap],
    profile: &CoreProfile,
    misp_rate_pct: u64,
    waterfall: Option<&PassWaterfall>,
    is_compare: bool,
) -> String {
    let json_payload = render_json(heatmaps, profile, misp_rate_pct, waterfall, is_compare)
        .replace("</", "<\\/");
    let safe_title = html_escape(title);
    let safe_profile = html_escape(&profile.name);
    let sym_summary: String = heatmaps
        .iter()
        .map(|h| format!("{}::{}", h.report.object, h.report.symbol))
        .collect::<Vec<_>>()
        .join("  vs  ");
    let safe_syms = html_escape(&sym_summary);

    format!(
r##"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>{safe_title} — Heather Assembly Performance Heatmap</title>
<style>
:root {{
  --bg: #080d1a;
  --surface: #11192e;
  --surface-2: #16213b;
  --border: #253457;
  --text: #e6edf7;
  --muted: #8ea0c0;
  --accent: #38bdf8;
  --green: #34d399;
  --amber: #fbbf24;
  --orange: #fb923c;
  --red: #f87171;
  --rose: #fb7185;
  --purple: #c084fc;
  --mono: 'JetBrains Mono', 'Fira Code', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sans: Inter, ui-sans-serif, system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif;
}}
* {{ box-sizing: border-box; }}
html, body {{
  margin: 0; padding: 0;
  background: radial-gradient(1200px 600px at 15% -10%, #162347 0%, var(--bg) 55%);
  color: var(--text);
  font-family: var(--sans);
  line-height: 1.45;
  min-height: 100vh;
}}
.wrap {{ max-width: 1580px; margin: 0 auto; padding: 24px 28px 60px; }}
header.hero {{
  display: flex; flex-wrap: wrap; align-items: flex-end; justify-content: space-between;
  gap: 16px; padding-bottom: 18px; border-bottom: 1px solid var(--border); margin-bottom: 22px;
}}
.brand {{
  font-size: 11px; letter-spacing: 0.14em; text-transform: uppercase;
  color: var(--accent); font-weight: 700; margin-bottom: 4px;
}}
h1 {{ margin: 0; font-size: 24px; font-weight: 700; letter-spacing: -0.02em; }}
.subtitle {{ color: var(--muted); font-family: var(--mono); font-size: 13px; margin-top: 4px; }}
.badges {{ display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }}
.badge {{
  background: var(--surface-2); border: 1px solid var(--border);
  border-radius: 999px; padding: 5px 12px; font-size: 12px; font-family: var(--mono);
  color: var(--text);
}}
.badge strong {{ color: var(--accent); }}
.kpi-grid {{
  display: grid; grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
  gap: 14px; margin-bottom: 22px;
}}
.kpi {{
  background: linear-gradient(180deg, rgba(22,33,59,0.92), rgba(17,25,46,0.92));
  border: 1px solid var(--border); border-radius: 12px; padding: 14px 16px;
  box-shadow: 0 8px 24px rgba(0,0,0,0.22);
}}
.kpi-label {{ font-size: 11px; text-transform: uppercase; letter-spacing: 0.08em; color: var(--muted); }}
.kpi-val {{ font-size: 24px; font-weight: 700; font-family: var(--mono); margin-top: 4px; }}
.kpi-sub {{ font-size: 12px; color: var(--muted); margin-top: 3px; font-family: var(--mono); }}
.delta-pill {{
  display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 11px;
  font-family: var(--mono); font-weight: 600; margin-left: 6px;
}}
.delta-good {{ background: rgba(52,211,153,0.16); color: var(--green); border: 1px solid rgba(52,211,153,0.35); }}
.delta-bad {{ background: rgba(248,113,113,0.16); color: var(--red); border: 1px solid rgba(248,113,113,0.35); }}
.delta-flat {{ background: rgba(142,160,192,0.14); color: var(--muted); border: 1px solid rgba(142,160,192,0.25); }}
.panel {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 14px;
  padding: 18px 20px; margin-bottom: 22px; box-shadow: 0 10px 30px rgba(0,0,0,0.26);
}}
.panel-head {{
  display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
  gap: 12px; margin-bottom: 14px;
}}
.panel-title {{ font-size: 15px; font-weight: 700; letter-spacing: -0.01em; margin: 0; }}
.controls {{ display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }}
.btn {{
  background: var(--surface-2); border: 1px solid var(--border); color: var(--text);
  border-radius: 8px; padding: 6px 12px; font-size: 12px; cursor: pointer;
  font-family: var(--sans); font-weight: 500; transition: all 0.12s ease;
}}
.btn:hover {{ border-color: var(--accent); }}
.btn.active {{ background: rgba(56,189,248,0.18); border-color: var(--accent); color: #fff; }}
.legend-bar {{
  display: flex; align-items: center; gap: 8px; font-size: 11px; color: var(--muted);
  font-family: var(--mono);
}}
.gradient-ramp {{
  width: 110px; height: 10px; border-radius: 5px;
  background: linear-gradient(90deg, #3b82f6 0%, #22d3ee 28%, #facc15 58%, #fb923c 80%, #ef4444 100%);
  border: 1px solid rgba(255,255,255,0.14);
}}
.waterfall-row {{
  display: grid; grid-template-columns: 185px 1fr 220px; align-items: center;
  gap: 12px; padding: 8px 0; border-bottom: 1px solid rgba(37,52,87,0.55);
}}
.waterfall-row:last-child {{ border-bottom: none; }}
.wf-label {{ font-family: var(--mono); font-size: 12.5px; color: var(--text); }}
.wf-track {{
  background: rgba(8,13,26,0.75); border: 1px solid var(--border); border-radius: 8px;
  height: 24px; position: relative; overflow: hidden;
}}
.wf-fill {{
  height: 100%; border-radius: 7px; transition: width 0.25s ease;
  background: linear-gradient(90deg, #2563eb, #38bdf8);
  display: flex; align-items: center; justify-content: flex-end; padding-right: 8px;
  font-family: var(--mono); font-size: 11px; font-weight: 700; color: #fff; min-width: 38px;
}}
.wf-fill.final {{ background: linear-gradient(90deg, #059669, #34d399); }}
.wf-meta {{ font-family: var(--mono); font-size: 12px; text-align: right; color: var(--muted); }}
.loops-strip {{
  display: grid; grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
  gap: 12px; margin-bottom: 18px;
}}
.loop-card {{
  background: rgba(251,191,36,0.06); border: 1px solid rgba(251,191,36,0.32);
  border-radius: 10px; padding: 12px 14px; font-family: var(--mono); font-size: 12px;
}}
.loop-card-head {{ display: flex; justify-content: space-between; font-weight: 700; color: var(--amber); margin-bottom: 6px; }}
.misp-sweep {{ display: flex; gap: 10px; margin-top: 6px; font-size: 11.5px; color: var(--muted); }}
.misp-sweep strong {{ color: var(--text); }}
.compare-grid {{ display: grid; grid-template-columns: 1fr 1fr; gap: 18px; }}
@media (max-width: 1180px) {{ .compare-grid {{ grid-template-columns: 1fr; }} }}
.sym-col {{ min-width: 0; }}
.sym-banner {{
  display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 8px;
  padding: 10px 14px; border-radius: 10px 10px 0 0;
  background: var(--surface-2); border: 1px solid var(--border); border-bottom: none;
  font-family: var(--mono); font-size: 13px; font-weight: 700;
}}
.asm-table-wrap {{
  border: 1px solid var(--border); border-radius: 0 0 10px 10px; overflow-x: auto;
  background: #0b1121;
}}
table.asm {{ width: 100%; border-collapse: collapse; font-family: var(--mono); font-size: 12.2px; }}
table.asm th {{
  text-align: left; padding: 8px 10px; font-size: 11px; text-transform: uppercase;
  letter-spacing: 0.06em; color: var(--muted); background: #0e162a;
  border-bottom: 1px solid var(--border); position: sticky; top: 0;
}}
tr.bb-row td {{
  background: rgba(37,52,87,0.45); color: #93c5fd; font-weight: 700;
  padding: 7px 10px; border-top: 1px solid var(--border); border-bottom: 1px solid var(--border);
  font-size: 11.8px;
}}
tr.bb-row.in-loop td {{
  background: rgba(251,191,36,0.10); color: var(--amber);
  border-left: 3px solid var(--amber);
}}
tr.insn-row {{
  border-bottom: 1px solid rgba(37,52,87,0.32); cursor: default; transition: background 0.1s ease;
}}
tr.insn-row:hover {{ outline: 1px solid rgba(56,189,248,0.65); background: rgba(56,189,248,0.12) !important; }}
tr.insn-row.target-flash {{ outline: 2px solid var(--green); background: rgba(52,211,153,0.18) !important; }}
tr.insn-row td {{ padding: 4px 10px; white-space: nowrap; vertical-align: middle; }}
td.col-off {{ color: var(--muted); font-size: 11.5px; }}
td.col-bytes {{ color: #64748b; font-size: 11px; max-width: 150px; overflow: hidden; text-overflow: ellipsis; }}
td.col-disasm {{ font-weight: 500; }}
.mnem {{ color: #7dd3fc; font-weight: 700; }}
.mnem-br {{ color: #fca5a5; font-weight: 700; }}
.mnem-mem {{ color: #fde68a; font-weight: 700; }}
.num {{ text-align: right; color: #cbd5e1; }}
.tag {{
  display: inline-block; padding: 1px 6px; border-radius: 4px; font-size: 10px;
  font-weight: 700; margin-right: 4px; letter-spacing: 0.03em;
}}
.tag-crit {{ background: rgba(251,113,133,0.22); color: #fda4af; border: 1px solid rgba(251,113,133,0.45); }}
.tag-spill {{ background: rgba(251,191,36,0.20); color: #fde047; border: 1px solid rgba(251,191,36,0.45); }}
.tag-br {{ background: rgba(239,68,68,0.25); color: #fca5a5; border: 1px solid rgba(239,68,68,0.55); }}
.tag-port {{ background: rgba(148,163,184,0.14); color: #94a3b8; border: 1px solid rgba(148,163,184,0.24); }}
.heat-cell {{ display: flex; align-items: center; gap: 8px; }}
.heat-bar-bg {{
  width: 76px; height: 9px; border-radius: 4px; background: rgba(255,255,255,0.07); overflow: hidden;
}}
.heat-bar-fg {{ height: 100%; border-radius: 4px; }}
.heat-num {{ font-size: 11.5px; min-width: 36px; text-align: right; color: var(--text); }}
#tooltip {{
  position: fixed; display: none; z-index: 9999; pointer-events: none;
  background: rgba(11,17,33,0.97); border: 1px solid var(--accent); border-radius: 10px;
  padding: 12px 14px; max-width: 360px; box-shadow: 0 14px 36px rgba(0,0,0,0.55);
  font-family: var(--mono); font-size: 12px; color: var(--text);
}}
.tt-title {{ font-weight: 700; color: var(--accent); margin-bottom: 6px; font-size: 13px; }}
.tt-grid {{ display: grid; grid-template-columns: auto 1fr; gap: 3px 14px; }}
.tt-k {{ color: var(--muted); }}
.tt-v {{ text-align: right; color: var(--text); }}
footer {{ margin-top: 26px; text-align: center; color: var(--muted); font-size: 12px; font-family: var(--mono); }}
</style>
</head>
<body>
<div class="wrap">
  <header class="hero">
    <div>
      <div class="brand">Heather Mechanistic Core Performance Model · {HEATMAP_SCHEMA}</div>
      <h1>{safe_title}</h1>
      <div class="subtitle">{safe_syms}</div>
    </div>
    <div class="badges">
      <span class="badge">CPU <strong>{safe_profile}</strong></span>
      <span class="badge">misp <strong>{misp_rate_pct}%</strong></span>
      <span class="badge">issue <strong>{issue_w}w</strong> · L1 <strong>{l1}c</strong> · misp <strong>{misp_c}c</strong></span>
    </div>
  </header>

  <section id="kpi-section" class="kpi-grid"></section>
  <section id="waterfall-section" class="panel" style="display:none"></section>
  <section id="loops-section"></section>

  <section class="panel">
    <div class="panel-head">
      <h2 class="panel-title">Instruction-Level Assembly Heatmap</h2>
      <div class="controls">
        <div id="view-controls" class="controls"></div>
        <button class="btn active" data-filter="all">All Instructions</button>
        <button class="btn" data-filter="crit">Critical Path</button>
        <button class="btn" data-filter="loop">Loops Only</button>
        <button class="btn" data-filter="hot">Branches &amp; Spills</button>
        <div class="legend-bar">
          <span>cool</span><span class="gradient-ramp"></span><span>hot</span>
        </div>
      </div>
    </div>
    <div id="heatmap-container"></div>
  </section>

  <footer>Generated by Heather · zero external dependencies · click jump rows to highlight target</footer>
</div>
<div id="tooltip"></div>

<script id="heatmap-data" type="application/json">{json_payload}</script>
<script>
(function() {{
  const data = JSON.parse(document.getElementById('heatmap-data').textContent);
  let activeFilter = 'all';
  let activeView = (data.symbols.length >= 2) ? 'split' : '0';
  let activeWfMetric = 'expected_misp_cyc';

  function esc(s) {{
    return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
  }}

  function heatColor(t) {{
    const x = Math.max(0, Math.min(1, t));
    if (x < 0.25) return '#3b82f6';
    if (x < 0.50) return '#22d3ee';
    if (x < 0.72) return '#facc15';
    if (x < 0.88) return '#fb923c';
    return '#ef4444';
  }}

  function heatRowBg(t) {{
    const x = Math.max(0, Math.min(1, t));
    if (x < 0.15) return 'transparent';
    if (x < 0.40) return 'rgba(34,211,238,0.06)';
    if (x < 0.65) return 'rgba(250,204,21,0.08)';
    if (x < 0.85) return 'rgba(251,146,60,0.12)';
    return 'rgba(239,68,68,0.16)';
  }}

  function fmtDelta(val, unit, lowerBetter = true) {{
    if (val === 0) return '<span class="delta-pill delta-flat">0' + unit + '</span>';
    const good = lowerBetter ? (val < 0) : (val > 0);
    const cls = good ? 'delta-good' : 'delta-bad';
    const sign = val > 0 ? '+' : '';
    const num = Number.isInteger(val) ? val : val.toFixed(2);
    return '<span class="delta-pill ' + cls + '">' + sign + num + unit + '</span>';
  }}

  function renderKpis() {{
    const sec = document.getElementById('kpi-section');
    const a = data.symbols[0];
    if (!a) return;
    const b = (data.comparison && data.symbols.length >= 2) ? data.symbols[1] : null;
    const cards = [
      {{ label: 'Code Size', a: a.summary.code_bytes + ' B', sub: a.summary.fetch_windows + ' fetch windows', d: b ? fmtDelta(a.summary.code_bytes - b.summary.code_bytes, ' B') : '' }},
      {{ label: 'Instructions / µops', a: a.summary.instructions + ' / ' + a.summary.uops, sub: 'bottleneck: ' + a.summary.bottleneck, d: b ? fmtDelta(a.summary.uops - b.summary.uops, ' uops') : '' }},
      {{ label: 'Critical Path', a: a.summary.critical_path_cyc + ' cyc', sub: 'throughput: ' + a.summary.throughput_cyc.toFixed(2) + ' cyc', d: b ? fmtDelta(a.summary.critical_path_cyc - b.summary.critical_path_cyc, ' c') : '' }},
      {{ label: 'Expected @ ' + data.misp_rate_pct + '% Misp', a: a.summary.expected_misp_cyc.toFixed(2) + ' cyc', sub: 'predicted base: ' + a.summary.predicted_cyc.toFixed(2) + ' cyc', d: b ? fmtDelta(a.summary.expected_misp_cyc - b.summary.expected_misp_cyc, ' c') : '' }},
      {{ label: 'Branches & Spills', a: a.summary.cond_branches + ' jcc · ' + a.summary.spills + ' spills', sub: a.summary.mem_loads + ' loads · ' + a.summary.mem_stores + ' stores', d: b ? fmtDelta(a.summary.cond_branches - b.summary.cond_branches, ' jcc') : '' }},
      {{ label: 'Hot Loops', a: String(a.summary.loop_count), sub: a.loops[0] ? ('loop #0 @50%: ' + a.loops[0].exp_50_cyc.toFixed(2) + ' c/iter') : 'loop-free', d: (b && a.loops[0] && b.loops[0]) ? fmtDelta(a.loops[0].exp_50_cyc - b.loops[0].exp_50_cyc, ' c') : '' }}
    ];
    sec.innerHTML = cards.map(c =>
      '<div class="kpi">' +
      '<div class="kpi-label">' + esc(c.label) + '</div>' +
      '<div class="kpi-val">' + esc(c.a) + c.d + '</div>' +
      '<div class="kpi-sub">' + esc(c.sub) + '</div>' +
      '</div>'
    ).join('');
  }}

  function renderWaterfall() {{
    const sec = document.getElementById('waterfall-section');
    if (!data.passes || !data.passes.stages || data.passes.stages.length === 0) {{
      sec.style.display = 'none';
      return;
    }}
    sec.style.display = 'block';
    const metrics = [
      ['expected_misp_cyc', 'Expected Cyc', ' c'],
      ['critical_path_cyc', 'Critical Path', ' c'],
      ['uops', 'µops', ' uops'],
      ['code_bytes', 'Code Bytes', ' B']
    ];
    const unit = (metrics.find(m => m[0] === activeWfMetric) || ['', '', ''])[2];
    const measured = data.passes.stages.filter(s => s.measured);
    const maxVal = Math.max(1, ...measured.map(s => Number(s[activeWfMetric]) || 0));

    let html = '<div class="panel-head"><h2 class="panel-title">Optimizer Pass-Impact Waterfall</h2><div class="controls">';
    for (const [key, lbl] of metrics) {{
      html += '<button class="btn ' + (key === activeWfMetric ? 'active' : '') + '" data-wf="' + key + '">' + esc(lbl) + '</button>';
    }}
    html += '</div></div>';

    data.passes.stages.forEach((st, idx) => {{
      const isFinal = idx === data.passes.stages.length - 1;
      if (!st.measured) {{
        html += '<div class="waterfall-row"><div class="wf-label">' + esc(st.label) + '</div><div class="wf-meta" style="text-align:left">stage unavailable</div><div class="wf-meta">-</div></div>';
        return;
      }}
      const val = Number(st[activeWfMetric]) || 0;
      const pct = Math.max(4, Math.round((val / maxVal) * 100));
      const d = st.delta_prev ? Number(st.delta_prev[activeWfMetric]) : null;
      const valText = Number.isInteger(val) ? String(val) : val.toFixed(2);
      const deltaHtml = (d === null) ? '<span class="delta-pill delta-flat">baseline</span>' : fmtDelta(d, unit);
      html += '<div class="waterfall-row">' +
        '<div class="wf-label">' + esc(st.label) + '</div>' +
        '<div class="wf-track"><div class="wf-fill ' + (isFinal ? 'final' : '') + '" style="width:' + pct + '%">' + valText + unit + '</div></div>' +
        '<div class="wf-meta">' + st.code_bytes + ' B · ' + st.uops + ' uops ' + deltaHtml + '</div>' +
        '</div>';
    }});
    sec.innerHTML = html;
    sec.querySelectorAll('[data-wf]').forEach(btn => {{
      btn.addEventListener('click', () => {{
        activeWfMetric = btn.getAttribute('data-wf');
        renderWaterfall();
      }});
    }});
  }}

  function renderLoops() {{
    const sec = document.getElementById('loops-section');
    const cards = [];
    data.symbols.forEach((sym, si) => {{
      sym.loops.forEach(lp => {{
        cards.push(
          '<div class="loop-card">' +
          '<div class="loop-card-head"><span>' + esc(sym.symbol) + ' · LOOP #' + lp.id + '</span><span>0x' + lp.header_offset.toString(16) + '..0x' + lp.latch_offset.toString(16) + '</span></div>' +
          '<div>' + lp.instructions + ' insns · ' + lp.uops + ' uops · ' + lp.code_bytes + ' B · ' + lp.inner_cond_branches + ' inner jcc · ' + esc(lp.bottleneck) + '</div>' +
          '<div class="misp-sweep"><span>0% misp: <strong>' + lp.exp_0_cyc.toFixed(2) + 'c</strong></span>' +
          '<span>25%: <strong>' + lp.exp_25_cyc.toFixed(2) + 'c</strong></span>' +
          '<span>50%: <strong>' + lp.exp_50_cyc.toFixed(2) + 'c</strong></span></div>' +
          '</div>'
        );
      }});
    }});
    sec.innerHTML = cards.length ? ('<div class="loops-strip">' + cards.join('') + '</div>') : '';
  }}

  function styleDisasm(insn) {{
    const parts = insn.disasm.split(' ');
    const mn = parts[0] || '';
    const rest = parts.slice(1).join(' ');
    const cls = insn.is_cond_branch || mn === 'jmp' || mn === 'call' || mn === 'ret'
      ? 'mnem-br' : (insn.ports.includes('LD') || insn.ports.includes('ST') ? 'mnem-mem' : 'mnem');
    return '<span class="' + cls + '">' + esc(mn) + '</span>' + (rest ? ' ' + esc(rest) : '');
  }}

  function passesFilter(insn) {{
    if (activeFilter === 'crit') return insn.on_critical_path;
    if (activeFilter === 'loop') return insn.loop_depth > 0;
    if (activeFilter === 'hot') return insn.is_cond_branch || insn.is_spill;
    return true;
  }}

  function renderSymbolTable(sym, symIdx) {{
    const byBlock = new Map();
    for (const bb of sym.blocks) byBlock.set(bb.id, []);
    for (const insn of sym.instructions) {{
      if (passesFilter(insn)) {{
        if (!byBlock.has(insn.block_id)) byBlock.set(insn.block_id, []);
        byBlock.get(insn.block_id).push(insn);
      }}
    }}
    let rows = '';
    for (const bb of sym.blocks) {{
      const list = byBlock.get(bb.id) || [];
      if (list.length === 0) continue;
      const inLoop = bb.loop_depth > 0;
      const loopBadge = inLoop ? (' · LOOP #' + bb.loop_ids.join(',#') + ' (depth ' + bb.loop_depth + ')') : '';
      rows += '<tr class="bb-row ' + (inLoop ? 'in-loop' : '') + '"><td colspan="8">' +
        'BB' + bb.id + ' [0x' + bb.start.toString(16) + '..0x' + bb.end.toString(16) + ')' + loopBadge +
        ' — ' + bb.instructions + ' insns, ' + bb.uops + ' uops, ' + bb.code_bytes + ' B · crit ' +
        bb.critical_path_cyc + 'c · thr ' + bb.throughput_cyc.toFixed(2) + 'c (' + esc(bb.bottleneck) + ')' +
        '</td></tr>';
      for (const insn of list) {{
        let tags = '';
        if (insn.on_critical_path) tags += '<span class="tag tag-crit">CRIT</span>';
        if (insn.is_spill) tags += '<span class="tag tag-spill">SPILL</span>';
        if (insn.is_cond_branch) tags += '<span class="tag tag-br">BR</span>';
        for (const pt of insn.ports) {{
          if (pt === 'BR' && insn.is_cond_branch) continue;
          tags += '<span class="tag tag-port">' + esc(pt) + '</span>';
        }}
        const color = heatColor(insn.heat_norm);
        const pct = Math.round(insn.heat_norm * 100);
        const mispText = insn.expected_misp_cyc > 0 ? insn.expected_misp_cyc.toFixed(1) : '-';
        rows += '<tr class="insn-row" data-sym="' + symIdx + '" data-off="' + insn.offset + '"' +
          (insn.branch_target !== null ? (' data-target="' + insn.branch_target + '"') : '') +
          ' style="background:' + heatRowBg(insn.heat_norm) + '">' +
          '<td class="col-off">0x' + insn.offset.toString(16).padStart(4, '0') + '</td>' +
          '<td class="col-bytes">' + esc(insn.bytes_hex) + '</td>' +
          '<td class="col-disasm">' + styleDisasm(insn) + '</td>' +
          '<td class="num">' + insn.latency + '</td>' +
          '<td class="num">' + insn.uops + '</td>' +
          '<td class="num">' + mispText + '</td>' +
          '<td>' + tags + '</td>' +
          '<td><div class="heat-cell"><div class="heat-bar-bg"><div class="heat-bar-fg" style="width:' + pct + '%;background:' + color + '"></div></div><span class="heat-num">' + insn.heat_cyc.toFixed(1) + '</span></div></td>' +
          '</tr>';
      }}
    }}
    if (!rows) {{
      rows = '<tr><td colspan="8" style="padding:18px;color:var(--muted);text-align:center">No instructions match the active filter.</td></tr>';
    }}
    return '<div class="sym-col">' +
      '<div class="sym-banner"><span>' + esc(sym.object + '::' + sym.symbol) + '</span>' +
      '<span style="color:var(--muted);font-size:12px">' + sym.summary.code_bytes + ' B · ' + sym.summary.uops + ' uops · crit ' + sym.summary.critical_path_cyc + 'c · exp ' + sym.summary.expected_misp_cyc.toFixed(2) + 'c</span></div>' +
      '<div class="asm-table-wrap"><table class="asm"><thead><tr>' +
      '<th>Offset</th><th>Bytes</th><th>Instruction</th><th class="num">Lat</th><th class="num">µops</th><th class="num">Misp</th><th>Flags / Ports</th><th>Heat (cyc)</th>' +
      '</tr></thead><tbody>' + rows + '</tbody></table></div></div>';
  }}

  function renderHeatmap() {{
    const box = document.getElementById('heatmap-container');
    if (activeView === 'split' && data.symbols.length >= 2) {{
      box.innerHTML = '<div class="compare-grid">' + renderSymbolTable(data.symbols[0], 0) + renderSymbolTable(data.symbols[1], 1) + '</div>';
    }} else {{
      const idx = Math.min(data.symbols.length - 1, parseInt(activeView, 10) || 0);
      box.innerHTML = renderSymbolTable(data.symbols[idx], idx);
    }}
    bindInteractions();
  }}

  function renderViewButtons() {{
    const vc = document.getElementById('view-controls');
    if (data.symbols.length < 2) {{ vc.innerHTML = ''; return; }}
    let html = '<button class="btn ' + (activeView === 'split' ? 'active' : '') + '" data-view="split">Side-by-Side</button>';
    data.symbols.forEach((s, i) => {{
      html += '<button class="btn ' + (activeView === String(i) ? 'active' : '') + '" data-view="' + i + '">' + esc(s.object) + '</button>';
    }});
    vc.innerHTML = html;
    vc.querySelectorAll('[data-view]').forEach(btn => {{
      btn.addEventListener('click', () => {{
        activeView = btn.getAttribute('data-view');
        renderViewButtons();
        renderHeatmap();
      }});
    }});
  }}

  const tooltip = document.getElementById('tooltip');
  function bindInteractions() {{
    document.querySelectorAll('tr.insn-row').forEach(tr => {{
      const sIdx = parseInt(tr.getAttribute('data-sym'), 10);
      const off = parseInt(tr.getAttribute('data-off'), 10);
      const insn = data.symbols[sIdx].instructions.find(x => x.offset === off);
      if (!insn) return;
      tr.addEventListener('mouseenter', e => {{
        const target = insn.branch_target !== null ? ('0x' + insn.branch_target.toString(16)) : 'fallthrough';
        tooltip.innerHTML =
          '<div class="tt-title">' + esc(insn.disasm) + '</div>' +
          '<div class="tt-grid">' +
          '<span class="tt-k">Offset / Bytes</span><span class="tt-v">0x' + insn.offset.toString(16) + ' (' + insn.len + ' B: ' + esc(insn.bytes_hex) + ')</span>' +
          '<span class="tt-k">Block / Loop</span><span class="tt-v">BB' + insn.block_id + ' · depth ' + insn.loop_depth + '</span>' +
          '<span class="tt-k">DAG Window</span><span class="tt-v">cyc ' + insn.start_cyc + ' &rarr; ' + insn.end_cyc + (insn.on_critical_path ? ' (CRITICAL)' : ' (slack)') + '</span>' +
          '<span class="tt-k">Lat / µops</span><span class="tt-v">' + insn.latency + ' cyc · ' + insn.uops + ' µops</span>' +
          '<span class="tt-k">Ports</span><span class="tt-v">' + esc(insn.ports.join(', ') || 'none') + '</span>' +
          '<span class="tt-k">Exp Misp Cyc</span><span class="tt-v">' + insn.expected_misp_cyc.toFixed(2) + ' cyc</span>' +
          '<span class="tt-k">Target</span><span class="tt-v">' + target + '</span>' +
          '<span class="tt-k">Heat Score</span><span class="tt-v">' + insn.heat_cyc.toFixed(2) + ' cyc (' + Math.round(insn.heat_norm * 100) + '%)</span>' +
          '</div>';
        tooltip.style.display = 'block';
        moveTooltip(e);
      }});
      tr.addEventListener('mousemove', moveTooltip);
      tr.addEventListener('mouseleave', () => {{ tooltip.style.display = 'none'; }});
      if (insn.branch_target !== null) {{
        tr.style.cursor = 'pointer';
        tr.addEventListener('click', () => {{
          document.querySelectorAll('tr.target-flash').forEach(el => el.classList.remove('target-flash'));
          const dst = document.querySelector('tr.insn-row[data-sym="' + sIdx + '"][data-off="' + insn.branch_target + '"]');
          if (dst) {{
            dst.classList.add('target-flash');
            dst.scrollIntoView({{ behavior: 'smooth', block: 'center' }});
          }}
        }});
      }}
    }});
  }}

  function moveTooltip(e) {{
    const x = Math.min(window.innerWidth - 380, e.clientX + 16);
    const y = Math.min(window.innerHeight - 220, e.clientY + 14);
    tooltip.style.left = Math.max(8, x) + 'px';
    tooltip.style.top = Math.max(8, y) + 'px';
  }}

  document.querySelectorAll('[data-filter]').forEach(btn => {{
    btn.addEventListener('click', () => {{
      activeFilter = btn.getAttribute('data-filter');
      document.querySelectorAll('[data-filter]').forEach(b => b.classList.toggle('active', b === btn));
      renderHeatmap();
    }});
  }});

  renderKpis();
  renderWaterfall();
  renderLoops();
  renderViewButtons();
  renderHeatmap();
}})();
</script>
</body>
</html>
"##,
        issue_w = profile.issue_width,
        l1 = profile.load_l1_lat,
        misp_c = profile.branch_mispredict_cost,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn analyze_bytes_marks_exact_critical_path_and_heat() {
        // Basic block:
        //   0x00: 4e 8b 14 c7       mov r10, [rdi + r8*8]   (L1 load = 4c, writes r10)
        //   0x04: 49 39 d2          cmp r10, rdx            (1c, reads r10, writes flags -> cyc 5)
        //   0x07: 48 8d 40 01       lea rax, [rax + 0x1]    (1c, does NOT touch flags, independent slack -> cyc 1)
        //   0x0b: 73 02             jae +0x02               (1c, reads flags -> cyc 6, branch!)
        //   0x0d: c3                ret
        let code: [u8; 14] = [
            0x4e, 0x8b, 0x14, 0xc7,
            0x49, 0x39, 0xd2,
            0x48, 0x8d, 0x40, 0x01,
            0x73, 0x02,
            0xc3,
        ];
        let profile = CoreProfile::zen3();
        let hm = analyze_bytes("raw", "probe_fn", &code, &profile, 50);
        assert_eq!(hm.instructions.len(), 5);
        assert_eq!(hm.instructions[0].disasm, "mov r10, [rdi + r8*8]");
        assert_eq!(hm.instructions[1].disasm, "cmp r10, rdx");
        assert_eq!(hm.instructions[2].disasm, "lea rax, [rax + 0x1]");
        assert_eq!(hm.instructions[3].disasm, "jae +0x02");
        assert_eq!(hm.instructions[4].disasm, "ret");

        // BB0 has instructions 0..=3: critical chain is mov -> cmp -> jae (4 + 1 + 1 = 6c),
        // while `lea rax, [rax + 0x1]` is independent off-critical-path (1c).
        assert!(hm.instructions[0].on_critical_path);
        assert!(hm.instructions[1].on_critical_path);
        assert!(!hm.instructions[2].on_critical_path);
        assert!(hm.instructions[3].on_critical_path);
        assert_eq!(hm.instructions[0].start_cyc, 0);
        assert_eq!(hm.instructions[0].end_cyc, 4);
        assert_eq!(hm.instructions[3].end_cyc, 6);
        assert!(hm.instructions[3].is_cond_branch);
        assert!((hm.instructions[3].expected_misp_cyc - 6.5).abs() < 1e-6);
        assert!((hm.instructions[3].heat_norm - 1.0).abs() < 1e-6);

        // Plain vs ANSI terminal renders must have identical stripped layout.
        let plain = render_terminal(&hm, &profile, 50, false);
        let ansi = render_terminal(&hm, &profile, 50, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert_eq!(color::strip_ansi(&ansi), plain);

        let hs_plain = render_terminal_hotspots(&hm, &profile, 50, 4, false);
        let hs_ansi = render_terminal_hotspots(&hm, &profile, 50, 4, true);
        assert!(!hs_plain.contains('\x1b'));
        assert_eq!(color::strip_ansi(&hs_ansi), hs_plain);

        let cmp_plain = render_terminal_compare(&hm, &hm, &profile, 50, false);
        let cmp_ansi = render_terminal_compare(&hm, &hm, &profile, 50, true);
        assert!(!cmp_plain.contains('\x1b'));
        assert_eq!(color::strip_ansi(&cmp_ansi), cmp_plain);

        let wf = build_waterfall(
            vec![
                ("unoptimized", "unoptimized", Some(hm.report.clone())),
                ("final", "short jumps (final)", Some(hm.report.clone())),
            ],
            &profile,
            50,
        );
        let wf_plain = render_terminal_waterfall(&wf, &profile, 50, false);
        let wf_ansi = render_terminal_waterfall(&wf, &profile, 50, true);
        assert!(!wf_plain.contains('\x1b'));
        assert_eq!(color::strip_ansi(&wf_ansi), wf_plain);
    }

    #[test]
    fn explain_report_aligns_tags_and_matches_plain_when_stripped() {
        let raw = "\
routine 0
  loop  bytes_level_guards::fuse_guards  applied
  loop  versioned on t1 == 256  generic fallback retained
  word  bytes_level_polarity::mask_polarity  at 4  applied  9 -> 7 nodes  skipped 1  estimated peak live words: late 6, early 5  chose early
  word  bytes_level_polarity::mask_polarity  at 0  rejected: live scratch t5
  replay 0.4  removed a dead computation
  replay 0.12  rule  t17 = (t1 & t0) << 1 = t2   by masked_add_carries   (t1 within 0 ..= 255)
    established  t1 within 0 ..= 255   by high_byte_range
  remaining rule patterns after replay
  not applied at t9 = t7.resize(64): narrow_back   (known: t5 within 0 ..= 4095)
";
        let plain = render_explain_report("step_twice", raw, false);
        let ansi = render_explain_report("step_twice", raw, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert_eq!(color::strip_ansi(&ansi), plain);
        assert!(plain.contains("optimizer for `step_twice`"), "{plain}");
        assert!(plain.contains("bytes_level_guards::fuse_guards  applied"), "{plain}");
        assert!(plain.contains("mask_polarity  at 0  rejected: live scratch t5"), "{plain}");
        assert!(plain.contains("skipped 1  estimated peak live words: late 6, early 5  chose early"), "{plain}");
        assert!(plain.contains("by masked_add_carries"), "{plain}");
        assert!(plain.contains("by high_byte_range"), "{plain}");
        assert!(plain.contains("not applied at t9 = t7.resize(64): narrow_back"), "{plain}");
        // Verify uniform payload column alignment across `loop`, `word`, `replay 0.4`, `replay 0.12`.
        let cols: Vec<usize> = plain
            .lines()
            .filter_map(|l| {
                l.find("bytes_level_guards::")
                    .or_else(|| l.find("bytes_level_polarity::"))
                    .or_else(|| l.find("removed a dead"))
                    .or_else(|| l.find("rule  t17"))
            })
            .collect();
        assert_eq!(cols.len(), 5, "{plain}");
        assert!(cols.iter().all(|&c| c == cols[0]), "misaligned payload columns {cols:?}:\n{plain}");
    }

    #[test]
    fn blocked_opportunities_rank_loop_bounds_above_cold_misses() {
        let raw = "\
routine 0
  licm  hoisted 1 loop-invariant large constant(s)
  remaining rule patterns after replay
  unpruned branch [L0] on t4 = t1 == 0
  unpruned branch [L1] on t33 = t21 < t23
  [L1] not applied at t34 = t21 << 3: within_shift   (known: t21 within 0 ..= 18446744073709551614)
  not applied at t9 = t7.resize(64): narrow_back
";
        let summary = parse_explain_report(raw);
        assert_eq!(summary.counts.licm_hoisted, 1);
        let profile = CoreProfile::zen3();
        let ranked = rank_blocked_opportunities(&summary, &profile, 50);
        assert_eq!(ranked.len(), 4);
        assert_eq!(ranked[0].kind, "unpruned_branch");
        assert_eq!(ranked[0].loop_depth, 1);
        assert!(ranked[0].est_cyc_impact > ranked[1].est_cyc_impact);
        let plain = render_terminal_blocked(&ranked, &profile, 8, false);
        let ansi = render_terminal_blocked(&ranked, &profile, 8, true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert_eq!(color::strip_ansi(&ansi), plain);
        assert!(plain.contains("blocked by missing proof"), "{plain}");
        assert!(plain.contains("t33 = t21 < t23"), "{plain}");
    }
}

