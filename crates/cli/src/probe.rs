//! `heather probe`: fast, low-memory top-down tactic failure-harvesting &
//! proof-compression harness.
//!
//! For each target `.hthr` file:
//! 1. Loads the file's dependency world ONCE in-process (replaying cached
//!    semantic module images when `--cache` / `--cache-dir` is given) and
//!    optionally loads `solver_push_inv` for tactic-only scope so
//!    `by cs_grind()` can be probed on any file without changing its closure.
//! 2. Walks the file's items once in order at kernel width 1. For every
//!    `theorem` whose body meets `--min-lines`, captures the pre-theorem
//!    world (`Rc<CommittedWorld>` copy-on-write), times the original theorem
//!    against the real kernel (`old_ms`), and then runs speculative probes
//!    with tight wall-clock and tactic-request caps — explicitly dropping
//!    each probe's `Elaborator` and clearing thread-local caches between
//!    probes so RSS stays flat across 100+ probes.
//! 3. Probes top-down: tries the ordered tactic ladder (`refl`, `omega`,
//!    `bv_omega`, `by cs_grind()`) on the whole theorem first; if a rung
//!    closes it, records a compression win (flagging slow regressions
//!    separately) and stops descending. Otherwise descends into proof-typed
//!    sub-blocks (`match`/`induct` arms, record literal/update/named fields,
//!    typed `let`/`have` bindings, and `on` discharges) up to `--max-depth`.
//! 4. Outputs both compression wins and a clustered failure report ranked by
//!    total manual lines blocked, distinguishing perf bugs, solver/tactic
//!    gaps, and concrete counterexamples. Optional `--apply` rewrites only
//!    safe, fast wins after re-verifying the modified file in-process.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::{Duration, Instant};

use heather_cache::Cache;
use heather_cache::module_image::ImageFreshness;
use heather_cli::loader::{self, Module};
use heather_cli::semantic::SemanticSession;
use heather_elab::ElabError;
use heather_elab::gate::{Except, KernelGate};
use heather_elab::{Elaborator, ProbeLimits};
use heather_syntax::{
    Block, Decl, DeclKind, Expr, ExprKind, InstanceBody, Item, Span, Stmt, Ty, TyKind,
    CASES_HYPOTHESIS, INDUCT_CASES, INVERT_HYPOTHESIS, RECORD_REST, SUFFICES,
};

use crate::color;

const DEFAULT_MIN_LINES: usize = 4;
const DEFAULT_MAX_DEPTH: usize = 2;
const DEFAULT_TIMEOUT_MS: u64 = 2_000;
const DEFAULT_MAX_REQUESTS: usize = 5_000;
const DEFAULT_MAX_SLOWDOWN: f64 = 5.0;
const SLOW_FLOOR_MS: f64 = 250.0;
const DEFAULT_APPLY_MIN_SAVED: usize = 3;
const DEFAULT_APPLY_MAX_MS: u64 = 500;
const DEFAULT_MAX_CLUSTERS: usize = 25;
const DEFAULT_SAMPLES: usize = 3;

const USAGE: &str = "usage: heather probe [-L <dir>]... [--cache | --cache-dir <dir>] [--accept-stale-images] [--min-lines <n>] [--max-depth <n>] [--timeout-ms <ms>] [--max-requests <n>] [--max-slowdown <x>] [--ladder <t1,t2,...>] [--only <decl>[,<decl>...]] [--no-extra-tactics] [--json <file>] [--apply] [--apply-min-saved <n>] [--apply-max-ms <ms>] [--max-clusters <n>] [--samples <n>] [-v|--verbose] <file-or-dir>...";

#[derive(Clone, Debug)]
struct TacticSpec {
    /// Short name shown in reports (`refl`, `omega`, `bv_omega`, `by cs_grind()`).
    label: String,
    /// Heather surface expression spliced into the target slot.
    expr_src: String,
    /// Parsed AST of `expr_src`.
    expr: Expr,
    /// Module required in scope for this tactic to be applicable (`None` = built-in).
    required_module: Option<&'static str>,
    /// Whether `required_module` may be auto-loaded as a tactic-only import.
    auto_tactic_import: bool,
}

#[derive(Clone, Debug)]
struct ProbeOpts {
    search: Vec<PathBuf>,
    cache: bool,
    cache_dir: PathBuf,
    freshness: ImageFreshness,
    min_lines: usize,
    max_depth: usize,
    timeout_ms: u64,
    max_requests: usize,
    max_slowdown: f64,
    ladder: Vec<TacticSpec>,
    only: Option<BTreeSet<String>>,
    extra_tactics: bool,
    json_out: Option<PathBuf>,
    apply: bool,
    apply_min_saved: usize,
    apply_max_ms: u64,
    max_clusters: usize,
    samples: usize,
    verbose: bool,
}

fn parse_tactic_expr(src: &str) -> Result<Expr, String> {
    let wrapped = format!("theorem _probe_tactic(): Nat {{ {src} }}");
    let file = heather_syntax::parse_file(&wrapped)
        .map_err(|e| format!("tactic `{src}` does not parse: {}", e.msg))?;
    match file.items.into_iter().next() {
        Some(Item::Decl(d)) => Ok(*d.body.result),
        _ => Err(format!("tactic `{src}` did not parse as an expression")),
    }
}

fn parse_ladder(spec: &str) -> Result<Vec<TacticSpec>, String> {
    let mut out = Vec::new();
    for raw in spec.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let (label, expr_src, required_module, auto_tactic_import) = match raw {
            "refl" => ("refl".to_string(), "refl".to_string(), None, false),
            "trivial" => ("trivial".to_string(), "trivial".to_string(), None, false),
            "decide" => ("decide".to_string(), "decide".to_string(), None, false),
            "omega" => ("omega".to_string(), "omega".to_string(), Some("omega"), false),
            "bv_omega" => ("bv_omega".to_string(), "bv_omega".to_string(), Some("bitvec_omega"), false),
            "cs_grind" | "by cs_grind()" => (
                "by cs_grind()".to_string(),
                "by cs_grind()".to_string(),
                Some("solver_push_inv"),
                true,
            ),
            "grind" | "by grind()" => (
                "by grind()".to_string(),
                "by grind()".to_string(),
                Some("grind"),
                true,
            ),
            "induct_grind" | "by induct_grind()" => (
                "by induct_grind()".to_string(),
                "by induct_grind()".to_string(),
                Some("solver_induct"),
                true,
            ),
            "auto_induct" | "by auto_induct()" => (
                "by auto_induct()".to_string(),
                "by auto_induct()".to_string(),
                Some("solver_induct"),
                true,
            ),
            "simp" | "by simp()" => (
                "by simp()".to_string(),
                "by simp()".to_string(),
                Some("simp"),
                true,
            ),
            "bv_decide" | "by bv_decide()" => (
                "by bv_decide()".to_string(),
                "by bv_decide()".to_string(),
                Some("bv_decide"),
                true,
            ),
            other => (other.to_string(), other.to_string(), None, false),
        };
        let expr = parse_tactic_expr(&expr_src)?;
        out.push(TacticSpec { label, expr_src, expr, required_module, auto_tactic_import });
    }
    if out.is_empty() {
        return Err("--ladder needs at least one tactic".into());
    }
    Ok(out)
}

fn parse_args(args: &[String]) -> Result<(ProbeOpts, Vec<PathBuf>), String> {
    let mut opts = ProbeOpts {
        search: Vec::new(),
        cache: false,
        cache_dir: heather_cache::default_dir(),
        freshness: ImageFreshness::Exact,
        min_lines: DEFAULT_MIN_LINES,
        max_depth: DEFAULT_MAX_DEPTH,
        timeout_ms: DEFAULT_TIMEOUT_MS,
        max_requests: DEFAULT_MAX_REQUESTS,
        max_slowdown: DEFAULT_MAX_SLOWDOWN,
        ladder: parse_ladder("refl,omega,bv_omega,cs_grind")?,
        only: None,
        extra_tactics: true,
        json_out: None,
        apply: false,
        apply_min_saved: DEFAULT_APPLY_MIN_SAVED,
        apply_max_ms: DEFAULT_APPLY_MAX_MS,
        max_clusters: DEFAULT_MAX_CLUSTERS,
        samples: DEFAULT_SAMPLES,
        verbose: false,
    };
    let mut files = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        let next = |i: &mut usize, flag: &str| -> Result<String, String> {
            *i += 1;
            args.get(*i).cloned().ok_or_else(|| format!("{flag} needs a value"))
        };
        match arg {
            "-L" => {
                let p = PathBuf::from(next(&mut i, "-L")?);
                if !opts.search.contains(&p) {
                    opts.search.push(p);
                }
            }
            "--cache" => opts.cache = true,
            "--cache-dir" => {
                opts.cache = true;
                opts.cache_dir = PathBuf::from(next(&mut i, "--cache-dir")?);
            }
            "--accept-stale-images" => opts.freshness = ImageFreshness::AcceptStale,
            "--min-lines" => {
                let v = next(&mut i, "--min-lines")?;
                opts.min_lines = v.parse::<usize>().ok().filter(|&n| n >= 1)
                    .ok_or_else(|| format!("--min-lines needs a positive integer, got `{v}`"))?;
            }
            "--max-depth" => {
                let v = next(&mut i, "--max-depth")?;
                opts.max_depth = v.parse::<usize>()
                    .map_err(|_| format!("--max-depth needs a non-negative integer, got `{v}`"))?;
            }
            "--timeout-ms" => {
                let v = next(&mut i, "--timeout-ms")?;
                opts.timeout_ms = v.parse::<u64>().ok().filter(|&n| n >= 1)
                    .ok_or_else(|| format!("--timeout-ms needs a positive integer, got `{v}`"))?;
            }
            "--max-requests" => {
                let v = next(&mut i, "--max-requests")?;
                opts.max_requests = v.parse::<usize>().ok().filter(|&n| n >= 1)
                    .ok_or_else(|| format!("--max-requests needs a positive integer, got `{v}`"))?;
            }
            "--max-slowdown" => {
                let v = next(&mut i, "--max-slowdown")?;
                opts.max_slowdown = v.parse::<f64>().ok().filter(|&x| x > 0.0 && x.is_finite())
                    .ok_or_else(|| format!("--max-slowdown needs a positive number, got `{v}`"))?;
            }
            "--ladder" => {
                let v = next(&mut i, "--ladder")?;
                opts.ladder = parse_ladder(&v)?;
            }
            "--only" => {
                let v = next(&mut i, "--only")?;
                let set = opts.only.get_or_insert_with(BTreeSet::new);
                for name in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    set.insert(name.to_string());
                }
            }
            "--no-extra-tactics" => opts.extra_tactics = false,
            "--json" => {
                opts.json_out = Some(PathBuf::from(next(&mut i, "--json")?));
            }
            "--apply" => opts.apply = true,
            "--apply-min-saved" => {
                let v = next(&mut i, "--apply-min-saved")?;
                opts.apply_min_saved = v.parse::<usize>()
                    .map_err(|_| format!("--apply-min-saved needs a non-negative integer, got `{v}`"))?;
            }
            "--apply-max-ms" => {
                let v = next(&mut i, "--apply-max-ms")?;
                opts.apply_max_ms = v.parse::<u64>()
                    .map_err(|_| format!("--apply-max-ms needs a non-negative integer, got `{v}`"))?;
            }
            "--max-clusters" => {
                let v = next(&mut i, "--max-clusters")?;
                opts.max_clusters = v.parse::<usize>().ok().filter(|&n| n >= 1)
                    .ok_or_else(|| format!("--max-clusters needs a positive integer, got `{v}`"))?;
            }
            "--samples" => {
                let v = next(&mut i, "--samples")?;
                opts.samples = v.parse::<usize>()
                    .map_err(|_| format!("--samples needs a non-negative integer, got `{v}`"))?;
            }
            "-v" | "--verbose" => opts.verbose = true,
            "-h" | "--help" => return Err(USAGE.into()),
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`\n{USAGE}")),
            _ => files.push(PathBuf::from(arg)),
        }
        i += 1;
    }
    if files.is_empty() {
        return Err(USAGE.into());
    }
    // Match `heather check`: default `-L lib/std -L lib` when present.
    for default in [loader::STDLIB_DIR, "lib"] {
        let p = PathBuf::from(default);
        if p.is_dir() && !opts.search.contains(&p) {
            opts.search.push(p);
        }
    }
    Ok((opts, files))
}

fn expand_inputs(inputs: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    for p in inputs {
        if p.is_dir() {
            let mut entries: Vec<PathBuf> = std::fs::read_dir(p)
                .map_err(|e| format!("cannot read `{}`: {e}", p.display()))?
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "hthr"))
                .collect();
            entries.sort();
            out.extend(entries);
        } else {
            out.push(p.clone());
        }
    }
    if out.is_empty() {
        return Err("no `.hthr` files found in inputs".into());
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Memory telemetry (Linux /proc/self/status)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default)]
struct MemSnapshot {
    rss_kb: Option<u64>,
    hwm_kb: Option<u64>,
}

fn read_mem() -> MemSnapshot {
    let Ok(text) = std::fs::read_to_string("/proc/self/status") else {
        return MemSnapshot::default();
    };
    let mut snap = MemSnapshot::default();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            snap.rss_kb = rest.split_whitespace().next().and_then(|s| s.parse().ok());
        } else if let Some(rest) = line.strip_prefix("VmHWM:") {
            snap.hwm_kb = rest.split_whitespace().next().and_then(|s| s.parse().ok());
        }
    }
    snap
}

fn fmt_mb(kb: Option<u64>) -> String {
    match kb {
        Some(k) => format!("{:.1} MiB", k as f64 / 1024.0),
        None => "n/a".into(),
    }
}

// ---------------------------------------------------------------------------
// Source line helpers & goal-head extraction
// ---------------------------------------------------------------------------

fn line_of(src: &str, offset: usize) -> usize {
    let end = offset.min(src.len());
    src[..end].bytes().filter(|&b| b == b'\n').count() + 1
}

fn span_lines(src: &str, span: Span) -> usize {
    let start = span.start.min(src.len());
    let end = span.end.clamp(start, src.len());
    let slice = src[start..end].trim();
    if slice.is_empty() {
        return 0;
    }
    slice.bytes().filter(|&b| b == b'\n').count() + 1
}

fn expr_head_label(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Dot { name, .. } => format!(".{name}"),
        ExprKind::App { head, .. } => match &head.kind {
            ExprKind::Var(name) => name.clone(),
            ExprKind::OpSymbol { symbol, .. } => format!("({symbol})"),
            ExprKind::TyApp { head, .. } => expr_head_label(head),
            ExprKind::Dot { name, .. } => format!(".{name}"),
            _ => expr_head_label(head),
        },
        ExprKind::TyApp { head, .. } => expr_head_label(head),
        ExprKind::Var(name) => name.clone(),
        ExprKind::OpSymbol { symbol, .. } => format!("({symbol})"),
        ExprKind::Index { .. } => "[]".into(),
        ExprKind::Slice { .. } => "[..]".into(),
        ExprKind::Num(_) | ExprKind::SuffixedNum { .. } => "lit".into(),
        ExprKind::RecordLit { name, .. } => name.clone(),
        ExprKind::RecordUpdate { .. } => "with".into(),
        ExprKind::Match { .. } => "match".into(),
        ExprKind::Lam { .. } => "λ".into(),
        ExprKind::Block(b) => expr_head_label(&b.result),
        _ => "expr".into(),
    }
}

fn ty_goal_head(ty: &Ty) -> String {
    let mut cur = ty;
    let mut quantified = false;
    while let TyKind::Fn { cod, .. } = &cur.kind {
        quantified = true;
        cur = cod;
    }
    let head = match &cur.kind {
        TyKind::Eq(lhs, _) => format!("={}", expr_head_label(lhs)),
        TyKind::Named { name, .. } => name.clone(),
        TyKind::OfExpr(e) => expr_head_label(e),
        TyKind::Squash(inner) => format!("∥{}∥", ty_goal_head(inner)),
        TyKind::Nat => "Nat".into(),
        TyKind::Fin(_) => "Fin".into(),
        TyKind::Vec { .. } => "Vec".into(),
        TyKind::Univ { .. } => "Type".into(),
        _ => "type".into(),
    };
    if quantified && !head.starts_with("∀/") {
        format!("∀/{head}")
    } else {
        head
    }
}

/// Conservative filter to avoid wasting probes on obviously data-typed `let`
/// bindings (like `let n: Nat = ...;` or `let x: u64 = ...;`) inside proofs.
fn is_obvious_data_ty(ty: &Ty) -> bool {
    match &ty.kind {
        TyKind::Nat | TyKind::Fin(_) | TyKind::Vec { .. } => true,
        TyKind::Named { name, .. } => matches!(
            name.as_str(),
            "Bool" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64"
            | "Int" | "Nat" | "Char" | "String" | "List" | "Option" | "Result"
            | "BitVec" | "Unit"
        ),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// AST target extraction & surgical replacement
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum TargetPath {
    /// Replace the entire theorem body `{ ... }` with `{ <tactic> }`.
    WholeBody,
    /// Replace a sub-expression inside the RHS of statement `stmt_idx` in the top-level block.
    TopLetRhs { stmt_idx: usize, steps: Vec<ResultStep> },
    /// Replace a sub-expression inside `on` discharge `on_idx` in the top-level block.
    TopOnExpr { on_idx: usize, steps: Vec<ResultStep> },
    /// Replace a sub-expression inside `body.result` along a deterministic path.
    InResult(Vec<ResultStep>),
}

#[derive(Clone, Copy, Debug)]
enum TargetRoot {
    Result,
    TopLet(usize),
    TopOn(usize),
}

impl TargetRoot {
    fn into_path(self, steps: Vec<ResultStep>) -> TargetPath {
        match self {
            Self::Result => TargetPath::InResult(steps),
            Self::TopLet(stmt_idx) => TargetPath::TopLetRhs { stmt_idx, steps },
            Self::TopOn(on_idx) => TargetPath::TopOnExpr { on_idx, steps },
        }
    }
}

#[derive(Clone, Debug)]
enum ResultStep {
    LamBody,
    BlockResult,
    BlockLetRhs(usize),
    BlockOnExpr(usize),
    MatchArm(usize),
    InductCaseArm(usize),
    RecordLitField(usize),
    RecordUpdateField(usize),
    NamedArg(usize),
    PosArg(usize),
    /// Step into continuation of `cases h; <rest>`, `invert h; <rest>`, or `suffices P by j; <rest>`.
    WrapperCont(usize),
}

#[derive(Clone, Debug)]
struct ProbeTarget {
    /// Human label for the sub-target (`whole`, `let maps_other`, `arm Cons`, `field on_miss`, ...).
    label: String,
    /// Path inside `Decl` for surgical AST replacement.
    path: TargetPath,
    /// Exact byte span in the source file that will be replaced (for line count & `--apply`).
    span: Span,
    /// Whether replacement text should be wrapped in `{ ... }` (true for `WholeBody`).
    wrap_braces: bool,
    /// Number of source lines spanned by the original proof block.
    lines: usize,
    /// Compact goal head for failure clustering.
    goal_head: String,
}

fn respan_expr(expr: &mut Expr, span: Span) {
    expr.span = span;
    match &mut expr.kind {
        ExprKind::App { head, args, named, .. } => {
            respan_expr(head, span);
            for a in args {
                respan_expr(a, span);
            }
            for n in named {
                n.span = span;
                n.name_span = span;
                respan_expr(&mut n.expr, span);
            }
        }
        ExprKind::TyApp { head, .. } => respan_expr(head, span),
        ExprKind::Lam { body, .. } => respan_expr(body, span),
        ExprKind::Dot { recv, args, named, .. } => {
            respan_expr(recv, span);
            if let Some(args) = args {
                for a in args {
                    respan_expr(a, span);
                }
            }
            for n in named {
                n.span = span;
                n.name_span = span;
                respan_expr(&mut n.expr, span);
            }
        }
        ExprKind::Block(b) => {
            b.span = span;
            respan_expr(&mut b.result, span);
        }
        _ => {}
    }
}

fn peel_lams_ref<'a>(mut expr: &'a Expr) -> (&'a Expr, usize) {
    let mut n = 0;
    while let ExprKind::Lam { body, .. } = &expr.kind {
        expr = body;
        n += 1;
    }
    (expr, n)
}

fn get_result_expr<'a>(mut expr: &'a Expr, steps: &[ResultStep]) -> Option<&'a Expr> {
    for step in steps {
        match (step, &expr.kind) {
            (ResultStep::LamBody, ExprKind::Lam { body, .. }) => expr = body,
            (ResultStep::BlockResult, ExprKind::Block(b)) => expr = &b.result,
            (ResultStep::BlockLetRhs(idx), ExprKind::Block(b)) => match b.stmts.get(*idx)? {
                Stmt::Let { expr: rhs, .. } => expr = rhs,
                _ => return None,
            },
            (ResultStep::BlockOnExpr(idx), ExprKind::Block(b)) => {
                expr = &b.ons.get(*idx)?.expr;
            }
            (ResultStep::MatchArm(idx), ExprKind::Match { arms, .. }) => {
                expr = &arms.get(*idx)?.body;
            }
            (ResultStep::InductCaseArm(idx), ExprKind::App { args, .. }) => {
                let m = args.first()?;
                match &m.kind {
                    ExprKind::Match { arms, .. } => expr = &arms.get(*idx)?.body,
                    _ => return None,
                }
            }
            (ResultStep::RecordLitField(idx), ExprKind::RecordLit { fields, .. }) => {
                expr = &fields.get(*idx)?.expr;
            }
            (ResultStep::RecordUpdateField(idx), ExprKind::RecordUpdate { fields, .. }) => {
                expr = &fields.get(*idx)?.expr;
            }
            (ResultStep::NamedArg(idx), ExprKind::App { named, .. }) => {
                expr = &named.get(*idx)?.expr;
            }
            (ResultStep::PosArg(idx), ExprKind::App { args, .. }) => {
                expr = args.get(*idx)?;
            }
            (ResultStep::WrapperCont(arg_idx), ExprKind::App { args, .. }) => {
                expr = args.get(*arg_idx)?;
            }
            _ => return None,
        }
    }
    Some(expr)
}

fn apply_result_steps<'a>(mut expr: &'a mut Expr, steps: &[ResultStep]) -> Option<&'a mut Expr> {
    for step in steps {
        match (step, &mut expr.kind) {
            (ResultStep::LamBody, ExprKind::Lam { body, .. }) => expr = body,
            (ResultStep::BlockResult, ExprKind::Block(b)) => expr = &mut b.result,
            (ResultStep::BlockLetRhs(idx), ExprKind::Block(b)) => match b.stmts.get_mut(*idx)? {
                Stmt::Let { expr: rhs, .. } => expr = rhs,
                _ => return None,
            },
            (ResultStep::BlockOnExpr(idx), ExprKind::Block(b)) => {
                expr = &mut b.ons.get_mut(*idx)?.expr;
            }
            (ResultStep::MatchArm(idx), ExprKind::Match { arms, .. }) => {
                expr = &mut arms.get_mut(*idx)?.body;
            }
            (ResultStep::InductCaseArm(idx), ExprKind::App { args, .. }) => {
                let m = args.get_mut(0)?;
                match &mut m.kind {
                    ExprKind::Match { arms, .. } => expr = &mut arms.get_mut(*idx)?.body,
                    _ => return None,
                }
            }
            (ResultStep::RecordLitField(idx), ExprKind::RecordLit { fields, .. }) => {
                expr = &mut fields.get_mut(*idx)?.expr;
            }
            (ResultStep::RecordUpdateField(idx), ExprKind::RecordUpdate { fields, .. }) => {
                expr = &mut fields.get_mut(*idx)?.expr;
            }
            (ResultStep::NamedArg(idx), ExprKind::App { named, .. }) => {
                expr = &mut named.get_mut(*idx)?.expr;
            }
            (ResultStep::PosArg(idx), ExprKind::App { args, .. }) => {
                expr = args.get_mut(*idx)?;
            }
            (ResultStep::WrapperCont(arg_idx), ExprKind::App { args, .. }) => {
                expr = args.get_mut(*arg_idx)?;
            }
            _ => return None,
        }
    }
    Some(expr)
}

fn build_probed_decl(orig: &Decl, target: &ProbeTarget, tactic: &TacticSpec) -> Option<Decl> {
    let mut decl = orig.clone();
    let mut rep = tactic.expr.clone();
    respan_expr(&mut rep, target.span);
    match &target.path {
        TargetPath::WholeBody => {
            decl.body = Block {
                stmts: Vec::new(),
                result: Box::new(rep),
                ons: Vec::new(),
                span: orig.body.span,
            };
            Some(decl)
        }
        TargetPath::TopLetRhs { stmt_idx, steps } => {
            // Truncate everything AFTER `stmt_idx` so probing a typed `let h: T = ...;`
            // (or any sub-block inside it) never re-runs downstream `by cs_grind()` /
            // body checks! Keeping `stmts[0..=stmt_idx]` with `result = 0 = 0` and
            // body `refl` preserves every earlier local in scope.
            let stmt_idx = *stmt_idx;
            if stmt_idx >= decl.body.stmts.len() {
                return None;
            }
            decl.body.stmts.truncate(stmt_idx + 1);
            let Stmt::Let { expr, .. } = decl.body.stmts.get_mut(stmt_idx)? else { return None };
            *apply_result_steps(expr, steps)? = rep;
            let zero = Expr { kind: ExprKind::Num(heather_syntax::Numeral::from(0u64)), span: target.span };
            decl.result = Ty { kind: TyKind::Eq(Box::new(zero.clone()), Box::new(zero)), span: target.span };
            decl.body.result = Box::new(Expr { kind: ExprKind::Refl, span: target.span });
            decl.body.ons.clear();
            Some(decl)
        }
        TargetPath::TopOnExpr { on_idx, steps } => {
            let on = decl.body.ons.get_mut(*on_idx)?;
            *apply_result_steps(&mut on.expr, steps)? = rep;
            Some(decl)
        }
        TargetPath::InResult(steps) => {
            *apply_result_steps(&mut decl.body.result, steps)? = rep;
            Some(decl)
        }
    }
}

/// Extract direct proof-typed child sub-targets of `parent` inside `decl`.
/// Only returns targets whose byte span is strictly smaller than `parent.span`
/// so recursive descent is guaranteed to shrink and terminate.
fn extract_children(
    decl: &Decl,
    parent: &ProbeTarget,
    src: &str,
    min_lines: usize,
) -> Vec<ProbeTarget> {
    let mut out = Vec::new();
    match &parent.path {
        TargetPath::WholeBody => {
            // 1. Typed `let` / `have` statements in the top-level block.
            for (idx, stmt) in decl.body.stmts.iter().enumerate() {
                if let Stmt::Let { name, ty: Some(ty), expr, .. } = stmt {
                    if is_obvious_data_ty(ty) {
                        continue;
                    }
                    let (inner, peel_lams) = peel_lams_ref(expr);
                    let lines = span_lines(src, inner.span);
                    if lines >= min_lines {
                        out.push(ProbeTarget {
                            label: format!("let {name}"),
                            path: TargetPath::TopLetRhs {
                                stmt_idx: idx,
                                steps: vec![ResultStep::LamBody; peel_lams],
                            },
                            span: inner.span,
                            wrap_braces: false,
                            lines,
                            goal_head: ty_goal_head(ty),
                        });
                    }
                }
            }
            // 2. `on` goal-discharge statements in the top-level block.
            for (idx, on) in decl.body.ons.iter().enumerate() {
                let (inner, peel_lams) = peel_lams_ref(&on.expr);
                let lines = span_lines(src, inner.span);
                if lines >= min_lines {
                    let (label, gh) = match &on.target {
                        heather_syntax::OnTarget::Name(n) => (format!("on ?{n}"), parent.goal_head.clone()),
                        heather_syntax::OnTarget::Stmt(ty) => ("on stmt".to_string(), ty_goal_head(ty)),
                        heather_syntax::OnTarget::Ctor { ctor, .. } => (format!("on {ctor}"), parent.goal_head.clone()),
                    };
                    out.push(ProbeTarget {
                        label,
                        path: TargetPath::TopOnExpr {
                            on_idx: idx,
                            steps: vec![ResultStep::LamBody; peel_lams],
                        },
                        span: inner.span,
                        wrap_braces: false,
                        lines,
                        goal_head: gh,
                    });
                }
            }
            // 3. Descend into `decl.body.result`.
            let mut prefix = Vec::new();
            collect_expr_children(
                &decl.body.result,
                TargetRoot::Result,
                &mut prefix,
                src,
                min_lines,
                &parent.goal_head,
                &mut out,
            );
        }
        TargetPath::TopLetRhs { stmt_idx, steps } => {
            if let Some(Stmt::Let { expr, .. }) = decl.body.stmts.get(*stmt_idx)
                && let Some(cur) = get_result_expr(expr, steps)
            {
                let mut prefix = steps.clone();
                collect_expr_children(
                    cur,
                    TargetRoot::TopLet(*stmt_idx),
                    &mut prefix,
                    src,
                    min_lines,
                    &parent.goal_head,
                    &mut out,
                );
            }
        }
        TargetPath::TopOnExpr { on_idx, steps } => {
            if let Some(on) = decl.body.ons.get(*on_idx)
                && let Some(cur) = get_result_expr(&on.expr, steps)
            {
                let mut prefix = steps.clone();
                collect_expr_children(
                    cur,
                    TargetRoot::TopOn(*on_idx),
                    &mut prefix,
                    src,
                    min_lines,
                    &parent.goal_head,
                    &mut out,
                );
            }
        }
        TargetPath::InResult(steps) => {
            if let Some(cur) = get_result_expr(&decl.body.result, steps) {
                let mut prefix = steps.clone();
                collect_expr_children(
                    cur,
                    TargetRoot::Result,
                    &mut prefix,
                    src,
                    min_lines,
                    &parent.goal_head,
                    &mut out,
                );
            }
        }
    }
    // Enforce strict span containment so we never re-probe the exact same node.
    out.retain(|t| {
        t.span != parent.span
            && t.span.start >= parent.span.start
            && t.span.end <= parent.span.end
    });
    if parent.label != "whole" {
        for child in &mut out {
            child.label = format!("{} > {}", parent.label, child.label);
        }
    }
    out
}

/// Extract one level of proof-typed sub-block targets from a theorem body
/// when the whole theorem did not close.
#[cfg(test)]
fn extract_sub_targets(
    decl: &Decl,
    src: &str,
    min_lines: usize,
    decl_goal_head: &str,
) -> Vec<ProbeTarget> {
    let whole = ProbeTarget {
        label: "whole".into(),
        path: TargetPath::WholeBody,
        span: decl.body.span,
        wrap_braces: true,
        lines: span_lines(src, decl.body.span),
        goal_head: decl_goal_head.to_string(),
    };
    extract_children(decl, &whole, src, min_lines)
}

fn collect_expr_children(
    mut expr: &Expr,
    root: TargetRoot,
    prefix: &mut Vec<ResultStep>,
    src: &str,
    min_lines: usize,
    decl_goal_head: &str,
    out: &mut Vec<ProbeTarget>,
) {
    // Peel leading lambdas and transparent statement wrappers (`cases`, `invert`, `suffices`).
    loop {
        match &expr.kind {
            ExprKind::Lam { body, .. } => {
                prefix.push(ResultStep::LamBody);
                expr = body;
            }
            ExprKind::Block(b) if b.stmts.is_empty() && b.ons.is_empty() => {
                prefix.push(ResultStep::BlockResult);
                expr = &b.result;
            }
            ExprKind::App { head, args, .. } => match &head.kind {
                ExprKind::Var(h) if h.starts_with(CASES_HYPOTHESIS) && args.len() == 2 => {
                    prefix.push(ResultStep::WrapperCont(1));
                    expr = &args[1];
                }
                ExprKind::Var(h) if h.starts_with(INVERT_HYPOTHESIS) && args.len() == 1 => {
                    prefix.push(ResultStep::WrapperCont(0));
                    expr = &args[0];
                }
                ExprKind::Var(h) if h == SUFFICES && args.len() == 3 => {
                    prefix.push(ResultStep::WrapperCont(2));
                    expr = &args[2];
                }
                _ => break,
            },
            _ => break,
        }
    }

    let push_expr_leaf = |target_expr: &Expr, mut path: Vec<ResultStep>, label: String, gh: String, out: &mut Vec<ProbeTarget>| {
        let (inner, peel) = peel_lams_ref(target_expr);
        for _ in 0..peel {
            path.push(ResultStep::LamBody);
        }
        let lines = span_lines(src, inner.span);
        if lines >= min_lines {
            out.push(ProbeTarget {
                label,
                path: root.into_path(path),
                span: inner.span,
                wrap_braces: false,
                lines,
                goal_head: gh,
            });
        }
    };

    match &expr.kind {
        ExprKind::Match { arms, .. } => {
            for (idx, arm) in arms.iter().enumerate() {
                let mut path = prefix.clone();
                path.push(ResultStep::MatchArm(idx));
                let arm_name = if arm.default { "_" } else { arm.ctor.as_str() };
                push_expr_leaf(&arm.body, path, format!("arm {arm_name}"), decl_goal_head.to_string(), out);
            }
        }
        ExprKind::App { head, args, named, .. } => {
            if matches!(&head.kind, ExprKind::Var(h) if h == INDUCT_CASES)
                && let Some(Expr { kind: ExprKind::Match { arms, .. }, .. }) = args.first()
            {
                for (idx, arm) in arms.iter().enumerate() {
                    let mut path = prefix.clone();
                    path.push(ResultStep::InductCaseArm(idx));
                    let arm_name = if arm.default { "_" } else { arm.ctor.as_str() };
                    push_expr_leaf(&arm.body, path, format!("induct {arm_name}"), decl_goal_head.to_string(), out);
                }
                return;
            }
            let head_name = expr_head_label(head);
            if !named.is_empty() {
                // Record / constructor call with named fields: `ScanMaskSpec(on_hit := ..., ...)`
                for (idx, n) in named.iter().enumerate() {
                    let mut path = prefix.clone();
                    path.push(ResultStep::NamedArg(idx));
                    push_expr_leaf(&n.expr, path, format!("field {}", n.name), format!("{head_name}.{}", n.name), out);
                }
                return;
            }
            // Positional proof combinators: `Iff(mp, mpr)`, `And(l, r)`
            if matches!(head_name.as_str(), "Iff" | "And") && args.len() == 2 {
                let names = if head_name == "Iff" { ["mp", "mpr"] } else { ["left", "right"] };
                for (idx, arg) in args.iter().enumerate() {
                    let mut path = prefix.clone();
                    path.push(ResultStep::PosArg(idx));
                    push_expr_leaf(arg, path, format!("{head_name}.{}", names[idx]), format!("{head_name}.{}", names[idx]), out);
                }
                return;
            }
            // Otherwise if `prefix` descended through lambdas/wrappers or we already had lets,
            // offer the result expression itself if it's multi-line and distinct.
            let lines = span_lines(src, expr.span);
            if lines >= min_lines {
                out.push(ProbeTarget {
                    label: "result".into(),
                    path: root.into_path(prefix.clone()),
                    span: expr.span,
                    wrap_braces: false,
                    lines,
                    goal_head: decl_goal_head.to_string(),
                });
            }
        }
        ExprKind::RecordLit { name, fields, .. } => {
            for (idx, f) in fields.iter().enumerate() {
                let mut path = prefix.clone();
                path.push(ResultStep::RecordLitField(idx));
                push_expr_leaf(&f.expr, path, format!("field {}", f.name), format!("{name}.{}", f.name), out);
            }
        }
        ExprKind::RecordUpdate { fields, .. } => {
            for (idx, f) in fields.iter().enumerate() {
                if f.name == RECORD_REST {
                    continue;
                }
                let mut path = prefix.clone();
                path.push(ResultStep::RecordUpdateField(idx));
                push_expr_leaf(&f.expr, path, format!("field {}", f.name), format!("{decl_goal_head}.{}", f.name), out);
            }
        }
        ExprKind::Block(b) => {
            for (idx, stmt) in b.stmts.iter().enumerate() {
                if let Stmt::Let { name, ty: Some(ty), expr: rhs, .. } = stmt {
                    if is_obvious_data_ty(ty) {
                        continue;
                    }
                    let mut path = prefix.clone();
                    path.push(ResultStep::BlockLetRhs(idx));
                    push_expr_leaf(rhs, path, format!("let {name}"), ty_goal_head(ty), out);
                }
            }
            for (idx, on) in b.ons.iter().enumerate() {
                let mut path = prefix.clone();
                path.push(ResultStep::BlockOnExpr(idx));
                push_expr_leaf(&on.expr, path, "on".into(), decl_goal_head.to_string(), out);
            }
            let lines = span_lines(src, b.result.span);
            if lines >= min_lines {
                let mut path = prefix.clone();
                path.push(ResultStep::BlockResult);
                push_expr_leaf(&b.result, path, "result".into(), decl_goal_head.to_string(), out);
            }
        }
        _ => {
            let lines = span_lines(src, expr.span);
            if lines >= min_lines {
                out.push(ProbeTarget {
                    label: "result".into(),
                    path: root.into_path(prefix.clone()),
                    span: expr.span,
                    wrap_braces: false,
                    lines,
                    goal_head: decl_goal_head.to_string(),
                });
            }
        }
    }
}

/// Skip probing a target with the exact same tactic already written there.
fn already_uses_tactic(src: &str, span: Span, tactic: &TacticSpec) -> bool {
    let start = span.start.min(src.len());
    let end = span.end.clamp(start, src.len());
    let text = src[start..end].trim();
    let stripped = text
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .map(str::trim)
        .unwrap_or(text);
    stripped == tactic.expr_src
        || (tactic.expr_src == "omega" && stripped == "omega()")
        || (tactic.expr_src == "bv_omega" && stripped == "bv_omega()")
}

// ---------------------------------------------------------------------------
// Failure classification & clustering
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum FailureCategory {
    PerfBug,
    TacticGap,
    Counterexample,
}

impl FailureCategory {
    fn tag(self) -> &'static str {
        match self {
            Self::PerfBug => "PERF BUG",
            Self::TacticGap => "TACTIC GAP",
            Self::Counterexample => "COUNTEREXAMPLE",
        }
    }

    fn json_name(self) -> &'static str {
        match self {
            Self::PerfBug => "perf_bug",
            Self::TacticGap => "tactic_gap",
            Self::Counterexample => "counterexample",
        }
    }
}

#[derive(Clone, Debug)]
struct RungAttempt {
    tactic: String,
    ms: f64,
    requests: usize,
    timed_out: bool,
    hit_request_cap: bool,
    error_msg: Option<String>,
    is_kernel_error: bool,
    is_unsolved_goals: bool,
    err_outside_target: bool,
}

fn classify_attempt(a: &RungAttempt) -> (FailureCategory, String, String) {
    let msg = a.error_msg.as_deref().unwrap_or("");
    // 1. Perf bugs take top priority so runaway tactics never masquerade as tactic gaps.
    if a.timed_out || msg.contains("exceeded the probe time limit") {
        return (
            FailureCategory::PerfBug,
            format!("{}:timeout", a.tactic),
            first_meaningful_line(msg),
        );
    }
    if a.hit_request_cap || msg.contains("requests without finishing") {
        return (
            FailureCategory::PerfBug,
            format!("{}:request_cap", a.tactic),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("step budget exhausted") {
        return (
            FailureCategory::PerfBug,
            format!("{}:step_budget", a.tactic),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("out of fuel")
        || msg.contains("OutOfFuel")
        || msg.contains("past the host's read budget")
        || msg.contains("conversion budget")
    {
        return (
            FailureCategory::PerfBug,
            format!("{}:fuel_or_budget", a.tactic),
            first_meaningful_line(msg),
        );
    }

    // 2. Counterexamples (confirmed by evaluation vs. possible integer model).
    if let Some(idx) = msg.find("\ncounterexample:") {
        let excerpt = msg[idx + 1..].lines().take(2).collect::<Vec<_>>().join(" | ");
        return (
            FailureCategory::Counterexample,
            format!("{}:counterexample", a.tactic),
            truncate(&excerpt, 140),
        );
    }
    if let Some(idx) = msg.find("\npossible counterexample:") {
        let excerpt = msg[idx + 1..].lines().take(2).collect::<Vec<_>>().join(" | ");
        return (
            FailureCategory::Counterexample,
            format!("{}:possible_counterexample", a.tactic),
            truncate(&excerpt, 140),
        );
    }

    // 3. Solver / tactic gaps.
    if a.err_outside_target {
        return (
            FailureCategory::TacticGap,
            "sub_block:broke_sibling_or_motive".into(),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("`refl` needs both sides") || msg.contains("not definitionally equal") {
        return (
            FailureCategory::TacticGap,
            "refl:not_defeq".into(),
            first_meaningful_line(msg),
        );
    }
    if a.is_kernel_error {
        return (
            FailureCategory::TacticGap,
            format!("{}:kernel_refused", a.tactic),
            first_meaningful_line(msg),
        );
    }
    if a.is_unsolved_goals {
        return (
            FailureCategory::TacticGap,
            format!("{}:unsolved_goals", a.tactic),
            first_meaningful_line(msg),
        );
    }
    if let Some(rest) = after_substring(msg, "push_inv: failed on ") {
        let field = rest.lines().next().unwrap_or("?").trim();
        let first_field = field.split(',').next().unwrap_or(field).trim();
        return (
            FailureCategory::TacticGap,
            format!("push_inv:stuck_on({first_field})"),
            first_meaningful_line(msg),
        );
    }
    if let Some(rest) = after_substring(msg, "blackboard: saturated without closing (") {
        let inner = rest.split(')').next().unwrap_or("?").trim();
        let sub = classify_sub_reason(inner);
        return (
            FailureCategory::TacticGap,
            format!("cs_grind:saturated({sub})"),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("blackboard: saturated without closing") {
        return (
            FailureCategory::TacticGap,
            "cs_grind:saturated".into(),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("blackboard: split depth exhausted") {
        return (
            FailureCategory::TacticGap,
            "cs_grind:split_depth_exhausted".into(),
            first_meaningful_line(msg),
        );
    }
    if let Some(rest) = after_substring(msg, "blackboard (") {
        let solver = rest.split(')').next().unwrap_or("?").trim();
        return (
            FailureCategory::TacticGap,
            format!("cs_grind:branch_unclosed({solver})"),
            first_meaningful_line(msg),
        );
    }
    if let Some(rest) = after_substring(msg, "congruence: ") {
        let sub = classify_sub_reason(rest);
        return (
            FailureCategory::TacticGap,
            format!("congruence:{sub}"),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("may overflow") {
        return (
            FailureCategory::TacticGap,
            "bv_omega:overflow_guard".into(),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("`bv_omega` got stuck:") || msg.contains("`bv_omega`:") {
        let sub = if msg.contains("unspellable") || msg.contains("cannot spell") {
            "unspellable"
        } else if msg.contains("could not prove") {
            "side_obligation"
        } else if msg.contains("requires its lemmas") {
            "missing_import"
        } else {
            "stuck"
        };
        return (
            FailureCategory::TacticGap,
            format!("bv_omega:{sub}"),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("`omega` got stuck:") {
        let sub = if msg.contains("unspellable") || msg.contains("cannot spell") {
            "unspellable"
        } else if msg.contains("not an arithmetic") || msg.contains("unsupported") {
            "non_arithmetic"
        } else {
            "stuck"
        };
        return (
            FailureCategory::TacticGap,
            format!("omega:{sub}"),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("two sides are not in one class") {
        return (
            FailureCategory::TacticGap,
            "grind:not_in_one_class".into(),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("transport:") {
        return (
            FailureCategory::TacticGap,
            "transport:stuck".into(),
            first_meaningful_line(msg),
        );
    }
    if msg.contains("`refl` needs both sides") || msg.contains("not definitionally equal") {
        return (
            FailureCategory::TacticGap,
            "refl:not_defeq".into(),
            first_meaningful_line(msg),
        );
    }
    (
        FailureCategory::TacticGap,
        format!("{}:other", a.tactic),
        first_meaningful_line(msg),
    )
}

fn classify_sub_reason(inner: &str) -> String {
    if inner.contains("congruence:") {
        "congruence".into()
    } else if inner.contains("bv_omega:") || inner.contains("`bv_omega`") {
        "bv_omega".into()
    } else if inner.contains("omega:") || inner.contains("`omega`") {
        "omega".into()
    } else if inner.contains("push_inv:") {
        "push_inv".into()
    } else if inner.contains("apply_local:") {
        "apply_local".into()
    } else if inner.contains("transport:") {
        "transport".into()
    } else if inner.contains("not in one class") {
        "egraph_not_merged".into()
    } else {
        let head = inner.split(':').next().unwrap_or(inner).trim();
        truncate(head, 32)
    }
}

fn after_substring<'a>(haystack: &'a str, needle: &str) -> Option<&'a str> {
    let idx = haystack.find(needle)?;
    Some(&haystack[idx + needle.len()..])
}

fn first_meaningful_line(msg: &str) -> String {
    let line = msg
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or("(no message)");
    truncate(line, 140)
}

fn truncate(s: &str, max_chars: usize) -> String {
    if s.chars().count() <= max_chars {
        s.to_string()
    } else {
        let mut out: String = s.chars().take(max_chars.saturating_sub(1)).collect();
        out.push('…');
        out
    }
}

fn pick_primary_failure(attempts: &[RungAttempt]) -> Option<(FailureCategory, String, String, &RungAttempt)> {
    // 1. Any perf bug wins immediately so timeouts/request-caps are never hidden.
    for a in attempts.iter().rev() {
        let (cat, kind, excerpt) = classify_attempt(a);
        if cat == FailureCategory::PerfBug {
            return Some((cat, kind, excerpt, a));
        }
    }
    // 2. Any confirmed counterexample is super informative.
    for a in attempts.iter().rev() {
        let (cat, kind, excerpt) = classify_attempt(a);
        if cat == FailureCategory::Counterexample && !kind.ends_with("possible_counterexample") {
            return Some((cat, kind, excerpt, a));
        }
    }
    // 3. Otherwise use the strongest (last) rung that ran!
    let last = attempts.last()?;
    let (cat, kind, excerpt) = classify_attempt(last);
    Some((cat, kind, excerpt, last))
}

// ---------------------------------------------------------------------------
// Collected report structures
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct WinRecord {
    file: String,
    decl: String,
    target_label: String,
    line: usize,
    span: Span,
    wrap_braces: bool,
    tactic_label: String,
    tactic_expr: String,
    requires_cs_grind_import: bool,
    old_lines: usize,
    lines_saved: usize,
    old_ms: f64,
    new_ms: f64,
    requests: usize,
    slow_regression: bool,
    slowdown_ratio: f64,
}

#[derive(Clone, Debug)]
struct FailureRecord {
    file: String,
    decl: String,
    target_label: String,
    line: usize,
    lines_blocked: usize,
    goal_head: String,
    category: FailureCategory,
    failure_kind: String,
    tactic: String,
    ms: f64,
    requests: usize,
    excerpt: String,
    tried_summary: String,
}

#[derive(Default)]
struct FileSummary {
    file: String,
    dep_load_ms: f64,
    replayed_items: usize,
    theorems_seen: usize,
    theorems_probed: usize,
    probes_run: usize,
    baseline_errors: usize,
    wins: Vec<WinRecord>,
    failures: Vec<FailureRecord>,
    rss_after_deps: MemSnapshot,
    rss_after_probe: MemSnapshot,
    applied_count: usize,
    applied_lines_saved: usize,
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

pub fn run(args: &[String]) -> ExitCode {
    let stderr_color = color::stderr_enabled();
    let (opts, inputs) = match parse_args(args) {
        Ok(parsed) => parsed,
        Err(msg) => {
            if msg == USAGE {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
            eprintln!("{}: {msg}", color::error_label(stderr_color));
            return ExitCode::from(2);
        }
    };
    let files = match expand_inputs(&inputs) {
        Ok(f) => f,
        Err(msg) => {
            eprintln!("{}: {msg}", color::error_label(stderr_color));
            return ExitCode::from(2);
        }
    };

    let run_start = Instant::now();
    let mem_start = read_mem();
    let mut summaries = Vec::new();
    let mut had_error = false;

    for path in &files {
        match probe_file(path, &opts) {
            Ok(summary) => summaries.push(summary),
            Err(msg) => {
                eprintln!("{}: {}: {msg}", color::error_label(stderr_color), path.display());
                had_error = true;
            }
        }
    }

    let mem_end = read_mem();
    let total_ms = run_start.elapsed().as_secs_f64() * 1e3;
    print_report(&summaries, &opts, total_ms, mem_start, mem_end);

    if let Some(json_path) = &opts.json_out {
        if let Err(msg) = write_json_report(json_path, &summaries, &opts, total_ms, mem_start, mem_end) {
            eprintln!("{}: could not write JSON report: {msg}", color::error_label(stderr_color));
            return ExitCode::from(2);
        }
    }

    if had_error { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

/// Load the dependency closure of `path` (plus any non-cyclic auto-tactic
/// modules) ONCE into an `Elaborator`, returning `(elab, root_module,
/// loaded_extra_tactics, dep_load_ms, verdicts_cache)`.
fn load_file_world(
    path: &Path,
    opts: &ProbeOpts,
) -> Result<(Elaborator, Module, Vec<&'static str>, Option<heather_elab::ModuleDelta>, f64, Option<Arc<Cache>>), String> {
    let dep_start = Instant::now();
    let canonical = path.canonicalize().map_err(|e| format!("cannot read `{}`: {e}", path.display()))?;
    // Probe edits the root in isolation. Its dependencies may contain
    // cycles, but its own component must be separable from them.
    let mut dependencies = loader::load_cyclic_graph(&[path], &opts.search)
        .map_err(|e| e.msg)?.into_components();
    let mut targets = dependencies.pop().ok_or("missing probe target")?;
    if targets.len() != 1 {
        return Err("cannot probe a member of a mutually importing group in isolation".into());
    }
    let root = targets.pop().unwrap();
    let mut loaded_names: BTreeSet<String> = dependencies.iter().flatten().map(|m| m.name.clone()).collect();
    loaded_names.insert(root.name.clone());

    // Optionally load auto-tactic modules (e.g. `solver_push_inv`) as long as
    // their closure does not depend on `root` (avoiding cycles on core stdlib files).
    let mut extra_tactics: Vec<&'static str> = Vec::new();
    if opts.extra_tactics {
        let mut wanted: Vec<&'static str> = Vec::new();
        for t in &opts.ladder {
            if t.auto_tactic_import
                && let Some(m) = t.required_module
                && !wanted.contains(&m)
            {
                wanted.push(m);
            }
        }
        for m in wanted {
            if loaded_names.contains(m) {
                if m != root.name {
                    extra_tactics.push(m);
                }
                continue;
            }
            // Locate `<m>.hthr` via search dirs and check its closure doesn't contain `root`.
            if let Some(extra_path) = find_module_file(m, &opts.search)
                && let Ok(extra_graph) = loader::load_cyclic_graph(&[extra_path.as_path()], &opts.search)
                && extra_graph.graph.modules.iter().all(|em| em.path != canonical)
            {
                for group in extra_graph.into_components() {
                    if group.iter().all(|em| !loaded_names.contains(&em.name)) {
                        loaded_names.extend(group.iter().map(|em| em.name.clone()));
                        dependencies.push(group);
                    }
                }
                extra_tactics.push(m);
            }
        }
    }

    let verdicts = if opts.cache {
        let (store, _) = Cache::open(opts.cache_dir.clone());
        Some(Arc::new(store))
    } else {
        None
    };

    let mut elab = Elaborator::with_prelude().map_err(|e| format!("prelude failed: {e:?}"))?;
    elab.set_kernel_workers(1);
    if let Some(store) = &verdicts {
        elab.set_gate(Arc::clone(store) as Arc<dyn KernelGate>);
    }

    let stdlib_dir = Path::new(loader::STDLIB_DIR).canonicalize().ok();
    let mut semantic = SemanticSession::new(opts.cache.then(|| opts.cache_dir.clone()))
        .with_freshness(opts.freshness);

    // A SemanticSession can only relocate over modules it loaded itself.
    // Once a group is elaborated together, keep the remaining dependencies
    // in that same world instead of restoring an earlier session snapshot.
    let mut in_session = true;
    for group in &dependencies {
        if !in_session || group.len() > 1 {
            in_session = false;
            let specs: Vec<_> = group.iter().map(|m| {
                (m.name.as_str(), m.src.as_str(), m.lint_profile_with(stdlib_dir.as_deref()))
            }).collect();
            elab.elab_cyclic_modules_with_profiles(&specs).map_err(|(i, err)| {
                format!("dependency `{}` failed to check:\n{}", group[i].name, err.render(&group[i].src))
            })?;
            continue;
        }
        let m = &group[0];
        let profile = m.lint_profile_with(stdlib_dir.as_deref());
        let outcome = semantic.check_with_imports(&mut elab, m, profile, None);
        if !outcome.errors.is_empty() {
            let first = outcome.errors[0].render(&m.src);
            return Err(format!("dependency `{}` failed to check:\n{first}", m.name));
        }
    }
    // Try to load a previous cached delta for `root` (when `--cache` is enabled
    // and we didn't have to inject extra out-of-closure tactic modules) so
    // non-probed declarations in `root` can slice-replay instead of re-elaborating.
    let previous_delta = if opts.cache && in_session {
        semantic.load_previous_delta(&elab, &root)
    } else {
        None
    };
    // Release intermediate per-module snapshots held by SemanticSession immediately.
    drop(semantic);
    if let Some(store) = &verdicts {
        let _ = store.save();
    }
    heather_elab::clear_thread_caches();

    let dep_load_ms = dep_start.elapsed().as_secs_f64() * 1e3;
    Ok((elab, root, extra_tactics, previous_delta, dep_load_ms, verdicts))
}

fn find_module_file(name: &str, search: &[PathBuf]) -> Option<PathBuf> {
    let target = format!("{name}.hthr");
    let mut stack: Vec<PathBuf> = search.to_vec();
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let p = entry.path();
            if entry.file_name().to_string_lossy().starts_with('.') {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else if p.file_name().and_then(|n| n.to_str()) == Some(target.as_str()) {
                return Some(p);
            }
        }
    }
    None
}

fn probe_file(path: &Path, opts: &ProbeOpts) -> Result<FileSummary, String> {
    let file_display = path.display().to_string();
    let (mut elab, root, extra_tactics, previous_delta, dep_load_ms, verdicts) = load_file_world(path, opts)?;
    let rss_after_deps = read_mem();

    // Save a clean pre-root world snapshot if `--apply` needs to re-verify the edited file.
    let pre_root_world = opts.apply.then(|| elab.semantic_image());

    let pm = elab
        .begin_probe_module(&root.name, &root.src, &extra_tactics, previous_delta.as_ref())
        .map_err(|e| format!("failed to parse/enter `{}`: {}", root.name, e.render(&root.src)))?;
    drop(previous_delta);

    // Collect the names and last index of candidate theorems (both top-level
    // and inside `instance` blocks) so `Except` forces them through the real
    // kernel during baseline timing and we stop walking after the last candidate.
    let mut probed_names = BTreeSet::new();
    let mut last_candidate_idx: Option<usize> = None;
    let mut total_theorems_in_file = 0usize;
    for (idx, item) in pm.file.items.iter().enumerate() {
        match item {
            Item::Decl(d) if d.kind == DeclKind::Theorem && !d.is_meta => {
                total_theorems_in_file += 1;
                if is_candidate_theorem(d, &pm, idx, &root.src, opts) {
                    probed_names.insert(d.name.clone());
                    last_candidate_idx = Some(idx);
                }
            }
            Item::Instance(inst) => {
                if let InstanceBody::Block(members) = &inst.body {
                    for m in members {
                        if m.kind == DeclKind::Theorem && !m.is_meta {
                            total_theorems_in_file += 1;
                            if is_candidate_instance_member_prescan(m, &root.src, opts) {
                                last_candidate_idx = Some(idx);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(store) = &verdicts {
        elab.set_gate(Arc::new(Except::new(
            Arc::clone(store) as Arc<dyn KernelGate>,
            probed_names,
        )));
    }

    // Determine which ladder rungs are actually applicable in this module's scope.
    let active_ladder: Vec<&TacticSpec> = opts
        .ladder
        .iter()
        .filter(|t| match t.required_module {
            None => true,
            Some(req) => elab.active_scope_imports(req) || elab.active_scope_imports("tactics"),
        })
        .collect();

    let file_has_cs_grind = heather_syntax::leading_imports(&root.src)
        .iter()
        .any(|imp| imp.module == "solver_push_inv" || imp.module == "tactics");

    let mut summary = FileSummary {
        file: file_display.clone(),
        dep_load_ms,
        theorems_seen: total_theorems_in_file,
        rss_after_deps,
        ..Default::default()
    };

    let limits = ProbeLimits {
        timeout: Some(Duration::from_millis(opts.timeout_ms)),
        max_requests: Some(opts.max_requests),
    };

    let stop_after = last_candidate_idx.map(|i| i + 1).unwrap_or(0);
    for idx in 0..stop_after {
        match &pm.file.items[idx] {
            Item::Decl(d) if is_candidate_theorem(d, &pm, idx, &root.src, opts) => {
                let decl = d.clone();
                summary.theorems_probed += 1;
                let decl_goal_head = ty_goal_head(&decl.result);
                let body_lines = span_lines(&root.src, decl.body.span);
                let decl_line = line_of(&root.src, decl.span.start);

                let whole_target = ProbeTarget {
                    label: "whole".into(),
                    path: TargetPath::WholeBody,
                    span: decl.body.span,
                    wrap_braces: true,
                    lines: body_lines,
                    goal_head: decl_goal_head,
                };

                if opts.verbose {
                    eprintln!("probing {}:{decl_line} {} ({body_lines} lines)...", summary.file, decl.name);
                }

                let mut pending_outcomes: Vec<PendingOutcome> = Vec::new();
                probe_node(
                    &|probed_decl, lim| elab.probe_decl_speculative(probed_decl, lim),
                    &decl,
                    whole_target,
                    0,
                    &active_ladder,
                    &root.src,
                    opts,
                    limits,
                    &mut summary.probes_run,
                    &mut pending_outcomes,
                );

                // Only pay for baseline re-elaboration (`old_ms`) when at least one probe
                // won; when all probes failed, slice-replay the original theorem in <1ms!
                let has_win = pending_outcomes.iter().any(|o| matches!(o, PendingOutcome::Win { .. }));
                let (base_res, base_elapsed, base_replayed) = elab.probe_commit_item(&pm, idx, !has_win);
                if base_replayed {
                    summary.replayed_items += 1;
                }
                let old_ms = base_elapsed.as_secs_f64() * 1e3;
                if base_res.is_err() {
                    summary.baseline_errors += 1;
                }

                record_outcomes(
                    &mut summary,
                    &file_display,
                    &decl.name,
                    &root.src,
                    file_has_cs_grind,
                    opts,
                    old_ms,
                    pending_outcomes,
                );
            }
            Item::Instance(inst)
                if matches!(
                    &inst.body,
                    InstanceBody::Block(members)
                        if members.iter().any(|m| is_candidate_instance_member_prescan(m, &root.src, opts))
                ) =>
            {
                let InstanceBody::Block(members) = &inst.body else { unreachable!() };
                if let Ok(mut inst_block) = elab.begin_probe_instance_block(inst) {
                    let prefix = inst_block.prefix().to_string();
                    for member in members {
                        let full_name = format!("{prefix}::{}", member.name);
                        if !is_candidate_instance_member(member, &full_name, &root.src, opts) {
                            let _ = inst_block.commit_member(member);
                            continue;
                        }
                        let expanded = inst_block.expanded_member(member);
                        summary.theorems_probed += 1;
                        let decl_goal_head = ty_goal_head(&expanded.result);
                        let body_lines = span_lines(&root.src, expanded.body.span);
                        let decl_line = line_of(&root.src, expanded.span.start);

                        let whole_target = ProbeTarget {
                            label: "whole".into(),
                            path: TargetPath::WholeBody,
                            span: expanded.body.span,
                            wrap_braces: true,
                            lines: body_lines,
                            goal_head: decl_goal_head,
                        };

                        if opts.verbose {
                            eprintln!("probing {}:{decl_line} {full_name} ({body_lines} lines)...", summary.file);
                        }

                        let mut pending_outcomes: Vec<PendingOutcome> = Vec::new();
                        probe_node(
                            &|probed_decl, lim| inst_block.probe_member_speculative(probed_decl, lim),
                            &expanded,
                            whole_target,
                            0,
                            &active_ladder,
                            &root.src,
                            opts,
                            limits,
                            &mut summary.probes_run,
                            &mut pending_outcomes,
                        );

                        let (base_res, base_elapsed) = inst_block.commit_member(member);
                        let old_ms = base_elapsed.as_secs_f64() * 1e3;
                        if base_res.is_err() {
                            summary.baseline_errors += 1;
                        }

                        record_outcomes(
                            &mut summary,
                            &file_display,
                            &full_name,
                            &root.src,
                            file_has_cs_grind,
                            opts,
                            old_ms,
                            pending_outcomes,
                        );
                    }
                    drop(inst_block);
                    heather_elab::clear_probe_caches();
                }

                // Commit (or slice-replay) the whole instance item on the main world.
                let (res, _, replayed) = elab.probe_commit_item(&pm, idx, true);
                if replayed {
                    summary.replayed_items += 1;
                }
                if res.is_err() {
                    summary.baseline_errors += 1;
                }
            }
            _ => {
                let (res, _, replayed) = elab.probe_commit_item(&pm, idx, true);
                if replayed {
                    summary.replayed_items += 1;
                }
                if res.is_err() {
                    summary.baseline_errors += 1;
                }
            }
        }
    }

    elab.finish_probe_module();
    drop(pm);
    drop(elab);
    heather_elab::clear_thread_caches();
    summary.rss_after_probe = read_mem();

    // Optional `--apply`: splice safe, fast wins, re-verify in-process, then write.
    if opts.apply {
        let mut safe_wins: Vec<&WinRecord> = summary
            .wins
            .iter()
            .filter(|w| {
                !w.slow_regression
                    && w.lines_saved >= opts.apply_min_saved
                    && w.new_ms <= opts.apply_max_ms as f64
            })
            .collect();
        // Prefer outermost (larger) spans first when filtering overlaps, then
        // apply disjoint edits in reverse byte order so earlier offsets stay valid.
        safe_wins.sort_by(|a, b| {
            a.span
                .start
                .cmp(&b.span.start)
                .then_with(|| b.span.end.cmp(&a.span.end))
        });
        let mut non_overlapping: Vec<&WinRecord> = Vec::new();
        let mut prev_end = 0usize;
        for w in safe_wins {
            if w.span.start >= prev_end {
                prev_end = w.span.end;
                non_overlapping.push(w);
            }
        }
        non_overlapping.sort_by(|a, b| b.span.start.cmp(&a.span.start));
        if !non_overlapping.is_empty() {
            let mut updated = root.src.clone();
            let mut needs_cs_import = false;
            let mut saved_total = 0usize;
            for w in &non_overlapping {
                let replacement = if w.wrap_braces {
                    format!("{{ {} }}", w.tactic_expr)
                } else {
                    w.tactic_expr.clone()
                };
                updated.replace_range(w.span.start..w.span.end, &replacement);
                needs_cs_import |= w.requires_cs_grind_import;
                saved_total += w.lines_saved;
            }
            if needs_cs_import {
                updated = insert_tactic_import(&updated, "solver_push_inv");
            }
            // Verify modified file against the exact pre-root world before touching disk!
            if let Some(world) = pre_root_world {
                let mut verify_elab = world.elaborator();
                verify_elab.set_kernel_workers(1);
                let errs = verify_elab.check_module_source(&root.name, &updated);
                drop(verify_elab);
                heather_elab::clear_thread_caches();
                if !errs.is_empty() {
                    return Err(format!(
                        "--apply verification failed ({} error(s)); file not modified:\n{}",
                        errs.len(),
                        errs[0].render(&updated),
                    ));
                }
            }
            std::fs::write(path, &updated)
                .map_err(|e| format!("could not write `{}`: {e}", path.display()))?;
            summary.applied_count = non_overlapping.len();
            summary.applied_lines_saved = saved_total;
        }
    }

    Ok(summary)
}

enum PendingOutcome {
    Win {
        target: ProbeTarget,
        tactic: TacticSpec,
        new_ms: f64,
        requests: usize,
    },
    Fail {
        target: ProbeTarget,
        attempts: Vec<RungAttempt>,
    },
}

/// Top-down recursive probe over a theorem body: stops descending into a node's
/// children the moment a ladder rung closes the node cleanly.
#[allow(clippy::too_many_arguments)]
fn probe_node(
    probe_fn: &dyn Fn(&Decl, ProbeLimits) -> heather_elab::ProbeOutcome,
    decl: &Decl,
    target: ProbeTarget,
    depth: usize,
    active_ladder: &[&TacticSpec],
    src: &str,
    opts: &ProbeOpts,
    limits: ProbeLimits,
    probes_run: &mut usize,
    pending_outcomes: &mut Vec<PendingOutcome>,
) {
    let (win, attempts) = run_ladder(probe_fn, decl, &target, active_ladder, src, limits, probes_run);
    if let Some((tactic, new_ms, requests)) = win {
        pending_outcomes.push(PendingOutcome::Win {
            target,
            tactic,
            new_ms,
            requests,
        });
        return;
    }

    let children = if depth < opts.max_depth {
        extract_children(decl, &target, src, opts.min_lines)
    } else {
        Vec::new()
    };

    if children.is_empty() {
        if !attempts.is_empty() {
            pending_outcomes.push(PendingOutcome::Fail { target, attempts });
        }
        return;
    }

    // Preserve any perf bug at this level even when descending so runaway
    // tactics at an enclosing block are never hidden by leaf failures.
    let had_perf_bug = attempts
        .iter()
        .any(|a| classify_attempt(a).0 == FailureCategory::PerfBug);
    if had_perf_bug {
        pending_outcomes.push(PendingOutcome::Fail { target, attempts });
    }

    for child in children {
        probe_node(
            probe_fn,
            decl,
            child,
            depth + 1,
            active_ladder,
            src,
            opts,
            limits,
            probes_run,
            pending_outcomes,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn record_outcomes(
    summary: &mut FileSummary,
    file_display: &str,
    decl_name: &str,
    src: &str,
    file_has_cs_grind: bool,
    opts: &ProbeOpts,
    old_ms: f64,
    pending_outcomes: Vec<PendingOutcome>,
) {
    for outcome in pending_outcomes {
        match outcome {
            PendingOutcome::Win { target, tactic, new_ms, requests } => {
                let lines_saved = target.lines.saturating_sub(1);
                let slowdown_ratio = if old_ms > 0.1 { new_ms / old_ms } else { new_ms };
                let slow_regression = new_ms > SLOW_FLOOR_MS && new_ms > old_ms * opts.max_slowdown;
                let requires_cs_grind_import =
                    tactic.required_module == Some("solver_push_inv") && !file_has_cs_grind;
                summary.wins.push(WinRecord {
                    file: file_display.to_string(),
                    decl: decl_name.to_string(),
                    target_label: target.label,
                    line: line_of(src, target.span.start),
                    span: target.span,
                    wrap_braces: target.wrap_braces,
                    tactic_label: tactic.label,
                    tactic_expr: tactic.expr_src,
                    requires_cs_grind_import,
                    old_lines: target.lines,
                    lines_saved,
                    old_ms,
                    new_ms,
                    requests,
                    slow_regression,
                    slowdown_ratio,
                });
            }
            PendingOutcome::Fail { target, attempts } => {
                if let Some((category, failure_kind, excerpt, primary)) = pick_primary_failure(&attempts) {
                    let tried_summary = attempts
                        .iter()
                        .map(|a| {
                            if a.requests > 0 {
                                format!("{}({:.0}ms,{}r)", a.tactic, a.ms, a.requests)
                            } else {
                                format!("{}({:.0}ms)", a.tactic, a.ms)
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    summary.failures.push(FailureRecord {
                        file: file_display.to_string(),
                        decl: decl_name.to_string(),
                        target_label: target.label,
                        line: line_of(src, target.span.start),
                        lines_blocked: target.lines,
                        goal_head: target.goal_head,
                        category,
                        failure_kind,
                        tactic: primary.tactic.clone(),
                        ms: primary.ms,
                        requests: primary.requests,
                        excerpt,
                        tried_summary,
                    });
                }
            }
        }
    }
}

fn is_candidate_theorem(
    decl: &Decl,
    pm: &heather_elab::ProbeModule,
    idx: usize,
    src: &str,
    opts: &ProbeOpts,
) -> bool {
    if decl.kind != DeclKind::Theorem || decl.is_meta || pm.in_mutual_group(idx) {
        return false;
    }
    if let Some(only) = &opts.only
        && !only.contains(&decl.name)
    {
        return false;
    }
    span_lines(src, decl.body.span) >= opts.min_lines
}

fn is_candidate_instance_member_prescan(member: &Decl, src: &str, opts: &ProbeOpts) -> bool {
    if member.kind != DeclKind::Theorem || member.is_meta {
        return false;
    }
    if span_lines(src, member.body.span) < opts.min_lines {
        return false;
    }
    if let Some(only) = &opts.only {
        let suffix = format!("::{}", member.name);
        if !only.contains(&member.name) && !only.iter().any(|o| o.ends_with(&suffix)) {
            return false;
        }
    }
    true
}

fn is_candidate_instance_member(member: &Decl, full_name: &str, src: &str, opts: &ProbeOpts) -> bool {
    if member.kind != DeclKind::Theorem || member.is_meta {
        return false;
    }
    if span_lines(src, member.body.span) < opts.min_lines {
        return false;
    }
    if let Some(only) = &opts.only
        && !only.contains(&member.name)
        && !only.contains(full_name)
    {
        return false;
    }
    true
}

fn run_ladder(
    probe_fn: &dyn Fn(&Decl, ProbeLimits) -> heather_elab::ProbeOutcome,
    decl: &Decl,
    target: &ProbeTarget,
    ladder: &[&TacticSpec],
    src: &str,
    limits: ProbeLimits,
    probes_run: &mut usize,
) -> (Option<(TacticSpec, f64, usize)>, Vec<RungAttempt>) {
    let mut attempts = Vec::new();
    for &tactic in ladder {
        if already_uses_tactic(src, target.span, tactic) {
            continue;
        }
        let Some(probed_decl) = build_probed_decl(decl, target, tactic) else {
            continue;
        };
        *probes_run += 1;
        let outcome = probe_fn(&probed_decl, limits);
        let ms = outcome.elapsed.as_secs_f64() * 1e3;
        match outcome.result {
            Ok(()) => {
                return (Some((tactic.clone(), ms, outcome.tactic_requests)), attempts);
            }
            Err(err) => {
                let is_kernel_error = matches!(err, ElabError::Kernel { .. });
                let is_unsolved_goals = matches!(err, ElabError::UnsolvedGoals { .. });
                let err_span = match &err {
                    ElabError::Elab { span, .. }
                    | ElabError::Kernel { span, .. }
                    | ElabError::Resolution { span, .. }
                    | ElabError::ArgSlotEscape { span } => Some(*span),
                    ElabError::UnsolvedGoals { goals, .. } => goals.first().map(|g| g.span),
                    ElabError::Parse(p) => Some(p.span),
                };
                // On a sub-block probe (not `WholeBody`), if the error points strictly
                // outside `target.span` (e.g., removing a recursive call in one arm broke
                // motive generalization in a sibling arm), flag it rather than misattributing.
                let err_outside_target = !matches!(target.path, TargetPath::WholeBody)
                    && err_span.is_some_and(|es| {
                        es.start != es.end
                            && (es.end <= target.span.start || es.start >= target.span.end)
                            && es != decl.span
                    });
                let error_msg = match &err {
                    ElabError::Elab { msg, .. } => msg.clone(),
                    _ => err.render(src),
                };
                attempts.push(RungAttempt {
                    tactic: tactic.label.clone(),
                    ms,
                    requests: outcome.tactic_requests,
                    timed_out: outcome.timed_out,
                    hit_request_cap: outcome.hit_request_cap,
                    error_msg: Some(error_msg),
                    is_kernel_error,
                    is_unsolved_goals,
                    err_outside_target,
                });
            }
        }
    }
    (None, attempts)
}

fn insert_tactic_import(src: &str, module: &str) -> String {
    let line = format!("import {module} for tactics;\n");
    let imports = heather_syntax::leading_imports(src);
    if let Some(last) = imports.last() {
        let mut pos = last.span.end.min(src.len());
        if let Some(nl) = src[pos..].find('\n') {
            pos += nl + 1;
        }
        let mut out = String::with_capacity(src.len() + line.len());
        out.push_str(&src[..pos]);
        out.push_str(&line);
        out.push_str(&src[pos..]);
        out
    } else {
        format!("{line}{src}")
    }
}

// ---------------------------------------------------------------------------
// Reporting (human terminal + JSON)
// ---------------------------------------------------------------------------

struct Cluster<'a> {
    category: FailureCategory,
    failure_kind: String,
    goal_head: String,
    blocked_lines: usize,
    items: Vec<&'a FailureRecord>,
}

fn build_clusters(summaries: &[FileSummary]) -> Vec<Cluster<'_>> {
    let mut map: BTreeMap<(FailureCategory, String, String), Vec<&FailureRecord>> = BTreeMap::new();
    for s in summaries {
        for f in &s.failures {
            map.entry((f.category, f.failure_kind.clone(), f.goal_head.clone()))
                .or_default()
                .push(f);
        }
    }
    let mut clusters: Vec<Cluster<'_>> = map
        .into_iter()
        .map(|((category, failure_kind, goal_head), mut items)| {
            items.sort_by(|a, b| b.lines_blocked.cmp(&a.lines_blocked));
            let blocked_lines = items.iter().map(|i| i.lines_blocked).sum();
            Cluster { category, failure_kind, goal_head, blocked_lines, items }
        })
        .collect();
    clusters.sort_by(|a, b| {
        b.blocked_lines
            .cmp(&a.blocked_lines)
            .then_with(|| b.items.len().cmp(&a.items.len()))
            .then_with(|| a.category.cmp(&b.category))
    });
    clusters
}

fn print_report(
    summaries: &[FileSummary],
    opts: &ProbeOpts,
    total_ms: f64,
    mem_start: MemSnapshot,
    mem_end: MemSnapshot,
) {
    let total_theorems: usize = summaries.iter().map(|s| s.theorems_seen).sum();
    let total_probed: usize = summaries.iter().map(|s| s.theorems_probed).sum();
    let total_probes: usize = summaries.iter().map(|s| s.probes_run).sum();
    let total_dep_ms: f64 = summaries.iter().map(|s| s.dep_load_ms).sum();
    let ladder_str = opts.ladder.iter().map(|t| t.label.as_str()).collect::<Vec<_>>().join(" -> ");

    println!("=== heather probe report ===");
    println!(
        "files: {} | theorems: {} ({} probed, >= {} lines, depth <= {}) | probes: {}",
        summaries.len(),
        total_theorems,
        total_probed,
        opts.min_lines,
        opts.max_depth,
        total_probes,
    );
    println!(
        "ladder: {ladder_str} | caps: {}ms / {} reqs | time: {:.1}ms (deps {:.1}ms)",
        opts.timeout_ms,
        opts.max_requests,
        total_ms,
        total_dep_ms,
    );
    println!(
        "memory: start {} | end {} | peak {}",
        fmt_mb(mem_start.rss_kb),
        fmt_mb(mem_end.rss_kb),
        fmt_mb(mem_end.hwm_kb),
    );
    for s in summaries {
        let base_note = if s.baseline_errors > 0 {
            format!(", {} baseline err(s)", s.baseline_errors)
        } else {
            String::new()
        };
        let apply_note = if s.applied_count > 0 {
            format!(", applied {} (-{} lines)", s.applied_count, s.applied_lines_saved)
        } else {
            String::new()
        };
        let replay_note = if s.replayed_items > 0 {
            format!(", {} replayed", s.replayed_items)
        } else {
            String::new()
        };
        println!(
            "  {} : deps {:.0}ms, {} probed, {} probes{}, rss {} -> {}{}{}",
            s.file,
            s.dep_load_ms,
            s.theorems_probed,
            s.probes_run,
            replay_note,
            fmt_mb(s.rss_after_deps.rss_kb),
            fmt_mb(s.rss_after_probe.rss_kb),
            base_note,
            apply_note,
        );
    }

    let mut fast_wins: Vec<&WinRecord> = Vec::new();
    let mut slow_wins: Vec<&WinRecord> = Vec::new();
    for s in summaries {
        for w in &s.wins {
            if w.slow_regression {
                slow_wins.push(w);
            } else {
                fast_wins.push(w);
            }
        }
    }
    fast_wins.sort_by(|a, b| b.lines_saved.cmp(&a.lines_saved).then_with(|| a.new_ms.total_cmp(&b.new_ms)));
    slow_wins.sort_by(|a, b| b.new_ms.total_cmp(&a.new_ms));

    let total_saved: usize = fast_wins.iter().map(|w| w.lines_saved).sum();
    println!("\n--- Compression Wins (fast): {} wins, {} lines saveable ---", fast_wins.len(), total_saved);
    if fast_wins.is_empty() {
        println!("  (none)");
    } else {
        for w in &fast_wins {
            let loc = if w.target_label == "whole" {
                w.decl.clone()
            } else {
                format!("{} [{}]", w.decl, w.target_label)
            };
            let req_note = if w.requests > 0 { format!(", {} reqs", w.requests) } else { String::new() };
            println!(
                "  -{:<3} lines | {}:{} | {} | {} | {:.1}ms -> {:.1}ms{}",
                w.lines_saved, w.file, w.line, loc, w.tactic_label, w.old_ms, w.new_ms, req_note
            );
        }
    }

    if !slow_wins.is_empty() {
        println!(
            "\n--- Slow Regressions (closed, but >{:.1}x slower & >{:.0}ms): {} ---",
            opts.max_slowdown,
            SLOW_FLOOR_MS,
            slow_wins.len(),
        );
        for w in &slow_wins {
            let loc = if w.target_label == "whole" {
                w.decl.clone()
            } else {
                format!("{} [{}]", w.decl, w.target_label)
            };
            println!(
                "  [PERF] -{:<3} lines | {}:{} | {} | {} | {:.1}ms -> {:.1}ms ({:.1}x, {} reqs)",
                w.lines_saved, w.file, w.line, loc, w.tactic_label, w.old_ms, w.new_ms, w.slowdown_ratio, w.requests
            );
        }
    }

    let clusters = build_clusters(summaries);
    let perf_count: usize = clusters.iter().filter(|c| c.category == FailureCategory::PerfBug).map(|c| c.items.len()).sum();
    let gap_count: usize = clusters.iter().filter(|c| c.category == FailureCategory::TacticGap).map(|c| c.items.len()).sum();
    let cex_count: usize = clusters.iter().filter(|c| c.category == FailureCategory::Counterexample).map(|c| c.items.len()).sum();
    let total_blocked: usize = clusters.iter().map(|c| c.blocked_lines).sum();

    println!(
        "\n--- Clustered Failures (ranked by manual lines blocked): {} clusters, {} targets, {} lines blocked ---",
        clusters.len(),
        perf_count + gap_count + cex_count,
        total_blocked,
    );
    println!(
        "  breakdown: {} perf bug(s), {} solver/tactic gap(s), {} counterexample(s)",
        perf_count, gap_count, cex_count,
    );
    if clusters.is_empty() {
        println!("  (none)");
    } else {
        for (rank, c) in clusters.iter().take(opts.max_clusters).enumerate() {
            let max_ms = c.items.iter().map(|i| i.ms).fold(0.0_f64, f64::max);
            let max_reqs = c.items.iter().map(|i| i.requests).max().unwrap_or(0);
            println!(
                "\n  #{:<2} [{}] ({}, goal={}) — {} lines blocked across {} site(s) (max {:.0}ms, {} reqs)",
                rank + 1,
                c.category.tag(),
                c.failure_kind,
                c.goal_head,
                c.blocked_lines,
                c.items.len(),
                max_ms,
                max_reqs,
            );
            for item in c.items.iter().take(opts.samples) {
                let loc = if item.target_label == "whole" {
                    item.decl.clone()
                } else {
                    format!("{} [{}]", item.decl, item.target_label)
                };
                println!(
                    "      {}:{} {} ({} lines, {:.0}ms, {} reqs) [{}]",
                    item.file, item.line, loc, item.lines_blocked, item.ms, item.requests, item.tried_summary
                );
                println!("        -> {}", item.excerpt);
            }
            if c.items.len() > opts.samples {
                println!("      ... +{} more site(s)", c.items.len() - opts.samples);
            }
        }
        if clusters.len() > opts.max_clusters {
            println!("\n  ... {} more clusters omitted (pass --max-clusters to widen)", clusters.len() - opts.max_clusters);
        }
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn write_json_report(
    path: &Path,
    summaries: &[FileSummary],
    opts: &ProbeOpts,
    total_ms: f64,
    mem_start: MemSnapshot,
    mem_end: MemSnapshot,
) -> Result<(), String> {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"total_ms\": {:.2},\n", total_ms));
    out.push_str(&format!("  \"timeout_ms\": {},\n", opts.timeout_ms));
    out.push_str(&format!("  \"max_requests\": {},\n", opts.max_requests));
    out.push_str(&format!("  \"min_lines\": {},\n", opts.min_lines));
    out.push_str(&format!("  \"max_depth\": {},\n", opts.max_depth));
    out.push_str(&format!("  \"rss_start_kb\": {},\n", mem_start.rss_kb.unwrap_or(0)));
    out.push_str(&format!("  \"rss_end_kb\": {},\n", mem_end.rss_kb.unwrap_or(0)));
    out.push_str(&format!("  \"rss_peak_kb\": {},\n", mem_end.hwm_kb.unwrap_or(0)));

    // Wins
    out.push_str("  \"wins\": [\n");
    let all_wins: Vec<&WinRecord> = summaries.iter().flat_map(|s| s.wins.iter()).collect();
    for (i, w) in all_wins.iter().enumerate() {
        let comma = if i + 1 < all_wins.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"file\": {}, \"decl\": {}, \"target\": {}, \"line\": {}, \"tactic\": {}, \"old_lines\": {}, \"lines_saved\": {}, \"old_ms\": {:.2}, \"new_ms\": {:.2}, \"requests\": {}, \"slow_regression\": {}}}{}\n",
            json_escape(&w.file),
            json_escape(&w.decl),
            json_escape(&w.target_label),
            w.line,
            json_escape(&w.tactic_label),
            w.old_lines,
            w.lines_saved,
            w.old_ms,
            w.new_ms,
            w.requests,
            w.slow_regression,
            comma,
        ));
    }
    out.push_str("  ],\n");

    // Clusters
    let clusters = build_clusters(summaries);
    out.push_str("  \"clusters\": [\n");
    for (i, c) in clusters.iter().enumerate() {
        let comma = if i + 1 < clusters.len() { "," } else { "" };
        out.push_str(&format!(
            "    {{\"category\": {}, \"failure_kind\": {}, \"goal_head\": {}, \"blocked_lines\": {}, \"count\": {}, \"sites\": [",
            json_escape(c.category.json_name()),
            json_escape(&c.failure_kind),
            json_escape(&c.goal_head),
            c.blocked_lines,
            c.items.len(),
        ));
        for (j, item) in c.items.iter().enumerate() {
            let scomma = if j + 1 < c.items.len() { ", " } else { "" };
            out.push_str(&format!(
                "{{\"file\": {}, \"decl\": {}, \"target\": {}, \"line\": {}, \"lines\": {}, \"tactic\": {}, \"ms\": {:.2}, \"requests\": {}, \"excerpt\": {}}}{}",
                json_escape(&item.file),
                json_escape(&item.decl),
                json_escape(&item.target_label),
                item.line,
                item.lines_blocked,
                json_escape(&item.tactic),
                item.ms,
                item.requests,
                json_escape(&item.excerpt),
                scomma,
            ));
        }
        out.push_str(&format!("]}}{}\n", comma));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");

    if path == Path::new("-") {
        print!("{out}");
    } else {
        std::fs::write(path, out).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classify_perf_and_gaps_and_counterexamples() {
        let timeout = RungAttempt {
            tactic: "by cs_grind()".into(),
            ms: 2005.0,
            requests: 412,
            timed_out: true,
            hit_request_cap: false,
            error_msg: Some("the tactic exceeded the probe time limit after 412 requests".into()),
            is_kernel_error: false,
            is_unsolved_goals: false,
            err_outside_target: false,
        };
        assert_eq!(classify_attempt(&timeout).0, FailureCategory::PerfBug);
        assert_eq!(classify_attempt(&timeout).1, "by cs_grind():timeout");

        let push_inv = RungAttempt {
            tactic: "by cs_grind()".into(),
            ms: 40.0,
            requests: 120,
            timed_out: false,
            hit_request_cap: false,
            error_msg: Some("the tactic failed: push_inv: failed on no_dup, len_eq".into()),
            is_kernel_error: false,
            is_unsolved_goals: false,
            err_outside_target: false,
        };
        assert_eq!(classify_attempt(&push_inv).0, FailureCategory::TacticGap);
        assert_eq!(classify_attempt(&push_inv).1, "push_inv:stuck_on(no_dup)");

        let cex = RungAttempt {
            tactic: "omega".into(),
            ms: 12.0,
            requests: 0,
            timed_out: false,
            hit_request_cap: false,
            error_msg: Some("`omega` got stuck: no contradiction\ncounterexample: x = 0, y = 1\n  goal is false".into()),
            is_kernel_error: false,
            is_unsolved_goals: false,
            err_outside_target: false,
        };
        assert_eq!(classify_attempt(&cex).0, FailureCategory::Counterexample);
        assert_eq!(classify_attempt(&cex).1, "omega:counterexample");
    }

    #[test]
    fn sub_target_extraction_skips_data_lets_and_finds_proof_arms() {
        let src = r#"
theorem demo(xs: List<Nat>, n: Nat): xs.len() = n {
    let k: Nat =
        n + 1 + 2
        + 3 + 4;
    let h: (n = n) = {
        let a = n;
        let b = a;
        let c = b;
        refl
    };
    match xs {
        Nil => {
            let x = 0;
            let y = 1;
            let z = 2;
            refl
        },
        Cons(_, t) => refl,
    }
}
"#;
        let file = heather_syntax::parse_file(src).unwrap();
        let Item::Decl(decl) = &file.items[0] else { panic!("expected decl") };
        let gh = ty_goal_head(&decl.result);
        assert_eq!(gh, "=.len");
        let subs = extract_sub_targets(decl, src, 4, &gh);
        let labels: Vec<&str> = subs.iter().map(|s| s.label.as_str()).collect();
        assert_eq!(labels, vec!["let h", "arm Nil"]);
    }
}
