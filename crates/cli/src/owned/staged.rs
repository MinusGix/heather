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

use crate::native::{emission, labels, lowered::{bv_literal, Reader}, verified};

/// Items between the literal's cuts at most, so the label table's pass is
/// a stretch at a time (as `compile-x86` cuts it).
const STRETCH: usize = 32;

/// Seq parts a routine's body is stated in, at most this many
/// instructions each: past it, a part is its own statement.
pub(super) const PART: usize = 16;

/// Beyond this many instructions, stage placement separately from replay.
/// Heather can also request sharing for a shorter word patch.
pub(super) const REPLAY_LIMIT: usize = 96;

/// What the probe read of each routine's emission: its items (name, item
/// literal) and their lengths, its placement's rest's length after it, and
/// the label counter after it.
pub(super) struct Emit { pub items: Vec<(u64, String)>, pub lens: Vec<u64>, pub rest: usize, pub names: u64 }

/// A body as a tree, its nodes' literals built from their children's.
pub(super) enum Bd {
    Leaf(Vec<String>),
    Seq(Box<Bd>, Box<Bd>),
    Branch(u64, Box<Bd>, Box<Bd>),
    Loop { inputs: String, parameters: String, inner: Box<Bd>, outputs: String },
    /// A call, a system call, an exit or a pass's leaf: its literal.
    Other(String),
}

impl Bd {
    fn literal(&self) -> String {
        match self {
            Bd::Leaf(is) => format!("bytes_level::Leaf([{}])", is.join(", ")),
            Bd::Seq(a, b) => format!("bytes_level::Seq({}, {})", a.literal(), b.literal()),
            Bd::Branch(c, a, b) => format!("bytes_level::Branch({c}, {}, {})", a.literal(), b.literal()),
            Bd::Loop { inputs, parameters, inner, outputs } => format!("bytes_level::Loop({inputs}, {parameters}, {}, {outputs})", inner.literal()),
            Bd::Other(text) => text.clone(),
        }
    }
}

/// A state the probe spelled (`Emitted::spelled`): items from the routine's
/// start, the file's literal, the placement's rest's length, the counter.
#[derive(Clone)]
pub(super) struct St { pub items: usize, pub file: String, pub rest: usize, pub names: u64 }

/// How a part is stated (`Body::staged`), with the state and the frame
/// map each part leaves.
pub(super) enum Stage {
    /// One `refl`; the state after and its frame.
    Whole(St, String),
    Seq(Box<Stage>, Box<Stage>),
    /// A leaf's first `k` instructions (the state after them and its frame),
    /// then the rest.
    Chunk(usize, St, String, Box<Stage>),
    /// A branch's arms, then the state after the join and its frame.
    Branch(Box<Stage>, Box<Stage>, St, String),
    /// A loop's pass (stated at the pass's ends), then the state after the
    /// loop and its frame.
    Loop(Box<Stage>, St, String),
    /// A branch where a pass ends: its arms, the second's state the
    /// branch's (no join).
    PassBranch(Box<Stage>, Box<Stage>),
}

/// A long routine's parts: its saves, slots, spare id and short labels, its
/// body with its answer, and the parts.
/// `scope`: the routine's scope a node at a time (the probe's `oc_scope`),
/// empty where the probe gave none.
pub(super) struct Parts { pub saves: u64, pub slots: u64, pub spare: u64, pub short: Vec<u64>, pub whole: Bd, pub stage: Stage, pub scope: Vec<u64> }

/// Chunked replay data for a long `Leaf` (> 16 instructions), aligned with
/// `Gen::list`'s `PART = 16` splits.
pub(super) struct LeafChunksData {
    pub chunks: Vec<(Vec<String>, String)>,
    pub final_ys: Vec<String>,
}

/// Untrusted loop-header witnesses, in the order spelled by oc_replay_tree_res.
/// Discovery and each pass over the loop get separate conversion budgets.
pub(super) struct HeaderRounds {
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
pub(super) enum ReplayTree {
    Leaf { end_pos: u64 },
    LeafChunks { end_pos: u64, data: LeafChunksData },
    Seq { first: Box<ReplayTree>, mid_pos: u64, mid_known: String, rest: Box<ReplayTree> },
    Branch { cond: u64, yes: Box<ReplayTree>, no: Box<ReplayTree> },
    BranchShaped { cond: u64, yes_pos: u64, yes_known: String, yes: Box<ReplayTree>, no_pos: u64, no_known: String, no: Box<ReplayTree> },
    Loop { header: Box<HeaderRounds>, inner: Box<ReplayTree> },
}

/// One routine's optimizer plan (`RoutinePlan`), kept structured so staged
/// certificates can hoist its `live` view table and chain its `leaves`
/// suffixes instead of repeating `({plan}).leaves.drop(pos)` or writing one
/// flat list literal.
#[derive(Clone)]
pub(super) struct RoutinePlanLit {
    pub live: String,
    pub leaves: Vec<String>,
}

impl RoutinePlanLit {
    pub(super) fn literal(&self) -> String {
        format!("RoutinePlan({}, [{}])", self.live, self.leaves.join(", "))
    }
}

pub(super) fn format_plans(plans: &[RoutinePlanLit]) -> String {
    plans.iter().map(RoutinePlanLit::literal).collect::<Vec<_>>().join(", ")
}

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
    pub inputs: Vec<Option<(String, Bd, String)>>,
    pub preps: Vec<Option<(String, Bd, String)>>,
    pub mids: Vec<Option<(String, Bd, String)>>,
    pub post1s: Vec<Option<(String, Bd, String)>>,
    pub post2s: Vec<Option<(String, Bd, String)>>,
    pub post2_starts: Vec<u64>,
    pub post_chains: Vec<Vec<(String, Bd, String)>>,
    pub replay_steps: Vec<Option<ReplayTree>>,
    pub emits: Vec<Emit>,
    pub parts: Vec<Option<Parts>>,
    pub cyclic: Option<Cyclic>,
    pub places: Vec<String>,
    pub plans: Vec<RoutinePlanLit>,
    pub callees: Vec<Vec<u64>>,
    pub frames: Vec<u64>,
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
                prev.get(g as usize).copied().unwrap_or(0) + 24 + 8 * extra
            })
            .max().unwrap_or(0);
        frames[f] + stop
    }).collect()
}

// ---------------------------------------------------------------------------
// Reading the probe

/// A counted list of typed ids (`typed_spelled`).
fn typed(r: &mut Reader<'_>) -> Result<String, String> {
    let count = r.next()?;
    let mut out = Vec::new();
    for _ in 0..count {
        let id = r.next()?;
        out.push(format!("Typed({id}, {})", match r.next()? { 0 => "WordKind", 1 => "RefKind", _ => return Err(bad("routines")) }));
    }
    Ok(format!("[{}]", out.join(", ")))
}

fn instr(r: &mut Reader<'_>) -> Result<String, String> {
    let mut fields = |n: usize| -> Result<String, String> { Ok(join(&(0..n).map(|_| r.next()).collect::<Result<Vec<_>, _>>()?)) };
    Ok(match fields(1)?.parse::<u64>().map_err(|_| bad("routines"))? {
        0 => return Ok(format!("bytes_level::Compute({})", r.next_node()?)),
        1 => format!("bytes_level::Load({})", fields(4)?),
        2 => format!("bytes_level::Store({})", fields(4)?),
        3 => format!("bytes_level::LoadRef({})", fields(2)?),
        4 => format!("bytes_level::StoreRef({})", fields(2)?),
        5 => format!("bytes_level::Offset({})", fields(3)?),
        6 => format!("bytes_level::Copy({})", fields(3)?),
        7 => format!("bytes_level::Alloc({})", fields(3)?),
        _ => return Err(bad("routines")),
    })
}

trait NodeReader { fn next_node(&mut self) -> Result<String, String>; }
impl NodeReader for Reader<'_> {
    /// The node as the CLI's reader spells it, its constructor (and an
    /// operation's) qualified: the certificate imports modules that share
    /// their names.
    fn next_node(&mut self) -> Result<String, String> {
        let node = self.node()?;
        Ok(match node.strip_prefix("Apply(") {
            Some(rest) => format!("function_ir::Apply(function_ir_operation::{rest}"),
            None => format!("function_ir::{node}"),
        })
    }
}

/// A body (`Body::spelled`).
fn body(r: &mut Reader<'_>) -> Result<Bd, String> {
    Ok(match r.next()? {
        0 => {
            let count = r.next()? as usize;
            Bd::Leaf((0..count).map(|_| instr(r)).collect::<Result<Vec<_>, _>>()?)
        }
        1 => {
            let first = body(r)?;
            Bd::Seq(Box::new(first), Box::new(body(r)?))
        }
        2 => {
            let condition = r.next()?;
            let yes = body(r)?;
            Bd::Branch(condition, Box::new(yes), Box::new(body(r)?))
        }
        3 => {
            let callee = r.next()?;
            let arguments = typed(r)?;
            Bd::Other(format!("bytes_level::Call({callee}, {arguments}, {})", typed(r)?))
        }
        4 => {
            let inputs = typed(r)?;
            let parameters = typed(r)?;
            let inner = Box::new(body(r)?);
            Bd::Loop { inputs, parameters, inner, outputs: typed(r)? }
        }
        5 => {
            let call = match r.next()? { 0 => "Read", 1 => "Write", _ => return Err(bad("routines")) };
            let fields = (0..4).map(|_| r.next()).collect::<Result<Vec<_>, _>>()?;
            Bd::Other(format!("bytes_level::Sys(bytes_level::{call}({}))", join(&fields)))
        }
        6 => Bd::Other(format!("bytes_level::Exit({})", r.next()?)),
        7 => Bd::Other(format!("bytes_level::Again({})", typed(r)?)),
        8 => Bd::Other(format!("bytes_level::Leave({})", typed(r)?)),
        _ => return Err(bad("routines")),
    })
}

/// One `Routine::spelled`, shared by the optimized output and the
/// optional input to replay.
fn routine(numbers: &[u64]) -> Result<(String, Bd, String), String> {
    let mut r = Reader { numbers, at: 0 };
    let parameters = typed(&mut r)?;
    let b = body(&mut r)?;
    let results = typed(&mut r)?;
    if r.at != numbers.len() { return Err(bad("routines")); }
    Ok((parameters, b, results))
}

pub(super) fn routines(numbers: &[u64]) -> Result<Vec<RoutineLit>, String> {
    read_lists(numbers, "routines", |ns| {
        let (params, b, results) = routine(ns)?;
        // The first counted list read by routine is the parameters.
        Ok(RoutineLit { params, body: b.literal(), results, arity: ns[0] })
    })
}

pub(super) fn replay_inputs(numbers: &[u64], count: usize) -> Result<Vec<Option<(String, Bd, String)>>, String> {
    let inputs = read_lists(numbers, "replay inputs", |ns| {
        if ns.is_empty() { Ok(None) } else { routine(ns).map(Some) }
    })?;
    if inputs.len() != count { return Err(bad("replay inputs")); }
    Ok(inputs)
}

pub(super) fn post_chains(numbers: &[u64], count: usize) -> Result<Vec<Vec<(String, Bd, String)>>, String> {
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

pub(super) fn replay_steps(numbers: &[u64], count: usize) -> Result<Vec<Option<ReplayTree>>, String> {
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

/// Counted lists, one after another.
fn read_lists<T>(numbers: &[u64], what: &str, read: impl Fn(&[u64]) -> Result<T, String>) -> Result<Vec<T>, String> {
    let mut out = Vec::new();
    let mut at = numbers;
    while let [len, tail @ ..] = at {
        let len = *len as usize;
        out.push(read(tail.get(..len).ok_or_else(|| bad(what))?)?);
        at = &tail[len..];
    }
    Ok(out)
}

pub(super) fn lists(numbers: &[u64]) -> Result<Vec<Vec<u64>>, String> {
    read_lists(numbers, "guards", |ns| Ok(ns.to_vec()))
}

/// A file (`File::spelled`): sixteen slots, each 0 for none or 1, the id and
/// the kind; then the known facts, counted.
fn file(r: &mut Reader<'_>) -> Result<String, String> {
    let mut slots = Vec::new();
    for _ in 0..16 {
        slots.push(match r.next()? {
            0 => "None".to_string(),
            1 => {
                let id = r.next()?;
                let kind = match r.next()? {
                    0 => "function_ir_lower::Word".to_string(),
                    1 => "function_ir_lower::Bit".to_string(),
                    2 => format!("function_ir_lower::Narrow({})", r.next()?),
                    3 => format!("function_ir_lower::Low({})", r.next()?),
                    _ => return Err(bad("file")),
                };
                format!("Some(function_ir_lower::Held({id}, {kind}))")
            }
            _ => return Err(bad("file")),
        });
    }
    // `Two(low, high)` four deep, the register's index bits from the low.
    let mut level: Vec<String> = slots;
    while level.len() > 1 { level = level.chunks(2).map(|pair| format!("function_ir_lower::Two({}, {})", pair[0], pair[1])).collect(); }
    let count = r.next()?;
    let mut known = Vec::new();
    for _ in 0..count {
        known.push(match r.next()? {
            0 => format!("function_ir_lower::Constant({}, {})", r.next()?, r.next()?),
            1 => {
                let id = r.next()?;
                let op = match r.next()? { 0 => "function_ir_lower::Below", 1 => "function_ir_lower::Less", 2 => "function_ir_lower::Same", _ => return Err(bad("file")) };
                format!("function_ir_lower::Compared({id}, {op}, {}, {})", r.next()?, r.next()?)
            }
            2 => format!("function_ir_lower::Truth({})", r.next()?),
            3 => format!("function_ir_lower::Falsity({})", r.next()?),
            5 => {
                let id = r.next()?;
                let source = r.next()?;
                let scale = match r.next()? { 0 => "Times1", 1 => "Times2", 2 => "Times4", 3 => "Times8", _ => return Err(bad("scale")) };
                format!("function_ir_lower::Scaled({id}, {source}, x86_64::{scale})")
            }
            6 => format!("function_ir_lower::SumOf({}, {}, {})", r.next()?, r.next()?, r.next()?),
            4 => format!("function_ir_lower::Offset({}, {}, {})", r.next()?, r.next()?, r.next()?),
            7 => format!("function_ir_lower::UnderBound({}, {})", r.next()?, r.next()?),
            _ => return Err(bad("file")),
        });
    }
    Ok(format!("function_ir_lower::File({}, [{}])", level[0], known.join(", ")))
}

/// A frame map: counted, each 0 for none or 1 and the id.
fn frame(r: &mut Reader<'_>) -> Result<String, String> {
    let count = r.next()?;
    let mut out = Vec::new();
    for _ in 0..count {
        out.push(match r.next()? { 0 => "None".to_string(), 1 => format!("Some({})", r.next()?), _ => return Err(bad("frame")) });
    }
    Ok(format!("[{}]", out.join(", ")))
}

fn st(r: &mut Reader<'_>) -> Result<St, String> {
    let items = r.next()? as usize;
    let file = file(r)?;
    let rest = r.next()? as usize;
    Ok(St { items, file, rest, names: r.next()? })
}

/// A part's state after a 1 (a 0: its emission failed), with its frame.
fn state_of(r: &mut Reader<'_>) -> Result<(St, String), String> {
    if r.next()? != 1 { return Err(bad("parts (a part's emission failed)")); }
    let s = st(r)?;
    Ok((s, frame(r)?))
}

fn stage(r: &mut Reader<'_>, node: &Bd) -> Result<Stage, String> {
    let tag = r.next()?;
    Ok(match (tag, node) {
        (0, _) => { let (s, f) = state_of(r)?; Stage::Whole(s, f) }
        (1, Bd::Seq(a, b)) => {
            let first = stage(r, a)?;
            Stage::Seq(Box::new(first), Box::new(stage(r, b)?))
        }
        (2, Bd::Leaf(is)) if is.len() > PART => {
            let (s, f) = state_of(r)?;
            let rest = Bd::Leaf(is[PART..].to_vec());
            Stage::Chunk(PART, s, f, Box::new(stage(r, &rest)?))
        }
        (6, Bd::Leaf(is)) => {
            let k = r.next()? as usize;
            if k == 0 || k >= is.len() { return Err(bad("parts (chunk size)")); }
            let (s, f) = state_of(r)?;
            let rest = Bd::Leaf(is[k..].to_vec());
            Stage::Chunk(k, s, f, Box::new(stage(r, &rest)?))
        }
        (3, Bd::Branch(_, yes, no)) => {
            let y = stage(r, yes)?;
            let n = stage(r, no)?;
            let (s, f) = state_of(r)?;
            Stage::Branch(Box::new(y), Box::new(n), s, f)
        }
        (4, Bd::Loop { inner, .. }) => {
            let pass = stage(r, inner)?;
            let (s, f) = state_of(r)?;
            Stage::Loop(Box::new(pass), s, f)
        }
        (5, Bd::Branch(_, yes, no)) => {
            let y = stage(r, yes)?;
            Stage::PassBranch(Box::new(y), Box::new(stage(r, no)?))
        }
        (9, _) => return Err(bad("parts (a part's emission failed)")),
        _ => return Err(bad("parts")),
    })
}

/// Each routine's parts (`oc_parts`), `None` where it is short.
pub(super) fn parts(numbers: &[u64], routines: usize) -> Result<Vec<Option<Parts>>, String> {
    let mut out = Vec::new();
    let mut at = numbers;
    for _ in 0..routines {
        let [len, tail @ ..] = at else { return Err(bad("parts")) };
        let len = *len as usize;
        let slice = tail.get(..len).ok_or_else(|| bad("parts"))?;
        at = &tail[len..];
        let mut r = Reader { numbers: slice, at: 0 };
        if r.next()? == 0 { out.push(None); continue; }
        let (saves, slots, spare) = (r.next()?, r.next()?, r.next()?);
        let count = r.next()? as usize;
        let short = (0..count).map(|_| r.next()).collect::<Result<Vec<_>, _>>()?;
        let whole = body(&mut r)?;
        let stage = stage(&mut r, &whole)?;
        let scope = slice[r.at..].to_vec();
        out.push(Some(Parts { saves, slots, spare, short, whole, stage, scope }));
    }
    if !at.is_empty() { return Err(bad("parts")); }
    Ok(out)
}

// ---------------------------------------------------------------------------
// The statements

impl Staging {
    pub(super) fn compact_placement(&self) -> bool {
        self.routines.len() <= 4 && self.inputs.iter().all(Option::is_none)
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
        let opts_replay = format!("patches := {patches}, table := {rules}");
        for (k, input) in self.inputs.iter().enumerate() {
            let arguments = format!("{tys}, {prefix}_cx(), {p}_merge(), func_at({p}_pf(), {k})");
            let plan = if k < self.plans.len() {
                format!("{p}_plan_{k}()")
            } else {
                format!("replay_plan_at({p}_plans(), {k})")
            };
            let proof = if input.is_some() {
                if !spec {
                    if self.mids[k].is_some() {
                        if self.preps[k].is_some() {
                            text.push_str(&format!("theorem {p}_replay_prep_{k}(): owned_plans::prep_words({p}_input_{k}(), {p}_merge(), patches := {patches}) = {p}_prep_{k}() {{ refl }}\n"));
                            if let Some(tree) = &self.replay_steps[k] {
                                let Some((p_meta, m_meta)) = meta else { return Err(bad("replay steps")) };
                                let (Some((p_root, p_defs)), Some((m_root, m_defs)), Some((_, p_bd, _))) = (&p_meta[k], &m_meta[k], &self.preps[k]) else {
                                    return Err(bad("replay steps"));
                                };
                                let hoisted_leaves = k < self.plans.len();
                                emit_staged_replay_run(text, p, k, &plan, &rules, hoisted_leaves, p_root, p_defs, p_bd, m_root, m_defs, tree)?;
                            } else {
                                text.push_str(&format!("theorem {p}_replay_run_{k}(): bytes_level_replay::replay_routine({rules}, {p}_prep_{k}(), {plan}) = Some({p}_mid_{k}()) {{ refl }}\n"));
                            }
                            text.push_str(&format!("theorem {p}_replay_core_{k}(): owned_plans::replay_core({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_mid_{k}()) {{ replay_core_of({p}_input_{k}(), {p}_merge(), {plan}, {p}_prep_{k}(), {p}_mid_{k}(), {p}_replay_prep_{k}(), {p}_replay_run_{k}(), {opts_replay}) }}\n"));
                        } else {
                            text.push_str(&format!("theorem {p}_replay_core_{k}(): owned_plans::replay_core({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_mid_{k}()) {{ refl }}\n"));
                        }
                        if self.post1s[k].is_some() && self.post2s[k].is_some() {
                            text.push_str(&format!("theorem {p}_replay_post_b_{k}(): owned_plans::post_branchless({p}_mid_{k}()) = {p}_post1_{k}() {{ refl }}\n"));
                            text.push_str(&format!("theorem {p}_replay_post_p_{k}(): owned_plans::post_prune({p}_post1_{k}()) = {p}_post2_{k}() {{ refl }}\n"));
                            let m = self.post_chains[k].len();
                            let h_last = if m == 0 {
                                let start = self.post2_starts.get(k).copied().unwrap_or(0);
                                text.push_str(&format!("theorem {p}_replay_post_hs_{k}(): owned_plans::post_hoist_start({p}_post2_{k}()) = {start} {{ refl }}\n"));
                                text.push_str(&format!("theorem {p}_replay_post_hf_{k}(): owned_plans::post_hoist_from({p}_post2_{k}(), {start}) = {p}_post2_{k}() {{ refl }}\n"));
                                text.push_str(&format!("theorem {p}_replay_post_h_{k}(): owned_plans::post_hoist({p}_post2_{k}()) = {p}_post2_{k}() {{ owned_plans::post_hoist_of({p}_post2_{k}(), {p}_post2_{k}(), {start}, {p}_replay_post_hs_{k}(), {p}_replay_post_hf_{k}()) }}\n"));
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
                                text.push_str(&format!("theorem {p}_replay_post_h_{k}(): owned_plans::post_hoist({p}_post2_{k}()) = {} {{ {hl_proof} }}\n", node(m)));
                                node(m)
                            };
                            text.push_str(&format!("theorem {p}_replay_post_u_{k}(): owned_plans::post_unroll({h_last}) = {p}_r{k}() {{ refl }}\n"));
                            text.push_str(&format!("theorem {p}_replay_post_{k}(): owned_plans::post_words({p}_mid_{k}(), {p}_merge()) = {p}_r{k}() {{ owned_plans::post_words_of({p}_mid_{k}(), {p}_post1_{k}(), {p}_post2_{k}(), {h_last}, {p}_r{k}(), {p}_replay_post_b_{k}(), {p}_replay_post_p_{k}(), {p}_replay_post_h_{k}(), {p}_replay_post_u_{k}()) }}\n"));
                        } else {
                            text.push_str(&format!("theorem {p}_replay_post_{k}(): owned_plans::post_words({p}_mid_{k}(), {p}_merge()) = {p}_r{k}() {{ refl }}\n"));
                        }
                        text.push_str(&format!("theorem {p}_replay_{k}(): owned_plans::replay_words({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_r{k}()) {{ replay_words_of({p}_input_{k}(), {p}_merge(), {plan}, {p}_mid_{k}(), {p}_r{k}(), {p}_replay_core_{k}(), {p}_replay_post_{k}(), {opts_replay}) }}\n"));
                    } else {
                        text.push_str(&format!("theorem {p}_replay_{k}(): owned_plans::replay_words({p}_input_{k}(), {p}_merge(), {plan}, {opts_replay}) = Some({p}_r{k}()) {{ refl }}\n"));
                    }
                }
                text.push_str(&format!("theorem {prefix}_input_eq_{k}(): place_replay_input({arguments}, passes := {passes}) = Some({p}_input_{k}()) {{ refl }}\n"));
                format!("place_replay_one_of({arguments}, {plan}, {p}_input_{k}(), {p}_r{k}(), {prefix}_input_eq_{k}(), {p}_replay_{k}(), {opts_all})")
            } else { "refl".to_string() };
            text.push_str(&format!("theorem {prefix}_place_one_{k}(): place_replay_one({arguments}, {plan}, {opts_all}) = Some({p}_r{k}()) {{ {proof} }}\n"));
        }
        Ok(())
    }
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
fn emit_hoisted_plans(text: &mut String, p: &str, plans: &[RoutinePlanLit], replay_steps: &[Option<ReplayTree>]) -> Result<(), String> {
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
pub(super) fn state(p: &str, s: &Staging, bytes: &[u8], program_len: usize, budget: u64) -> Result<String, String> {
    let n = s.routines.len();
    let mut t = String::new();
    // Hoist plans and registry tables once for non-compact certificates so
    // `registered(...)` is elaborated once and replay leaves are chained.
    if !s.compact_placement() {
        emit_hoisted_plans(&mut t, p, &s.plans, &s.replay_steps)?;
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
    let mut prev_len: Option<usize> = None;
    for &len in &rest_lens {
        let body = if len == 0 {
            "[]".to_string()
        } else {
            let start = total_places - len;
            match prev_len {
                Some(prev) if prev > 0 => {
                    let end = total_places - prev;
                    format!("[{}] ++ {p}_pl_{prev}()", s.places[start..end].join(", "))
                }
                _ => format!("[{}]", s.places[start..].join(", ")),
            }
        };
        t.push_str(&format!("fn {p}_pl_{len}() → List<function_ir_lower::Place> {{ {body} }}\n"));
        prev_len = Some(len);
    }
    let pl = |len: usize| format!("{p}_pl_{len}()");
    // The long routines' bodies as definitions of their parts, then the
    // placed program.
    let define_body = |p: &str, k, tree: &Bd, st: Option<&Stage>| {
        let mut staging = Gen { p, k, g: String::new(), saves: 0, slots: 0, short: String::new(), bound: n, spare: 0, start: 0,
            at: &|_| String::new(), pl: &pl, defs: String::new(), thms: String::new(), next: 0 };
        (staging.node_staged(tree, st), staging.defs)
    };
    let mut bodies: Vec<Option<String>> = Vec::new();
    let mut defs_by_routine: Vec<Option<(String, String)>> = vec![None; n];
    for (k, parts) in s.parts.iter().enumerate() {
        if let Some(parts) = parts {
            let (whole, defs) = define_body(p, k, &parts.whole, Some(&parts.stage));
            let (body, _) = children(&defs, &whole)?;
            t.push_str(&defs);
            defs_by_routine[k] = Some((whole, body));
        }
    }
    let input_prefix = format!("{p}_input");
    for (k, input) in s.inputs.iter().enumerate() {
        if let Some((params, tree, results)) = input {
            let (body, defs) = define_body(&input_prefix, k, tree, None);
            t.push_str(&defs);
            t.push_str(&format!("fn {p}_input_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
        }
    }
    let prep_prefix = format!("{p}_prep");
    let mut prep_meta: Vec<Option<(String, String)>> = vec![None; n];
    for (k, prep) in s.preps.iter().enumerate() {
        if let Some((params, tree, results)) = prep {
            let (body, defs) = define_body(&prep_prefix, k, tree, None);
            t.push_str(&defs);
            t.push_str(&format!("fn {p}_prep_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
            prep_meta[k] = Some((body, defs));
        }
    }
    let mid_prefix = format!("{p}_mid");
    let mut mid_meta: Vec<Option<(String, String)>> = vec![None; n];
    for (k, mid) in s.mids.iter().enumerate() {
        if let Some((params, tree, results)) = mid {
            let (body, defs) = define_body(&mid_prefix, k, tree, None);
            t.push_str(&defs);
            t.push_str(&format!("fn {p}_mid_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
            mid_meta[k] = Some((body, defs));
        }
    }
    let post1_prefix = format!("{p}_post1");
    for (k, post1) in s.post1s.iter().enumerate() {
        if let Some((params, tree, results)) = post1 {
            let (body, defs) = define_body(&post1_prefix, k, tree, None);
            t.push_str(&defs);
            t.push_str(&format!("fn {p}_post1_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
        }
    }
    let post2_prefix = format!("{p}_post2");
    for (k, post2) in s.post2s.iter().enumerate() {
        if let Some((params, tree, results)) = post2 {
            let (body, defs) = define_body(&post2_prefix, k, tree, None);
            t.push_str(&defs);
            t.push_str(&format!("fn {p}_post2_{k}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
        }
    }
    for (k, chain) in s.post_chains.iter().enumerate() {
        for (idx, (params, tree, results)) in chain.iter().enumerate() {
            let pfx = format!("{p}_post_{idx}");
            let (body, defs) = define_body(&pfx, k, tree, None);
            t.push_str(&defs);
            t.push_str(&format!("fn {p}_post_{k}_{idx}() → bytes_level::Routine {{ bytes_level::Routine({params}, {body}(), {results}) }}\n"));
        }
    }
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
    t.push_str(&format!("fn {p}_ps() → List<function_ir_lower::Place> {{ {p}_pl_{total_places}() }}\n"));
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

/// A long routine's emission from its parts' (`Body::staged_framed`): each
/// node it states is a definition built from its children's
/// (`{p}_k{k}_n{i}`, a long leaf's lists `{p}_k{k}_l{i}_{c}`), each part's
/// emission its own statement at the state the parts before it left
/// (`{p}_k{k}_t{i}`), composed by the library's lemmas up to the routine's.
struct Gen<'a> {
    p: &'a str,
    k: usize,
    /// The guards, saves, slots, short labels, bound and spare id every part
    /// shares, as the statements write them after the receiver.
    g: String,
    #[allow(dead_code)]
    saves: u64,
    #[allow(dead_code)]
    slots: u64,
    short: String,
    bound: usize,
    spare: u64,
    start: usize,
    at: &'a dyn Fn(usize) -> String,
    pl: &'a dyn Fn(usize) -> String,
    defs: String,
    thms: String,
    next: usize,
}

/// A state's inputs as a part's statement writes them.
#[derive(Clone)]
struct In { prog: String, file: String, frame: String, placement: String, names: u64 }

impl Gen<'_> {
    fn fresh(&mut self) -> usize { self.next += 1; self.next - 1 }

    fn def(&mut self, tag: &str, ty: &str, body: &str) -> String {
        let i = self.fresh();
        let name = format!("{}_k{}_{tag}{i}", self.p, self.k);
        self.defs.push_str(&format!("fn {name}() → {ty} {{ {body} }}\n"));
        format!("{name}()")
    }

    /// Hoist a part's resulting `File`, frame map, and `FEmitted` once into
    /// `self.defs` so neither the theorem statements nor downstream nodes
    /// duplicate `File(...)` literals.
    fn emit_state(&mut self, s: &St, frame: &str) -> (String, In) {
        let prog = (self.at)(self.start + s.items);
        let fl = self.def("fl", "function_ir_lower::File", &s.file);
        let fr = if frame == "[]" {
            "[]".to_string()
        } else {
            self.def("fr", "List<Option<Nat>>", frame)
        };
        let pl = (self.pl)(s.rest);
        let fe = self.def(
            "fe",
            "bytes_level_frame::FEmitted",
            &format!("FEmitted(function_ir_lower_structured::Emitted({prog}, {fl}, {pl}, {}), {fr})", s.names),
        );
        (fe, In { prog, file: fl, frame: fr, placement: pl, names: s.names })
    }

    /// A body node as a definition, guided by `st` so adaptive leaf chunk
    /// cuts (`Stage::Chunk(k, ...)`) match `staged_leaf` exactly; its name.
    fn node_staged(&mut self, b: &Bd, st: Option<&Stage>) -> String {
        let i = self.fresh();
        let name = format!("{}_k{}_n{i}", self.p, self.k);
        let literal = match b {
            Bd::Seq(a, c) => {
                let (sa, sc) = match st { Some(Stage::Seq(x, y)) => (Some(x.as_ref()), Some(y.as_ref())), _ => (None, None) };
                format!("bytes_level::Seq({}(), {}())", self.node_staged(a, sa), self.node_staged(c, sc))
            }
            Bd::Branch(cond, y, n) => {
                let (sy, sn) = match st {
                    Some(Stage::Branch(x, z, _, _) | Stage::PassBranch(x, z)) => (Some(x.as_ref()), Some(z.as_ref())),
                    _ => (None, None),
                };
                format!("bytes_level::Branch({cond}, {}(), {}())", self.node_staged(y, sy), self.node_staged(n, sn))
            }
            Bd::Loop { inputs, parameters, inner, outputs } => {
                let si = match st { Some(Stage::Loop(x, _, _)) => Some(x.as_ref()), _ => None };
                format!("bytes_level::Loop({inputs}, {parameters}, {}(), {outputs})", self.node_staged(inner, si))
            }
            Bd::Leaf(is) => match st {
                Some(Stage::Chunk(..)) => format!("bytes_level::Leaf({}())", self.list_staged(is, st)),
                None if is.len() > PART => format!("bytes_level::Leaf({}())", self.list(is)),
                _ => b.literal(),
            },
            _ => b.literal(),
        };
        self.defs.push_str(&format!("fn {name}() → bytes_level::Body {{ {literal} }}\n"));
        name
    }

    /// A long leaf's instructions cut according to `Stage::Chunk(k, ...)`.
    fn list_staged(&mut self, is: &[String], st: Option<&Stage>) -> String {
        let i = self.fresh();
        let name = format!("{}_k{}_l{i}", self.p, self.k);
        let literal = if let Some(Stage::Chunk(k, _, _, rest)) = st && *k > 0 && *k < is.len() {
            let head = format!("{}_k{}_h{i}", self.p, self.k);
            self.defs.push_str(&format!("fn {head}() → List<bytes_level::Instr> {{ [{}] }}\n", is[..*k].join(", ")));
            format!("{head}() ++ {}()", self.list_staged(&is[*k..], Some(rest)))
        } else {
            format!("[{}]", is.join(", "))
        };
        self.defs.push_str(&format!("fn {name}() → List<bytes_level::Instr> {{ {literal} }}\n"));
        name
    }

    /// A long leaf's instructions as its first `PART` then the rest; the
    /// list's name.
    fn list(&mut self, is: &[String]) -> String {
        let i = self.fresh();
        let name = format!("{}_k{}_l{i}", self.p, self.k);
        let literal = if is.len() > PART {
            let head = format!("{}_k{}_h{i}", self.p, self.k);
            self.defs.push_str(&format!("fn {head}() → List<bytes_level::Instr> {{ [{}] }}\n", is[..PART].join(", ")));
            format!("{head}() ++ {}()", self.list(&is[PART..]))
        } else {
            format!("[{}]", is.join(", "))
        };
        self.defs.push_str(&format!("fn {name}() → List<bytes_level::Instr> {{ {literal} }}\n"));
        name
    }

    fn common(&self, saves: &str, slots: &str) -> String {
        format!("{}, {saves}, {slots}, {}, {}, {}", self.g, self.short, self.bound, self.spare)
    }

    fn theorem(&mut self, statement: String, proof: String) -> String {
        let i = self.fresh();
        let name = format!("{}_k{}_t{i}", self.p, self.k);
        self.thms.push_str(&format!("theorem {name}(): {statement} {{ {proof} }}\n"));
        name
    }

    /// The node `n` (its definition `name`, its tree `b`) emitted from `x`
    /// at a frame of `slots` words, as `stage` states it: the theorem, the
    /// state after (`FEmitted`) and the inputs it leaves. `ends`: where a
    /// loop's pass ends, for a part of the pass that ends it
    /// (`Body::emit_in`).
    ///
    /// Every intermediate (`Moved`, `Tested`, `LoopSaves`, `LoopTaken`,
    /// `PlainEntry`, `PassEnds`, branch `Prog`/`File`, output `File`/`FEmitted`)
    /// is hoisted once into `self.defs` so nested branches and loops stay O(1)
    /// per theorem instead of blowing up exponentially in AST size.
    fn framed(&mut self, name: &str, b: &Bd, stage: &Stage, x: &In, saves: &str, slots: &str, leaf: Option<&str>, ends: Option<&str>)
        -> Result<(String, String, In), String> {
        let c = self.common(saves, slots);
        let args = |x: &In| format!("{}, {}, {}, {}, {}", x.prog, x.file, x.frame, x.placement, x.names);
        let lhs = match (leaf, ends) {
            (Some(list), None) => format!("emit_framed_instrs({saves}, {slots}, {}, {}, {}, {list}(), {}, {})",
                x.prog, x.file, x.frame, x.placement, x.names),
            (_, None) => format!("{name}().emit_by({c}, {})", args(x)),
            (_, Some(e)) => format!("{name}().emit_in({c}, {}, Some({e}))", args(x)),
        };
        Ok(match (stage, b) {
            (Stage::Whole(s, f), _) => {
                let (out, next_in) = self.emit_state(s, f);
                (self.theorem(format!("{lhs} = Some({out})"), "refl".into()), out, next_in)
            }
            (Stage::Seq(a, rest), Bd::Seq(ba, brest)) => {
                let (na, nb) = children(&self.defs, name)?;
                let (ta, oa, xa) = self.framed(&na, ba, a, x, saves, slots, None, None)?;
                let (tb, ob, xb) = self.framed(&nb, brest, rest, &xa, saves, slots, None, ends)?;
                let proof = match ends {
                    None => format!("Body::emit_by_seq_of({na}(), {nb}(), {c}, {}, {oa}, {ta}(), Some({ob}), {tb}())", args(x)),
                    Some(e) => format!("Body::emit_in_seq_of({na}(), {nb}(), {c}, {}, Some({e}), {oa}, {ta}(), Some({ob}), {tb}())", args(x)),
                };
                (self.theorem(format!("{lhs} = Some({ob})"), proof), ob, xb)
            }
            (Stage::Chunk(k, s, f, rest), Bd::Leaf(is)) if ends.is_none() => {
                // The node's list is `head() ++ rest()` (`Gen::list_staged`).
                let list = leaf.map(str::to_string).unwrap_or_else(|| leaf_list(&self.defs, name));
                let (head, tail) = split_list(&self.defs, &list)?;
                let (mid, xm) = self.emit_state(s, f);
                let here = self.theorem(format!("emit_framed_instrs({saves}, {slots}, {}, {}, {}, {head}(), {}, {}) = Some({mid})",
                    x.prog, x.file, x.frame, x.placement, x.names), "refl".into());
                let (tr, out, xo) = self.framed(name, &Bd::Leaf(is[*k..].to_vec()), rest, &xm, saves, slots, Some(&tail), None)?;
                let proof = format!("emit_framed_instrs_append_of({saves}, {slots}, {head}(), {tail}(), {}, {}, {}, {}, {}, {mid}, {here}(), Some({out}), {tr}())",
                    x.prog, x.file, x.frame, x.placement, x.names);
                // Only the outer list passes through the leaf dispatcher. Prove
                // that choice separately from the conversion of the append.
                let proof = if leaf.is_none() {
                    format!("emit_by_plain_leaf_of({c}, {}, {list}(), refl, refl, refl, refl, Some({out}), {proof})", args(x))
                } else { proof };
                (self.theorem(format!("{lhs} = Some({out})"), proof), out, xo)
            }
            (Stage::Branch(sy, sn, s, f), Bd::Branch(cond, by, bn)) if ends.is_none() => {
                let (ny, nn) = children(&self.defs, name)?;
                let mo = self.def("mo", "Option<bytes_level_frame::Moved>",
                    &format!("frame_moves({saves}, {slots}, {}, {}, {}, {})", x.prog, x.file, x.frame, x.placement));
                let mv = self.def("mv", "bytes_level_frame::Moved", &format!("{mo}.get(trivial)"));
                let to = self.def("to", &format!("Option<function_ir_lower_calls::Tested({mv}.file, {cond})>"),
                    &format!("({mv}.file).branch_test({cond})"));
                let ts = self.def("ts", &format!("function_ir_lower_calls::Tested({mv}.file, {cond})"),
                    &format!("{to}.get(trivial)"));
                let n = x.names;
                let yp = self.def("yp", "x86_64_asm::Prog",
                    &format!("({mv}.prog).branched_by({ts}.test, {}, shorts({}, {}))", n + 1, self.short, n + 1));
                let yf = self.def("yf", "function_ir_lower::File",
                    &format!("({mv}.file).know(function_ir_lower::Truth({cond}))"));
                let mf = self.def("mf", "List<Option<Nat>>", &format!("{mv}.frame"));
                let mp = self.def("mp", "List<function_ir_lower::Place>", &format!("{mv}.placement"));
                let xy = In { prog: yp, file: yf, frame: mf.clone(), placement: mp, names: n + 2 };
                let (ty, left, xl) = self.framed(&ny, by, sy, &xy, saves, slots, None, None)?;
                let np = self.def("np", "x86_64_asm::Prog",
                    &format!("{}.else_label_by({}, {}, shorts({}, {}))", xl.prog, n + 1, n + 2, self.short, n + 2));
                let nf = self.def("nf", "function_ir_lower::File",
                    &format!("({mv}.file).know(function_ir_lower::Falsity({cond}))"));
                let xn = In { prog: np, file: nf, frame: mf, placement: xl.placement.clone(), names: xl.names };
                let (tn, right, _) = self.framed(&nn, bn, sn, &xn, saves, slots, None, None)?;
                let (out, next_in) = self.emit_state(s, f);
                let proof = format!("Body::emit_by_branch_of({cond}, {ny}(), {nn}(), {c}, {}, {mv}, {mo}.get_some(trivial), refl, {ts}, {to}.get_some(trivial), {left}, {ty}(), {right}, {tn}())",
                    args(x));
                (self.theorem(format!("{lhs} = Some({out})"), proof), out, next_in)
            }
            (Stage::PassBranch(sy, sn), Bd::Branch(cond, by, bn)) => {
                let Some(e) = ends else { return Err(bad("parts (a branch with no join outside a pass)")) };
                let (ny, nn) = children(&self.defs, name)?;
                let mo = self.def("mo", "Option<bytes_level_frame::Moved>",
                    &format!("frame_moves({saves}, {slots}, {}, {}, {}, {})", x.prog, x.file, x.frame, x.placement));
                let mv = self.def("mv", "bytes_level_frame::Moved", &format!("{mo}.get(trivial)"));
                let to = self.def("to", &format!("Option<function_ir_lower_calls::Tested({mv}.file, {cond})>"),
                    &format!("({mv}.file).branch_test({cond})"));
                let ts = self.def("ts", &format!("function_ir_lower_calls::Tested({mv}.file, {cond})"),
                    &format!("{to}.get(trivial)"));
                let n = x.names;
                let yp = self.def("yp", "x86_64_asm::Prog",
                    &format!("({mv}.prog).branched_by({ts}.test, {}, shorts({}, {}))", n + 1, self.short, n + 1));
                let yf = self.def("yf", "function_ir_lower::File",
                    &format!("({mv}.file).know(function_ir_lower::Truth({cond}))"));
                let mf = self.def("mf", "List<Option<Nat>>", &format!("{mv}.frame"));
                let mp = self.def("mp", "List<function_ir_lower::Place>", &format!("{mv}.placement"));
                let xy = In { prog: yp, file: yf, frame: mf.clone(), placement: mp, names: n + 1 };
                let inside = self.def("pe", "bytes_level_lower::PassEnds", &format!("({e}).inside()"));
                let (ty, left, xl) = self.framed(&ny, by, sy, &xy, saves, slots, None, Some(&inside))?;
                let np = self.def("np", "x86_64_asm::Prog", &format!("At({}, {}, Block([]))", xl.prog, n + 1));
                let nf = self.def("nf", "function_ir_lower::File",
                    &format!("({mv}.file).know(function_ir_lower::Falsity({cond}))"));
                let xn = In { prog: np, file: nf, frame: mf, placement: xl.placement.clone(), names: xl.names };
                let (tn, right, xo) = self.framed(&nn, bn, sn, &xn, saves, slots, None, Some(e))?;
                let proof = format!("Body::emit_in_branch_of({cond}, {ny}(), {nn}(), {c}, {}, {e}, {mv}, {mo}.get_some(trivial), {ts}, {to}.get_some(trivial), {left}, {ty}(), Some({right}), {tn}())",
                    args(x));
                (self.theorem(format!("{lhs} = Some({right})"), proof), right, xo)
            }
            (Stage::Loop(sp, s, f), Bd::Loop { inputs, parameters, inner, outputs }) if ends.is_none() => {
                let ni = only_child(&self.defs, name)?;
                let n = x.names;
                let mo = self.def("mo", "Option<bytes_level_frame::Moved>",
                    &format!("frame_moves({saves}, {slots}, {}, {}, {}, {})", x.prog, x.file, x.frame, x.placement));
                let mv = self.def("mv", "bytes_level_frame::Moved", &format!("{mo}.get(trivial)"));
                let ls = self.def("ls", "bytes_level_lower::LoopSaves", &format!("loop_saves({saves}, {mv}.placement)"));
                let pass_saves = self.def("ps", "Nat", &format!("{ls}.pass_saves"));
                let tko = self.def("tko", "Option<bytes_level_lower::LoopTaken>",
                    &format!("state_registers({ls}.rest, typed_ids({parameters}).len())"));
                let tk = self.def("tk", "bytes_level_lower::LoopTaken", &format!("{tko}.get(trivial)"));
                let oso = self.def("oso", "Option<bytes_level_lower::LoopTaken>",
                    &format!("state_registers({tk}.rest, typed_ids({outputs}).len())"));
                let os = self.def("os", "bytes_level_lower::LoopTaken", &format!("{oso}.get(trivial)"));
                let eno = self.def("eno", "Option<bytes_level_lower::PlainEntry>",
                    &format!("({mv}.file).plain_entry({pass_saves}, typed_ids({inputs}), typed_ids({parameters}), {tk}.registers)"));
                let en = self.def("en", "bytes_level_lower::PlainEntry", &format!("{eno}.get(trivial)"));
                let pe = self.def("pe", "bytes_level_lower::PassEnds",
                    &format!("PassEnds({tk}.registers, {os}.registers, {}, {}, True)", n + 1, n + 3));
                let ip = self.def("ip", "x86_64_asm::Prog", &format!("plain_head({mv}.prog, {en}.code, {n})"));
                let ifl = self.def("if", "function_ir_lower::File", &format!("{en}.head"));
                let ipl = self.def("il", "List<function_ir_lower::Place>", &format!("{os}.rest"));
                let inner_slots = self.def("sl", "Nat", &format!("frame_room({mv}.frame, {slots})"));
                let xi = In { prog: ip, file: ifl, frame: "[]".into(), placement: ipl, names: n + 4 };
                let (tp, pass, _) = self.framed(&ni, inner, sp, &xi, &pass_saves, &inner_slots, None, Some(&pe))?;
                let opn = self.def("opn", "Option<function_ir_lower::File>",
                    &format!("input_file(word_ports(typed_ids({outputs})), {os}.registers)"));
                let op = self.def("op", "function_ir_lower::File", &format!("{opn}.get(trivial)"));
                let proof = format!("Body::emit_by_loop_of({inputs}, {parameters}, {ni}(), {outputs}, {c}, {}, {mv}, {mo}.get_some(trivial), refl, {tk}, \
                    {tko}.get_some(trivial), {os}, {oso}.get_some(trivial), {en}, {eno}.get_some(trivial), {pass}, {tp}(), {op}, \
                    {opn}.get_some(trivial))", args(x));
                let (out, next_in) = self.emit_state(s, f);
                (self.theorem(format!("{lhs} = Some({out})"), proof), out, next_in)
            }
            _ => return Err(bad("parts (the walk and the body disagree)")),
        })
    }
}

/// The states a stage's parts leave, in order.
fn stage_states<'s>(stage: &'s Stage, out: &mut Vec<&'s St>) {
    match stage {
        Stage::Whole(s, _) => out.push(s),
        Stage::Seq(a, b) => { stage_states(a, out); stage_states(b, out); }
        Stage::Chunk(_, s, _, rest) => { out.push(s); stage_states(rest, out); }
        Stage::Branch(y, n, s, _) => { stage_states(y, out); stage_states(n, out); out.push(s); }
        Stage::Loop(pass, s, _) => { stage_states(pass, out); out.push(s); }
        Stage::PassBranch(y, n) => { stage_states(y, out); stage_states(n, out); }
    }
}

/// The definition text of `name` (`fn name() → … { literal }`).
fn definition<'d>(defs: &'d str, name: &str) -> Result<&'d str, String> {
    let head = format!("fn {name}() → ");
    let at = defs.find(&head).ok_or_else(|| bad("parts (a definition)"))?;
    let line = defs[at..].lines().next().unwrap_or("");
    let open = line.find("{ ").ok_or_else(|| bad("parts (a definition)"))?;
    Ok(line[open + 2..].trim_end_matches(" }"))
}

/// The children's names of a node defined from them.
fn children(defs: &str, name: &str) -> Result<(String, String), String> {
    let calls = called(definition(defs, name)?);
    match calls.as_slice() { [a, b] => Ok((a.clone(), b.clone())), _ => Err(bad("parts (a node's children)")) }
}

fn only_child(defs: &str, name: &str) -> Result<String, String> {
    let calls = called(definition(defs, name)?);
    match calls.as_slice() { [a] => Ok(a.clone()), _ => Err(bad("parts (a loop's body)")) }
}

/// The names a literal calls (`name()`), in order.
fn called(literal: &str) -> Vec<String> {
    let mut out = Vec::new();
    for (i, _) in literal.match_indices("()") {
        let start = literal[..i].rfind(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(0, |s| s + 1);
        let word = &literal[start..i];
        if !word.is_empty() && word.contains("_k") { out.push(word.to_string()); }
    }
    out
}

/// A long leaf node's list's name.
fn leaf_list(defs: &str, name: &str) -> String {
    definition(defs, name).ok().map(called).and_then(|c| c.into_iter().next()).unwrap_or_default()
}

/// A long list's head and rest (`head() ++ rest()`).
fn split_list(defs: &str, list: &str) -> Result<(String, String), String> {
    let calls = called(definition(defs, list)?);
    match calls.as_slice() { [h, t] => Ok((h.clone(), t.clone())), _ => Err(bad("parts (a long leaf)")) }
}

/// Routine `k`'s emission from its parts: its body's definitions and the
/// parts' theorems, then the routine's (`Routine::emit_of` or
/// `Routine::emit_by_of`, `Routine::emit_body_by_of`); the routine's body's
/// the proof of `{p}_emits_{k}`'s statement.
#[allow(clippy::too_many_arguments)]
fn parts_text(p: &str, k: usize, parts: &Parts, whole: &str, g: &str, guarded: bool, before: &str, start: usize, at: &dyn Fn(usize) -> String,
    pl: &dyn Fn(usize) -> String, rest: &str, names: u64, bound: usize, out: &str) -> Result<(String, String), String> {
    let short = format!("[{}]", join(&parts.short));
    let mut staging = Gen { p, k, g: g.to_string(), saves: parts.saves, slots: parts.slots, short, bound, spare: parts.spare, start, at, pl,
        defs: String::new(), thms: String::new(), next: 0 };
    // The body's definitions again (printed before the routine's literal):
    // the same names, as `Gen::node` numbers them in the same order.
    let again = staging.node_staged(&parts.whole, Some(&parts.stage));
    if again != whole { return Err(bad("parts")); }
    let printed = std::mem::take(&mut staging.defs);
    let r = format!("{p}_r{k}()");
    let printed_len = printed.len();
    staging.defs = printed;
    let g_def = staging.def("g", "bytes_level_lower::CallGuards", g);
    let sh_def = staging.def("sh", "List<Nat>", &staging.short.clone());
    staging.g = g_def.clone();
    staging.short = sh_def;
    let ifo = staging.def("ifo", "Option<function_ir_lower::File>",
        &format!("input_file(word_ports(entry_ids(typed_ids({r}.parameters))), parameter_registers())"));
    let if_def = staging.def("if", "function_ir_lower::File", &format!("{ifo}.get(trivial)"));
    let op_def = staging.def("op", "x86_64_asm::Prog",
        &format!("function_opened({before}, {k}, {r}.loads(), {}, {})", parts.slots, parts.saves));
    let pb_def = staging.def("pb", "List<function_ir_lower::Place>", &format!("placement_body({rest})"));
    // Splitting starts after any stack arguments have been copied. The
    // closing theorem still takes the original prologue as its input.
    let seeded = staging.def("seed", "x86_64_asm::Prog",
        &format!("seeded_prog({op_def}, {}, {}, {r}.seeds())", parts.slots, parts.saves));
    let frame = staging.def("homes", "List<Option<Nat>>", &format!("seeded_frame({}, {r}.seeds())", parts.slots));
    let x = In { prog: seeded, file: if_def, frame, placement: pb_def, names };
    let (framed, fout, _) = staging.framed(whole, &parts.whole, &parts.stage, &x, &parts.saves.to_string(), &parts.slots.to_string(), None, None)?;
    // Definitions made on the way (hoisted intermediates and long leaf rests) come first.
    let mut made = staging.defs.split_off(printed_len);
    // The scope a node at a time where the probe read it (`scope_text`):
    // its list a definition, and `r.scope() = Some(list)` a theorem of
    // its own. Otherwise one walk, at `get(trivial)`.
    let (used, scoped) = match (&parts.whole, parts.scope.is_empty()) {
        (Bd::Seq(b, _), false) => {
            let (body, _) = children(&staging.defs, whole)?;
            let (text, list, scoped) = scope_text(p, k, &r, &staging.defs, &body, b, &parts.scope)?;
            made.push_str(&text);
            (format!("{list}()"), format!("{scoped}()"))
        }
        _ => (format!("{r}.scope().get(trivial)"), format!("{r}.scope().get_some(trivial)")),
    };
    let asked = format!("{r}.asked({rest})");
    // The spare id as the probe found it, `ids_past(scope)`: the closing and
    // the body's theorems state it as a numeral, and only the routine's own
    // (`emit_of`, which walks the scope for `get_some` anyway) meets it by
    // conversion. Computed in the closing as well, a long routine's scope
    // walk put that one theorem past the kernel's budget (wc_c).
    let spare = parts.spare;
    let closed = staging.theorem(format!("{r}.close_framed({asked}, placement_saves({rest}), {spare}, {op_def}, {}, {fout}) = Some({out})", x.file),
        "refl".into());
    let body = staging.theorem(
        format!("{r}.emit_body_by({g_def}, {asked}, placement_saves({rest}), placement_short({rest}), {before}, {k}, {bound}, {spare}, {}, {}, {names}) = Some({out})",
            x.file, x.placement),
        format!("{r}.emit_body_by_of({g_def}, {asked}, placement_saves({rest}), placement_short({rest}), {before}, {k}, {bound}, {spare}, {}, {}, {names}, {fout}, {framed}(), Some({out}), {closed}())",
            x.file, x.placement));
    // The spare id's numeral is the scope's (one walk, a stage of its
    // own), and the body's theorem is moved along it to the form `emit_of`
    // takes; left to conversion there, the kernel unfolds the emission
    // instead.
    let spared = staging.theorem(format!("ids_past({used}) = {spare}"), "refl".into());
    let at = |s: &str| format!("{r}.emit_body_by({g_def}, {asked}, placement_saves({rest}), placement_short({rest}), {before}, {k}, {bound}, {s}, {}, {}, {names}) = Some({out})",
        x.file, x.placement);
    let body = staging.theorem(at(&format!("ids_past({used})")), format!("j(sym({spared}()), λ s _ => {}, {body}())", at("s")));
    let proof = match guarded {
        false => format!("{r}.emit_of({before}, {k}, {bound}, {rest}, {names}, {used}, {scoped}, {}, {ifo}.get_some(trivial), Some({out}), {body}())",
            x.file),
        true => format!("{r}.emit_by_of({g_def}, {before}, {k}, {bound}, {rest}, {names}, {used}, {scoped}, {}, {ifo}.get_some(trivial), refl, Some({out}), {body}())",
            x.file),
    };
    Ok((format!("{made}{}", staging.thms), proof))
}

/// Routine `k`'s scope a node at a time (lib/native/bytes_level/bytes_level_scope_staged.hthr):
/// each node of its body (`body`, its definition among `defs`, its tree
/// `b`) a theorem `node().fresh(before()) = Some(after())` at the lists the
/// probe read (`oc_scope`, pre-order), a leaf's by `refl` and the rest's
/// by the lemma of its construct; then `r.scope() = Some(list())`. The
/// definitions and theorems, the scope's list's name and that theorem's.
fn scope_text(p: &str, k: usize, r: &str, defs: &str, body: &str, b: &Bd, numbers: &[u64]) -> Result<(String, String, String), String> {
    let mut sc = Scoper { p, k, defs, lists: std::collections::HashMap::new(), text: String::new(), thms: String::new(), numbers, at: 0, next: 0 };
    let start = sc.list()?;
    let (proof, after) = sc.node(body, b, &start)?;
    if sc.at != numbers.len() { return Err(bad("scope")); }
    let scoped = sc.theorem(format!("{r}.scope() = Some({after}())"), format!("{r}.scope_of({start}(), refl, Some({after}()), {proof}())"));
    Ok((format!("{}{}", sc.text, sc.thms), after, scoped))
}

struct Scoper<'a> {
    p: &'a str,
    k: usize,
    defs: &'a str,
    /// Each list stated once, by its ids.
    lists: std::collections::HashMap<Vec<u64>, String>,
    text: String,
    thms: String,
    numbers: &'a [u64],
    at: usize,
    next: usize,
}

impl Scoper<'_> {
    fn fresh(&mut self) -> usize { self.next += 1; self.next - 1 }

    /// The next counted list the probe read, as a definition; its name.
    /// Shares the longest already-emitted suffix (`[prefix...] ++ prev()`)
    /// so monotonically growing scope lists stay O(N) instead of O(N^2).
    fn list(&mut self) -> Result<String, String> {
        let count = *self.numbers.get(self.at).ok_or_else(|| bad("scope"))? as usize;
        let ids = self.numbers.get(self.at + 1..self.at + 1 + count).ok_or_else(|| bad("scope"))?.to_vec();
        self.at += 1 + count;
        if let Some(name) = self.lists.get(&ids) { return Ok(name.clone()); }
        let body = (1..ids.len())
            .find_map(|cut| self.lists.get(&ids[cut..]).map(|prev| format!("[{}] ++ {prev}()", join(&ids[..cut]))))
            .unwrap_or_else(|| format!("[{}]", join(&ids)));
        let i = self.fresh();
        let name = format!("{}_k{}_u{i}", self.p, self.k);
        self.text.push_str(&format!("fn {name}() → List<Nat> {{ {body} }}\n"));
        self.lists.insert(ids, name.clone());
        Ok(name)
    }

    fn theorem(&mut self, statement: String, proof: String) -> String {
        let i = self.fresh();
        let name = format!("{}_k{}_f{i}", self.p, self.k);
        self.thms.push_str(&format!("theorem {name}(): {statement} {{ {proof} }}\n"));
        name
    }

    /// The node `name` (its tree `b`) from the ids `before`: its
    /// theorem's name and its list's.
    fn node(&mut self, name: &str, b: &Bd, before: &str) -> Result<(String, String), String> {
        let after = self.list()?;
        let statement = format!("{name}().fresh({before}()) = Some({after}())");
        let proof = match b {
            Bd::Seq(first, rest) => {
                let (nf, nr) = children(self.defs, name)?;
                let (tf, mid) = self.node(&nf, first, before)?;
                let (tr, _) = self.node(&nr, rest, &mid)?;
                format!("Body::fresh_seq_of({nf}(), {nr}(), {before}(), {mid}(), {tf}(), Some({after}()), {tr}())")
            }
            Bd::Branch(condition, yes, no) => {
                let (ny, nn) = children(self.defs, name)?;
                let (ty, ay) = self.node(&ny, yes, before)?;
                let (tn, an) = self.node(&nn, no, before)?;
                format!("Body::fresh_branch_of({condition}, {ny}(), {nn}(), {before}(), {ay}(), {an}(), {ty}(), {tn}(), Some({after}()), refl)")
            }
            Bd::Loop { inputs, parameters, inner, outputs } => {
                let start = self.list()?;
                let ni = only_child(self.defs, name)?;
                let (ti, inside) = self.node(&ni, inner, &start)?;
                format!("Body::fresh_loop_of({inputs}, {parameters}, {ni}(), {outputs}, {before}(), {start}(), {inside}(), refl, {ti}(), \
                    Some({after}()), refl)")
            }
            _ => "refl".to_string(),
        };
        Ok((self.theorem(statement, proof), after))
    }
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

    #[test]
    fn scoper_list_shares_longest_suffix() {
        // Two scope lists: [1, 2, 3] then [4, 5, 1, 2, 3] then [6, 4, 5, 1, 2, 3].
        let nums = [3, 1, 2, 3, 5, 4, 5, 1, 2, 3, 6, 6, 4, 5, 1, 2, 3];
        let mut sc = Scoper {
            p: "p",
            k: 0,
            defs: "",
            lists: std::collections::HashMap::new(),
            text: String::new(),
            thms: String::new(),
            numbers: &nums,
            at: 0,
            next: 0,
        };
        let u0 = sc.list().unwrap();
        let u1 = sc.list().unwrap();
        let u2 = sc.list().unwrap();
        assert_eq!(u0, "p_k0_u0");
        assert_eq!(u1, "p_k0_u1");
        assert_eq!(u2, "p_k0_u2");
        assert!(sc.text.contains("fn p_k0_u0() → List<Nat> { [1, 2, 3] }"), "{}", sc.text);
        assert!(sc.text.contains("fn p_k0_u1() → List<Nat> { [4, 5] ++ p_k0_u0() }"), "{}", sc.text);
        assert!(sc.text.contains("fn p_k0_u2() → List<Nat> { [6] ++ p_k0_u1() }"), "{}", sc.text);
    }

    #[test]
    fn framed_hoists_nested_branches_without_exponential_duplication() {
        let leaf = || Bd::Leaf(vec!["bytes_level::Load(1, 0, 1, 0)".into()]);
        let st = |items: usize, rest: usize, names: u64| St {
            items,
            file: "function_ir_lower::File(None, [])".into(),
            rest,
            names,
        };
        // Three nested branches: without hoisting, `frame_moves` would nest 2^3 times.
        let inner = Bd::Branch(3, Box::new(leaf()), Box::new(leaf()));
        let mid = Bd::Branch(2, Box::new(inner), Box::new(leaf()));
        let outer = Bd::Branch(1, Box::new(mid), Box::new(leaf()));
        let stage = Stage::Branch(
            Box::new(Stage::Branch(
                Box::new(Stage::Branch(
                    Box::new(Stage::Whole(st(1, 5, 10), "[]".into())),
                    Box::new(Stage::Whole(st(2, 4, 11), "[]".into())),
                    st(3, 3, 12),
                    "[]".into(),
                )),
                Box::new(Stage::Whole(st(4, 2, 13), "[]".into())),
                st(5, 1, 14),
                "[]".into(),
            )),
            Box::new(Stage::Whole(st(6, 0, 15), "[]".into())),
            st(7, 0, 16),
            "[]".into(),
        );
        let at = |c: usize| format!("p_at_{c}()");
        let pl = |r: usize| format!("p_pl_{r}()");
        let mut g = Gen {
            p: "p",
            k: 0,
            g: "p_k0_g()".into(),
            saves: 0,
            slots: 0,
            short: "p_k0_sh()".into(),
            bound: 1,
            spare: 10,
            start: 0,
            at: &at,
            pl: &pl,
            defs: String::new(),
            thms: String::new(),
            next: 0,
        };
        let root = g.node_staged(&outer, Some(&stage));
        let x0 = In { prog: "p_k0_op()".into(), file: "p_k0_if()".into(), frame: "[]".into(), placement: "p_k0_pb()".into(), names: 1 };
        g.framed(&root, &outer, &stage, &x0, "0", "0", None, None).unwrap();
        // Exactly 3 branches -> exactly 3 `frame_moves(` calls in defs, 0 in theorems!
        assert_eq!(g.defs.matches("frame_moves(").count(), 3, "defs:\n{}", g.defs);
        assert_eq!(g.thms.matches("frame_moves(").count(), 0, "thms:\n{}", g.thms);
        assert_eq!(g.thms.matches("function_ir_lower::File(").count(), 0, "thms:\n{}", g.thms);
    }
}
