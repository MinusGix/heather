//! Shared routine emission certificates. A probe records intermediate
//! files and frames at body cuts. Each bounded step is checked against
//! the actual program, code prefix and unconsumed placement.

use super::lowered::Reader;
use std::collections::HashMap;

/// Probe granularity and the size of a replay leaf chunk. The certificate
/// may subsequently combine small subtrees of the emission trace.
pub(crate) const PART: usize = 16;

fn bad(what: &str) -> String { format!("the routine probe's {what} did not read back") }
fn join(numbers: &[u64]) -> String { numbers.iter().map(u64::to_string).collect::<Vec<_>>().join(", ") }

pub(crate) fn define_body(n: usize, p: &str, k: usize, tree: &Bd, st: Option<&Stage>) -> (String, String) {
    define_nodes(n, p, k, tree, st, None)
}

/// One routine's replay inputs and intermediate results. The children of
/// each definition may have been emitted by any earlier pass.
#[derive(Default)]
pub(crate) struct ReplayBodies {
    names: HashMap<String, String>,
    pub defs: String,
}

impl ReplayBodies {
    pub(crate) fn define(&mut self, n: usize, p: &str, k: usize, tree: &Bd) -> String {
        let (name, defs) = define_nodes(n, p, k, tree, None, Some(&mut self.names));
        self.defs.push_str(&defs);
        name
    }
}

fn define_nodes(n: usize, p: &str, k: usize, tree: &Bd, st: Option<&Stage>, intern: Option<&mut HashMap<String, String>>) -> (String, String) {
    let mut staging = Gen { p, k, g: String::new(), saves: 0, slots: 0, short: String::new(), bound: n, spare: 0, start: 0,
        at: &|_| String::new(), pl: &|_| String::new(), defs: String::new(), thms: String::new(), next: 0, intern };
    (staging.node_staged(tree, st), staging.defs)
}

/// Name only the suffixes needed by a routine or a staged proof.
/// Chaining adjacent cuts keeps each Place literal in the text once.
pub(crate) fn placement_suffixes(t: &mut String, p: &str, places: &[String], rest_lens: &std::collections::BTreeSet<usize>) {
    let total_places = places.len();
    let mut prev_len: Option<usize> = None;
    for &len in rest_lens {
        let body = if len == 0 {
            "[]".to_string()
        } else {
            let start = total_places - len;
            match prev_len {
                Some(prev) if prev > 0 => {
                    let end = total_places - prev;
                    format!("[{}] ++ {p}_pl_{prev}()", places[start..end].join(", "))
                }
                _ => format!("[{}]", places[start..].join(", ")),
            }
        };
        t.push_str(&format!("fn {p}_pl_{len}() → List<function_ir_lower::Place> {{ {body} }}\n"));
        prev_len = Some(len);
    }
}

/// A body as a tree, its nodes' literals built from their children's.
pub(crate) enum Bd {
    Leaf(Vec<String>),
    Seq(Box<Bd>, Box<Bd>),
    Branch(u64, Box<Bd>, Box<Bd>),
    Loop { inputs: String, parameters: String, inner: Box<Bd>, outputs: String },
    /// A call, a system call, an exit or a pass's leaf: its literal.
    Other(String),
}

impl Bd {
    /// Count the preorder lists in stage_fresh, charging for both body
    /// nodes and instructions. Stop looking as soon as a cut is necessary.
    fn small_trace(&self, budget: &mut usize) -> Option<usize> {
        *budget = budget.checked_sub(1)?;
        Some(match self {
            Bd::Seq(a, b) | Bd::Branch(_, a, b) =>
                1 + a.small_trace(budget)? + b.small_trace(budget)?,
            // The loop also records its initial scope before the inner body.
            Bd::Loop { inner, .. } => 2 + inner.small_trace(budget)?,
            Bd::Leaf(is) => { *budget = budget.checked_sub(is.len())?; 1 }
            Bd::Other(_) => 1,
        })
    }

    pub(crate) fn literal(&self) -> String {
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
pub(crate) struct St { pub items: usize, pub file: String, pub rest: usize, pub names: u64 }

/// How a part is stated (`Body::staged`), with the state and the frame
/// map each part leaves.
pub(crate) enum Stage {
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
pub(crate) struct Parts { pub saves: u64, pub slots: u64, pub spare: u64, pub short: Vec<u64>, pub whole: Bd, pub stage: Stage, pub scope: Vec<u64> }
fn instr(r: &mut Reader<'_>) -> Result<String, String> {
    let mut fields = |n: usize| -> Result<String, String> { Ok(join(&(0..n).map(|_| r.next()).collect::<Result<Vec<_>, _>>()?)) };
    Ok(match fields(1)?.parse::<u64>().map_err(|_| bad("routines"))? {
        0 => return Ok(format!("bytes_level::Compute({})", r.next_node()?)),
        1 => format!("bytes_level::Load({})", fields(3)?),
        2 => format!("bytes_level::Store({})", fields(3)?),
        3 => format!("bytes_level::LoadRef({})", fields(2)?),
        4 => format!("bytes_level::StoreRef({})", fields(2)?),
        5 => format!("bytes_level::Offset({})", fields(3)?),
        6 => format!("bytes_level::Copy({})", fields(3)?),
        7 => format!("bytes_level::Alloc({})", fields(3)?),
        _ => return Err(bad("routines")),
    })
}

pub(crate) trait NodeReader { fn next_node(&mut self) -> Result<String, String>; }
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
pub(crate) fn body(r: &mut Reader<'_>) -> Result<Bd, String> {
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
            let arguments = r.typed_ids()?;
            Bd::Other(format!("bytes_level::Call({callee}, {arguments}, {})", r.typed_ids()?))
        }
        4 => {
            let inputs = r.typed_ids()?;
            let parameters = r.typed_ids()?;
            let inner = Box::new(body(r)?);
            Bd::Loop { inputs, parameters, inner, outputs: r.typed_ids()? }
        }
        5 => {
            let call = match r.next()? { 0 => "Read", 1 => "Write", _ => return Err(bad("routines")) };
            let fields = (0..4).map(|_| r.next()).collect::<Result<Vec<_>, _>>()?;
            Bd::Other(format!("bytes_level::Sys(bytes_level::{call}({}))", join(&fields)))
        }
        6 => Bd::Other(format!("bytes_level::Exit({})", r.next()?)),
        7 => Bd::Other(format!("bytes_level::Again({})", r.typed_ids()?)),
        8 => Bd::Other(format!("bytes_level::Leave({})", r.typed_ids()?)),
        _ => return Err(bad("routines")),
    })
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

// The probe splits at PART instructions. Combine neighboring small checks
// when both children already have a single exit. Count control nodes as
// well, so even a sequence of empty leaves has a bounded conversion.
const CHECK_BUDGET: usize = 64;

// The count bounds a merged emission `refl` only loosely: what its
// conversion costs depends on the program, not on the count alone. At
// 64, the loop pass of `matchers::word_scan` (25 nodes, 29 instructions,
// three joined branches) merged into one check that ran past the
// kernel's default fuel, while `kernels::add_into` merged 62 under a
// sixteenth of it. At 32 (and 48) no merged check of either matcher
// costs more than its heaviest unmerged check.
const EMIT_CHECK_BUDGET: usize = 32;

fn compact_stage(node: &Bd, stage: Stage) -> Stage {
    // A sequence or a pass-ending branch leaves the right child's
    // result. An ordinary branch has its own joined file and frame.
    // Keep the probe's cuts at loops and adaptive instruction chunks.
    let small = |a: &Stage, b: &Stage| {
        let mut budget = EMIT_CHECK_BUDGET;
        matches!((a, b), (Stage::Whole(..), Stage::Whole(..))) && node.small_trace(&mut budget).is_some()
    };
    match stage {
        Stage::Seq(a, b) | Stage::PassBranch(a, b) if small(&a, &b) => *b,
        Stage::Branch(a, b, state, frame) if small(&a, &b) => Stage::Whole(state, frame),
        other => other,
    }
}

fn stage(r: &mut Reader<'_>, node: &Bd) -> Result<Stage, String> {
    let tag = r.next()?;
    let part = match (tag, node) {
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
    };
    Ok(compact_stage(node, part))
}

/// Each routine's parts (`oc_parts`), `None` where it is short.
pub(crate) fn parts(numbers: &[u64], routines: usize) -> Result<Vec<Option<Parts>>, String> {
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
    // Only replay may share identical nodes. Emission's stage cuts and
    // stateful proofs depend on a node's occurrence in the tree.
    intern: Option<&'a mut HashMap<String, String>>,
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
        // Check a long leaf before assigning fresh names to its chunks.
        let long = self.intern.is_some() && matches!(b, Bd::Leaf(is) if is.len() > PART);
        if long && let Some(names) = &mut self.intern {
            let key = b.literal();
            if let Some(old) = names.get(&key) { return old.clone(); }
            names.insert(key, name.clone());
        }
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
        // Children already have canonical names. Matching the exact node
        // literal therefore shares unchanged subtrees in a single walk.
        if !long && let Some(names) = &mut self.intern {
            if let Some(old) = names.get(&literal) { return old.clone(); }
            names.insert(literal.clone(), name.clone());
        }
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
pub(crate) fn stage_states<'s>(stage: &'s Stage, out: &mut Vec<&'s St>) {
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
pub(crate) fn definition<'d>(defs: &'d str, name: &str) -> Result<&'d str, String> {
    let head = format!("fn {name}() → ");
    let at = defs.find(&head).ok_or_else(|| bad("parts (a definition)"))?;
    let line = defs[at..].lines().next().unwrap_or("");
    let open = line.find("{ ").ok_or_else(|| bad("parts (a definition)"))?;
    Ok(line[open + 2..].trim_end_matches(" }"))
}

/// The children's names of a node defined from them.
pub(crate) fn children(defs: &str, name: &str) -> Result<(String, String), String> {
    let calls = called(definition(defs, name)?);
    match calls.as_slice() { [a, b] => Ok((a.clone(), b.clone())), _ => Err(bad("parts (a node's children)")) }
}

pub(crate) fn only_child(defs: &str, name: &str) -> Result<String, String> {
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
pub(crate) fn leaf_list(defs: &str, name: &str) -> String {
    definition(defs, name).ok().map(called).and_then(|c| c.into_iter().next()).unwrap_or_default()
}

/// A long list's head and rest (`head() ++ rest()`).
pub(crate) fn split_list(defs: &str, list: &str) -> Result<(String, String), String> {
    let calls = called(definition(defs, list)?);
    match calls.as_slice() { [h, t] => Ok((h.clone(), t.clone())), _ => Err(bad("parts (a long leaf)")) }
}

/// Routine `k`'s emission from its parts: its body's definitions and the
/// parts' theorems, then the routine's (`Routine::emit_of` or
/// `Routine::emit_by_of`, `Routine::emit_body_by_of`); the routine's body's
/// the proof of `{p}_emits_{k}`'s statement.
#[allow(clippy::too_many_arguments)]
pub(crate) fn parts_text(p: &str, k: usize, parts: &Parts, whole: &str, g: &str, guarded: bool, before: &str, start: usize, at: &dyn Fn(usize) -> String,
    pl: &dyn Fn(usize) -> String, rest: &str, names: u64, bound: usize, out: &str) -> Result<(String, String), String> {
    let short = format!("[{}]", join(&parts.short));
    let mut staging = Gen { p, k, g: g.to_string(), saves: parts.saves, slots: parts.slots, short, bound, spare: parts.spare, start, at, pl,
        defs: String::new(), thms: String::new(), next: 0, intern: None };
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

/// Check small subtrees with one conversion. Larger trees still compose
/// bounded checks with the scope lemmas. Every result list used as a cut
/// is justified by a theorem `node().fresh(before()) = Some(after())`.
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

    fn read_list(&mut self) -> Result<&[u64], String> {
        let count = *self.numbers.get(self.at).ok_or_else(|| bad("scope"))?;
        let count = usize::try_from(count).map_err(|_| bad("scope"))?;
        let ids = self.numbers[self.at + 1..].get(..count).ok_or_else(|| bad("scope"))?;
        self.at += 1 + count;
        Ok(ids)
    }

    /// The next counted list the probe read, as a definition; its name.
    /// Shares the longest already-emitted suffix (`[prefix...] ++ prev()`)
    /// so monotonically growing scope lists stay O(N) instead of O(N^2).
    fn list(&mut self) -> Result<String, String> {
        let ids = self.read_list()?.to_vec();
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
        let mut budget = CHECK_BUDGET;
        if let Some(lists) = b.small_trace(&mut budget) {
            // The root result above is checked against the entire subtree.
            // Consume its intermediate trace without emitting definitions.
            for _ in 1..lists { self.read_list()?; }
            return Ok((self.theorem(statement, "refl".into()), after));
        }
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
    fn compact_emission_preserves_the_exit_and_the_cut_bound() {
        let state = |items| St { items, file: format!("f{items}"), rest: 10 - items, names: items as u64 };
        let whole = |i| Box::new(Stage::Whole(state(i), format!("frame{i}")));
        let leaf = |n| Box::new(Bd::Leaf(vec!["instr".into(); n]));
        let check_exit = |stage: Stage, i| {
            let Stage::Whole(s, frame) = stage else { panic!("expected one conversion") };
            assert_eq!((s.items, s.file, s.rest, s.names, frame),
                (i, format!("f{i}"), 10 - i, i as u64, format!("frame{i}")));
        };
        let branch = Bd::Branch(0, leaf(1), leaf(1));
        check_exit(compact_stage(&branch, Stage::PassBranch(whole(1), whole(2))), 2);
        check_exit(compact_stage(&branch, Stage::Branch(whole(1), whole(2), state(3), "frame3".into())), 3);

        // Three nodes plus the instructions. One more instruction keeps the cut.
        let seq = |n| Bd::Seq(leaf(1), leaf(n));
        let parts = || Stage::Seq(whole(1), whole(2));
        check_exit(compact_stage(&seq(EMIT_CHECK_BUDGET - 4), parts()), 2);
        assert!(matches!(compact_stage(&seq(EMIT_CHECK_BUDGET - 3), parts()), Stage::Seq(..)));
        let chunk = Stage::Chunk(1, state(2), "frame2".into(), whole(3));
        assert!(matches!(compact_stage(&seq(2), Stage::Seq(whole(1), Box::new(chunk))), Stage::Seq(..)));
    }

    #[test]
    fn small_scope_cuts_consume_exactly_the_nested_trace() {
        let tree = Bd::Loop { inputs: "[]".into(), parameters: "[]".into(), outputs: "[]".into(),
            inner: Box::new(Bd::Branch(0, Box::new(Bd::Leaf(vec![])), Box::new(Bd::Leaf(vec![])))) };
        // Routine start, loop result and start, branch result, two leaves.
        let trace = [0, 1, 42, 0, 1, 9, 0, 0];
        let check = |ids: &[u64]| scope_text("p", 0, "r", "", "b", &tree, ids);
        let (text, _, _) = check(&trace).unwrap();
        assert_eq!(text.matches(".fresh(").count(), 1);
        assert!(!text.contains("[9]"));
        assert!(check(&trace[..7]).is_err());
        assert!(check(&[0, u64::MAX]).is_err());
        assert!(tree.small_trace(&mut 3).is_none());
    }

    #[test]
    fn replay_bodies_share_only_equal_subtrees_and_keep_leaf_cuts() {
        let tree = |x: u64| Bd::Seq(
            Box::new(Bd::Leaf(vec!["bytes_level::Offset(1, 2, 3)".to_string(); PART + 1])),
            Box::new(Bd::Other(format!("bytes_level::Leave([{x}])"))),
        );
        let mut bodies = ReplayBodies::default();
        let input = bodies.define(1, "p_input", 0, &tree(1));
        let len = bodies.defs.len();
        assert_eq!(bodies.define(1, "p_prep", 0, &tree(1)), input);
        assert_eq!(bodies.defs.len(), len);
        let mid = bodies.define(1, "p_mid", 0, &tree(2));
        assert_ne!(input, mid);
        let (first, rest) = children(&bodies.defs, &input).unwrap();
        let (same, changed) = children(&bodies.defs, &mid).unwrap();
        assert_eq!(first, same);
        assert_ne!(rest, changed);
        let list = leaf_list(&bodies.defs, &same);
        let (head, tail) = split_list(&bodies.defs, &list).unwrap();
        assert_eq!(definition(&bodies.defs, &head).unwrap().matches("Offset(").count(), PART);
        assert_eq!(definition(&bodies.defs, &tail).unwrap().matches("Offset(").count(), 1);
        assert_eq!(bodies.defs.matches("Offset(").count(), PART + 1);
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
    fn memory_instructions_consume_three_fields() {
        let mut r = Reader { numbers: &[1, 4, 7, 6, 2, 1, 6, 7], at: 0 };
        assert_eq!(instr(&mut r).unwrap(), "bytes_level::Load(4, 7, 6)");
        assert_eq!(instr(&mut r).unwrap(), "bytes_level::Store(1, 6, 7)");
        assert_eq!(r.at, r.numbers.len());
    }

    #[test]
    fn framed_hoists_nested_branches_without_exponential_duplication() {
        let leaf = || Bd::Leaf(vec!["bytes_level::Load(1, 1, 0)".into()]);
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
            intern: None,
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
