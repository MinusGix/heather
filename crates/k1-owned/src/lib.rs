#![forbid(unsafe_code)]
//! A first-order subset. Slice IDs denote whole allocations at call boundaries.
//! Checking and printing share a traversal so no unchecked access can be printed.
use heather_k1_codegen::{AbiType, C99Module};
use std::collections::BTreeMap;
mod reference;
pub use reference::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Param {
    Word,
    Shared,
    Exclusive,
}
impl Param {
    pub fn abi(self) -> AbiType {
        if self == Self::Word {
            AbiType::U64
        } else {
            AbiType::U64Slice
        }
    }
}
/// Erased caller obligations. IDs refer to original parameter positions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Premise {
    SameLength(usize, usize),
    Bound { slice: usize, index: usize },
    SumFits { slice: usize, seed: usize },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Index {
    Mirror,
    Loop,
    Argument(usize),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Witness {
    LoopBound,
    Proof(usize),
}
#[derive(Clone, Debug)]
pub enum Expr {
    Lit(u64),
    Arg(usize),
    Acc,
    Len(usize),
    Index,
    Read(usize, Index, Option<Witness>),
    Add(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    Select(Box<Self>, Box<Self>, Box<Self>),
    Lt(Box<Self>, Box<Self>),
    Eq(Box<Self>, Box<Self>),
}
#[derive(Clone, Debug)]
pub enum Stmt {
    Set(Expr),
    CheckedAdd(Expr),
    Write(usize, Index, Option<Witness>, Expr),
    For(usize, Vec<Self>),
    FirstHalf(usize, Vec<Self>),
    Reverse(usize, Vec<Self>),
    ReturnIf(Expr, Expr),
    /// Transfer a slice to a fresh place. The old place is dead.
    Move(usize, usize),
}
pub struct OwnedIr {
    pub symbol: String,
    pub params: Vec<Param>,
    pub proofs: Vec<Premise>,
    pub body: Vec<Stmt>,
    pub result: Expr,
}
type Result<T> = std::result::Result<T, String>;

/// Check simultaneous actual arguments, before entering a callee. The ID
/// denotes allocation identity, not a formal parameter number.
pub fn check_call(formals: &[Param], actuals: &[(usize, Param)]) -> Result<()> {
    if formals.len() != actuals.len() {
        return Err("call arity mismatch".into());
    }
    let mut loans = BTreeMap::new();
    for (&want, &(id, have)) in formals.iter().zip(actuals) {
        if want != have && !(want == Param::Shared && have == Param::Exclusive) {
            return Err(format!("place {id}: expected {want:?}, got {have:?}"));
        }
        if want == Param::Word {
            continue;
        }
        if let Some(old) = loans.insert(id, want)
            && (old != Param::Shared || want != Param::Shared)
        {
            return Err(format!(
                "place {id}: conflicting {old:?} and {want:?} loans"
            ));
        }
    }
    Ok(())
}
struct State<'a> {
    ir: &'a OwnedIr,
    // A tombstone prevents both reuse and resurrection of a moved ID.
    places: BTreeMap<usize, Option<usize>>,
    loops: Vec<usize>,
}
impl State<'_> {
    fn slice(&self, id: usize) -> Result<usize> {
        match self.places.get(&id) {
            Some(Some(p)) => Ok(*p),
            Some(None) => Err(format!("use after move of slice {id}")),
            None => Err(format!("expected slice at {id}")),
        }
    }
    fn word(&self, p: usize) -> Result<String> {
        if self.ir.params.get(p) == Some(&Param::Word) {
            Ok(format!("x{p}"))
        } else {
            Err(format!("expected scalar at {p}"))
        }
    }
    fn index(&self) -> Result<String> {
        if self.loops.is_empty() {
            Err("index outside loop".into())
        } else {
            Ok(format!("i{}", self.loops.len()))
        }
    }
    fn access(&self, id: usize, i: Index, w: Option<Witness>, write: bool) -> Result<String> {
        let p = self.slice(id)?;
        if write && self.ir.params[p] != Param::Exclusive {
            return Err(format!("write through shared slice {id}"));
        }
        let idx = match (i, w) {
            (Index::Loop, Some(Witness::LoopBound)) if self.loops.last() == Some(&p) => {
                self.index()?
            }
            (Index::Mirror, Some(Witness::LoopBound)) if self.loops.last() == Some(&p) => {
                format!("n{p} - {} - 1", self.index()?)
            }
            (Index::Loop, Some(Witness::Proof(k)))
                if self.loops.last().is_some_and(|&q|
                    self.ir.proofs.get(k) == Some(&Premise::SameLength(q, p))) =>
            {
                self.index()?
            }
            (Index::Argument(index), Some(Witness::Proof(k)))
                if self.ir.proofs.get(k) == Some(&Premise::Bound { slice: p, index }) =>
            {
                self.word(index)?
            }
            _ => {
                return Err(format!(
                    "slice {id}: missing or mismatched bounds witness for {i:?}"
                ));
            }
        };
        Ok(format!("x{p}[{idx}]"))
    }
    fn expr(&self, e: &Expr) -> Result<String> {
        use Expr::*;
        Ok(match e {
            Lit(n) => format!("UINT64_C({n})"),
            Arg(p) => self.word(*p)?,
            Acc => "acc".into(),
            Len(p) => format!("n{}", self.slice(*p)?),
            Index => self.index()?,
            Read(p, i, w) => self.access(*p, *i, *w, false)?,
            Select(c, a, b) => format!("({} ? {} : {})", self.expr(c)?, self.expr(a)?, self.expr(b)?),
            Lt(a, b) | Add(a, b) | Mul(a, b) | Eq(a, b) => {
                let op = match e {
                    Add(..) => "+",
                    Mul(..) => "*",
                    Lt(..) => "<",
                    _ => "==",
                };
                // C comparisons produce int. Keep nested arithmetic unsigned.
                format!("((uint64_t)({} {op} {}))", self.expr(a)?, self.expr(b)?)
            }
        })
    }
    fn block(&mut self, body: &[Stmt], out: &mut String) -> Result<()> {
        for s in body {
            let pad = "    ".repeat(self.loops.len() + 1);
            let line = match s {
                Stmt::Set(e) => format!("acc = {};", self.expr(e)?),
                Stmt::CheckedAdd(e) => format!(
                    "{{ uint64_t v = {}; if (v > UINT64_MAX - acc) __builtin_trap(); acc += v; }}",
                    self.expr(e)?
                ),
                Stmt::Write(p, i, w, e) => {
                    format!("{} = {};", self.access(*p, *i, *w, true)?, self.expr(e)?)
                }
                Stmt::ReturnIf(c, e) => format!("if ({}) return {};", self.expr(c)?, self.expr(e)?),
                Stmt::Move(a, b) => {
                    let p = self.slice(*a)?;
                    if !self.loops.is_empty() {
                        return Err("move violates loop ownership invariant".into());
                    }
                    if *b < self.ir.params.len() || self.places.contains_key(b) {
                        return Err(format!("move destination {b} is not fresh"));
                    }
                    self.places.insert(*a, None);
                    self.places.insert(*b, Some(p));
                    continue;
                }
                Stmt::FirstHalf(id, inner) | Stmt::For(id, inner) | Stmt::Reverse(id, inner) => {
                    let p = self.slice(*id)?;
                    self.loops.push(p);
                    let i = self.index()?;
                    if matches!(s, Stmt::Reverse(..)) {
                        out.push_str(&format!(
                            "{pad}for (size_t {i} = n{p}; {i} != 0;) {{\n{pad}    --{i};\n"
                        ));
                    } else {
                        let divisor = if matches!(s, Stmt::FirstHalf(..)) { " / 2" } else { "" };
                        out.push_str(&format!(
                            "{pad}for (size_t {i} = 0; {i} < n{p}{divisor}; ++{i}) {{\n"
                        ));
                    }
                    self.block(inner, out)?;
                    self.loops.pop();
                    "}".into()
                }
            };
            out.push_str(&format!("{pad}{line}\n"));
        }
        Ok(())
    }
}
impl OwnedIr {
    pub fn emit(&self) -> Result<C99Module> {
        if !self.symbol.starts_with("owned_")
            || !self
                .symbol
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_')
        {
            return Err("expected owned_ C identifier".into());
        }
        let mut state = State {
            ir: self,
            places: BTreeMap::new(),
            loops: vec![],
        };
        let mut args = vec![];
        let mut code = String::from("    uint64_t acc = 0;\n    (void)acc;\n");
        for (i, p) in self.params.iter().enumerate() {
            let arg = if p.abi() == AbiType::U64 {
                format!("uint64_t x{i}")
            } else {
                state.places.insert(i, Some(i));
                code.push_str(&format!("    if (n{i} && (!x{i} || n{i} > PTRDIFF_MAX / sizeof(*x{i}) || (uintptr_t)x{i} > UINTPTR_MAX - n{i} * sizeof(*x{i}))) __builtin_trap();\n"));
                let ptr = if *p == Param::Exclusive {
                    "uint64_t *restrict "
                } else {
                    "const uint64_t *"
                };
                format!("{ptr}x{i}, size_t n{i}")
            };
            args.push(arg);
            code.push_str(&format!("    (void)x{i};\n"));
        }
        for proof in &self.proofs {
            let (p, i) = match *proof {
                Premise::SameLength(a, b) => {
                    state.slice(a)?;
                    state.slice(b)?;
                    code.push_str(&format!("    if (n{a} != n{b}) __builtin_trap();\n"));
                    continue;
                }
                Premise::Bound { slice, index } => (slice, index),
                Premise::SumFits { slice, seed } => (slice, seed),
            };
            state.slice(p)?;
            state.word(i)?;
        }
        state.block(&self.body, &mut code)?;
        if args.is_empty() {
            args.push("void".into())
        }
        let sig = format!("uint64_t {}({})", self.symbol, args.join(", "));
        let includes = "#include <stdint.h>\n#include <stddef.h>\n";
        Ok(C99Module {
            header: format!(
                "{includes}/* Caller must ensure valid spans, exclusive mutable storage and {:?}. */\n{sig};\n",
                self.proofs
            ),
            implementation: format!(
                "{includes}{sig} {{\n{code}    return {};\n}}\n",
                state.expr(&self.result)?
            ),
        })
    }
}
