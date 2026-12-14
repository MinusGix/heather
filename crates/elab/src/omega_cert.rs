//! Reflection and proof reconstruction for the first kernel-certified Omega
//! slice.
//!
//! The frontend reflects affine `Int` inequalities and equalities, sharing
//! arbitrary unrecognized subterms as opaque atoms. Explicit `omega::dot`
//! constraints remain as a low-level diagnostic boundary. Direct `<=`, `<`,
//! and `=` goals reuse recursively certified order consequences.

use heather_kernel::rc::Rc;

use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::term::{LocalSubst, Term, Type};
use heather_syntax::{Expr, Item, parse_file};

use crate::oracle::Unfold;
use crate::arithmetic::{
    Affine, AtomId, AtomTable, Coeffs as AffineCoeffs, Domain, ReflectedConstraint, Relation,
};
use crate::cutsat::{
    Limits as CutLimits, Outcome as CutOutcome,
    Problem as CutProblem,
};
use crate::omega::{Coeffs, Derivation, DerivationId, Interval, LinearExpr, Outcome, Problem, Z};
use crate::{Cx, Elaborator};
use crate::gendefs::GeneratedDefs;

pub(crate) struct CertificateScope<'a> {
    depth: &'a std::cell::Cell<usize>,
    outer: usize,
}

impl<'a> CertificateScope<'a> {
    pub(crate) fn enter(depth: &'a std::cell::Cell<usize>) -> Self {
        let outer = depth.get();
        depth.set(outer + 1);
        Self { depth, outer }
    }
}

impl Drop for CertificateScope<'_> {
    fn drop(&mut self) {
        self.depth.set(self.outer);
    }
}

pub(crate) enum DirectGoalStep {
    Trivial,
    NatLe { left: Rc<Term>, right: Rc<Term> },
    NatLt { left: Rc<Term>, right: Rc<Term> },
    IntLe { left: Rc<Term>, right: Rc<Term> },
    IntLt { left: Rc<Term>, right: Rc<Term> },
    NatEq { left: Rc<Term>, right: Rc<Term> },
    IntEq { left: Rc<Term>, right: Rc<Term> },
    Negated { dom: Type },
    NatSubElim { k: usize, a: Rc<Term>, b: Rc<Term> },
    NatDiseqElim { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term> },
    IntDiseqElim { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term> },
}

pub(crate) enum CertBody {
    /// Kernel term constructed directly by [`crate::omega_term::OmegaTermBuilder`]
    /// without text rendering, parsing, or surface re-elaboration.
    Direct(Rc<Term>),
    /// Direct top-level goal wrapper elaborated without parsing or re-elaborating
    /// goal operands from surface text.
    DirectGoal(DirectGoalStep),
    /// Surface expression for logical splits, CutSat, and quotation fallback.
    Expr(Expr),
}

pub(crate) struct Certificate {
    pub body: CertBody,
    pub source: String,
    pub report: OmegaReport,
    /// The atom list `source` names [`ATOMS`] for, spelled out: the caller
    /// binds it once, so the checker meets one list rather than one per row.
    /// `None` when `source` does not use the name.
    pub atoms: Option<String>,
    /// A Bool-guard round's facts (`split_bool_guards`): what the caller
    /// binds before checking, and the facts it settles while it does.
    pub guards: Option<GuardRound>,
}

/// A fact the caller binds before checking a certificate: `term` (a fact
/// already in scope) at `ty`, its guard's definition unfolded.
pub(crate) struct GuardAlias {
    pub name: String,
    pub term: Rc<Term>,
    pub ty: Type,
    pub level: Level,
}

pub(crate) struct GuardRound {
    pub aliases: Vec<GuardAlias>,
    /// The names of the facts the round reads: no `omega` inside the
    /// certificate reads them again.
    pub settles: Vec<String>,
}

/// The name a certificate uses for its atom list (`Certificate::atoms`).
pub(crate) const ATOMS: &str = "__omega_atoms";

pub(crate) fn parse_generated_expr(source: &str) -> Result<Expr, String> {
    timed(|p| &mut p.parse_ns, crate::stats::Timer::OmegaParse, || {
        parse_generated_expr_untimed(source)
    })
}

/// A certificate's atom list (`Certificate::atoms`) and the type it is
/// checked at: an empty list infers no element type.
pub(crate) fn parse_atom_list(literal: &str) -> Result<(heather_syntax::Ty, Expr), String> {
    let wrapper = format!("theorem __omega_generated(): list::List<int::Int> {{ {literal} }}");
    let mut file = parse_file(&wrapper).map_err(|error| error.msg)?;
    let Some(Item::Decl(decl)) = file.items.pop() else {
        return Err("the generated Omega atom list did not parse".into());
    };
    Ok((decl.result, *decl.body.result))
}

fn parse_generated_expr_untimed(source: &str) -> Result<Expr, String> {
    let wrapper = format!("theorem __omega_generated(): 0 = 0 {{ {source} }}");
    let mut file = parse_file(&wrapper).map_err(|error| error.msg)?;
    let Some(Item::Decl(decl)) = file.items.pop() else {
        return Err("the generated Omega proof wrapper did not parse as a theorem".into());
    };
    Ok(*decl.body.result)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmegaResidualConstraint {
    pub coefficients: Vec<Z>,
    pub lower: Option<Z>,
    pub upper: Option<Z>,
    pub rendered: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmegaReport {
    pub atoms: usize,
    pub atom_labels: Vec<String>,
    pub assumptions: usize,
    pub reachable_derivations: usize,
    pub total_derivations: usize,
    pub discarded_derivations: usize,
    pub logical_splits: usize,
    pub stats: crate::omega::Stats,
    pub used_lemmas: Vec<&'static str>,
    pub residual: Vec<OmegaResidualConstraint>,
    pub cutsat: Option<CutSatReport>,
    pub phases: OmegaPhases,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutSatReport {
    pub reachable_derivations: usize,
    pub total_derivations: usize,
    pub stats: crate::cutsat::Stats,
}

/// Where one `omega` invocation's wall time went. Search phases are measured
/// inside [`reconstruct`]; `reconstruct_ns` and `check_ns` are stamped by the
/// dispatcher in `lib.rs` around the whole reconstruction and around the
/// checking of the generated certificate. `check_ns` is inclusive: a
/// certificate that re-invokes `omega` (`le_of_not_lt(… ⊢ omega)`) pays for
/// those nested invocations inside it, so `depth` says which reports are
/// inner ones.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct OmegaPhases {
    pub depth: usize,
    pub source_len: usize,
    pub reflect_ns: u64,
    pub omega_search_ns: u64,
    pub cutsat_search_ns: u64,
    pub render_ns: u64,
    pub parse_ns: u64,
    pub reconstruct_ns: u64,
    pub check_ns: u64,
    /// Locals the reconstruction resolved and read as candidate facts,
    /// summed over every reading of the context (each split reads it
    /// again). A count, not a time: what `omega_only(h…)` bounds by its
    /// list (issues/omega-listed-facts-only.md).
    pub locals_read: u64,
}

thread_local! {
    static PHASES: std::cell::Cell<OmegaPhases> = std::cell::Cell::new(OmegaPhases::default());
}

/// Run `f`, adding its duration to the named phase of the reconstruction in
/// progress. Reconstructions never nest (nested `omega` uses happen while the
/// outer certificate is *checked*, after its reconstruction returned), so one
/// thread-local accumulator per thread is enough.
///
/// The bracket is the registry's (`docs/infrastructure/instrumentation-design.md` §3), read
/// twice: the registry gets the phase's **exclusive** self time, for the
/// per-declaration columns of the dump, and the per-invocation accumulator
/// keeps the **inclusive** elapsed time it always kept, so an `OmegaReport`
/// still says what it said.
fn timed<T>(
    phase: fn(&mut OmegaPhases) -> &mut u64,
    timer: crate::stats::Timer,
    f: impl FnOnce() -> T,
) -> T {
    let guard = crate::stats::guard(timer);
    let out = f();
    let ns = guard.finish();
    add_phase(phase, ns);
    out
}

/// Add `ns` to one field of the reconstruction in progress.
fn add_phase(phase: fn(&mut OmegaPhases) -> &mut u64, ns: u64) {
    PHASES.with(|c| {
        let mut phases = c.get();
        *phase(&mut phases) = phase(&mut phases).saturating_add(ns);
        c.set(phases);
    });
}

/// Zero the phase accumulator; the dispatcher calls this before [`reconstruct`].
pub(crate) fn reset_phases() {
    PHASES.with(|c| c.set(OmegaPhases::default()));
}

/// The phases accumulated since [`reset_phases`].
pub(crate) fn phases() -> OmegaPhases {
    PHASES.with(|c| c.get())
}

fn wrapper_report(lemma: &'static str, logical_splits: usize) -> OmegaReport {
    OmegaReport {
        atoms: 0,
        atom_labels: Vec::new(),
        assumptions: 0,
        reachable_derivations: 0,
        total_derivations: 0,
        discarded_derivations: 0,
        logical_splits,
        stats: crate::omega::Stats::default(),
        used_lemmas: vec![lemma],
        residual: Vec::new(),
        cutsat: None,
        phases: OmegaPhases::default(),
    }
}

fn reconstruction_lemmas(source: &str) -> Vec<&'static str> {
    use crate::omega_term::RECONSTRUCTION_CANDIDATES as CANDIDATES;
    // Single-pass scan over `source` for `omega::…(` and `int::Int::…(` calls,
    // preserving `CANDIDATES`'s canonical order with zero per-lemma allocations.
    let mut seen = [false; CANDIDATES.len()];
    let bytes = source.as_bytes();
    let mut pos = 0;
    while pos < bytes.len() {
        let rest = &source[pos..];
        let next_omega = rest.find("omega::");
        let next_int = rest.find("int::Int::");
        let rel = match (next_omega, next_int) {
            (Some(a), Some(b)) => a.min(b),
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => break,
        };
        let start = pos + rel;
        let tail = &source[start..];
        let prefix_len = if tail.starts_with("omega::") { 7 } else { 10 };
        let mut end = start + prefix_len;
        while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
            end += 1;
        }
        if end < bytes.len() && bytes[end] == b'(' {
            let ident = &source[start..end];
            for (idx, &cand) in CANDIDATES.iter().enumerate() {
                if !seen[idx] && cand == ident {
                    seen[idx] = true;
                    break;
                }
            }
            pos = end + 1;
        } else {
            pos = start + prefix_len;
        }
    }
    CANDIDATES
        .iter()
        .enumerate()
        .filter_map(|(idx, &lemma)| seen[idx].then_some(lemma))
        .collect()
}

#[derive(Clone)]
struct ReflectedAssumption {
    name: String,
    term: Rc<Term>,
    coeffs: Coeffs,
    coeffs_term: Rc<Term>,
    coeffs_source: String,
    interval: Interval,
    atoms: Rc<Term>,
    atoms_source: String,
}

#[derive(Clone)]
struct InitialAssumption {
    row_source: String,
    lower: Option<String>,
    upper: Option<String>,
    exact: Option<String>,
    /// A `≠` fact: no bounds, and a proof of
    /// `dot(row, atoms) + c ≠ 0` with `c = -interval`'s exact value. Only
    /// CutSat reads it; such facts come after every bounded one, so Omega's
    /// assumption indices are positions in the bounded prefix.
    disequality: Option<String>,
}

fn indexed_atom_labels(count: usize) -> Vec<String> {
    (0..count).map(|index| format!("atom[{index}]")).collect()
}

fn render_linear(coefficients: &[Z], atom_labels: &[String]) -> String {
    let mut rendered = String::new();
    for (index, &coefficient) in coefficients.iter().enumerate() {
        if coefficient == 0 {
            continue;
        }
        let atom = atom_labels
            .get(index)
            .cloned()
            .unwrap_or_else(|| format!("aux[{}]", index - atom_labels.len()));
        let magnitude = coefficient.unsigned_abs();
        let term = if magnitude == 1 {
            atom
        } else {
            format!("{magnitude} * {atom}")
        };
        if rendered.is_empty() {
            if coefficient < 0 {
                rendered.push('-');
            }
            rendered.push_str(&term);
        } else if coefficient < 0 {
            rendered.push_str(" - ");
            rendered.push_str(&term);
        } else {
            rendered.push_str(" + ");
            rendered.push_str(&term);
        }
    }
    if rendered.is_empty() {
        rendered.push('0');
    }
    rendered
}

fn render_residual(
    coefficients: &[Z],
    lower: Option<Z>,
    upper: Option<Z>,
    atom_labels: &[String],
) -> String {
    let linear = render_linear(coefficients, atom_labels);
    match (lower, upper) {
        (Some(lower), Some(upper)) if lower == upper => format!("{linear} = {lower}"),
        (Some(lower), Some(upper)) => format!("{lower} <= {linear} <= {upper}"),
        (Some(lower), None) => format!("{lower} <= {linear}"),
        (None, Some(upper)) => format!("{linear} <= {upper}"),
        (None, None) => linear,
    }
}

#[derive(Clone)]
enum Evidence {
    /// Fact already proving the reflected Int relation (`Int::Le`, `Int::Lt`, `Int::Eq`, `Int::Ne`).
    Direct { term: Rc<Term>, name: String },
    NatLeToInt { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NatLtToInt { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NatEqToInt { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NotIntLe { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NotIntLt { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NotNatLe { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NotNatLt { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    NotNatEq { left: Rc<Term>, right: Rc<Term>, proof: Rc<Term>, name: String },
    WordRange { nat_term: Rc<Term>, width: Z, word_term: Rc<Term> },
    NatDivLower { dividend: Rc<Term>, divisor_pred: Z },
    NatDivUpper { dividend: Rc<Term>, divisor_pred: Z },
    IntDivLower { dividend: Rc<Term>, divisor: Z },
    IntDivUpper { dividend: Rc<Term>, divisor: Z },
}

#[derive(Clone)]
enum AffineSyntax {
    Const {
        value: Z,
    },
    Atom {
        index: AtomId,
    },
    Mod {
        dividend_term: Rc<Term>,
        divisor: Z,
        expanded: Box<AffineSyntax>,
    },
    DivZero {
        dividend_term: Rc<Term>,
    },
    ModZero {
        dividend_term: Rc<Term>,
        dividend: Box<AffineSyntax>,
    },
    NatMod {
        dividend_term: Rc<Term>,
        divisor_term: Rc<Term>,
        expanded: Box<AffineSyntax>,
    },
    NatDivZero {
        dividend_term: Rc<Term>,
    },
    NatModZero {
        dividend_term: Rc<Term>,
        dividend: Box<AffineSyntax>,
    },
    Add {
        left: Box<AffineSyntax>,
        right: Box<AffineSyntax>,
    },
    Neg {
        inner: Box<AffineSyntax>,
    },
    NatAdd {
        left_nat: Rc<Term>,
        right_nat: Rc<Term>,
        left: Box<AffineSyntax>,
        right: Box<AffineSyntax>,
    },
    NatScale {
        factor: Z,
        factor_on_left: bool,
        factor_nat: Rc<Term>,
        inner_nat: Rc<Term>,
        inner: Box<AffineSyntax>,
    },
    Scale {
        factor: Z,
        factor_on_left: bool,
        inner: Box<AffineSyntax>,
    },
}

struct Normalized {
    source: String,
    linear: LinearExpr,
    row_source: String,
    proof: String,
}

struct NormalizedTerm {
    term: Rc<Term>,
    linear: LinearExpr,
    row: Rc<Term>,
    proof: Rc<Term>,
}

#[derive(Clone)]
struct ReflectedAtom {
    /// Underlying `Nat` term if `is_nat`, else `Int` term.
    /// For `Int::mod` / `Nat::mod`, this is the quotient `div(dividend, divisor)` term.
    term: Rc<Term>,
    is_nat: bool,
    division: Option<DivisionAtom>,
}

#[derive(Clone)]
struct DivisionAtom {
    dividend: AffineSyntax,
    dividend_term: Rc<Term>,
    divisor: Z,
    natural: bool,
}

#[derive(Clone)]
struct BoundProof {
    row_source: String,
    interval: Interval,
    lower: Option<String>,
    upper: Option<String>,
    exact: Option<String>,
}

#[derive(Clone)]
struct BoundTermProof {
    row: Rc<Term>,
    interval: Interval,
    lower: Option<Rc<Term>>,
    upper: Option<Rc<Term>>,
    exact: Option<Rc<Term>>,
}

/// Read a syntactic natural literal (`Zero`, `NatLit`, `Succ^k(...)`) directly from a kernel [`Term`].
pub(crate) fn term_nat_value(tm: &Term) -> Option<Z> {
    let mut succs: Z = 0;
    let mut cur = tm;
    while let Term::Succ(inner) = cur {
        succs = succs.checked_add(1)?;
        cur = inner;
    }
    let base = match cur {
        Term::Zero => 0,
        Term::NatLit(n) => Z::try_from(n.as_u128()?).ok()?,
        _ => return None,
    };
    base.checked_add(succs)
}

/// Read a syntactic integer literal (`OfNat(k)` or `NegSucc(k)`) directly from a kernel [`Term`].
fn term_int_value(elab: &Elaborator, tm: &Term) -> Option<Z> {
    let (of_nat, inner) = int_ctor_payload(elab, tm)?;
    let n = term_nat_value(inner)?;
    if of_nat {
        Some(n)
    } else {
        n.checked_add(1)?.checked_neg()
    }
}

/// Syntactic equality for atom interning that ignores `@` vs annotated projection/application variants.
/// Syntactic equality for atom interning that ignores `@` vs annotated
/// projection/application/pair/injection variants and proof-irrelevant tags.
pub(crate) fn terms_same_atom(a: &Term, b: &Term) -> bool {
    if a == b {
        return true;
    }
    if matches!((a, b), (Term::SRefl { .. }, Term::SRefl { .. }) | (Term::Triv { .. }, Term::Triv { .. })) {
        return true;
    }
    if let (Term::Succ(pa), Term::Succ(pb)) = (a, b) {
        return terms_same_atom(pa, pb);
    }
    if let (Some((fa, pa)), Some((fb, pb))) = (crate::spelling::proj_of(a), crate::spelling::proj_of(b)) {
        return fa == fb && terms_same_atom(pa, pb);
    }
    if let (Some((fa, aa)), Some((fb, ab))) = (crate::spelling::app_of(a), crate::spelling::app_of(b)) {
        return terms_same_atom(fa, fb) && terms_same_atom(aa, ab);
    }
    if let (Some((la, va)), Some((lb, vb))) = (crate::spelling::inj_of(a), crate::spelling::inj_of(b)) {
        return la == lb && terms_same_atom(va, vb);
    }
    if let (Some((a1, a2)), Some((b1, b2))) = (crate::spelling::pair_of(a), crate::spelling::pair_of(b)) {
        return terms_same_atom(a1, b1) && terms_same_atom(a2, b2);
    }
    false
}

fn atom_label(elab: &Elaborator, cx: &Cx, atom: &ReflectedAtom) -> String {
    if atom.is_nat {
        nat_term_source(elab, cx, &atom.term)
            .unwrap_or_else(|_| elab.display_rough_term(cx, &atom.term, &[]))
    } else {
        int_term_source(elab, cx, &atom.term)
            .unwrap_or_else(|_| elab.display_rough_term(cx, &atom.term, &[]))
    }
}

fn atom_source(elab: &Elaborator, cx: &Cx, atom: &ReflectedAtom) -> Result<String, String> {
    if atom.is_nat {
        Ok(format!("int::OfNat({})", nat_term_source(elab, cx, &atom.term)?))
    } else {
        int_term_source(elab, cx, &atom.term)
    }
}

pub(crate) fn named_args<'a>(elab: &Elaborator, t: &'a Term, wanted: &str) -> Option<Vec<&'a Rc<Term>>> {
    let mut head = t;
    let mut depth = 0usize;
    while let Some((fun, _)) = crate::spelling::app_of(head) {
        depth += 1;
        head = fun;
    }
    let Term::GlobalTm {
        var,
        subst: LocalSubst { terms, .. },
    } = head
    else {
        return None;
    };
    if !terms.is_empty() {
        return None;
    }
    let abs = elab.global_abs_of(*var)?;
    let want_abs = if let Some(&cached) = elab.memos.canon_abs.borrow().get(wanted) {
        cached
    } else {
        let resolved = elab.global_abs(wanted)?;
        elab.memos.canon_abs.borrow_mut().insert(wanted.to_string(), resolved);
        resolved
    };
    if abs != want_abs {
        return None;
    }
    let mut args = Vec::with_capacity(depth);
    let mut cur = t;
    while let Some((fun, arg)) = crate::spelling::app_of(cur) {
        args.push(arg);
        cur = fun;
    }
    args.reverse();
    Some(args)
}

fn relation_args<'a>(elab: &Elaborator, ty: &'a Type) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "int::Int::Le")?;
    let [left, right] = args.as_slice() else {
        return None;
    };
    Some((left, right))
}

fn strict_relation_args<'a>(
    elab: &Elaborator,
    ty: &'a Type,
) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "int::Int::Lt")?;
    let [left, right] = args.as_slice() else {
        return None;
    };
    Some((left, right))
}

fn nat_relation_args<'a>(elab: &Elaborator, ty: &'a Type) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "nat::Nat::Le")?;
    let [left, right] = args.as_slice() else {
        return None;
    };
    Some((left, right))
}

fn nat_strict_relation_args<'a>(
    elab: &Elaborator,
    ty: &'a Type,
) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "nat::Nat::Lt")?;
    let [left, right] = args.as_slice() else {
        return None;
    };
    Some((left, right))
}

fn equality_args<'a>(
    elab: &Elaborator,
    cx: &Cx,
    ty: &'a Type,
) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::Id { ty, lhs, rhs, .. } = ty else {
        return None;
    };
    (elab.display_type(cx, ty) == "Int").then_some((lhs, rhs))
}

fn nat_equality_args<'a>(
    elab: &Elaborator,
    cx: &Cx,
    ty: &'a Type,
) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::Id { ty, lhs, rhs, .. } = ty else {
        return None;
    };
    (elab.display_type(cx, ty) == "Nat").then_some((lhs, rhs))
}

fn int_divides_args<'a>(elab: &Elaborator, ty: &'a Type) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "int::Int::Divides")?;
    let [divisor, dividend] = args.as_slice() else {
        return None;
    };
    Some((divisor, dividend))
}

fn nat_divides_args<'a>(elab: &Elaborator, ty: &'a Type) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "nat::Nat::Divides")?;
    let [divisor, dividend] = args.as_slice() else {
        return None;
    };
    Some((divisor, dividend))
}

pub(crate) fn negated_domain(elab: &Elaborator, cx: &Cx, ty: &Type) -> Option<Type> {
    if let Type::El { level, tm } = ty {
        let args = named_args(elab, tm, "logic::Not")?;
        let [domain] = args.as_slice() else {
            return None;
        };
        return Some(Type::El {
            level: level.clone(),
            tm: Rc::clone(domain),
        });
    }
    let Type::Pi { dom, cod, .. } = ty else {
        return None;
    };
    let cod_is_false = matches!(&**cod, Type::Empty { .. } | Type::SEmpty { .. })
        || matches!(&**cod, Type::El { tm, .. } if named_args(elab, tm, "logic::False").is_some())
        || elab.display_type(cx, ty).ends_with(" -> False");
    cod_is_false.then(|| (**dom).clone())
}

/// Whether `ty` is a relation this frontend reflects as stated: `<=`, `<`
/// or `=` at `Int` or `Nat`, an equality possibly still a code.
fn reads_as_relation(elab: &Elaborator, cx: &Cx, ty: &Type) -> bool {
    let decoded = crate::inductive::decoded(ty);
    relation_args(elab, ty).is_some()
        || strict_relation_args(elab, ty).is_some()
        || nat_relation_args(elab, ty).is_some()
        || nat_strict_relation_args(elab, ty).is_some()
        || equality_args(elab, cx, &decoded).is_some()
        || nat_equality_args(elab, cx, &decoded).is_some()
}

/// An order at `Int` or `Nat` as written, not unfolded: whether it is at
/// `Nat`, whether it is strict, and its two sides. `nlinarith` multiplies
/// these (docs/tactics/nonlinear-arithmetic-design.md §4.4).
/// A head β-redex is read through its contractum, as [`push_conjuncts`] does.
pub(crate) fn integral_order(elab: &Elaborator, ty: &Type) -> Option<(bool, bool, Rc<Term>, Rc<Term>)> {
    let contracted = crate::spelling::beta_head_ty(ty);
    let ty = contracted.as_ref().unwrap_or(ty);
    let found = |nat, strict, sides: Option<(&Rc<Term>, &Rc<Term>)>| sides.map(|(l, r)| (nat, strict, Rc::clone(l), Rc::clone(r)));
    found(false, false, relation_args(elab, ty))
        .or_else(|| found(false, true, strict_relation_args(elab, ty)))
        .or_else(|| found(true, false, nat_relation_args(elab, ty)))
        .or_else(|| found(true, true, nat_strict_relation_args(elab, ty)))
}

/// The two sides of a relation this frontend reflects, as `linarith` at
/// `Int` and `Nat` reads them (docs/tactics/linarith-design.md §8): `<=`, `<` or `=`
/// at either, its negation, or a defined proposition that unfolds to one;
/// `true` for `Nat`. A head β-redex is read through its contractum, as
/// [`push_conjuncts`] does.
pub(crate) fn integral_sides(elab: &Elaborator, cx: &Cx, ty: &Type) -> Option<(bool, Rc<Term>, Rc<Term>)> {
    let contracted = crate::spelling::beta_head_ty(ty);
    let ty = contracted.as_ref().unwrap_or(ty);
    let stated = |ty: &Type| {
        let decoded = crate::inductive::decoded(ty);
        let int = relation_args(elab, ty)
            .or_else(|| strict_relation_args(elab, ty))
            .or_else(|| equality_args(elab, cx, &decoded));
        let nat = || {
            nat_relation_args(elab, ty)
                .or_else(|| nat_strict_relation_args(elab, ty))
                .or_else(|| nat_equality_args(elab, cx, &decoded))
        };
        match int {
            Some((l, r)) => Some((false, Rc::clone(l), Rc::clone(r))),
            None => nat().map(|(l, r)| (true, Rc::clone(l), Rc::clone(r))),
        }
    };
    let relation = |ty: &Type| {
        stated(ty).or_else(|| {
            unfolded_proposition(elab, cx, ty, |ty| reads_as_relation(elab, cx, ty)).and_then(|ty| stated(&ty))
        })
    };
    relation(ty).or_else(|| relation(&negated_domain(elab, cx, ty)?))
}


/// The relation a defined proposition unfolds to
/// (issues/omega-unfolds-defined-propositions.md): `Rat::Le(x, y)` is
/// `x.num * y.den.int() <= y.num * x.den.int()`. Its head is unfolded step by
/// step and the first reduct `reads` accepts is kept, not the weak head
/// normal form, which would unfold `Le` itself into its recursor; then the
/// arguments, which arrive as passed (`Rat::ofInt(0).num`), are simplified as a
/// goal's are. Only an applied global that is not a type former is asked: a
/// local `x: Rat` or `l: List<Int>` is data, and asking it would cost every
/// call a reduction per binder.
pub(crate) fn unfolded_proposition(
    elab: &Elaborator,
    cx: &Cx,
    ty: &Type,
    reads: impl Fn(&Type) -> bool,
) -> Option<Type> {
    let Type::El { level, tm } = ty else {
        return None;
    };
    if !head_is_global(tm) || elab.display_tag_of(ty).is_some() {
        return None;
    }
    let oracle = elab.goal_oracle();
    let unfolded = oracle.unfold_to(&cx.gamma, tm, Unfold::Proposition, |reduct| {
        let unfolded = Type::El { level: level.clone(), tm: Rc::new(reduct) };
        reads(&unfolded).then_some(unfolded)
    })?;
    let decoded = crate::inductive::decoded(&unfolded);
    Some(crate::goal_combinators::simplify_goal(elab, cx, &decoded))
}

fn dot_args<'a>(elab: &Elaborator, tm: &'a Term) -> Option<(&'a Rc<Term>, &'a Rc<Term>)> {
    let args = named_args(elab, tm, "omega::dot")?;
    let [coeffs, atoms] = args.as_slice() else {
        return None;
    };
    Some((coeffs, atoms))
}

pub(crate) fn integer_source(source: &str) -> Option<Z> {
    let source = source.strip_prefix("int::").unwrap_or(source);
    let compact: String = source.chars().filter(|c| !c.is_whitespace()).collect();
    if let Ok(value) = compact.parse() {
        return Some(value);
    }
    if let Some(value) = nat_lit_value(&compact) {
        return Some(value);
    }
    // `nat_term_source` deliberately preserves kernel constructors instead
    // of asking the surface printer to turn a numeral back into decimal.
    // Keep that stable spelling usable as a literal too: otherwise a
    // structural divisor becomes an opaque atom and never receives its
    // certified division bounds.
    let mut structural = compact.as_str();
    let mut value = 0i128;
    while let Some(inner) = structural
        .strip_prefix("Succ(")
        .and_then(|s| s.strip_suffix(')'))
    {
        value = value.checked_add(1)?;
        structural = inner;
    }
    if structural == "0" {
        return Some(value);
    }
    if let Some(inner) = compact
        .strip_prefix("OfNat(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return nat_lit_value(inner);
    }
    if let Some(inner) = compact
        .strip_prefix("NegSucc(")
        .and_then(|s| s.strip_suffix(')'))
    {
        let payload = nat_lit_value(inner)?;
        return payload.checked_add(1)?.checked_neg();
    }
    None
}

struct ListParser<'a> {
    input: &'a [u8],
    cursor: usize,
}

impl<'a> ListParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input: input.as_bytes(),
            cursor: 0,
        }
    }

    fn spaces(&mut self) {
        while self
            .input
            .get(self.cursor)
            .is_some_and(u8::is_ascii_whitespace)
        {
            self.cursor += 1;
        }
    }

    fn token(&mut self, token: &[u8]) -> bool {
        self.spaces();
        if self.input.get(self.cursor..self.cursor + token.len()) == Some(token) {
            self.cursor += token.len();
            true
        } else {
            false
        }
    }

    fn signed_number(&mut self) -> Option<Z> {
        self.spaces();
        let start = self.cursor;
        if self.input.get(self.cursor) == Some(&b'-') {
            self.cursor += 1;
        }
        let digits = self.cursor;
        while self.input.get(self.cursor).is_some_and(u8::is_ascii_digit) {
            self.cursor += 1;
        }
        (self.cursor > digits).then(|| {
            std::str::from_utf8(&self.input[start..self.cursor])
                .ok()?
                .parse()
                .ok()
        })?
    }

    /// A [`nat_lit`] spelling up to the parenthesis that closes its
    /// constructor, which is left for the caller.
    fn nat_lit(&mut self) -> Option<Z> {
        let start = self.cursor;
        let mut depth = 0usize;
        while let Some(&byte) = self.input.get(self.cursor) {
            match byte {
                b'(' => depth += 1,
                b')' if depth == 0 => break,
                b')' => depth -= 1,
                _ => {}
            }
            self.cursor += 1;
        }
        let compact: String = std::str::from_utf8(&self.input[start..self.cursor])
            .ok()?
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect();
        nat_lit_value(&compact)
    }

    fn integer(&mut self) -> Option<Z> {
        if self.token(b"OfNat") || self.token(b"int::OfNat") {
            self.token(b"(").then_some(())?;
            let value = self.nat_lit()?;
            if !self.token(b")") {
                return None;
            }
            return Some(value);
        }
        if self.token(b"NegSucc") || self.token(b"int::NegSucc") {
            self.token(b"(").then_some(())?;
            let payload = self.nat_lit()?;
            if !self.token(b")") {
                return None;
            }
            return payload.checked_add(1)?.checked_neg();
        }
        self.signed_number()
    }

    fn list(&mut self, out: &mut Vec<Z>) -> Option<()> {
        if self.token(b"Nil") || self.token(b"list::Nil") {
            // The source speller writes `Nil<int::Int>` where nothing in the
            // spelling infers the element type
            // (issues/omega-certificate-drops-type-arguments.md).
            return self.type_arguments();
        }
        if !(self.token(b"Cons") || self.token(b"list::Cons")) || !self.token(b"(") {
            return None;
        }
        out.push(self.integer()?);
        if !self.token(b",") {
            return None;
        }
        self.list(out)?;
        self.token(b")").then_some(())
    }
}

impl ListParser<'_> {
    /// An optional `<…>` after a constructor, skipped: balanced on `<`/`>`,
    /// with an arrow's `>` not counted.
    fn type_arguments(&mut self) -> Option<()> {
        if !self.token(b"<") {
            return Some(());
        }
        let mut depth = 1usize;
        while depth > 0 {
            let c = *self.input.get(self.cursor)?;
            let arrow = c == b'>' && self.cursor > 0 && self.input[self.cursor - 1] == b'-';
            match c {
                b'<' => depth += 1,
                b'>' if !arrow => depth -= 1,
                _ => {}
            }
            self.cursor += 1;
        }
        Some(())
    }
}

fn coefficient_source(source: &str) -> Option<Vec<Z>> {
    let mut parser = ListParser::new(source);
    let mut out = Vec::new();
    parser.list(&mut out)?;
    parser.spaces();
    (parser.cursor == parser.input.len()).then_some(out)
}

/// Give shadowed binders source names for both reconstruction and checking.
/// Only the surface name table changes: the kernel context, alias terms and
/// goal keep their original de Bruijn indices. This lets a certificate use an
/// outer fact without spelling its variable as an unrelated inner binder.
///
/// A generated binder (`#p1`, the variable a nested pattern binds before the
/// written name aliases it; `#ih`) gets a name too, `__omega_hidden_N`: a
/// fact's type can mention one, and spelled raw it stopped the call with
/// "unexpected character '#'"
/// (issues/omega-unspellable-local-in-scope.md). Such a binder is still not
/// read as a fact itself ([`local_fact_entries`]).
pub(crate) fn source_context(cx: &Cx) -> std::borrow::Cow<'_, Cx> {
    source_context_naming(cx, false)
}

/// [`source_context`], with every generated binder named as well: what
/// `omega` retries with when a certificate spelled a generated name and did
/// not parse. Only then, since a generated binder is also a structure's
/// instance dictionary, whose operations `ring` and `omega` itself read by
/// the spelling the plain context gives them.
pub(crate) fn source_context_naming(cx: &Cx, hidden: bool) -> std::borrow::Cow<'_, Cx> {
    let renamed: Vec<_> = cx.names.iter().enumerate().filter_map(|(pos, name)| {
        if name.starts_with('#') {
            return hidden.then_some(pos);
        }
        (cx.names.iter().skip(pos + 1).any(|later| later == name)
            || cx.aliases.iter_inner().any(|alias| alias.name == *name && alias.depth > pos))
            .then_some(pos)
    }).collect();
    if renamed.is_empty() {
        return std::borrow::Cow::Borrowed(cx);
    }
    let mut used: std::collections::HashSet<String> = cx.names.iter().map(str::to_string)
        .chain(cx.aliases.iter_inner().map(|alias| alias.name.clone())).collect();
    let mut fresh = std::collections::HashMap::new();
    let mut next = 0;
    for pos in renamed {
        let prefix = if cx.names.iter().nth(pos).is_some_and(|name| name.starts_with('#')) { HIDDEN } else { "__omega_local_" };
        loop {
            let name = format!("{prefix}{next}");
            next += 1;
            if used.insert(name.clone()) {
                fresh.insert(pos, name);
                break;
            }
        }
    }
    let mut named = cx.clone();
    let mut pos = 0;
    named.names = cx.names.renamed(|name| {
        let new = fresh.remove(&pos).unwrap_or_else(|| name.to_string());
        pos += 1;
        new
    });
    std::borrow::Cow::Owned(named)
}

/// The prefix [`source_context`] names a generated binder by.
const HIDDEN: &str = "__omega_hidden_";

// Resolve each visible name once through the same binder/alias precedence as
// ordinary expressions. Alias types are weakened to this context by resolve.
// A hidden binder (`#ih`, a `match`'s induction hypothesis) is left out: a
// certificate is source, and source cannot name it. A conjunction is listed
// as its conjuncts, at every depth, each named by its projection path
// (`h.right.left`): a certificate cites only the ones it uses
// (issues/omega-nested-conjunction-facts.md).
pub(crate) fn local_facts(elab: &Elaborator, cx: &Cx) -> Vec<(String, Type)> {
    local_fact_entries(elab, cx).into_iter().map(|fact| (fact.name, fact.ty)).collect()
}

/// The narrowed spelling of `omega(h…)`: reads only the listed facts and
/// what its own certificate binds (issues/omega-listed-facts-only.md).
pub(crate) const OMEGA_ONLY: &str = "omega_only";

/// What an `omega_only(h…)` call may read of the context it was written in:
/// the binders and aliases from `names` and `aliases` on (the facts its
/// arguments were bound as, then whatever its certificate binds), and of
/// those before, only the ones `listed` names. Set for the call's extent in
/// [`DynamicScope::omega_only`](crate::lifetimes::DynamicScope), so the
/// certificate's inner calls (a disequality's branches, a guard round's
/// `omega`s) read the same narrowed context.
#[derive(Debug)]
pub(crate) struct Narrowing {
    pub(crate) names: usize,
    pub(crate) aliases: usize,
    pub(crate) listed: std::collections::HashSet<String>,
}

/// A fact `local_facts` lists, with its evidence and its type's level.
pub(crate) struct LocalFact {
    pub(crate) name: String,
    pub(crate) term: Rc<Term>,
    pub(crate) ty: Type,
    pub(crate) level: Level,
    unfolded_rel: std::cell::OnceCell<Option<Type>>,
    sides: std::cell::OnceCell<Option<(bool, Rc<Term>, Rc<Term>)>>,
}

impl LocalFact {
    /// Cached result of unfolding `self.ty` as a defined proposition to a
    /// relation or negated relation. Computed at most once per `omega` call.
    fn unfolded_relation(&self, elab: &Elaborator, cx: &Cx) -> Option<&Type> {
        self.unfolded_rel
            .get_or_init(|| {
                let reads = |ty: &Type| {
                    reads_as_relation(elab, cx, ty) || negated_domain(elab, cx, ty).is_some()
                };
                unfolded_proposition(elab, cx, &self.ty, reads)
            })
            .as_ref()
    }

    /// Cached [`integral_sides`] of `self.ty`, reusing [`Self::unfolded_relation`]
    /// so `split_*` passes never re-unfold non-relation propositions.
    fn integral_sides(&self, elab: &Elaborator, cx: &Cx) -> Option<&(bool, Rc<Term>, Rc<Term>)> {
        self.sides
            .get_or_init(|| {
                let contracted = crate::spelling::beta_head_ty(&self.ty);
                let ty = contracted.as_ref().unwrap_or(&self.ty);
                let stated = |ty: &Type| {
                    let decoded = crate::inductive::decoded(ty);
                    let int = relation_args(elab, ty)
                        .or_else(|| strict_relation_args(elab, ty))
                        .or_else(|| equality_args(elab, cx, &decoded));
                    let nat = || {
                        nat_relation_args(elab, ty)
                            .or_else(|| nat_strict_relation_args(elab, ty))
                            .or_else(|| nat_equality_args(elab, cx, &decoded))
                    };
                    match int {
                        Some((l, r)) => Some((false, Rc::clone(l), Rc::clone(r))),
                        None => nat().map(|(l, r)| (true, Rc::clone(l), Rc::clone(r))),
                    }
                };
                if let Some(res) = stated(ty) {
                    return Some(res);
                }
                if contracted.is_none() {
                    if let Some(unfolded) = self.unfolded_relation(elab, cx) {
                        if reads_as_relation(elab, cx, unfolded) {
                            if let Some(res) = stated(unfolded) {
                                return Some(res);
                            }
                        } else if let Some(res) = unfolded_proposition(elab, cx, ty, |t| reads_as_relation(elab, cx, t)).and_then(|t| stated(&t)) {
                            return Some(res);
                        }
                    }
                } else if let Some(res) = unfolded_proposition(elab, cx, ty, |t| reads_as_relation(elab, cx, t)).and_then(|t| stated(&t)) {
                    return Some(res);
                }
                let dom = negated_domain(elab, cx, ty)?;
                stated(&dom).or_else(|| {
                    unfolded_proposition(elab, cx, &dom, |t| reads_as_relation(elab, cx, t))
                        .and_then(|t| stated(&t))
                })
            })
            .as_ref()
    }
}

/// The squashed facts in scope (`h: ∥P∥`), each with the name its release
/// binds (`__unsq_h`, a field's path joined by `_`): locals, aliases and the
/// fields of records in scope (`s.ok`), as [`local_fact_entries`] reads
/// them, minus those already released here.
pub(crate) fn squashed_fact_entries(elab: &Elaborator, cx: &Cx) -> Vec<(String, Rc<Term>, Level, Rc<Type>)> {
    let span = heather_syntax::Span { start: 0, end: 0 };
    local_fact_entries_with(elab, cx, false)
        .into_iter()
        .filter_map(|f| {
            let released = format!("__unsq_{}", f.name.replace('.', "_"));
            if cx.names.iter().any(|n| *n == released) {
                return None;
            }
            match elab.whnf(cx, &f.ty, span).ok()? {
                Type::Squash { level, ty } => Some((released, f.term, level, ty)),
                _ => None,
            }
        })
        .collect()
}

pub(crate) fn local_fact_entries(elab: &Elaborator, cx: &Cx) -> Vec<LocalFact> {
    local_fact_entries_with(elab, cx, true)
}

fn local_fact_entries_with(elab: &Elaborator, cx: &Cx, check_spellable: bool) -> Vec<LocalFact> {
    let narrowing = elab.scope.omega_only.borrow().clone();
    let mut seen = std::collections::HashSet::new();
    let mut facts = Vec::new();
    let binders = cx.names.iter().enumerate().map(|(pos, name)| (name, narrowing.as_ref().is_none_or(|n| pos >= n.names)));
    let aliases = cx.aliases.iter().into_iter().enumerate().map(|(pos, alias)| (alias.name.as_str(), narrowing.as_ref().is_none_or(|n| pos >= n.aliases)));
    for (name, after) in binders.chain(aliases) {
        if name.starts_with('#') || name.starts_with(HIDDEN) {
            continue;
        }
        // Under `omega_only(h…)`, a local bound before the call is read
        // only when it is listed; what the call's own certificate binds
        // (the negated goal, a branch's assumption, a guard's parts) is
        // always read.
        if !after && !narrowing.as_ref().is_some_and(|n| n.listed.contains(name)) {
            continue;
        }
        if !seen.insert(name.to_string()) {
            continue;
        }
        add_phase(|p| &mut p.locals_read, 1);
        if let Ok((term, ty, level)) = elab.resolve_reading(cx, name, heather_syntax::Span { start: 0, end: 0 }) {
            push_conjuncts(elab, cx, name.to_string(), Rc::new(term), ty, level, check_spellable, &mut facts);
        }
    }
    facts
}

/// `name: ty`, or, when `ty` is `logic::And`, each side read through its
/// projection, recursively. A head β-redex is contracted first, as the
/// unifier does (`spelling::beta_head`): an `Exists`'s `.proof` is typed
/// `(λ k => P(k))(e.witness)`, and read raw no relation is visible in it
/// (issues/omega-redex-typed-fact-ignored.md).
fn push_conjuncts(
    elab: &Elaborator,
    cx: &Cx,
    name: String,
    term: Rc<Term>,
    ty: Type,
    level: Level,
    check_spellable: bool,
    out: &mut Vec<LocalFact>,
) {
    let ty = crate::spelling::beta_head_ty(&ty).unwrap_or(ty);
    // Unfold a transparent defined predicate whose head is `logic::And`
    // (e.g. `RingValid(cap, head, count) := … ∧ count <= cap`) so its
    // conjuncts are visible to `omega` without a manual `let _ = rv.right.right;`.
    let conj_ty = if elab.display_tag_of(&ty).is_none()
        && matches!(ty, Type::El { .. })
        && name.matches('.').count() < 8
    {
        elab.goal_oracle()
            .bounded(64)
            .whnf_type(&cx.gamma, &ty)
            .ok()
            .filter(|w| elab.display_tag_of(w).is_some_and(|ind| crate::goal_combinators::conjunction(&ind)))
    } else {
        None
    };
    let check_ty = conj_ty.as_ref().unwrap_or(&ty);
    if let Some(ind) = elab.display_tag_of(check_ty)
        && crate::goal_combinators::conjunction(&ind)
    {
        let sides: Option<Vec<_>> = ["left", "right"]
            .into_iter()
            .enumerate()
            .map(|(idx, field)| {
                elab.project_field(cx, &ind, check_ty, Rc::clone(&term), idx, heather_syntax::Span { start: 0, end: 0 })
                    .ok()
                    .map(|(side, side_ty, side_level)| (format!("{name}.{field}"), Rc::new(side), side_ty, side_level))
            })
            .collect();
        if let Some(sides) = sides {
            for (side_name, side, side_ty, side_level) in sides {
                push_conjuncts(elab, cx, side_name, side, side_ty, side_level, check_spellable, out);
            }
            return;
        }
    }
    // A record's fields that are not functions, read as `name.field` beside
    // the record itself (issues/word-guard-proof-gaps.md gap 3): a validity
    // record `v: UfValid(p, n)` states `v.len: p.len() = n.toNat()`, which
    // a goal needs without a `let l = v.len;` first. Nested records are read
    // a few levels deep.
    let fields = match elab.display_tag_of(&ty) {
        Some(ind) if ind.is_record && !ind.codata && !ind.recursive && ind.index.is_none() && ind.ctors.len() == 1 && name.matches('.').count() < 3 => {
            use heather_syntax::TyKind;
            let named: Vec<(usize, String)> = ind.ctors[0]
                .fields
                .iter()
                .enumerate()
                .filter_map(|(idx, (field, fty))| {
                    let f = field.clone()?;
                    if matches!(
                        fty.kind,
                        TyKind::Fn { .. }
                            | TyKind::Nat
                            | TyKind::Univ { .. }
                            | TyKind::Vec { .. }
                            | TyKind::Fin(_)
                            | TyKind::Ctx
                            | TyKind::TyCode { .. }
                            | TyKind::Code { .. }
                    ) {
                        return None;
                    }
                    Some((idx, f))
                })
                .collect();
            let mut read = Vec::new();
            for (idx, field) in named {
                let Ok((side, side_ty, side_level)) = elab.project_field(cx, &ind, &ty, Rc::clone(&term), idx, heather_syntax::Span { start: 0, end: 0 }) else { continue };
                let decoded_side = crate::inductive::decoded(&side_ty);
                if matches!(
                    &*decoded_side,
                    Type::Pi { .. }
                        | Type::UPi { .. }
                        | Type::Nat
                        | Type::Unit { .. }
                        | Type::Ty(_)
                        | Type::Fin { .. }
                        | Type::Vec { .. }
                        | Type::DVec { .. }
                        | Type::W { .. }
                        | Type::Wf { .. }
                        | Type::IWf { .. }
                        | Type::M { .. }
                ) {
                    continue;
                }
                // A field the generated proofs could not name is left out:
                // a record bound to a write (`s = s.put(…)` in sequenced
                // code) states `len(put(…).bytes) = …`, which has no
                // source spelling, and a fact that does not spell fails
                // `bv_omega`'s whole call.
                if check_spellable && elab.spell_type_source(cx, &side_ty).is_none() {
                    continue;
                }
                read.push((format!("{name}.{field}"), Rc::new(side), side_ty, side_level));
            }
            read
        }
        _ => Vec::new(),
    };
    out.push(LocalFact {
        name,
        term,
        ty,
        level,
        unfolded_rel: std::cell::OnceCell::new(),
        sides: std::cell::OnceCell::new(),
    });
    for (field_name, side, side_ty, side_level) in fields {
        push_conjuncts(elab, cx, field_name, side, side_ty, side_level, check_spellable, out);
    }
}

fn reflect_assumption(
    elab: &Elaborator,
    cx: &Cx,
    fact: &LocalFact,
) -> Result<Option<ReflectedAssumption>, String> {
    let name = &fact.name;
    let ty = &fact.ty;
    let Some((left, right)) = relation_args(elab, ty) else {
        return Ok(None);
    };
    let (coeff_term, atoms, interval) = if let Some((coeffs, atoms)) = dot_args(elab, right) {
        let lower = term_int_value(elab, left).ok_or_else(|| {
            let lower_source = elab
                .spell_term_source(cx, left)
                .unwrap_or_else(|| elab.display_rough_term(cx, left, &[]));
            format!("Omega requires a literal lower bound, got `{lower_source}`")
        })?;
        (coeffs, atoms, Interval::lower(lower))
    } else if let Some((coeffs, atoms)) = dot_args(elab, left) {
        let upper = term_int_value(elab, right).ok_or_else(|| {
            let upper_source = elab
                .spell_term_source(cx, right)
                .unwrap_or_else(|| elab.display_rough_term(cx, right, &[]));
            format!("Omega requires a literal upper bound, got `{upper_source}`")
        })?;
        (coeffs, atoms, Interval::upper(upper))
    } else {
        return Ok(None);
    };
    let coeff_source = elab
        .spell_term_source(cx, coeff_term)
        .ok_or_else(|| format!("Omega could not spell the coefficient row in `{}`", name))?;
    let coeffs = coefficient_source(&coeff_source).ok_or_else(|| {
        format!(
            "Omega's first certificate frontend requires a literal `Cons`/`Nil` coefficient row, got `{coeff_source}`"
        )
    })?;
    if coeffs.contains(&Z::MIN) || interval.lower == Some(Z::MIN) || interval.upper == Some(Z::MIN)
    {
        return Err("Omega cannot reconstruct the minimum `i128` literal".into());
    }
    let atoms_source = elab
        .spell_term_source(cx, atoms)
        .unwrap_or_else(|| elab.display_rough_term(cx, atoms, &[]));
    Ok(Some(ReflectedAssumption {
        name: name.to_string(),
        term: Rc::clone(&fact.term),
        coeffs: Coeffs::new(coeffs),
        coeffs_term: Rc::clone(coeff_term),
        coeffs_source: coeff_source,
        interval,
        atoms: Rc::clone(atoms),
        atoms_source,
    }))
}

fn affine_syntax(
    elab: &Elaborator,
    cx: &Cx,
    tm: &Rc<Term>,
    atoms: &mut AtomTable<ReflectedAtom>,
) -> Result<AffineSyntax, String> {
    let mut beta_storage;
    let tm = if let Some(contracted) = crate::spelling::beta_head(tm) {
        beta_storage = Rc::new(contracted);
        while let Some(next) = crate::spelling::beta_head(&beta_storage) {
            beta_storage = Rc::new(next);
        }
        &beta_storage
    } else {
        tm
    };
    if let Some(value) = term_int_value(elab, tm) {
        if value == Z::MIN {
            return Err("Omega cannot reconstruct the minimum `i128` literal".into());
        }
        return Ok(AffineSyntax::Const { value });
    }
    // An Int `OfNat(e)` is read through the Nat side, which is how a Nat fact
    // arrives: otherwise `OfNat(x)` in an Int fact and `x` in a Nat fact are
    // two unrelated atoms, and nothing links them.
    if let Some(inner) = of_nat_payload(elab, tm) {
        return nat_affine_syntax(elab, cx, inner, atoms);
    }
    if let Some(args) = named_args(elab, tm, "int::Int::add") {
        if let [left, right] = args.as_slice() {
            return Ok(AffineSyntax::Add {
                left: Box::new(affine_syntax(elab, cx, left, atoms)?),
                right: Box::new(affine_syntax(elab, cx, right, atoms)?),
            });
        }
    }
    // A sum at a successor bound, as at `Nat`.
    if let Some(peeled) = crate::range_sum::peel(elab, tm)
        && crate::range_sum::op_is(elab, &peeled.op, "int::Int::add")
    {
        return Ok(AffineSyntax::Add {
            left: Box::new(affine_syntax(elab, cx, &peeled.rest, atoms)?),
            right: Box::new(affine_syntax(elab, cx, &peeled.last, atoms)?),
        });
    }
    if let Some(args) = named_args(elab, tm, "int::Int::sub") {
        if let [left, right] = args.as_slice() {
            return Ok(AffineSyntax::Add {
                left: Box::new(affine_syntax(elab, cx, left, atoms)?),
                right: Box::new(AffineSyntax::Neg {
                    inner: Box::new(affine_syntax(elab, cx, right, atoms)?),
                }),
            });
        }
    }
    if let Some(args) = named_args(elab, tm, "int::Int::neg") {
        if let [inner] = args.as_slice() {
            return Ok(AffineSyntax::Neg {
                inner: Box::new(affine_syntax(elab, cx, inner, atoms)?),
            });
        }
    }
    if let Some(args) = named_args(elab, tm, "int::Int::mul") {
        if let [left, right] = args.as_slice() {
            if let Some(factor) = term_int_value(elab, left) {
                if factor == Z::MIN {
                    return Err("Omega cannot reconstruct the minimum `i128` literal".into());
                }
                return Ok(AffineSyntax::Scale {
                    factor,
                    factor_on_left: true,
                    inner: Box::new(affine_syntax(elab, cx, right, atoms)?),
                });
            }
            if let Some(factor) = term_int_value(elab, right) {
                if factor == Z::MIN {
                    return Err("Omega cannot reconstruct the minimum `i128` literal".into());
                }
                return Ok(AffineSyntax::Scale {
                    factor,
                    factor_on_left: false,
                    inner: Box::new(affine_syntax(elab, cx, left, atoms)?),
                });
            }
            // A factor that computes to a numeral is that numeral, as an
            // atom is (`x.num * Rat::ofInt(1).den.int()` is `x.num * 1`); the
            // checker's conversion computes it again.
            for (factor, inner, factor_on_left) in [(left, right, true), (right, left, false)] {
                if let Some(factor) = int_value(elab, cx, factor).filter(|value| *value != Z::MIN) {
                    return Ok(AffineSyntax::Scale {
                        factor,
                        factor_on_left,
                        inner: Box::new(affine_syntax(elab, cx, inner, atoms)?),
                    });
                }
            }
        }
    }
    if let Some(args) = named_args(elab, tm, "int::Int::mod")
        && let [dividend, divisor] = args.as_slice()
    {
        if let Some(divisor_val) = term_int_value(elab, divisor) {
            let dividend_syntax = affine_syntax(elab, cx, dividend, atoms)?;
            if divisor_val == 0 {
                return Ok(AffineSyntax::ModZero {
                    dividend_term: Rc::clone(dividend),
                    dividend: Box::new(dividend_syntax),
                });
            }
            divisor_val
                .checked_abs()
                .ok_or("Omega cannot reflect division by the minimum `i128` literal")?;
            if let Some(div_fn) = crate::omega_term::global_const_term(elab, "int::Int::div") {
                let quotient_tm = Rc::new(Term::AppAt {
                    fun: Rc::new(Term::AppAt {
                        fun: div_fn,
                        arg: Rc::clone(dividend),
                    }),
                    arg: Rc::clone(divisor),
                });
                let quotient_index = atoms.intern_by(
                    |atom| !atom.is_nat && terms_same_atom(&atom.term, &quotient_tm),
                    || ReflectedAtom {
                        term: Rc::clone(&quotient_tm),
                        is_nat: false,
                        division: Some(DivisionAtom {
                            dividend: dividend_syntax.clone(),
                            dividend_term: Rc::clone(dividend),
                            divisor: divisor_val,
                            natural: false,
                        }),
                    },
                );
                let quotient = AffineSyntax::Atom {
                    index: quotient_index,
                };
                let expanded = AffineSyntax::Add {
                    left: Box::new(dividend_syntax),
                    right: Box::new(AffineSyntax::Neg {
                        inner: Box::new(AffineSyntax::Scale {
                            factor: divisor_val,
                            factor_on_left: false,
                            inner: Box::new(quotient),
                        }),
                    }),
                };
                return Ok(AffineSyntax::Mod {
                    dividend_term: Rc::clone(dividend),
                    divisor: divisor_val,
                    expanded: Box::new(expanded),
                });
            }
        }
    }
    if let Some(args) = named_args(elab, tm, "int::Int::div")
        && let [dividend, divisor] = args.as_slice()
    {
        if let Some(divisor_val) = term_int_value(elab, divisor) {
            let dividend_syntax = affine_syntax(elab, cx, dividend, atoms)?;
            if divisor_val == 0 {
                return Ok(AffineSyntax::DivZero {
                    dividend_term: Rc::clone(dividend),
                });
            }
            divisor_val
                .checked_abs()
                .ok_or("Omega cannot reflect division by the minimum `i128` literal")?;
            let index = atoms.intern_by(
                |atom| !atom.is_nat && terms_same_atom(&atom.term, tm),
                || ReflectedAtom {
                    term: Rc::clone(tm),
                    is_nat: false,
                    division: Some(DivisionAtom {
                        dividend: dividend_syntax,
                        dividend_term: Rc::clone(dividend),
                        divisor: divisor_val,
                        natural: false,
                    }),
                },
            );
            return Ok(AffineSyntax::Atom { index });
        }
    }

    // The Nat side's two questions (issues/omega-int-atoms-up-to-computation.md),
    // asked only of a term the table has not met.
    if let Some(index) = atoms.find(|atom| !atom.is_nat && terms_same_atom(&atom.term, tm)) {
        return Ok(AffineSyntax::Atom { index });
    }
    if let Some(value) = int_value(elab, cx, tm) {
        return Ok(AffineSyntax::Const { value });
    }
    if let Some(reduct) = computed_of_nat(elab, cx, tm) {
        return affine_syntax(elab, cx, &reduct, atoms);
    }
    // A field of a call that unfolds to a constructor (`(x + y).num`), read
    // as the expression put there.
    if is_field_read(elab, tm)
        && let Some(field) = field_as_put(elab, cx, tm)
    {
        return affine_syntax(elab, cx, &field, atoms);
    }
    if let Some(index) = convertible_atom(elab, cx, tm, atoms, Carrier::Int) {
        return Ok(AffineSyntax::Atom { index });
    }
    let index = atoms.intern_by(
        |atom| !atom.is_nat && terms_same_atom(&atom.term, tm),
        || ReflectedAtom {
            term: Rc::clone(tm),
            is_nat: false,
            division: None,
        },
    );
    Ok(AffineSyntax::Atom { index })
}

/// The integer a global-headed Int term, or a field of one, computes to: its bounded weak head
/// is a constructor whose Nat payload computes to a numeral
/// ([`SemanticOracle::nat_value`](crate::oracle::SemanticOracle::nat_value)).
fn int_value(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Option<Z> {
    // A field of a call (`Rat::ofInt(1).num`) computes as the call does.
    if !head_is_global(projection_path(tm).1) {
        return None;
    }
    let oracle = elab.goal_oracle();
    let head = oracle.bounded(ATOM_COMPUTATION_STEPS).whnf_term(&cx.gamma, tm).ok()?;
    let (of_nat, payload) = int_ctor_payload(elab, &head)?;
    let n = Z::try_from(oracle.nat_value(&cx.gamma, payload, ATOM_COMPUTATION_STEPS)?).ok()?;
    if !EVAL_LARGE_POWERS.with(|c| c.get()) && n > SMALL_POWER_VALUE {
        SAW_LARGE_POWER.with(|c| c.set(true));
        return None;
    }
    if of_nat { Some(n) } else { n.checked_add(1)?.checked_neg() }
}

/// `int::Int` as a kernel type, for comparing Int atoms by conversion: a
/// `Le`/`Lt` fact does not carry its carrier, so it is elaborated from its
/// name, and only once a comparison has passed every syntactic gate.
fn int_carrier(elab: &Elaborator, cx: &Cx) -> Option<(Type, Level)> {
    if let Some(templates) = crate::omega_term::OmegaTemplates::get(elab) {
        return Some(((*templates.int_ty).clone(), templates.int_lvl.clone()));
    }
    let file = parse_file("theorem __omega_generated(): int::Int { 0 }").ok()?;
    let Some(Item::Decl(decl)) = file.items.last() else {
        return None;
    };
    elab.elab_ty(cx, &decl.result).ok()
}

/// The Nat `e` of an Int constructor value `OfNat(e)`.
fn of_nat_payload<'a>(elab: &Elaborator, tm: &'a Term) -> Option<&'a Rc<Term>> {
    match int_ctor_payload(elab, tm)? {
        (true, inner) => Some(inner),
        (false, _) => None,
    }
}

/// An Int constructor value's side and Nat payload: `(true, e)` for
/// `OfNat(e)`, `(false, e)` for `NegSucc(e)`.
fn int_ctor_payload<'a>(elab: &Elaborator, tm: &'a Term) -> Option<(bool, &'a Rc<Term>)> {
    let ind = match tm {
        Term::Inl { lhs, .. } | Term::Inr { lhs, .. } => elab.display_tag_of(lhs)?,
        Term::InlAt { ty, .. } | Term::InrAt { ty, .. } => elab.display_tag_of(ty.as_deref()?)?,
        _ => return None,
    };
    if ind.ctors.len() != 2 || ind.ctors[0].name != "OfNat" || ind.ctors[1].name != "NegSucc" {
        return None;
    }
    let (of_nat, val) = crate::spelling::inj_of(tm)?;
    let (_, payload) = crate::spelling::pair_of(val)?;
    let (inner, _) = crate::spelling::pair_of(payload)?;
    Some((of_nat, inner))
}

fn int_term_source(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Result<String, String> {
    for (name, arity) in [
        ("int::Int::add", 2usize),
        ("int::Int::sub", 2),
        ("int::Int::mul", 2),
        ("int::Int::neg", 1),
        ("int::Int::div", 2),
        ("int::Int::mod", 2),
    ] {
        if let Some(args) = named_args(elab, tm, name)
            && args.len() == arity
        {
            let args = args
                .into_iter()
                .map(|arg| int_term_source(elab, cx, arg))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(format!("{}({})", name, args.join(", ")));
        }
    }
    elab.spell_term_source(cx, tm)
        .or_else(|| elab.spell_term_source_aliased(cx, tm))
        .ok_or_else(|| format!("Omega could not spell an integer expression: `{}` has no source spelling here; bind it with a `let` it can be named by", elab.display_rough_term(cx, tm, &[])))
}

pub(crate) fn nat_term_source(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Result<String, String> {
    match &**tm {
        Term::Zero => return Ok("0".into()),
        Term::NatLit(n) => return Ok(n.to_string()),
        Term::Succ(inner) => {
            return Ok(format!("Succ({})", nat_term_source(elab, cx, inner)?));
        }
        _ => {}
    }
    for name in ["nat::Nat::add", "nat::Nat::sub", "nat::Nat::mul", "nat::Nat::div", "nat::Nat::mod"] {
        if let Some(args) = named_args(elab, tm, name)
            && let [left, right] = args.as_slice()
        {
            return Ok(format!(
                "{name}({}, {})",
                nat_term_source(elab, cx, left)?,
                nat_term_source(elab, cx, right)?,
            ));
        }
    }
    if let Some(s) = elab.spell_term_source(cx, tm).or_else(|| elab.spell_term_source_aliased(cx, tm)) {
        return Ok(s);
    }
    // A term no source names, left by instantiating a motive at an arm
    // (`match Inl(le) { Inl(_) => 1, … }`, `if True { f(k) } else { 0 }`):
    // the `case` on a constructor is its arm, spelled as that, and a closed
    // numeral is that numeral, whatever produced it
    // (issues/omega-reduced-literal-spelling.md). Only the redex is
    // contracted: a weak head would unfold the calls the arm makes, which
    // `omega` reads as atoms. The certificate is checked as any other, so a
    // spelling the kernel does not convert to the term is refused there.
    if let Some(arm) = case_on_constructor(cx, tm) {
        return nat_term_source(elab, cx, &arm);
    }
    if let Some(n) = elab.goal_oracle().nat_value(&cx.gamma, tm, ATOM_COMPUTATION_STEPS)
    {
        return Ok(n.to_string());
    }
    Err(format!("Omega could not spell a natural expression: `{}` has no source spelling here; bind it with a `let` it can be named by", elab.display_rough_term(cx, tm, &[])))
}

/// `case inl(v) { l => a, r => b }` contracted to `a[v]` (and `inr` to `b`),
/// and `elimN(base, step, 0)` contracted to `base`, as often as the result is
/// another such redex: what a `match`'s motive or a `whnf` projection leaves.
fn case_on_constructor(cx: &Cx, tm: &Rc<Term>) -> Option<Rc<Term>> {
    let mut tm = Rc::clone(tm);
    let mut contracted = false;
    loop {
        match &*tm {
            Term::Case { case_l, case_r, scrut, .. } => {
                let Some((left, val)) = crate::spelling::inj_of(scrut) else { break };
                let body = if left { case_l } else { case_r };
                tm = Rc::new(body.apply_local(&LocalSubst::id(&cx.gamma).extended(Rc::clone(val))));
                contracted = true;
            }
            Term::ElimNat { base, scrut, .. } if matches!(&**scrut, Term::Zero) => {
                tm = Rc::clone(base);
                contracted = true;
            }
            _ => break,
        }
    }
    contracted.then_some(tm)
}

/// The arithmetic a projection out of a value computes to
/// (docs/tactics/omega-measure-reduction-design.md §10): a field read off a
/// constructor, or off a `match` on one — what a motive instantiated at
/// `False` leaves, `(match False { … }).words` — whose bounded weak head is
/// `Succ(s.words)` or `0`. Kept only on an arithmetic head whose leaves spell,
/// as §2 keeps a call's reduct: a projection out of a neutral is its own weak
/// head, and one out of a call that unfolds (`step_fold(…).bytes`) reduces to
/// an eliminator, and both intern as they always did (§5).
fn projection_reduct(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, depth: u32) -> Option<Rc<Term>> {
    if !is_field_read(elab, tm) {
        return None;
    }
    // A read at closed arguments whose field computes past the budget has no
    // weak head here; it is still read as put, below
    // (issues/omega-closed-field-value-atomised.md).
    if let Ok(reduct) = elab.goal_oracle().whnf_term_bounded(&cx.gamma, tm) {
        let reduct = Rc::new(reduct);
        if matches!(&*reduct, Term::NatLit(_)) {
            return Some(reduct);
        }
        if let Some(shaped) = named_arithmetic_shape(elab, cx, &reduct, &[], depth) {
            return Some(shaped);
        }
    }
    let field = field_as_put(elab, cx, tm)?;
    named_arithmetic_shape(elab, cx, &field, &[], depth).or_else(|| {
        // A field put as a plain atom (`P::of(n).pred` is `n`) is read as
        // that atom, so that it meets the goal's other mentions of it; a
        // stuck eliminator put there stays behind its projection
        // (issues/omega-nested-projection-of-call.md).
        let (head, _) = app_spine(&field);
        ((matches!(head, Term::Var(_) | Term::GlobalTm { .. })
            || is_field_read(elab, &field)
            || crate::spelling::proj_of(head).is_some())
            && nat_term_source(elab, cx, &field).is_ok())
            .then_some(field)
    })
}

/// A field of a call that unfolds to a constructor, read as what was put
/// there (issues/omega-unfolds-defined-propositions.md): `(x * y).den` is
/// `x.den * y.den`. The weak head of the whole read would
/// unfold that sum on into its recursor, so the receiver is unfolded only as
/// far as the constructor and the field projected without δ, as
/// `simplify_goal` does for a goal's fields. A field that is itself a
/// field of such a call (`Q::at(n).den.pred`, where `den` is put as
/// `P::of(n)`) is read on, up to [`FIELD_NESTING_DEPTH`] receivers deep.
fn field_as_put(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Option<Rc<Term>> {
    field_as_put_within(elab, cx, tm, FIELD_NESTING_DEPTH)
}

/// The most receivers [`field_as_put`] unfolds for one read.
const FIELD_NESTING_DEPTH: u32 = 8;

fn field_as_put_within(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, depth: u32) -> Option<Rc<Term>> {
    fn with_receiver(tm: &Rc<Term>, receiver: &Rc<Term>) -> Rc<Term> {
        let mut out = (**tm).clone();
        match &mut out {
            Term::Fst { pair, .. } | Term::FstAt { pair } | Term::Snd { pair, .. } | Term::SndAt { pair } => {
                *pair = with_receiver(pair, receiver);
            }
            _ => return Rc::clone(receiver),
        }
        Rc::new(out)
    }
    // A read off a record constructed in place (a `decreases` measure at a
    // self-call's argument, `CdState(s.m - 1, …).m`) is the component as
    // put, by syntax: no receiver to unfold, and a weak head of the read
    // would unfold the field's value on into its eliminator
    // (issues/decreases-measure-record-field-unspelled.md).
    if let Some(field) = crate::spelling::project_value(tm) {
        if is_field_read(elab, field) {
            return field_as_put_within(elab, cx, field, depth.checked_sub(1)?);
        }
        return Some(Rc::clone(field));
    }
    let named = GeneratedDefs(elab).named_field_read(tm);
    let (_, receiver) = named.clone().unwrap_or_else(|| projection_path(tm));
    if let Some(arm) = case_on_constructor(cx, receiver) {
        let read = match named {
            Some((path, _)) => path.into_iter().rev().fold(arm, |pair, first| {
                Rc::new(if first { Term::FstAt { pair } } else { Term::SndAt { pair } })
            }),
            None => with_receiver(tm, &arm),
        };
        return field_as_put_within(elab, cx, &read, depth.checked_sub(1)?).or(Some(read));
    }
    if !head_is_global(receiver) {
        return None;
    }
    let oracle = elab.goal_oracle();
    let unfolded = Rc::new(oracle.whnf_term_bounded(&cx.gamma, receiver).ok()?);
    if !matches!(&*unfolded, Term::Pair { .. } | Term::PairAt { .. }) {
        return None;
    }
    // A named projection is read as the inline walk it names, so that the
    // walk, not the definition, meets the constructor.
    let read = match named {
        Some((path, _)) => path.into_iter().rev().fold(unfolded, |pair, first| {
            Rc::new(if first { Term::FstAt { pair } } else { Term::SndAt { pair } })
        }),
        None => with_receiver(tm, &unfolded),
    };
    let field = Rc::new(oracle.bounded(64).whnf_term_opaque(&cx.gamma, &read).ok()?);
    if is_field_read(elab, &field) {
        // A field put as a read off a neutral (`s.take(k).base` is put as
        // `s.base`) is that read: it unfolds no further, and it is the atom
        // the goal's other mentions of it intern as
        // (issues/omega-field-of-record-valued-call.md).
        return field_as_put_within(elab, cx, &field, depth.checked_sub(1)?).or(Some(field));
    }
    Some(field)
}

/// The most kernel steps a closed power may cost to be read as its value.
const POWER_EVALUATION_STEPS: Z = 4096;

/// Maximum value of `Nat::pow(a, b)` evaluated eagerly during the first
/// (symbolic) Omega pass. Larger closed powers (e.g. `2^31`, `2^32`, `2^47`,
/// `2^64`) stay symbolic atoms first so certificates remain `K0`-checkable
/// without unary `Nat::pow` reduction; if the symbolic pass cannot refute the
/// goal, `reconstruct` retries with `EVAL_LARGE_POWERS = true`.
const SMALL_POWER_VALUE: Z = 4096;
const SMALL_WORD_RANGE_WIDTH: u32 = 12;

thread_local! {
    static EVAL_LARGE_POWERS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SAW_LARGE_POWER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The value of `pow(a, b)` at literal `a` and `b`, which is how a word's
/// bound is written (`pow(2, 64)`). The certificate states the value and the
/// kernel checks it by evaluation: `b` steps of the exponent, each a
/// multiplication recursing `a` times, so a power past
/// [`POWER_EVALUATION_STEPS`] stays an atom.
fn closed_power(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Option<Z> {
    let args = named_args(elab, tm, "nat::Nat::pow")?;
    let [base, exponent] = args.as_slice() else {
        return None;
    };
    let literal = |arg: &Rc<Term>| {
        integer_source(&nat_term_source(elab, cx, arg).ok()?).filter(|value| *value >= 0)
    };
    let (base, exponent) = (literal(base)?, literal(exponent)?);
    if base.checked_add(1)?.checked_mul(exponent)? > POWER_EVALUATION_STEPS {
        return None;
    }
    let value = base.checked_pow(u32::try_from(exponent).ok()?)?;
    if !EVAL_LARGE_POWERS.with(|c| c.get()) && value > SMALL_POWER_VALUE {
        SAW_LARGE_POWER.with(|c| c.set(true));
        return None;
    }
    Some(value)
}

fn nat_affine_syntax(
    elab: &Elaborator,
    cx: &Cx,
    tm: &Rc<Term>,
    atoms: &mut AtomTable<ReflectedAtom>,
) -> Result<AffineSyntax, String> {
    nat_affine_syntax_within(elab, cx, tm, atoms, MEASURE_REDUCTION_DEPTH)
}

/// [`nat_affine_syntax`] with the budget the atom fallback's reduce-and-name
/// step spends (docs/tactics/omega-measure-reduction-design.md §2, §2.1): each
/// re-entry on a reduct costs one.
fn nat_affine_syntax_within(
    elab: &Elaborator,
    cx: &Cx,
    tm: &Rc<Term>,
    atoms: &mut AtomTable<ReflectedAtom>,
    depth: u32,
) -> Result<AffineSyntax, String> {
    let mut beta_storage;
    let tm = if let Some(contracted) = crate::spelling::beta_head(tm) {
        beta_storage = Rc::new(contracted);
        while let Some(next) = crate::spelling::beta_head(&beta_storage) {
            beta_storage = Rc::new(next);
        }
        &beta_storage
    } else {
        tm
    };
    // A projection out of a value is reflected as its reduct, so that a
    // field computing to `Succ(…)` or a sum keeps its arithmetic (§10).
    if depth > 0
        && let Some(reduct) = projection_reduct(elab, cx, tm, depth)
    {
        return nat_affine_syntax_within(elab, cx, &reduct, atoms, depth - 1);
    }
    let contracted_storage;
    let tm = if let Some(arm) = case_on_constructor(cx, tm) {
        contracted_storage = arm;
        &contracted_storage
    } else {
        tm
    };
    if let Some(value) = term_nat_value(tm)
        .filter(|value| *value >= 0)
        .or_else(|| closed_power(elab, cx, tm))
    {
        return Ok(AffineSyntax::Const { value });
    }
    // An open successor is `inner + 1`: pattern variables arrive as `Succ(k)`
    // from every `match` on a `Nat`, and a measure obligation is nothing but
    // those (docs/language/recursion/termination-measures-design.md §3). `nat::Nat::add(k, 1)` reduces
    // to `Succ(k)`, so a certificate stated over the sum checks at the goal.
    if let Term::Succ(inner) = &**tm {
        return Ok(AffineSyntax::NatAdd {
            left_nat: Rc::clone(inner),
            right_nat: Rc::new(Term::NatLit(heather_kernel::term::Numeral::from_u64(1))),
            left: Box::new(nat_affine_syntax_within(elab, cx, inner, atoms, depth)?),
            right: Box::new(AffineSyntax::Const { value: 1 }),
        });
    }
    if let Some(args) = named_args(elab, tm, "nat::Nat::add") {
        if let [left, right] = args.as_slice() {
            return Ok(AffineSyntax::NatAdd {
                left_nat: Rc::clone(left),
                right_nat: Rc::clone(right),
                left: Box::new(nat_affine_syntax_within(elab, cx, left, atoms, depth)?),
                right: Box::new(nat_affine_syntax_within(elab, cx, right, atoms, depth)?),
            });
        }
    }
    if let Some(args) = named_args(elab, tm, "nat::Nat::mul") {
        if let [left, right] = args.as_slice() {
            if let Some(factor) = term_nat_value(left).filter(|value| *value >= 0) {
                return Ok(AffineSyntax::NatScale {
                    factor,
                    factor_on_left: true,
                    factor_nat: Rc::clone(left),
                    inner_nat: Rc::clone(right),
                    inner: Box::new(nat_affine_syntax_within(elab, cx, right, atoms, depth)?),
                });
            }
            if let Some(factor) = term_nat_value(right).filter(|value| *value >= 0) {
                return Ok(AffineSyntax::NatScale {
                    factor,
                    factor_on_left: false,
                    factor_nat: Rc::clone(right),
                    inner_nat: Rc::clone(left),
                    inner: Box::new(nat_affine_syntax_within(elab, cx, left, atoms, depth)?),
                });
            }
            // A factor that computes to a numeral (`Rat::ofInt(1).den`) is that
            // numeral, as on the Int side; it keeps its own term, which
            // the checker's conversion computes.
            for (factor, inner, factor_on_left) in [(left, right, true), (right, left, false)] {
                if matches!(&***factor, Term::Var(_)) {
                    continue;
                }
                let Some(value) = elab
                    .goal_oracle()
                    .nat_value(&cx.gamma, factor, ATOM_COMPUTATION_STEPS)
                    .and_then(|value| Z::try_from(value).ok())
                else {
                    continue;
                };
                return Ok(AffineSyntax::NatScale {
                    factor: value,
                    factor_on_left,
                    factor_nat: Rc::clone(factor),
                    inner_nat: Rc::clone(inner),
                    inner: Box::new(nat_affine_syntax_within(elab, cx, inner, atoms, depth)?),
                });
            }
            // `a * Succ(b)` is `a * b + a` by `mul`'s definition, which
            // recurses on its right: the product of a variable and a pattern
            // variable's successor opens to the product at the pattern
            // variable, which the induction hypothesis states.
            if let Term::Succ(pred) = &***right {
                let product = with_arg_at(tm, 0, pred);
                return Ok(AffineSyntax::NatAdd {
                    left_nat: Rc::clone(&product),
                    right_nat: Rc::clone(left),
                    left: Box::new(nat_affine_syntax_within(elab, cx, &product, atoms, depth)?),
                    right: Box::new(nat_affine_syntax_within(elab, cx, left, atoms, depth)?),
                });
            }
        }
    }
    if let Some(args) = named_args(elab, tm, "nat::Nat::mod")
        && let [dividend, divisor] = args.as_slice()
    {
        if let Some(divisor_val) = term_nat_value(divisor).filter(|value| *value >= 0) {
            let dividend_syntax = nat_affine_syntax_within(elab, cx, dividend, atoms, depth)?;
            if divisor_val == 0 {
                return Ok(AffineSyntax::NatModZero {
                    dividend_term: Rc::clone(dividend),
                    dividend: Box::new(dividend_syntax),
                });
            }
            if let Some(div_fn) = crate::omega_term::global_const_term(elab, "nat::Nat::div") {
                let quotient_tm = Rc::new(Term::AppAt {
                    fun: Rc::new(Term::AppAt {
                        fun: div_fn,
                        arg: Rc::clone(dividend),
                    }),
                    arg: Rc::clone(divisor),
                });
                let quotient_index = atoms.intern_by(
                    |atom| atom.is_nat && terms_same_atom(&atom.term, &quotient_tm),
                    || ReflectedAtom {
                        term: Rc::clone(&quotient_tm),
                        is_nat: true,
                        division: Some(DivisionAtom {
                            dividend: dividend_syntax.clone(),
                            dividend_term: Rc::clone(dividend),
                            divisor: divisor_val,
                            natural: true,
                        }),
                    },
                );
                let expanded = AffineSyntax::Add {
                    left: Box::new(dividend_syntax),
                    right: Box::new(AffineSyntax::Neg {
                        inner: Box::new(AffineSyntax::Scale {
                            factor: divisor_val,
                            factor_on_left: false,
                            inner: Box::new(AffineSyntax::Atom {
                                index: quotient_index,
                            }),
                        }),
                    }),
                };
                return Ok(AffineSyntax::NatMod {
                    dividend_term: Rc::clone(dividend),
                    divisor_term: Rc::clone(divisor),
                    expanded: Box::new(expanded),
                });
            }
        }
    }
    if let Some(args) = named_args(elab, tm, "nat::Nat::div")
        && let [dividend, divisor] = args.as_slice()
    {
        if let Some(divisor_val) = term_nat_value(divisor).filter(|value| *value >= 0) {
            if divisor_val == 0 {
                return Ok(AffineSyntax::NatDivZero {
                    dividend_term: Rc::clone(dividend),
                });
            }
            let dividend_syntax = nat_affine_syntax_within(elab, cx, dividend, atoms, depth)?;
            let index = atoms.intern_by(
                |atom| atom.is_nat && terms_same_atom(&atom.term, tm),
                || ReflectedAtom {
                    term: Rc::clone(tm),
                    is_nat: true,
                    division: Some(DivisionAtom {
                        dividend: dividend_syntax,
                        dividend_term: Rc::clone(dividend),
                        divisor: divisor_val,
                        natural: true,
                    }),
                },
            );
            return Ok(AffineSyntax::Atom { index });
        }
    }
    // A sum at a successor bound is its last term added on, by its
    // definition (`crate::range_sum`); the certificate states the sum, which
    // converts to the range as written.
    if let Some(peeled) = crate::range_sum::peel(elab, tm)
        && crate::range_sum::op_is(elab, &peeled.op, "nat::Nat::add")
    {
        return Ok(AffineSyntax::NatAdd {
            left_nat: Rc::clone(&peeled.rest),
            right_nat: Rc::clone(&peeled.last),
            left: Box::new(nat_affine_syntax_within(elab, cx, &peeled.rest, atoms, depth)?),
            right: Box::new(nat_affine_syntax_within(elab, cx, &peeled.last, atoms, depth)?),
        });
    }
    // An atom already met under this term was already asked everything
    // below, and answered "atom".
    if let Some(index) = atoms.find(|atom| atom.is_nat && terms_same_atom(&atom.term, tm)) {
        return Ok(AffineSyntax::Atom { index });
    }
    // A term that computes to a numeral is that constant
    // (issues/omega-atoms-up-to-computation.md): `of_bit(True)` is `1`.
    if head_is_global(tm) {
        // A power keeps the probe's budget: `closed_power` is the gate on
        // what the kernel is asked to evaluate there.
        let steps = if named_args(elab, tm, "nat::Nat::pow").is_some() {
            ATOM_COMPUTATION_STEPS
        } else {
            NUMERAL_COMPUTATION_STEPS
        };
        match elab.goal_oracle().nat_value_within(&cx.gamma, tm, steps) {
            Ok(Some(value)) => {
                let value = Z::from(value);
                if !EVAL_LARGE_POWERS.with(|c| c.get()) && value > SMALL_POWER_VALUE {
                    SAW_LARGE_POWER.with(|c| c.set(true));
                } else {
                    return Ok(AffineSyntax::Const { value });
                }
            }
            Ok(None) => {}
            Err(()) => stopped(format!("`{}` did not compute within {steps} steps", elab.display_rough_term(cx, tm, &[]))),
        }
    } else if matches!(
        app_spine(tm).0,
        Term::ElimWf { .. }
            | Term::ElimW { .. }
            | Term::ElimIWf { .. }
            | Term::ElimNat { .. }
            | Term::Case { .. }
            | Term::Lam { .. }
    ) && let Some(value) = elab.goal_oracle().nat_value(&cx.gamma, tm, ATOM_COMPUTATION_STEPS)
    {
        let value = Z::from(value);
        if !EVAL_LARGE_POWERS.with(|c| c.get()) && value > SMALL_POWER_VALUE {
            SAW_LARGE_POWER.with(|c| c.set(true));
        } else {
            return Ok(AffineSyntax::Const { value });
        }
    }
    // The atom fallback (docs/tactics/omega-measure-reduction-design.md §2): before a
    // measure at a constructor pattern becomes an opaque atom, ask whether
    // reduction reaches arithmetic, and name the reduct's leaves by conversion
    // against the original's own spelling.
    if depth > 0
        && let Some(named) = reduce_and_name(elab, cx, tm, depth)
    {
        return nat_affine_syntax_within(elab, cx, &named, atoms, depth - 1);
    }
    // A call that computes to a successor of something the source names
    // (issues/omega-unfolds-defined-propositions.md): a shifted positive's
    // `p.val()` is `Succ(p.pred)`, so it is at least one, and `p.mul(q).val()`
    // reads on through the field to its arithmetic
    // (`crates/elab/tests/omega_defined_propositions.rs` declares one).
    if depth > 0
        && let Some(successor) = computed_successor(elab, cx, tm, depth)
    {
        return nat_affine_syntax_within(elab, cx, &successor, atoms, depth - 1);
    }
    if let Some(index) = convertible_atom(elab, cx, tm, atoms, Carrier::Nat) {
        if nat_term_source(elab, cx, &atoms.get(index).term).is_err() && nat_term_source(elab, cx, tm).is_ok() {
            atoms.get_mut(index).term = Rc::clone(tm);
        }
        return Ok(AffineSyntax::Atom { index });
    }
    let index = atoms.intern_by(
        |atom| atom.is_nat && terms_same_atom(&atom.term, tm),
        || ReflectedAtom {
            term: Rc::clone(tm),
            is_nat: true,
            division: None,
        },
    );
    Ok(AffineSyntax::Atom { index })
}

/// Evaluation steps an atom may spend proving it is a numeral, or that it
/// converts to an atom already in the table
/// (issues/omega-atoms-up-to-computation.md). Atoms are reflected per
/// hypothesis, so this is a probe's budget: past it, the atom stays opaque.
const ATOM_COMPUTATION_STEPS: u64 = 256;

/// Evaluation steps a call may spend computing to a numeral before it is an
/// atom: `u64::ofNat(0).toNat()` takes a few hundred, a layout's size a few
/// thousand. A call stuck on a local stops long before it, so the budget is
/// paid only by a computation that keeps going; one it stops is named in the
/// failure report ([`stopped`]).
const NUMERAL_COMPUTATION_STEPS: u64 = 4096;

thread_local! {
    /// What a bound stopped while reflecting the call in progress, for its
    /// failure report.
    static STOPPED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Note that a bound stopped opening a term; the failure report lists it.
fn stopped(note: String) {
    STOPPED.with(|cell| {
        let mut notes = cell.borrow_mut();
        if !notes.contains(&note) {
            notes.push(note);
        }
    });
}

fn take_stopped() -> Vec<String> {
    STOPPED.with(|cell| std::mem::take(&mut *cell.borrow_mut()))
}

fn head_is_global(tm: &Rc<Term>) -> bool {
    matches!(app_spine(tm).0, Term::GlobalTm { .. })
}

/// A plain atom of `carrier` already in the table that `tm` converts to: the same head
/// at the same arity, differing in arguments that may compute
/// (`f(append(Nil, Nil))` against `f(Nil)`). Arguments that are distinct
/// variables on both sides cannot meet by computation, so a pair differing
/// only there is never asked — every `toNat(w)` against `toNat(v)` in a word
/// proof. A field read is compared by its receiver, along the same
/// projection path: `step_fold(wc_region(), …).lines` against
/// `step_fold(ReadonlyLoop(wc_body), …).lines`.
fn convertible_atom(
    elab: &Elaborator,
    cx: &Cx,
    tm: &Rc<Term>,
    atoms: &AtomTable<ReflectedAtom>,
    carrier: Carrier,
) -> Option<AtomId> {
    let same_head = |a: &Term, b: &Term| match (a, b) {
        (Term::GlobalTm { var: va, .. }, Term::GlobalTm { var: vb, .. }) => va == vb,
        _ => a == b,
    };
    let (path, receiver) = full_projection_path(elab, tm);
    let (head, args) = app_spine(receiver);
    let tm_is_plain_var = path.is_empty() && args.is_empty() && matches!(head, Term::Var(_));
    // In the gate's world: another module's `interface fn` stays folded at
    // open arguments, so two atoms meet here only if the gate converts them.
    let oracle = crate::interfaces::InterfaceDefs(elab).gate_oracle().bounded(ATOM_COMPUTATION_STEPS);
    let mut carrier_ty: Option<Option<(Type, Level)>> = None;
    atoms.find(|atom| {
        if atom.is_nat != (carrier == Carrier::Nat) || atom.division.is_some() {
            return false;
        }
        let (other_path, other_receiver) = full_projection_path(elab, &atom.term);
        let same_field_path = !path.is_empty() && path == other_path;
        let same_field_read = same_field_path
            && (terms_same_atom(receiver, other_receiver)
                || !matches!((&**receiver, &**other_receiver), (Term::Var(_), Term::Var(_))));
        let (other_head, other_args) = app_spine(other_receiver);
        let other_is_plain_var = other_path.is_empty() && other_args.is_empty() && matches!(other_head, Term::Var(_));
        // Two distinct local variables are never definitionally equal.
        if tm_is_plain_var && other_is_plain_var {
            return false;
        }
        // Only spend conversion steps when:
        // - both sides read the same flattened projection path off the same receiver
        //   (mixing named `RecProj` with inline `Fst`/`Snd`, including match payloads), or
        // - both sides are non-empty calls with the same projection path and head, or
        // - at least one side's receiver is a literal constructor/pair/match
        //   (e.g. `Span(k, 1).base` vs `k`, or annotated constructor payloads).
        let is_reducible_non_call = |r: &Term, a: &[&Rc<Term>]| {
            a.is_empty()
                && (crate::spelling::inj_of(r).is_some()
                    || crate::spelling::pair_of(r).is_some()
                    || matches!(r, Term::Case { .. } | Term::ElimNat { .. }))
        };
        if !same_field_read
            && !is_reducible_non_call(receiver, &args)
            && !is_reducible_non_call(other_receiver, &other_args)
        {
            if args.is_empty() || other_args.is_empty() {
                return false;
            }
            if other_path != path || !same_head(other_head, head) || other_args.len() != args.len() {
                return false;
            }
            let may_meet = args.iter().zip(&other_args).any(|(a, b)| {
                a != b && !matches!((&***a, &***b), (Term::Var(_), Term::Var(_)))
            }) || *other_head != *head;
            if !may_meet {
                return false;
            }
        }
        let Some((ty, level)) = carrier_ty
            .get_or_insert_with(|| match carrier {
                Carrier::Nat => Some((Type::Nat, Level::Zero)),
                Carrier::Int => int_carrier(elab, cx),
            })
            .as_ref()
        else {
            return false;
        };
        oracle.convert_term(&cx.gamma, Layer::Prog, tm, &atom.term, ty, level).is_ok()
    })
}

/// The full projection path `tm` reads, outermost first (`true` for `fst`),
/// flattening both inline `Fst`/`Snd` projections and named `RecProj` reads,
/// together with the underlying non-projection receiver.
fn full_projection_path<'t>(elab: &Elaborator, tm: &'t Rc<Term>) -> (Vec<bool>, &'t Rc<Term>) {
    let mut path = Vec::new();
    let mut cur = tm;
    loop {
        if let Some((first, pair)) = crate::spelling::proj_of(cur) {
            path.push(first);
            cur = pair;
        } else if let Some((named_path, receiver)) = GeneratedDefs(elab).named_field_read(cur) {
            path.extend(named_path);
            cur = receiver;
        } else {
            break;
        }
    }
    (path, cur)
}

/// Is `tm` a field read: an inline projection, or a named one
/// ([`GeneratedDefs::named_field_read`])?
fn is_field_read(elab: &Elaborator, tm: &Rc<Term>) -> bool {
    crate::spelling::proj_of(tm).is_some() || GeneratedDefs(elab).named_field_read(tm).is_some()
}

/// The projections `tm` reads, outermost first (`true` for `fst`), and the
/// term they read from.
fn projection_path(tm: &Rc<Term>) -> (Vec<bool>, &Rc<Term>) {
    let mut path = Vec::new();
    let mut cur = tm;
    while let Some((first, pair)) = crate::spelling::proj_of(cur) {
        path.push(first);
        cur = pair;
    }
    (path, cur)
}

/// Which side of the table an atom lives on: a Nat atom carries its Nat
/// spelling, an Int atom does not.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Carrier {
    Nat,
    Int,
}

/// Re-entries the atom fallback may spend on a reduct
/// (docs/tactics/omega-measure-reduction-design.md §2.1). Two, so a measure whose
/// unfolding yields two successors still lands on a named leaf.
const MEASURE_REDUCTION_DEPTH: u32 = 2;

/// §2 steps 1–3. `None` leaves the original term to be interned unchanged,
/// which is every case where reduction bought nothing.
fn reduce_and_name(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, depth: u32) -> Option<Rc<Term>> {
    let (head, args) = app_spine(tm);
    // Cheap gate on step 1: the shape §2 is about is a call one of whose
    // arguments is a constructor value. Everything else — a call at a
    // variable, a projection out of a neutral — is left exactly as it was,
    // and pays no reduction.
    if !matches!(head, Term::GlobalTm { .. }) {
        return None;
    }
    // The operations `omega` reads, splits or keeps as atoms on purpose are
    // never unfolded here: a power past `POWER_EVALUATION_STEPS` stays an
    // atom, and `sub`, `min`, `max` have their case splits.
    if NAT_PRIMITIVES.iter().any(|name| named_args(elab, tm, name).is_some()) {
        return None;
    }
    if !args.iter().any(|arg| is_ctor_value(arg) || matches!(&***arg, Term::NatLit(_))) {
        return open_arithmetic_body(elab, cx, tm, depth);
    }
    // A word's value is `bv_omega`'s atom, and the gate above lets every one
    // through: the width is a numeral argument. `toNat` folds over the
    // word's bits, so at a word that is not a constructor value the walk
    // below spends its whole budget on a stuck fold and names nothing, once
    // per hypothesis that mentions the word
    // (issues/small-step-reducer-on-computed-terms.md). A closed word was
    // already a numeral (`nat_value_within`, in the caller).
    if let Some(args) = named_args(elab, tm, "bitvec::BitVec::toNat")
        && !args.last().is_some_and(|word| is_ctor_value(word))
    {
        return None;
    }
    let candidates = recursive_field_candidates(elab, cx, tm);
    let named = named_arithmetic_reduct(elab, cx, tm, &candidates, depth)?;
    (*named != **tm).then_some(named)
}

/// A call at open arguments whose definition's body is arithmetic,
/// `dist(a, b)` for `fn dist(a, b: Nat) → Nat { (b + 4 - a) % 4 }`, read as
/// that body (issues/arithmetic-definition-opaque-at-open-arguments.md):
/// the first few head reducts are walked (`Unfold::OpenArithmetic`, the δ
/// step and the β steps that instantiate the parameters) for one headed by
/// `+`, `*`, `div`, `mod` or a successor whose leaves spell. A recursive
/// definition is stuck on its match at an open argument long before an
/// arithmetic head, and a word's `toNat` folds over bits, so neither pays
/// more than the short walk. The certificate spells the call, and the
/// checker converts it at the body by the same δ step.
fn open_arithmetic_body(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, depth: u32) -> Option<Rc<Term>> {
    if named_args(elab, tm, "bitvec::BitVec::toNat").is_some() {
        return None;
    }
    let oracle = elab.goal_oracle();
    let (_, args) = app_spine(tm);
    for reduct in oracle.unfold(&cx.gamma, tm, Unfold::OpenArithmetic) {
        if !arithmetic_head(elab, &reduct) {
            continue;
        }
        // Only arithmetic over literals and the call's own arguments: a body
        // that calls further definitions (`bound(x)` is a quotient of
        // `x.at(0)`'s fields) is a quantity its own facts are stated about,
        // and opened it would no longer meet them.
        if !over_arguments(elab, &reduct, &args) {
            return None;
        }
        let named = named_arithmetic_shape(elab, cx, &Rc::new(reduct), &[], depth)?;
        return (*named != **tm).then_some(named);
    }
    None
}

/// Whether `tm` is built from `+`, `*`, `-`, `div`, `mod`, successors and
/// literals over `args` alone.
fn over_arguments(elab: &Elaborator, tm: &Term, args: &[&Rc<Term>]) -> bool {
    match tm {
        Term::Zero | Term::NatLit(_) => return true,
        Term::Succ(inner) => return over_arguments(elab, inner, args),
        _ => {}
    }
    if args.iter().any(|arg| ***arg == *tm) {
        return true;
    }
    for name in ["nat::Nat::add", "nat::Nat::mul", "nat::Nat::sub", "nat::Nat::div", "nat::Nat::mod"] {
        if let Some(operands) = named_args(elab, tm, name) {
            return operands.len() == 2 && operands.iter().all(|operand| over_arguments(elab, operand, args));
        }
    }
    false
}

/// The bounded weak head of a global call when it is `Succ` of a leaf that
/// spells, or reaches one by [`named_arithmetic_shape`]'s own reduction.
/// Anything else, a call stuck on a match among them, stays an atom.
fn computed_successor(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, depth: u32) -> Option<Rc<Term>> {
    if !head_is_global(tm) {
        return None;
    }
    let reduct = Rc::new(elab.goal_oracle().whnf_term_bounded(&cx.gamma, tm).ok()?);
    if !matches!(&*reduct, Term::Succ(_)) {
        return None;
    }
    // The leaves are named by the call at the parts of its arguments: the
    // fields of an argument that is, or computes to, a constructor value,
    // and those an argument's own call would name. `ending(z, l).len()`
    // is `Succ` of `(zero_bytes(z) ++ be_bytes(…)).len()`, its argument's
    // tail, and `spelled(Cons(w, rest)).len()` ends in
    // `spelled(rest).len()`.
    let candidates = computed_candidates(elab, cx, tm, CANDIDATE_NESTING);
    named_arithmetic_shape(elab, cx, &reduct, &candidates, depth)
}

/// Nat operations [`reduce_and_name`] leaves to the reader.
const NAT_PRIMITIVES: [&str; 8] = [
    "nat::Nat::add",
    "nat::Nat::mul",
    "nat::Nat::pow",
    "nat::Nat::sub",
    "nat::Nat::div",
    "nat::Nat::mod",
    "nat::Nat::max",
    "nat::Nat::min",
];

/// How deep [`computed_candidates`] looks into nested calls.
const CANDIDATE_NESTING: u32 = 2;

/// At most this many candidates are tried at each leaf.
const CANDIDATE_LIMIT: usize = 16;

/// `tm`, a global call, with one argument replaced by a part of it: a field
/// of a constructor value the argument is or computes to, or (to `nesting`
/// calls deep) one of the argument's own candidates. Each spells.
fn computed_candidates(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, nesting: u32) -> Vec<Rc<Term>> {
    let (head, args) = app_spine(tm);
    if !matches!(head, Term::GlobalTm { .. }) {
        return Vec::new();
    }
    let arity = args.len();
    let mut out = Vec::new();
    for (position, arg) in args.iter().enumerate() {
        let mut parts = Vec::new();
        let value = if is_ctor_value(arg) {
            Some(Rc::clone(arg))
        } else if head_is_global(arg) {
            elab.goal_oracle()
                .whnf_term_bounded(&cx.gamma, arg)
                .ok()
                .map(Rc::new)
                .filter(is_ctor_value)
        } else {
            None
        };
        if let Some(value) = value {
            parts.extend(constructor_fields(elab, cx, &value));
        }
        if nesting > 0 {
            parts.extend(computed_candidates(elab, cx, arg, nesting - 1));
        }
        for part in parts {
            let candidate = with_arg_at(tm, arity - 1 - position, &part);
            if !out.contains(&candidate) && nat_term_source(elab, cx, &candidate).is_ok() {
                out.push(candidate);
            }
            if out.len() >= CANDIDATE_LIMIT {
                return out;
            }
        }
    }
    out
}

/// The fields of a constructor value; none for anything else, or a
/// container constructor.
fn constructor_fields(elab: &Elaborator, cx: &Cx, value: &Rc<Term>) -> Vec<Rc<Term>> {
    match &**value {
        Term::Supf { shape, label, children, .. } => {
            let Some(ind) = elab.display_tag_of(shape) else { return Vec::new() };
            let index = crate::spelling::inj_path(label, ind.ctors.len()).ctor;
            let Some(ctor) = ind.ctors.get(index) else { return Vec::new() };
            if ctor.container().is_some() {
                return Vec::new();
            }
            crate::spelling::tuple_fields(elab, cx, children, 0, ctor.arity(), 0).unwrap_or_default()
        }
        Term::Succ(inner) => vec![Rc::clone(inner)],
        _ => Vec::new(),
    }
}

/// The Int constructor value `OfNat(e)` a global call computes to, when `e`
/// spells: `x.den.int()` is `OfNat(x.den)`. The Nat side then reads
/// `e`, so the call meets the same atoms a Nat fact about them states.
fn computed_of_nat(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Option<Rc<Term>> {
    if !head_is_global(tm) {
        return None;
    }
    let reduct = Rc::new(elab.goal_oracle().whnf_term_bounded(&cx.gamma, tm).ok()?);
    let payload = of_nat_payload(elab, &reduct)?;
    nat_term_source(elab, cx, payload).ok()?;
    Some(reduct)
}

/// The applied spine of `tm`: its head and its arguments, outermost last.
fn app_spine(tm: &Rc<Term>) -> (&Term, Vec<&Rc<Term>>) {
    let mut args = Vec::new();
    let mut head = &**tm;
    while let Some((fun, arg)) = crate::spelling::app_of(head) {
        args.push(arg);
        head = fun;
    }
    args.reverse();
    (head, args)
}

fn is_ctor_value(tm: &Rc<Term>) -> bool {
    matches!(
        &**tm,
        Term::Supf { .. }
            | Term::Inl { .. }
            | Term::Inr { .. }
            | Term::InlAt { .. }
            | Term::InrAt { .. }
            | Term::Zero
            | Term::Succ(_)
    )
}

/// §2 step 3's candidates: `g(ā[C(f̄) ↦ fᵢ])` for each recursive field `fᵢ` of
/// each constructor argument. Built from the *original* term, so a candidate
/// spells under a name the rest of the goal produces too (§5); one that does
/// not spell is no use to interning and is dropped here.
fn recursive_field_candidates(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>) -> Vec<Rc<Term>> {
    let (_, args) = app_spine(tm);
    let arity = args.len();
    let mut out = Vec::new();
    for (position, arg) in args.iter().enumerate() {
        for field in constructor_fields(elab, cx, arg) {
            // `app_spine` counts from the head; `with_arg_at` from the outside.
            let candidate = with_arg_at(tm, arity - 1 - position, &field);
            if nat_term_source(elab, cx, &candidate).is_ok() {
                out.push(candidate);
            }
        }
    }
    out
}

/// `tm` with the argument `outward` applications from the outside replaced.
pub(crate) fn with_arg_at(tm: &Rc<Term>, outward: usize, new: &Rc<Term>) -> Rc<Term> {
    // The checked spelling carries no annotation that a replaced argument
    // could leave stale (docs/elaborator/app-by-head-type-design.md §6.2).
    if let Term::AppAt { fun, arg } = &**tm {
        let (fun, arg) = if outward == 0 {
            (Rc::clone(fun), Rc::clone(new))
        } else {
            (with_arg_at(fun, outward - 1, new), Rc::clone(arg))
        };
        return Rc::new(Term::AppAt { fun, arg });
    }
    let Term::App {
        fun,
        dom_level,
        cod_level,
        dom,
        cod,
        arg,
    } = &**tm
    else {
        return Rc::clone(tm);
    };
    let (fun, arg) = if outward == 0 {
        (Rc::clone(fun), Rc::clone(new))
    } else {
        (with_arg_at(fun, outward - 1, new), Rc::clone(arg))
    };
    Rc::new(Term::App {
        fun,
        dom_level: dom_level.clone(),
        cod_level: cod_level.clone(),
        dom: Rc::clone(dom),
        cod: Rc::clone(cod),
        arg,
    })
}

/// §2 steps 1–2 on `tm`, with step 3 applied to each leaf: the reduct is kept
/// only when its head became arithmetic, and it is rebuilt so that every leaf
/// spells.
fn named_arithmetic_reduct(
    elab: &Elaborator,
    cx: &Cx,
    tm: &Rc<Term>,
    candidates: &[Rc<Term>],
    depth: u32,
) -> Option<Rc<Term>> {
    if depth == 0 {
        return None;
    }
    let oracle = elab.goal_oracle();
    if let Ok(reduct) = oracle.whnf_term_bounded(&cx.gamma, tm)
        && let Some(named) = named_arithmetic_shape(elab, cx, &Rc::new(reduct), candidates, depth)
    {
        return Some(named);
    }
    // The weak head may be past the arithmetic: `+` itself unfolds to its
    // eliminator. So the head reducts are walked for the first whose head
    // is arithmetic and whose leaves are named.
    let mut walked = 0;
    for reduct in oracle.unfold(&cx.gamma, tm, Unfold::ArithmeticBody) {
        walked += 1;
        if !arithmetic_head(elab, &reduct) {
            continue;
        }
        if let Some(named) = named_arithmetic_shape(elab, cx, &Rc::new(reduct), candidates, depth) {
            return Some(named);
        }
    }
    if walked as u64 == Unfold::ArithmeticBody.steps()
        && let Ok(spelled) = nat_term_source(elab, cx, tm)
    {
        stopped(format!("`{spelled}` reached no arithmetic within {walked} unfolding steps"));
    }
    None
}

/// Whether `tm`'s head is one [`named_arithmetic_shape`] reads.
fn arithmetic_head(elab: &Elaborator, tm: &Term) -> bool {
    matches!(tm, Term::Zero | Term::NatLit(_) | Term::Succ(_))
        || ["nat::Nat::add", "nat::Nat::mul", "nat::Nat::div", "nat::Nat::mod"]
            .iter()
            .any(|name| named_args(elab, tm, name).is_some())
}

/// §2 step 2's test and step 3's rebuild, on a term already in weak head
/// normal form: an arithmetic head is kept and each of its leaves named,
/// anything else declines.
fn named_arithmetic_shape(
    elab: &Elaborator,
    cx: &Cx,
    tm: &Rc<Term>,
    candidates: &[Rc<Term>],
    depth: u32,
) -> Option<Rc<Term>> {
    match &**tm {
        // A definition's base case that is a parameter or a numeral:
        // `x.doubled(0)` is `x`.
        Term::Zero | Term::NatLit(_) | Term::Var(_) => return Some(Rc::clone(tm)),
        Term::Succ(inner) => {
            let named = name_leaf(elab, cx, inner, candidates, depth)?;
            return Some(Rc::new(Term::Succ(named)));
        }
        _ => {}
    }
    for name in ["nat::Nat::add", "nat::Nat::mul", "nat::Nat::div", "nat::Nat::mod"] {
        let Some(args) = named_args(elab, tm, name) else {
            continue;
        };
        let [left, right] = args.as_slice() else {
            continue;
        };
        let left = name_leaf(elab, cx, left, candidates, depth)?;
        let right = name_leaf(elab, cx, right, candidates, depth)?;
        let rebuilt = with_arg_at(tm, 0, &right);
        return Some(with_arg_at(&rebuilt, 1, &left));
    }
    None
}

/// §2 step 3 at one leaf of the reduct, plus §2.1: a leaf no candidate
/// converts against is reduced once more under the *same* candidates, since
/// they are the only spellings the rest of the goal shares.
fn name_leaf(
    elab: &Elaborator,
    cx: &Cx,
    leaf: &Rc<Term>,
    candidates: &[Rc<Term>],
    depth: u32,
) -> Option<Rc<Term>> {
    if nat_term_source(elab, cx, leaf).is_ok() {
        return Some(Rc::clone(leaf));
    }
    // A leaf that is a β-redex is its contractum, at no cost to the depth:
    // a fold's accumulator is its step function applied
    // (`(λ acc b => acc * 256 + b.toNat())(acc′, b2)`).
    if let Some(contracted) = crate::spelling::beta_head(leaf) {
        return name_leaf(elab, cx, &Rc::new(contracted), candidates, depth);
    }
    for candidate in candidates {
        if elab
            .goal_oracle()
            .convert_term(
                &cx.gamma,
                Layer::Prog,
                leaf,
                candidate,
                &Type::Nat,
                &Level::Zero,
            )
            .is_ok()
        {
            return Some(Rc::clone(candidate));
        }
    }
    // A leaf that is *already* arithmetic — `nat::Nat::add(u₁, u₂)` under the
    // successor of a branching measure — is decomposed where it stands.
    // Reducing it would only unfold `add` into its eliminator and lose the
    // head this reflection is looking for.
    if let Some(shaped) = named_arithmetic_shape(elab, cx, leaf, candidates, depth) {
        return Some(shaped);
    }
    if let Some(peeled) = peeled_successors(elab, cx, leaf, candidates) {
        return Some(peeled);
    }
    named_arithmetic_reduct(elab, cx, leaf, candidates, depth - 1)
}

/// Successors a leaf computes to, one after another, peeled without
/// spending the reduction depth until what is left spells or converts to a
/// candidate: `spelled(Cons(w, rest)).len()` is four successors of
/// `spelled(rest).len()`. A list of known length has as many, so the peels
/// are bounded rather than counted against the depth.
fn peeled_successors(elab: &Elaborator, cx: &Cx, leaf: &Rc<Term>, candidates: &[Rc<Term>]) -> Option<Rc<Term>> {
    if candidates.is_empty() {
        return None;
    }
    let oracle = elab.goal_oracle();
    let mut current = Rc::clone(leaf);
    for peels in 1..=SUCCESSOR_PEELS {
        let reduct = oracle.whnf_term_bounded(&cx.gamma, &current).ok()?;
        let Term::Succ(inner) = reduct else { return None };
        // A candidate first: a reduct that spells may still be one no fact
        // states (`(Cons(b, …) ++ t).len()`), where the candidate is the
        // spelling the facts share.
        let named = candidates
            .iter()
            .find(|candidate| {
                oracle.convert_term(&cx.gamma, Layer::Prog, &inner, candidate, &Type::Nat, &Level::Zero).is_ok()
            })
            .cloned()
            .or_else(|| nat_term_source(elab, cx, &inner).is_ok().then(|| Rc::clone(&inner)));
        if let Some(named) = named {
            return Some((0..peels).fold(named, |term, _| Rc::new(Term::Succ(term))));
        }
        current = inner;
    }
    None
}

/// The successors [`peeled_successors`] takes off before it gives up.
const SUCCESSOR_PEELS: usize = 16;

fn atom_list_source(elab: &Elaborator, cx: &Cx, atoms: &AtomTable<ReflectedAtom>) -> Result<String, String> {
    let mut acc = "list::Nil".to_string();
    for atom in atoms.iter().rev() {
        let src = atom_source(elab, cx, atom)?;
        acc = format!("list::Cons({src}, {acc})");
    }
    Ok(acc)
}

/// Purely numeric linear evaluation of an [`AffineSyntax`] tree (no proof or string building).
fn eval_linear(syntax: &AffineSyntax) -> Result<LinearExpr, String> {
    match syntax {
        AffineSyntax::Const { value } => Ok(LinearExpr::constant(*value)),
        AffineSyntax::Atom { index } => Ok(LinearExpr::atom(index.index())),
        AffineSyntax::DivZero { .. } | AffineSyntax::NatDivZero { .. } => {
            Ok(LinearExpr::constant(0))
        }
        AffineSyntax::Mod { expanded, .. } | AffineSyntax::NatMod { expanded, .. } => {
            eval_linear(expanded)
        }
        AffineSyntax::ModZero { dividend, .. } | AffineSyntax::NatModZero { dividend, .. } => {
            eval_linear(dividend)
        }
        AffineSyntax::Add { left, right } | AffineSyntax::NatAdd { left, right, .. } => {
            let l = eval_linear(left)?;
            let r = eval_linear(right)?;
            l.checked_add(&r).map_err(|failure| failure.to_string())
        }
        AffineSyntax::Neg { inner } => {
            let i = eval_linear(inner)?;
            i.checked_scale(-1).map_err(|failure| failure.to_string())
        }
        AffineSyntax::Scale { factor, inner, .. } | AffineSyntax::NatScale { factor, inner, .. } => {
            let i = eval_linear(inner)?;
            i.checked_scale(*factor).map_err(|failure| failure.to_string())
        }
    }
}

/// Emit a direct kernel [`Term`] normalization proof for an [`AffineSyntax`] node.
fn normalize_syntax_term(
    b: &mut crate::omega_term::OmegaTermBuilder<'_>,
    syntax: &AffineSyntax,
    atoms_tm: &Rc<Term>,
    atom_int_terms: &[Rc<Term>],
) -> Result<NormalizedTerm, String> {
    match syntax {
        AffineSyntax::Const { value } => {
            let c = b.int_lit(*value);
            let row = b.call("omega::zeros", &[Rc::clone(atoms_tm)])?;
            let proof = b.call("omega::normalize_const", &[Rc::clone(&c), Rc::clone(atoms_tm)])?;
            Ok(NormalizedTerm {
                term: c,
                linear: LinearExpr::constant(*value),
                row,
                proof,
            })
        }
        AffineSyntax::Atom { index } => {
            let idx = index.index();
            let idx_tm = b.nat_lit(idx as Z);
            let row = b.call("omega::basis", &[Rc::clone(&idx_tm), Rc::clone(atoms_tm)])?;
            let proof = b.call("omega::normalize_atom", &[idx_tm, Rc::clone(atoms_tm)])?;
            Ok(NormalizedTerm {
                term: Rc::clone(&atom_int_terms[idx]),
                linear: LinearExpr::atom(idx),
                row,
                proof,
            })
        }
        AffineSyntax::Mod {
            dividend_term,
            divisor,
            expanded,
        } => {
            let exp = normalize_syntax_term(b, expanded, atoms_tm, atom_int_terms)?;
            let div_tm = b.int_lit(*divisor);
            let term = b.call("int::Int::mod", &[Rc::clone(dividend_term), Rc::clone(&div_tm)])?;
            let c_tm = b.int_lit(exp.linear.constant);
            let proof = b.call(
                "omega::normalize_mod",
                &[
                    Rc::clone(dividend_term),
                    div_tm,
                    c_tm,
                    Rc::clone(&exp.row),
                    Rc::clone(atoms_tm),
                    exp.proof,
                ],
            )?;
            Ok(NormalizedTerm {
                term,
                linear: exp.linear,
                row: exp.row,
                proof,
            })
        }
        AffineSyntax::DivZero { dividend_term } => {
            let zero = b.int_lit(0);
            let term = b.call("int::Int::div", &[Rc::clone(dividend_term), zero])?;
            let row = b.call("omega::zeros", &[Rc::clone(atoms_tm)])?;
            let proof = b.call(
                "omega::normalize_div_zero",
                &[Rc::clone(dividend_term), Rc::clone(atoms_tm)],
            )?;
            Ok(NormalizedTerm {
                term,
                linear: LinearExpr::constant(0),
                row,
                proof,
            })
        }
        AffineSyntax::ModZero {
            dividend_term,
            dividend,
        } => {
            let d = normalize_syntax_term(b, dividend, atoms_tm, atom_int_terms)?;
            let zero = b.int_lit(0);
            let term = b.call("int::Int::mod", &[Rc::clone(dividend_term), zero])?;
            let c_tm = b.int_lit(d.linear.constant);
            let proof = b.call(
                "omega::normalize_mod_zero",
                &[
                    Rc::clone(dividend_term),
                    c_tm,
                    Rc::clone(&d.row),
                    Rc::clone(atoms_tm),
                    d.proof,
                ],
            )?;
            Ok(NormalizedTerm {
                term,
                linear: d.linear,
                row: d.row,
                proof,
            })
        }
        AffineSyntax::NatMod {
            dividend_term,
            divisor_term,
            expanded,
        } => {
            let exp = normalize_syntax_term(b, expanded, atoms_tm, atom_int_terms)?;
            let mod_nat = b.call(
                "nat::Nat::mod",
                &[Rc::clone(dividend_term), Rc::clone(divisor_term)],
            )?;
            let term = b.of_nat(&mod_nat);
            let c_tm = b.int_lit(exp.linear.constant);
            let proof = b.call(
                "omega::normalize_nat_mod",
                &[
                    Rc::clone(dividend_term),
                    Rc::clone(divisor_term),
                    c_tm,
                    Rc::clone(&exp.row),
                    Rc::clone(atoms_tm),
                    exp.proof,
                ],
            )?;
            Ok(NormalizedTerm {
                term,
                linear: exp.linear,
                row: exp.row,
                proof,
            })
        }
        AffineSyntax::NatDivZero { dividend_term } => {
            let zero = b.nat_lit(0);
            let div_nat = b.call("nat::Nat::div", &[Rc::clone(dividend_term), zero])?;
            let term = b.of_nat(&div_nat);
            let row = b.call("omega::zeros", &[Rc::clone(atoms_tm)])?;
            let proof = b.call(
                "omega::normalize_nat_div_zero",
                &[Rc::clone(dividend_term), Rc::clone(atoms_tm)],
            )?;
            Ok(NormalizedTerm {
                term,
                linear: LinearExpr::constant(0),
                row,
                proof,
            })
        }
        AffineSyntax::NatModZero {
            dividend_term,
            dividend,
        } => {
            let d = normalize_syntax_term(b, dividend, atoms_tm, atom_int_terms)?;
            let zero = b.nat_lit(0);
            let mod_nat = b.call("nat::Nat::mod", &[Rc::clone(dividend_term), zero])?;
            let term = b.of_nat(&mod_nat);
            let c_tm = b.int_lit(d.linear.constant);
            let proof = b.call(
                "omega::normalize_nat_mod_zero",
                &[
                    Rc::clone(dividend_term),
                    c_tm,
                    Rc::clone(&d.row),
                    Rc::clone(atoms_tm),
                    d.proof,
                ],
            )?;
            Ok(NormalizedTerm {
                term,
                linear: d.linear,
                row: d.row,
                proof,
            })
        }
        AffineSyntax::Add { left, right } => {
            let l = normalize_syntax_term(b, left, atoms_tm, atom_int_terms)?;
            let r = normalize_syntax_term(b, right, atoms_tm, atom_int_terms)?;
            let linear = l
                .linear
                .checked_add(&r.linear)
                .map_err(|failure| failure.to_string())?;
            let row = b.call("omega::add_coeffs", &[Rc::clone(&l.row), Rc::clone(&r.row)])?;
            let lc = b.int_lit(l.linear.constant);
            let rc = b.int_lit(r.linear.constant);
            let proof = b.call(
                "omega::normalize_add",
                &[
                    Rc::clone(&l.term),
                    Rc::clone(&r.term),
                    lc,
                    rc,
                    l.row,
                    r.row,
                    Rc::clone(atoms_tm),
                    l.proof,
                    r.proof,
                ],
            )?;
            let term = b.call("int::Int::add", &[l.term, r.term])?;
            Ok(NormalizedTerm {
                term,
                linear,
                row,
                proof,
            })
        }
        AffineSyntax::NatAdd {
            left_nat,
            right_nat,
            left,
            right,
        } => {
            let l = normalize_syntax_term(b, left, atoms_tm, atom_int_terms)?;
            let r = normalize_syntax_term(b, right, atoms_tm, atom_int_terms)?;
            let linear = l
                .linear
                .checked_add(&r.linear)
                .map_err(|failure| failure.to_string())?;
            let row = b.call("omega::add_coeffs", &[Rc::clone(&l.row), Rc::clone(&r.row)])?;
            let lc = b.int_lit(l.linear.constant);
            let rc = b.int_lit(r.linear.constant);
            let proof = b.call(
                "omega::normalize_nat_add",
                &[
                    Rc::clone(left_nat),
                    Rc::clone(right_nat),
                    lc,
                    rc,
                    l.row,
                    r.row,
                    Rc::clone(atoms_tm),
                    l.proof,
                    r.proof,
                ],
            )?;
            let sum_nat = b.call("nat::Nat::add", &[Rc::clone(left_nat), Rc::clone(right_nat)])?;
            let term = b.of_nat(&sum_nat);
            Ok(NormalizedTerm {
                term,
                linear,
                row,
                proof,
            })
        }
        AffineSyntax::Neg { inner } => {
            let i = normalize_syntax_term(b, inner, atoms_tm, atom_int_terms)?;
            let linear = i
                .linear
                .checked_scale(-1)
                .map_err(|failure| failure.to_string())?;
            let neg1 = b.int_lit(-1);
            let row = b.call("omega::scale", &[neg1, Rc::clone(&i.row)])?;
            let ic = b.int_lit(i.linear.constant);
            let proof = b.call(
                "omega::normalize_neg",
                &[Rc::clone(&i.term), ic, i.row, Rc::clone(atoms_tm), i.proof],
            )?;
            let term = b.call("int::Int::neg", &[i.term])?;
            Ok(NormalizedTerm {
                term,
                linear,
                row,
                proof,
            })
        }
        AffineSyntax::Scale {
            factor,
            factor_on_left,
            inner,
        } => {
            let i = normalize_syntax_term(b, inner, atoms_tm, atom_int_terms)?;
            let linear = i
                .linear
                .checked_scale(*factor)
                .map_err(|failure| failure.to_string())?;
            let f_tm = b.int_lit(*factor);
            let row = b.call("omega::scale", &[Rc::clone(&f_tm), Rc::clone(&i.row)])?;
            let ic = b.int_lit(i.linear.constant);
            let (lemma, a0, a1) = if *factor_on_left {
                ("omega::normalize_scale", Rc::clone(&f_tm), Rc::clone(&i.term))
            } else {
                ("omega::normalize_scale_right", Rc::clone(&i.term), Rc::clone(&f_tm))
            };
            let proof = b.call(
                lemma,
                &[Rc::clone(&a0), Rc::clone(&a1), ic, i.row, Rc::clone(atoms_tm), i.proof],
            )?;
            let term = b.call("int::Int::mul", &[a0, a1])?;
            Ok(NormalizedTerm {
                term,
                linear,
                row,
                proof,
            })
        }
        AffineSyntax::NatScale {
            factor,
            factor_on_left,
            factor_nat,
            inner_nat,
            inner,
        } => {
            let i = normalize_syntax_term(b, inner, atoms_tm, atom_int_terms)?;
            let linear = i
                .linear
                .checked_scale(*factor)
                .map_err(|failure| failure.to_string())?;
            let f_tm = b.int_lit(*factor);
            let row = b.call("omega::scale", &[f_tm, Rc::clone(&i.row)])?;
            let ic = b.int_lit(i.linear.constant);
            let (lemma, a0, a1) = if *factor_on_left {
                (
                    "omega::normalize_nat_scale_left",
                    Rc::clone(factor_nat),
                    Rc::clone(inner_nat),
                )
            } else {
                (
                    "omega::normalize_nat_scale_right",
                    Rc::clone(inner_nat),
                    Rc::clone(factor_nat),
                )
            };
            let proof = b.call(
                lemma,
                &[Rc::clone(&a0), Rc::clone(&a1), ic, i.row, Rc::clone(atoms_tm), i.proof],
            )?;
            let prod_nat = b.call("nat::Nat::mul", &[a0, a1])?;
            let term = b.of_nat(&prod_nat);
            Ok(NormalizedTerm {
                term,
                linear,
                row,
                proof,
            })
        }
    }
}

fn normalize_syntax(
    elab: &Elaborator,
    cx: &Cx,
    syntax: &AffineSyntax,
    atoms_source: &str,
    atoms: &AtomTable<ReflectedAtom>,
) -> Result<Normalized, String> {
    match syntax {
        AffineSyntax::Const { value } => {
            let row_source = format!("omega::zeros({atoms_source})");
            Ok(Normalized {
                source: int(*value),
                linear: LinearExpr::constant(*value),
                proof: format!("omega::normalize_const({}, {})", int(*value), atoms_source),
                row_source,
            })
        }
        AffineSyntax::Atom { index } => {
            let idx = index.index();
            let source = atom_source(elab, cx, atoms.get(*index))?;
            let row_source = format!("omega::basis({idx}, {atoms_source})");
            Ok(Normalized {
                source,
                linear: LinearExpr::atom(idx),
                proof: format!("omega::normalize_atom({idx}, {atoms_source})"),
                row_source,
            })
        }
        AffineSyntax::Mod {
            dividend_term,
            divisor,
            expanded,
        } => {
            let expanded = normalize_syntax(elab, cx, expanded, atoms_source, atoms)?;
            let dividend_source = int_term_source(elab, cx, dividend_term)?;
            let divisor_source = int(*divisor);
            let proof = format!(
                "omega::normalize_mod({}, {}, {}, {}, {}, {})",
                dividend_source,
                divisor_source,
                int(expanded.linear.constant),
                expanded.row_source,
                atoms_source,
                expanded.proof,
            );
            Ok(Normalized {
                source: format!("int::Int::mod({dividend_source}, {divisor_source})"),
                linear: expanded.linear,
                row_source: expanded.row_source,
                proof,
            })
        }
        AffineSyntax::DivZero { dividend_term } => {
            let dividend_source = int_term_source(elab, cx, dividend_term)?;
            let row_source = format!("omega::zeros({atoms_source})");
            Ok(Normalized {
                source: format!("int::Int::div({dividend_source}, int::OfNat(0))"),
                linear: LinearExpr::constant(0),
                proof: format!(
                    "omega::normalize_div_zero({}, {})",
                    dividend_source, atoms_source
                ),
                row_source,
            })
        }
        AffineSyntax::ModZero {
            dividend_term,
            dividend,
        } => {
            let dividend_source = int_term_source(elab, cx, dividend_term)?;
            let dividend = normalize_syntax(elab, cx, dividend, atoms_source, atoms)?;
            let proof = format!(
                "omega::normalize_mod_zero({}, {}, {}, {}, {})",
                dividend_source,
                int(dividend.linear.constant),
                dividend.row_source,
                atoms_source,
                dividend.proof,
            );
            Ok(Normalized {
                source: format!("int::Int::mod({dividend_source}, int::OfNat(0))"),
                linear: dividend.linear,
                row_source: dividend.row_source,
                proof,
            })
        }
        AffineSyntax::NatMod {
            dividend_term,
            divisor_term,
            expanded,
        } => {
            let dividend_source = nat_term_source(elab, cx, dividend_term)?;
            let divisor_source = nat_term_source(elab, cx, divisor_term)?;
            let expanded = normalize_syntax(elab, cx, expanded, atoms_source, atoms)?;
            let proof = format!(
                "omega::normalize_nat_mod({}, {}, {}, {}, {}, {})",
                dividend_source,
                divisor_source,
                int(expanded.linear.constant),
                expanded.row_source,
                atoms_source,
                expanded.proof,
            );
            Ok(Normalized {
                source: format!("int::OfNat(nat::Nat::mod({dividend_source}, {divisor_source}))"),
                linear: expanded.linear,
                row_source: expanded.row_source,
                proof,
            })
        }
        AffineSyntax::NatDivZero { dividend_term } => {
            let dividend_source = nat_term_source(elab, cx, dividend_term)?;
            let row_source = format!("omega::zeros({atoms_source})");
            Ok(Normalized {
                source: format!("int::OfNat(nat::Nat::div({dividend_source}, 0))"),
                linear: LinearExpr::constant(0),
                proof: format!(
                    "omega::normalize_nat_div_zero({}, {})",
                    dividend_source, atoms_source
                ),
                row_source,
            })
        }
        AffineSyntax::NatModZero {
            dividend_term,
            dividend,
        } => {
            let dividend_source = nat_term_source(elab, cx, dividend_term)?;
            let dividend = normalize_syntax(elab, cx, dividend, atoms_source, atoms)?;
            let proof = format!(
                "omega::normalize_nat_mod_zero({}, {}, {}, {}, {})",
                dividend_source,
                int(dividend.linear.constant),
                dividend.row_source,
                atoms_source,
                dividend.proof,
            );
            Ok(Normalized {
                source: format!("int::OfNat(nat::Nat::mod({dividend_source}, 0))"),
                linear: dividend.linear,
                row_source: dividend.row_source,
                proof,
            })
        }
        AffineSyntax::Add { left, right } => {
            let left = normalize_syntax(elab, cx, left, atoms_source, atoms)?;
            let right = normalize_syntax(elab, cx, right, atoms_source, atoms)?;
            let linear = left
                .linear
                .checked_add(&right.linear)
                .map_err(|failure| failure.to_string())?;
            let row_source = format!(
                "omega::add_coeffs({}, {})",
                left.row_source, right.row_source
            );
            let proof = format!(
                "omega::normalize_add({}, {}, {}, {}, {}, {}, {}, {}, {})",
                left.source,
                right.source,
                int(left.linear.constant),
                int(right.linear.constant),
                left.row_source,
                right.row_source,
                atoms_source,
                left.proof,
                right.proof,
            );
            Ok(Normalized {
                source: format!("int::Int::add({}, {})", left.source, right.source),
                linear,
                row_source,
                proof,
            })
        }
        AffineSyntax::NatAdd {
            left_nat,
            right_nat,
            left,
            right,
        } => {
            let left_nat_s = nat_term_source(elab, cx, left_nat)?;
            let right_nat_s = nat_term_source(elab, cx, right_nat)?;
            let left = normalize_syntax(elab, cx, left, atoms_source, atoms)?;
            let right = normalize_syntax(elab, cx, right, atoms_source, atoms)?;
            let linear = left
                .linear
                .checked_add(&right.linear)
                .map_err(|failure| failure.to_string())?;
            let row_source = format!(
                "omega::add_coeffs({}, {})",
                left.row_source, right.row_source
            );
            let proof = format!(
                "omega::normalize_nat_add({}, {}, {}, {}, {}, {}, {}, {}, {})",
                left_nat_s,
                right_nat_s,
                int(left.linear.constant),
                int(right.linear.constant),
                left.row_source,
                right.row_source,
                atoms_source,
                left.proof,
                right.proof,
            );
            Ok(Normalized {
                source: format!("int::OfNat(nat::Nat::add({}, {}))", left_nat_s, right_nat_s),
                linear,
                row_source,
                proof,
            })
        }
        AffineSyntax::Neg { inner } => {
            let inner = normalize_syntax(elab, cx, inner, atoms_source, atoms)?;
            let linear = inner
                .linear
                .checked_scale(-1)
                .map_err(|failure| failure.to_string())?;
            let row_source = format!("omega::scale({}, {})", int(-1), inner.row_source);
            let proof = format!(
                "omega::normalize_neg({}, {}, {}, {}, {})",
                inner.source,
                int(inner.linear.constant),
                inner.row_source,
                atoms_source,
                inner.proof,
            );
            Ok(Normalized {
                source: format!("int::Int::neg({})", inner.source),
                linear,
                row_source,
                proof,
            })
        }
        AffineSyntax::Scale {
            factor,
            factor_on_left,
            inner,
        } => {
            let inner = normalize_syntax(elab, cx, inner, atoms_source, atoms)?;
            let linear = inner
                .linear
                .checked_scale(*factor)
                .map_err(|failure| failure.to_string())?;
            let row_source = format!("omega::scale({}, {})", int(*factor), inner.row_source);
            let lemma = if *factor_on_left {
                "omega::normalize_scale"
            } else {
                "omega::normalize_scale_right"
            };
            let proof = format!(
                "{lemma}({}, {}, {}, {}, {}, {})",
                if *factor_on_left {
                    int(*factor)
                } else {
                    inner.source.clone()
                },
                if *factor_on_left {
                    inner.source.clone()
                } else {
                    int(*factor)
                },
                int(inner.linear.constant),
                inner.row_source,
                atoms_source,
                inner.proof,
            );
            Ok(Normalized {
                source: if *factor_on_left {
                    format!("int::Int::mul({}, {})", int(*factor), inner.source)
                } else {
                    format!("int::Int::mul({}, {})", inner.source, int(*factor))
                },
                linear,
                row_source,
                proof,
            })
        }
        AffineSyntax::NatScale {
            factor,
            factor_on_left,
            factor_nat,
            inner_nat,
            inner,
        } => {
            let factor_nat_s = nat_term_source(elab, cx, factor_nat)?;
            let inner_nat_s = nat_term_source(elab, cx, inner_nat)?;
            let inner = normalize_syntax(elab, cx, inner, atoms_source, atoms)?;
            let linear = inner
                .linear
                .checked_scale(*factor)
                .map_err(|failure| failure.to_string())?;
            let row_source = format!("omega::scale({}, {})", int(*factor), inner.row_source);
            let lemma = if *factor_on_left {
                "omega::normalize_nat_scale_left"
            } else {
                "omega::normalize_nat_scale_right"
            };
            let proof = format!(
                "{lemma}({}, {}, {}, {}, {}, {})",
                if *factor_on_left {
                    &factor_nat_s
                } else {
                    &inner_nat_s
                },
                if *factor_on_left {
                    &inner_nat_s
                } else {
                    &factor_nat_s
                },
                int(inner.linear.constant),
                inner.row_source,
                atoms_source,
                inner.proof,
            );
            Ok(Normalized {
                source: if *factor_on_left {
                    format!("int::OfNat(nat::Nat::mul({}, {}))", factor_nat_s, inner_nat_s)
                } else {
                    format!("int::OfNat(nat::Nat::mul({}, {}))", inner_nat_s, factor_nat_s)
                },
                linear,
                row_source,
                proof,
            })
        }
    }
}

impl Evidence {
    fn to_term(&self, b: &mut crate::omega_term::OmegaTermBuilder<'_>) -> Result<Rc<Term>, String> {
        match self {
            Evidence::Direct { term, .. } => Ok(Rc::clone(term)),
            Evidence::NatLeToInt { left, right, proof, .. } => {
                b.call("omega::nat_le_to_int", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])
            }
            Evidence::NatLtToInt { left, right, proof, .. } => {
                b.call("omega::nat_lt_to_int", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])
            }
            Evidence::NatEqToInt { left, right, proof, .. } => {
                b.call("int::Int::cong_ofnat", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])
            }
            Evidence::NotIntLe { left, right, proof, .. } => {
                b.call("int::Int::lt_of_not_le", &[Rc::clone(right), Rc::clone(left), Rc::clone(proof)])
            }
            Evidence::NotIntLt { left, right, proof, .. } => {
                b.call("int::Int::le_of_not_lt", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])
            }
            Evidence::NotNatLe { left, right, proof, .. } => {
                let inner = b.call("omega::nat_lt_of_not_le", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])?;
                b.call("omega::nat_lt_to_int", &[Rc::clone(right), Rc::clone(left), inner])
            }
            Evidence::NotNatLt { left, right, proof, .. } => {
                let inner = b.call("omega::nat_le_of_not_lt", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])?;
                b.call("omega::nat_le_to_int", &[Rc::clone(right), Rc::clone(left), inner])
            }
            Evidence::NotNatEq { left, right, proof, .. } => {
                b.call("int::Int::ofnat_ne", &[Rc::clone(left), Rc::clone(right), Rc::clone(proof)])
            }
            Evidence::WordRange { nat_term, width, word_term } => {
                let w = b.nat_lit(*width);
                let two = b.nat_lit(2);
                let pow = b.call("nat::Nat::pow", &[two, Rc::clone(&w)])?;
                let lt = b.call(WORD_RANGE_LEMMA, &[w, Rc::clone(word_term)])?;
                b.call("omega::nat_lt_to_int", &[Rc::clone(nat_term), pow, lt])
            }
            Evidence::NatDivLower { dividend, divisor_pred } => {
                let dp = b.nat_lit(*divisor_pred);
                b.call("omega::nat_div_lower", &[Rc::clone(dividend), dp])
            }
            Evidence::NatDivUpper { dividend, divisor_pred } => {
                let dp = b.nat_lit(*divisor_pred);
                b.call("omega::nat_div_upper", &[Rc::clone(dividend), dp])
            }
            Evidence::IntDivLower { dividend, divisor } => {
                let d = b.int_lit(*divisor);
                let nz = b.literal_int_nonzero(*divisor)?;
                b.call("omega::div_lower_nonzero", &[Rc::clone(dividend), d, nz])
            }
            Evidence::IntDivUpper { dividend, divisor } => {
                let d = b.int_lit(*divisor);
                let nz = b.literal_int_nonzero(*divisor)?;
                b.call("omega::div_upper_nonzero", &[Rc::clone(dividend), d, nz])
            }
        }
    }

    fn to_source(&self, elab: &Elaborator, cx: &Cx) -> Result<String, String> {
        match self {
            Evidence::Direct { name, .. } => Ok(name.clone()),
            Evidence::NatLeToInt { left, right, name, .. } => Ok(format!(
                "omega::nat_le_to_int({}, {}, {})",
                nat_term_source(elab, cx, left)?,
                nat_term_source(elab, cx, right)?,
                name,
            )),
            Evidence::NatLtToInt { left, right, name, .. } => Ok(format!(
                "omega::nat_lt_to_int({}, {}, {})",
                nat_term_source(elab, cx, left)?,
                nat_term_source(elab, cx, right)?,
                name,
            )),
            Evidence::NatEqToInt { name, .. } => Ok(format!("int::Int::cong_ofnat({name})")),
            Evidence::NotIntLe { left, right, name, .. } => Ok(format!(
                "int::Int::lt_of_not_le({}, {}, {})",
                int_term_source(elab, cx, right)?,
                int_term_source(elab, cx, left)?,
                name,
            )),
            Evidence::NotIntLt { left, right, name, .. } => Ok(format!(
                "int::Int::le_of_not_lt({}, {}, {})",
                int_term_source(elab, cx, left)?,
                int_term_source(elab, cx, right)?,
                name,
            )),
            Evidence::NotNatLe { left, right, name, .. } => {
                let ls = nat_term_source(elab, cx, left)?;
                let rs = nat_term_source(elab, cx, right)?;
                Ok(format!(
                    "omega::nat_lt_to_int({rs}, {ls}, omega::nat_lt_of_not_le({ls}, {rs}, {name}))"
                ))
            }
            Evidence::NotNatLt { left, right, name, .. } => {
                let ls = nat_term_source(elab, cx, left)?;
                let rs = nat_term_source(elab, cx, right)?;
                Ok(format!(
                    "omega::nat_le_to_int({rs}, {ls}, omega::nat_le_of_not_lt({ls}, {rs}, {name}))"
                ))
            }
            Evidence::NotNatEq { name, .. } => Ok(format!("int::Int::ofnat_ne({name})")),
            Evidence::WordRange { nat_term, width, word_term } => {
                let ns = nat_term_source(elab, cx, nat_term)?;
                let ws = elab
                    .spell_term_source(cx, word_term)
                    .ok_or_else(|| "Omega could not spell a word range term".to_string())?;
                let w = nat_lit(*width);
                Ok(format!(
                    "omega::nat_lt_to_int({ns}, nat::Nat::pow(2, {w}), {WORD_RANGE_LEMMA}({w}, {ws}))"
                ))
            }
            Evidence::NatDivLower { dividend, divisor_pred } => Ok(format!(
                "omega::nat_div_lower({}, {})",
                nat_term_source(elab, cx, dividend)?,
                nat_lit(*divisor_pred),
            )),
            Evidence::NatDivUpper { dividend, divisor_pred } => Ok(format!(
                "omega::nat_div_upper({}, {})",
                nat_term_source(elab, cx, dividend)?,
                nat_lit(*divisor_pred),
            )),
            Evidence::IntDivLower { dividend, divisor } => Ok(format!(
                "omega::div_lower_nonzero({}, {}, {})",
                int_term_source(elab, cx, dividend)?,
                int(*divisor),
                literal_int_nonzero(*divisor)?,
            )),
            Evidence::IntDivUpper { dividend, divisor } => Ok(format!(
                "omega::div_upper_nonzero({}, {}, {})",
                int_term_source(elab, cx, dividend)?,
                int(*divisor),
                literal_int_nonzero(*divisor)?,
            )),
        }
    }
}

/// What an ordinary reflection read, before any of it is rendered: one
/// relation per local that states one, the local's name beside it, over one
/// atom table.
struct Collected {
    atoms: AtomTable<ReflectedAtom>,
    relations: Vec<ReflectedConstraint<AffineSyntax, Evidence>>,
    names: Vec<String>,
    skipped: Vec<String>,
    ranges: Vec<WordRange>,
}

/// A word's value is below its range: `toNat(w) < 2^n` at a literal width
/// `n`, for an atom `toNat(w)` met anywhere, in the goal or a fact
/// (issues/bv-omega-hypothesis-word-bound.md). Stated beside the facts, like a
/// division atom's bounds, so it never widens what a relevance layer reads.
struct WordRange {
    atom: AtomId,
    top: Z,
    nat_term: Rc<Term>,
    width: Z,
    word_term: Rc<Term>,
}

/// Widths past this have no `i128` range to state.
const WORD_RANGE_WIDTH: u32 = 126;

/// The range of every word atom of the table whose width is a literal and
/// whose range lemma is in scope.
fn word_ranges(elab: &Elaborator, _cx: &Cx, atoms: &AtomTable<ReflectedAtom>) -> Vec<WordRange> {
    if elab.lookup_global(WORD_RANGE_LEMMA).is_none() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (atom, entry) in atoms.iter_with_ids() {
        if !entry.is_nat || entry.division.is_some() {
            continue;
        }
        let Some(args) = named_args(elab, &entry.term, "bitvec::BitVec::toNat") else { continue };
        let [width, word] = args.as_slice() else { continue };
        let Some(width) = term_nat_value(width) else { continue };
        let eval_large = EVAL_LARGE_POWERS.with(|c| c.get());
        if !eval_large
            && u32::try_from(width).ok().is_some_and(|w| w > SMALL_WORD_RANGE_WIDTH && w <= WORD_RANGE_WIDTH)
        {
            SAW_LARGE_POWER.with(|c| c.set(true));
            continue;
        }
        let max_width = if eval_large { WORD_RANGE_WIDTH } else { SMALL_WORD_RANGE_WIDTH };
        let Some(top) = u32::try_from(width).ok().filter(|w| *w <= max_width).and_then(|w| 2i128.checked_pow(w)) else {
            continue;
        };
        out.push(WordRange {
            atom,
            top,
            nat_term: Rc::clone(&entry.term),
            width,
            word_term: Rc::clone(word),
        });
    }
    out
}

const WORD_RANGE_LEMMA: &str = "bitvec::BitVec::toNat_lt_pow";

const LENGTH_WORD: &str = "list_words::List::len_u64";

/// The proven write, `xs.put_at(i, v)`, and the length it keeps.
const WRITE: &str = "list_words::List::put_at";
const LENGTH_OF_WRITE: &str = "list_words::List::len_eq_put_at";

/// A list's length as a word, `xs.len_u64()` (`list_words`), is
/// `ofNat(xs.len())`, which wraps: at most the length. For each such word
/// among the atoms, the fact `toNat(xs.len_u64()) <= xs.len()`
/// (`List::len_u64_le`), so a test `i < xs.len_u64()` bounds an index
/// `i.toNat()` into `xs` (issues/owned-u64-indexing-auto-bounds.md). Its
/// evidence is the lemma's call, which a fact's name stands for.
fn length_links(
    elab: &Elaborator,
    cx: &Cx,
    facts: &[LocalFact],
    atoms: &mut AtomTable<ReflectedAtom>,
    relations: &mut Vec<ReflectedConstraint<AffineSyntax, Evidence>>,
    names: &mut Vec<String>,
) {
    if elab.lookup_global(LENGTH_WORD).is_none() {
        return;
    }
    let mut lists = Vec::new();
    for entry in atoms.iter() {
        let Some(args) = named_args(elab, &entry.term, "bitvec::BitVec::toNat") else { continue };
        let [_, word] = args.as_slice() else { continue };
        let Some(inner) = named_args(elab, word, LENGTH_WORD) else { continue };
        let Some(xs) = inner.last().and_then(|xs| elab.spell_term_source(cx, xs)) else { continue };
        if !lists.contains(&xs) {
            lists.push(xs);
        }
    }
    let mut proofs: Vec<String> = lists.into_iter().map(|xs| format!("list_words::List::len_u64_le({xs})")).collect();
    if elab.lookup_global(LENGTH_OF_WRITE).is_some() {
        for fact in facts {
            let decoded = crate::inductive::decoded(&fact.ty);
            let Type::Id { rhs, .. } = &*decoded else { continue };
            if named_args(elab, rhs, WRITE).is_none() {
                continue;
            }
            proofs.push(format!("{LENGTH_OF_WRITE}({})", fact.name));
        }
    }
    for proof in proofs {
        let Ok(expr) = parse_generated_expr(&proof) else { continue };
        let mark = (elab.pass.warnings.borrow().len(), elab.attempt.goal_arena.mark());
        let inferred = elab.generated_scope(|me| me.elab_infer(cx, &expr)).ok();
        elab.pass.warnings.borrow_mut().truncate(mark.0);
        let Some((tm, ty, _)) = inferred else {
            elab.attempt.goal_arena.rollback(mark.1);
            continue;
        };
        let tm_rc = Rc::new(tm);
        if heather_kernel::subst::global_var_bound_tm(&tm_rc) != 0 {
            elab.attempt.goal_arena.rollback(mark.1);
            continue;
        }
        elab.attempt.goal_arena.rollback(mark.1);
        let saved = atoms.iter().len();
        let label = format!("({proof})");
        match reflect_ordinary_relation(elab, cx, &label, &tm_rc, &ty, atoms) {
            Ok(Some(relation)) => {
                relations.push(relation);
                names.push(label);
            }
            _ => atoms.truncate(saved),
        }
    }
}

/// Numeric-only prepared assumption: carries its reflected [`AffineSyntax`] and
/// [`Evidence`] without eagerly rendering proof terms or strings.
enum PreparedAssumption {
    Relation {
        constraint: ReflectedConstraint<AffineSyntax, Evidence>,
        coeffs: Coeffs,
        interval: Interval,
    },
    AtomNonneg {
        index: usize,
        nat_term: Rc<Term>,
        coeffs: Coeffs,
        interval: Interval,
    },
    ExplicitDot {
        name: String,
        proof_term: Rc<Term>,
        row_term: Rc<Term>,
        row_source: String,
        coeffs: Coeffs,
        interval: Interval,
    },
}

impl PreparedAssumption {
    fn coeffs(&self) -> &Coeffs {
        match self {
            PreparedAssumption::Relation { coeffs, .. }
            | PreparedAssumption::AtomNonneg { coeffs, .. }
            | PreparedAssumption::ExplicitDot { coeffs, .. } => coeffs,
        }
    }

    fn interval(&self) -> Interval {
        match self {
            PreparedAssumption::Relation { interval, .. }
            | PreparedAssumption::AtomNonneg { interval, .. }
            | PreparedAssumption::ExplicitDot { interval, .. } => *interval,
        }
    }
}

struct PreparedSystem {
    assumptions: Vec<PreparedAssumption>,
    disequalities: Vec<PreparedAssumption>,
    atoms: Option<AtomTable<ReflectedAtom>>,
    explicit_atoms: Option<(Rc<Term>, String)>,
    atom_count: usize,
}

impl PreparedSystem {
    fn atom_labels(&self, elab: &Elaborator, cx: &Cx) -> Vec<String> {
        match &self.atoms {
            Some(atoms) => atoms.iter().map(|a| atom_label(elab, cx, a)).collect(),
            None => indexed_atom_labels(self.atom_count),
        }
    }
}

/// The relations among the locals, or only among those `keep` names.
/// `None` when a local is already a reflected `dot` row (the explicit
/// frontend's input) or no local states a relation.
fn collect_ordinary(
    elab: &Elaborator,
    cx: &Cx,
    facts: &[LocalFact],
    keep: Option<&std::collections::HashSet<String>>,
) -> Result<Option<Collected>, String> {
    let mut atoms = AtomTable::default();
    let mut relations = Vec::new();
    let mut names = Vec::new();
    let mut skipped = Vec::new();
    for fact in facts {
        let name = &fact.name;
        let ty = &fact.ty;
        if name.starts_with("__cutsat_nat_eq_") || name.starts_with("__cutsat_int_eq_") {
            continue;
        }
        if keep.is_some_and(|keep| !keep.contains(name)) {
            continue;
        }
        if relation_args(elab, ty).is_some_and(|(left, right)|
            dot_args(elab, left).is_some() || dot_args(elab, right).is_some()) {
            return Ok(None);
        }
        let saved_atoms = atoms.iter().len();
        let reflected = reflect_ordinary_relation_fact(elab, cx, fact, &mut atoms);
        match reflected {
            Ok(Some(relation)) => relations.push(relation),
            Ok(None) => continue,
            Err(error) if error.contains("could not spell") => {
                atoms.truncate(saved_atoms);
                skipped.push(format!("{name}: {error}"));
                continue;
            }
            Err(error) => return Err(error),
        }

        names.push(name.clone());
    }
    if relations.is_empty() && skipped.is_empty() {
        return Ok(None);
    }
    length_links(elab, cx, facts, &mut atoms, &mut relations, &mut names);
    let ranges = word_ranges(elab, cx, &atoms);
    Ok(Some(Collected { atoms, relations, names, skipped, ranges }))
}

fn reflect_ordinary_relation_fact(
    elab: &Elaborator,
    cx: &Cx,
    fact: &LocalFact,
    atoms: &mut AtomTable<ReflectedAtom>,
) -> Result<Option<ReflectedConstraint<AffineSyntax, Evidence>>, String> {
    let name = &fact.name;
    let term = &fact.term;
    let ty = &fact.ty;
    let saved_atoms = atoms.iter().len();
    match reflect_stated_relation(elab, cx, name, term, ty, atoms) {
        Ok(Some(relation)) => return Ok(Some(relation)),
        Ok(None) => {}
        Err(error) if error.contains("could not spell") => {
            let beta_redex = |tm: &Rc<Term>| {
                crate::spelling::app_of(tm).is_some_and(|(fun, _)| matches!(&**fun, Term::Lam { .. }))
            };
            let decoded = crate::inductive::decoded(ty);
            let Type::Id { lhs, rhs, .. } = &*decoded else {
                return Err(error);
            };
            if !beta_redex(lhs) && !beta_redex(rhs) {
                return Err(error);
            }
            let simplified = crate::goal_combinators::simplify_goal(elab, cx, &decoded);
            atoms.truncate(saved_atoms);
            return reflect_stated_relation(elab, cx, name, term, &simplified, atoms);
        }
        Err(error) => return Err(error),
    }
    match fact.unfolded_relation(elab, cx) {
        Some(unfolded) => reflect_stated_relation(elab, cx, name, term, unfolded, atoms),
        None => Ok(None),
    }
}

/// Reflect one fact. The caller rolls back its atoms if reflection fails.
/// A fact whose head is a defined proposition is reflected as the relation
/// it unfolds to; its evidence is still the fact's term, which the checker
/// converts to the unfolded statement at every use.
fn reflect_ordinary_relation(
    elab: &Elaborator,
    cx: &Cx,
    name: &str,
    term: &Rc<Term>,
    ty: &Type,
    atoms: &mut AtomTable<ReflectedAtom>,
) -> Result<Option<ReflectedConstraint<AffineSyntax, Evidence>>, String> {
    let saved_atoms = atoms.iter().len();
    match reflect_stated_relation(elab, cx, name, term, ty, atoms) {
        Ok(Some(relation)) => return Ok(Some(relation)),
        Ok(None) => {}
        Err(error) if error.contains("could not spell") => {
            let beta_redex = |tm: &Rc<Term>| {
                crate::spelling::app_of(tm).is_some_and(|(fun, _)| matches!(&**fun, Term::Lam { .. }))
            };
            let decoded = crate::inductive::decoded(ty);
            let Type::Id { lhs, rhs, .. } = &*decoded else {
                return Err(error);
            };
            if !beta_redex(lhs) && !beta_redex(rhs) {
                return Err(error);
            }
            let simplified = crate::goal_combinators::simplify_goal(elab, cx, &decoded);
            atoms.truncate(saved_atoms);
            return reflect_stated_relation(elab, cx, name, term, &simplified, atoms);
        }
        Err(error) => return Err(error),
    }
    let reads = |ty: &Type| reads_as_relation(elab, cx, ty) || negated_domain(elab, cx, ty).is_some();
    match unfolded_proposition(elab, cx, ty, reads) {
        Some(unfolded) => reflect_stated_relation(elab, cx, name, term, &unfolded, atoms),
        None => Ok(None),
    }
}

fn reflect_stated_relation(
    elab: &Elaborator,
    cx: &Cx,
    name: &str,
    term: &Rc<Term>,
    ty: &Type,
    atoms: &mut AtomTable<ReflectedAtom>,
) -> Result<Option<ReflectedConstraint<AffineSyntax, Evidence>>, String> {
    let decoded_ty = crate::inductive::decoded(ty);
    let (domain, left, right, relation, proof) =
        if let Some((left, right)) = relation_args(elab, ty) {
            (
                Domain::Int,
                affine_syntax(elab, cx, left, atoms)?,
                affine_syntax(elab, cx, right, atoms)?,
                Relation::Le,
                Evidence::Direct {
                    term: Rc::clone(term),
                    name: name.to_string(),
                },
            )
        } else if let Some((left, right)) = strict_relation_args(elab, ty) {
            let left = AffineSyntax::Add {
                left: Box::new(affine_syntax(elab, cx, left, atoms)?),
                right: Box::new(AffineSyntax::Const { value: 1 }),
            };
            (
                Domain::Int,
                left,
                affine_syntax(elab, cx, right, atoms)?,
                Relation::Le,
                Evidence::Direct {
                    term: Rc::clone(term),
                    name: name.to_string(),
                },
            )
        } else if let Some((left, right)) =
            equality_args(elab, cx, ty).or_else(|| equality_args(elab, cx, &decoded_ty))
        {
            (
                Domain::Int,
                affine_syntax(elab, cx, left, atoms)?,
                affine_syntax(elab, cx, right, atoms)?,
                Relation::Eq,
                Evidence::Direct {
                    term: Rc::clone(term),
                    name: name.to_string(),
                },
            )
        } else if let Some((left, right)) = nat_relation_args(elab, ty) {
            (
                Domain::NatEmbedded,
                nat_affine_syntax(elab, cx, left, atoms)?,
                nat_affine_syntax(elab, cx, right, atoms)?,
                Relation::Le,
                Evidence::NatLeToInt {
                    left: Rc::clone(left),
                    right: Rc::clone(right),
                    proof: Rc::clone(term),
                    name: name.to_string(),
                },
            )
        } else if let Some((left, right)) = nat_strict_relation_args(elab, ty) {
            let left_syntax = AffineSyntax::Add {
                left: Box::new(nat_affine_syntax(elab, cx, left, atoms)?),
                right: Box::new(AffineSyntax::Const { value: 1 }),
            };
            (
                Domain::NatEmbedded,
                left_syntax,
                nat_affine_syntax(elab, cx, right, atoms)?,
                Relation::Le,
                Evidence::NatLtToInt {
                    left: Rc::clone(left),
                    right: Rc::clone(right),
                    proof: Rc::clone(term),
                    name: name.to_string(),
                },
            )
        } else if let Some((left, right)) = nat_equality_args(elab, cx, ty)
            .or_else(|| nat_equality_args(elab, cx, &decoded_ty))
        {
            (
                Domain::NatEmbedded,
                nat_affine_syntax(elab, cx, left, atoms)?,
                nat_affine_syntax(elab, cx, right, atoms)?,
                Relation::Eq,
                Evidence::NatEqToInt {
                    left: Rc::clone(left),
                    right: Rc::clone(right),
                    proof: Rc::clone(term),
                    name: name.to_string(),
                },
            )
        } else if let Some(domain) = negated_domain(elab, cx, ty) {
            // `¬(x <= y)` at a defined `<=` reads the relation underneath.
            let domain = if reads_as_relation(elab, cx, &domain) {
                domain
            } else {
                unfolded_proposition(elab, cx, &domain, |ty| reads_as_relation(elab, cx, ty))
                    .unwrap_or(domain)
            };
            let decoded_domain = crate::inductive::decoded(&domain);
            if let Some((left, right)) = relation_args(elab, &domain) {
                let strict_left = AffineSyntax::Add {
                    left: Box::new(affine_syntax(elab, cx, right, atoms)?),
                    right: Box::new(AffineSyntax::Const { value: 1 }),
                };
                (
                    Domain::Int,
                    strict_left,
                    affine_syntax(elab, cx, left, atoms)?,
                    Relation::Le,
                    Evidence::NotIntLe {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(term),
                        name: name.to_string(),
                    },
                )
            } else if let Some((left, right)) = strict_relation_args(elab, &domain) {
                (
                    Domain::Int,
                    affine_syntax(elab, cx, right, atoms)?,
                    affine_syntax(elab, cx, left, atoms)?,
                    Relation::Le,
                    Evidence::NotIntLt {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(term),
                        name: name.to_string(),
                    },
                )
            } else if let Some((left, right)) = nat_relation_args(elab, &domain) {
                let strict_left = AffineSyntax::Add {
                    left: Box::new(nat_affine_syntax(elab, cx, right, atoms)?),
                    right: Box::new(AffineSyntax::Const { value: 1 }),
                };
                (
                    Domain::NatEmbedded,
                    strict_left,
                    nat_affine_syntax(elab, cx, left, atoms)?,
                    Relation::Le,
                    Evidence::NotNatLe {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(term),
                        name: name.to_string(),
                    },
                )
            } else if let Some((left, right)) = nat_strict_relation_args(elab, &domain) {
                (
                    Domain::NatEmbedded,
                    nat_affine_syntax(elab, cx, right, atoms)?,
                    nat_affine_syntax(elab, cx, left, atoms)?,
                    Relation::Le,
                    Evidence::NotNatLt {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(term),
                        name: name.to_string(),
                    },
                )
            } else if let Some((left, right)) = equality_args(elab, cx, &domain)
                .or_else(|| equality_args(elab, cx, &decoded_domain))
            {
                (
                    Domain::Int,
                    affine_syntax(elab, cx, left, atoms)?,
                    affine_syntax(elab, cx, right, atoms)?,
                    Relation::Ne,
                    Evidence::Direct {
                        term: Rc::clone(term),
                        name: name.to_string(),
                    },
                )
            } else if let Some((left, right)) = nat_equality_args(elab, cx, &domain)
                .or_else(|| nat_equality_args(elab, cx, &decoded_domain))
            {
                (
                    Domain::NatEmbedded,
                    nat_affine_syntax(elab, cx, left, atoms)?,
                    nat_affine_syntax(elab, cx, right, atoms)?,
                    Relation::Ne,
                    Evidence::NotNatEq {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(term),
                        name: name.to_string(),
                    },
                )
            } else {
                return Ok(None);
            }
        } else {
            return Ok(None);
        };
    Ok(Some(ReflectedConstraint {
        domain,
        lhs: left,
        relation,
        rhs: right,
        evidence: proof,
    }))
}

/// How many times [`relevant_layers`] widens past the goal's own atoms
/// before the caller falls back to every fact.
const RELEVANCE_WIDENINGS: usize = 3;

/// The locals worth refuting the goal with, as widening layers, each fewer
/// than all of them (issues/omega-relevant-facts-only.md).
///
/// The goal is the negated-goal local every relation goal reduces to. The
/// first layer is the facts over the goal's atoms alone; each next layer
/// takes in the atoms of every fact that touches the previous layer's atoms,
/// then the facts over those. A division atom brings its dividend's atoms,
/// since its bounds are stated over them. A fact with no atoms is in every
/// layer, since `1 < 0` refutes anything.
///
/// Layers are an order of attempts, not a claim: a system can need a fact
/// no layer reaches (its contradiction among facts away from the goal, or a
/// chain longer than [`RELEVANCE_WIDENINGS`]), so the caller ends with every
/// fact. What they buy is the common case, a goal about a few atoms in a
/// context full of facts that share one of them (every word equation in a
/// proof mentions the same `v`), which connectivity alone keeps whole.
fn relevant_layers(collected: &Collected) -> Vec<std::collections::HashSet<String>> {
    use std::collections::HashSet;
    fn atoms_of(syntax: &AffineSyntax, out: &mut Vec<usize>) {
        match syntax {
            AffineSyntax::Atom { index, .. } => out.push(index.index()),
            AffineSyntax::Mod { expanded: inner, .. }
            | AffineSyntax::NatMod { expanded: inner, .. }
            | AffineSyntax::ModZero { dividend: inner, .. }
            | AffineSyntax::NatModZero { dividend: inner, .. }
            | AffineSyntax::Neg { inner }
            | AffineSyntax::NatScale { inner, .. }
            | AffineSyntax::Scale { inner, .. } => atoms_of(inner, out),
            AffineSyntax::Add { left, right } | AffineSyntax::NatAdd { left, right, .. } => {
                atoms_of(left, out);
                atoms_of(right, out);
            }
            AffineSyntax::Const { .. }
            | AffineSyntax::DivZero { .. }
            | AffineSyntax::NatDivZero { .. } => {}
        }
    }

    let Some(goal) = collected.names.iter().position(|name| name == "__omega_negated_goal") else {
        return Vec::new();
    };
    // Each atom with the atoms its division bounds bring along, closed.
    let atom_count = collected.atoms.iter().len();
    let mut brings: Vec<Vec<usize>> = vec![Vec::new(); atom_count];
    for (index, atom) in collected.atoms.iter_with_ids() {
        if let Some(division) = &atom.division {
            atoms_of(&division.dividend, &mut brings[index.index()]);
        }
    }
    let close = |seed: Vec<usize>| {
        let mut closed: HashSet<usize> = HashSet::new();
        let mut work = seed;
        while let Some(atom) = work.pop() {
            if closed.insert(atom) {
                work.extend(brings[atom].iter().copied());
            }
        }
        closed
    };
    let facts: Vec<HashSet<usize>> = collected
        .relations
        .iter()
        .map(|relation| {
            let mut atoms = Vec::new();
            atoms_of(&relation.lhs, &mut atoms);
            atoms_of(&relation.rhs, &mut atoms);
            close(atoms)
        })
        .collect();

    let mut layers = Vec::new();
    let mut reach = facts[goal].clone();
    for _ in 0..=RELEVANCE_WIDENINGS {
        let layer: HashSet<String> = facts
            .iter()
            .zip(&collected.names)
            .filter(|(atoms, _)| atoms.is_subset(&reach))
            .map(|(_, name)| name.clone())
            .collect();
        if layer.len() == collected.names.len() {
            break;
        }
        if layers.last().is_none_or(|last: &HashSet<String>| last.len() < layer.len()) {
            layers.push(layer);
        }
        let wider: HashSet<usize> = facts
            .iter()
            .filter(|atoms| !atoms.is_disjoint(&reach))
            .flat_map(|atoms| atoms.iter().copied())
            .collect();
        if wider.is_subset(&reach) {
            break;
        }
        reach.extend(wider);
    }
    layers
}

/// Collect free De Bruijn local variable indices (relative to `cx`) occurring
/// anywhere in `ty`, with pointer memoization so shared DAG subterms stay linear.
pub(crate) fn free_vars_of_type(ty: &Type) -> std::collections::HashSet<u32> {
    use std::collections::HashSet;
    fn walk_tm(tm: &Rc<Term>, depth: u32, seen: &mut HashSet<(usize, u32)>, out: &mut HashSet<u32>) {
        let key = (Rc::as_ptr(tm) as usize, depth);
        if !seen.insert(key) {
            return;
        }
        match &**tm {
            Term::Var(v) => {
                if v.0 >= depth {
                    out.insert(v.0 - depth);
                }
            }
            Term::Succ(inner) | Term::TmSquash { ty: inner, .. } | Term::Squash { tm: inner, .. } | Term::TmFin { len: inner } => {
                walk_tm(inner, depth, seen, out);
            }
            Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => {
                walk_tm(fun, depth, seen, out);
                walk_tm(arg, depth, seen, out);
            }
            Term::Fst { pair, .. } | Term::Snd { pair, .. } | Term::FstAt { pair } | Term::SndAt { pair } => {
                walk_tm(pair, depth, seen, out);
            }
            Term::Pair { fst, snd, .. }
            | Term::PairAt { fst, snd, .. }
            | Term::TmSum { lhs: fst, rhs: snd, .. }
            | Term::TmVec { elem: fst, len: snd, .. } => {
                walk_tm(fst, depth, seen, out);
                walk_tm(snd, depth, seen, out);
            }
            Term::Inl { val, .. } | Term::Inr { val, .. } | Term::InlAt { val, .. } | Term::InrAt { val, .. } => {
                walk_tm(val, depth, seen, out);
            }
            Term::Lam { dom, body, .. } => {
                walk_ty(dom, depth, seen, out);
                walk_tm(body, depth + 1, seen, out);
            }
            Term::TmPi { dom, cod, .. } | Term::TmSigma { fst: dom, snd: cod, .. } | Term::TmW { shape: dom, pos: cod, .. } | Term::TmWf { shape: dom, arity: cod, .. } | Term::TmDVec { len: dom, fam: cod, .. } => {
                walk_tm(dom, depth, seen, out);
                walk_tm(cod, depth + 1, seen, out);
            }
            Term::TmId { ty, lhs, rhs, .. } | Term::TmSEq { ty, lhs, rhs, .. } => {
                walk_tm(ty, depth, seen, out);
                walk_tm(lhs, depth, seen, out);
                walk_tm(rhs, depth, seen, out);
            }
            Term::GlobalTm { subst, .. } => {
                for t in &subst.terms {
                    walk_tm(t, depth, seen, out);
                }
            }
            Term::ElimNat { motive, base, step, scrut, .. } => {
                walk_ty(motive, depth + 1, seen, out);
                walk_tm(base, depth, seen, out);
                walk_tm(step, depth + 2, seen, out);
                walk_tm(scrut, depth, seen, out);
            }
            Term::Case { motive, case_l, case_r, scrut, .. } => {
                walk_ty(motive, depth + 1, seen, out);
                walk_tm(case_l, depth + 1, seen, out);
                walk_tm(case_r, depth + 1, seen, out);
                walk_tm(scrut, depth, seen, out);
            }
            Term::J { motive, lhs, case, rhs, proof, .. } => {
                walk_ty(motive, depth + 2, seen, out);
                walk_tm(lhs, depth, seen, out);
                walk_tm(case, depth, seen, out);
                walk_tm(rhs, depth, seen, out);
                walk_tm(proof, depth, seen, out);
            }
            Term::ElimEmpty { motive, scrut, .. } | Term::ElimSEmpty { motive, scrut, .. } => {
                walk_ty(motive, depth + 1, seen, out);
                walk_tm(scrut, depth, seen, out);
            }
            Term::ElimW { scrut, .. } | Term::ElimWf { scrut, .. } | Term::ElimIWf { scrut, .. } => {
                walk_tm(scrut, depth, seen, out);
            }
            _ => {}
        }
    }
    fn walk_ty(ty: &Type, depth: u32, seen: &mut HashSet<(usize, u32)>, out: &mut HashSet<u32>) {
        match ty {
            Type::El { tm, .. } => walk_tm(tm, depth, seen, out),
            Type::Id { ty, lhs, rhs, .. } | Type::SEq { ty, lhs, rhs, .. } => {
                walk_ty(ty, depth, seen, out);
                walk_tm(lhs, depth, seen, out);
                walk_tm(rhs, depth, seen, out);
            }
            Type::Pi { dom, cod, .. } | Type::Sigma { fst: dom, snd: cod, .. } => {
                walk_ty(dom, depth, seen, out);
                walk_ty(cod, depth + 1, seen, out);
            }
            Type::Sum { lhs, rhs, .. } => {
                walk_ty(lhs, depth, seen, out);
                walk_ty(rhs, depth, seen, out);
            }
            Type::Squash { ty, .. } => walk_ty(ty, depth, seen, out),
            Type::Vec { elem, len, .. } => {
                walk_ty(elem, depth, seen, out);
                walk_tm(len, depth, seen, out);
            }
            Type::Fin { len } => walk_tm(len, depth, seen, out),
            _ => {}
        }
    }
    let mut seen = HashSet::new();
    let mut out = HashSet::new();
    walk_ty(ty, 0, &mut seen, &mut out);
    out
}

/// Fast zero-unfolding check: could `fact.ty` possibly be reflected as an
/// ordinary arithmetic relation or length link? Skips universally-quantified
/// non-negation functions (`∀ x, …`) and inductive/record carrier values.
fn is_pre_arith_candidate(elab: &Elaborator, ty: &Type) -> bool {
    match ty {
        Type::Pi { cod, .. } => matches!(&**cod, Type::El { tm, .. } if named_args(elab, tm, "logic::False").is_some()) || matches!(&**cod, Type::Empty { .. } | Type::SEmpty { .. }),
        Type::El { .. } | Type::Id { .. } | Type::SEq { .. } => true,
        _ => false,
    }
}

/// Cheap syntactic free-variable relevance layers built *before* reflecting or
/// unfolding facts in `collect_ordinary`. Each layer is a strict subset of
/// `all_facts` tried first; if none refutes the goal, the caller falls back to
/// reflecting every fact.
fn syntactic_pre_layers(elab: &Elaborator, all_facts: &[LocalFact]) -> Vec<std::collections::HashSet<String>> {
    use std::collections::HashSet;
    if all_facts.len() <= 10 {
        return Vec::new();
    }
    let seed_idx = all_facts
        .iter()
        .position(|f| f.name == "__omega_negated_goal")
        .or_else(|| {
            all_facts
                .iter()
                .rposition(|f| !f.name.starts_with("__cutsat_") && is_pre_arith_candidate(elab, &f.ty))
        });
    let Some(seed_idx) = seed_idx else {
        return Vec::new();
    };
    let fvars: Vec<Option<HashSet<u32>>> = all_facts
        .iter()
        .enumerate()
        .map(|(i, f)| {
            if i == seed_idx || is_pre_arith_candidate(elab, &f.ty) {
                Some(free_vars_of_type(&f.ty))
            } else {
                None
            }
        })
        .collect();
    let Some(seed_vars) = fvars[seed_idx].as_ref() else {
        return Vec::new();
    };
    let mut layers: Vec<HashSet<String>> = Vec::new();
    let mut reach = seed_vars.clone();
    // Try tight (vars ⊆ seed_vars) then 1-hop widening.
    for hop in 0..2 {
        let mut layer: HashSet<String> = HashSet::new();
        layer.insert(all_facts[seed_idx].name.clone());
        for (i, fv_opt) in fvars.iter().enumerate() {
            let Some(fv) = fv_opt else { continue };
            if fv.is_subset(&reach) {
                layer.insert(all_facts[i].name.clone());
            }
        }
        if layer.len() < all_facts.len()
            && layers.last().is_none_or(|prev| prev.len() < layer.len())
        {
            layers.push(layer);
        }
        if hop == 0 {
            let mut next = reach.clone();
            for fv in fvars.iter().flatten() {
                if !fv.is_empty() && !fv.is_disjoint(&reach) {
                    next.extend(fv.iter().copied());
                }
            }
            if next.len() == reach.len() {
                break;
            }
            reach = next;
        }
    }
    layers
}

/// Subset an already-reflected [`Collected`] to the relations named in `keep`,
/// compacting the atom table and remapping atom indices without re-running
/// reflection, unfolding, `length_links`, or `word_ranges`.
fn subset_collected(all: &Collected, keep: &std::collections::HashSet<String>) -> Option<Collected> {
    fn visit_atoms(
        syntax: &AffineSyntax,
        all_atoms: &[ReflectedAtom],
        seen: &mut [bool],
        order: &mut Vec<usize>,
    ) {
        match syntax {
            AffineSyntax::Atom { index, .. } => {
                let idx = index.index();
                if !seen[idx] {
                    seen[idx] = true;
                    if let Some(division) = &all_atoms[idx].division {
                        visit_atoms(&division.dividend, all_atoms, seen, order);
                    }
                    order.push(idx);
                }
            }
            AffineSyntax::Mod { expanded: inner, .. }
            | AffineSyntax::NatMod { expanded: inner, .. }
            | AffineSyntax::ModZero { dividend: inner, .. }
            | AffineSyntax::NatModZero { dividend: inner, .. }
            | AffineSyntax::Neg { inner }
            | AffineSyntax::NatScale { inner, .. }
            | AffineSyntax::Scale { inner, .. } => visit_atoms(inner, all_atoms, seen, order),
            AffineSyntax::Add { left, right } | AffineSyntax::NatAdd { left, right, .. } => {
                visit_atoms(left, all_atoms, seen, order);
                visit_atoms(right, all_atoms, seen, order);
            }
            AffineSyntax::Const { .. }
            | AffineSyntax::DivZero { .. }
            | AffineSyntax::NatDivZero { .. } => {}
        }
    }
    fn remap_syntax(syntax: &AffineSyntax, remap: &[Option<AtomId>]) -> AffineSyntax {
        match syntax {
            AffineSyntax::Const { value } => AffineSyntax::Const { value: *value },
            AffineSyntax::Atom { index } => AffineSyntax::Atom {
                index: remap[index.index()].expect("kept atom must be remapped"),
            },
            AffineSyntax::Mod { dividend_term, divisor, expanded } => AffineSyntax::Mod {
                dividend_term: Rc::clone(dividend_term),
                divisor: *divisor,
                expanded: Box::new(remap_syntax(expanded, remap)),
            },
            AffineSyntax::DivZero { dividend_term } => AffineSyntax::DivZero {
                dividend_term: Rc::clone(dividend_term),
            },
            AffineSyntax::ModZero { dividend_term, dividend } => AffineSyntax::ModZero {
                dividend_term: Rc::clone(dividend_term),
                dividend: Box::new(remap_syntax(dividend, remap)),
            },
            AffineSyntax::NatMod { dividend_term, divisor_term, expanded } => AffineSyntax::NatMod {
                dividend_term: Rc::clone(dividend_term),
                divisor_term: Rc::clone(divisor_term),
                expanded: Box::new(remap_syntax(expanded, remap)),
            },
            AffineSyntax::NatDivZero { dividend_term } => AffineSyntax::NatDivZero {
                dividend_term: Rc::clone(dividend_term),
            },
            AffineSyntax::NatModZero { dividend_term, dividend } => AffineSyntax::NatModZero {
                dividend_term: Rc::clone(dividend_term),
                dividend: Box::new(remap_syntax(dividend, remap)),
            },
            AffineSyntax::Add { left, right } => AffineSyntax::Add {
                left: Box::new(remap_syntax(left, remap)),
                right: Box::new(remap_syntax(right, remap)),
            },
            AffineSyntax::Neg { inner } => AffineSyntax::Neg {
                inner: Box::new(remap_syntax(inner, remap)),
            },
            AffineSyntax::NatAdd { left_nat, right_nat, left, right } => AffineSyntax::NatAdd {
                left_nat: Rc::clone(left_nat),
                right_nat: Rc::clone(right_nat),
                left: Box::new(remap_syntax(left, remap)),
                right: Box::new(remap_syntax(right, remap)),
            },
            AffineSyntax::NatScale { factor, factor_on_left, factor_nat, inner_nat, inner } => AffineSyntax::NatScale {
                factor: *factor,
                factor_on_left: *factor_on_left,
                factor_nat: Rc::clone(factor_nat),
                inner_nat: Rc::clone(inner_nat),
                inner: Box::new(remap_syntax(inner, remap)),
            },
            AffineSyntax::Scale { factor, factor_on_left, inner } => AffineSyntax::Scale {
                factor: *factor,
                factor_on_left: *factor_on_left,
                inner: Box::new(remap_syntax(inner, remap)),
            },
        }
    }

    let kept_indices: Vec<usize> = all
        .names
        .iter()
        .enumerate()
        .filter_map(|(i, name)| keep.contains(name).then_some(i))
        .collect();
    if kept_indices.is_empty() {
        return None;
    }
    let atom_count = all.atoms.iter().len();
    let all_atoms: Vec<ReflectedAtom> = all.atoms.iter().cloned().collect();
    let mut seen = vec![false; atom_count];
    let mut order = Vec::new();
    for &i in &kept_indices {
        visit_atoms(&all.relations[i].lhs, &all_atoms, &mut seen, &mut order);
        visit_atoms(&all.relations[i].rhs, &all_atoms, &mut seen, &mut order);
    }
    let mut remap: Vec<Option<AtomId>> = vec![None; atom_count];
    let mut new_id_table = AtomTable::default();
    for &old_idx in &order {
        let new_id = new_id_table.push(());
        remap[old_idx] = Some(new_id);
    }
    let mut atoms = AtomTable::default();
    for &old_idx in &order {
        let entry = &all_atoms[old_idx];
        atoms.push(ReflectedAtom {
            term: Rc::clone(&entry.term),
            is_nat: entry.is_nat,
            division: entry.division.as_ref().map(|d| DivisionAtom {
                dividend: remap_syntax(&d.dividend, &remap),
                dividend_term: Rc::clone(&d.dividend_term),
                divisor: d.divisor,
                natural: d.natural,
            }),
        });
    }
    let relations = kept_indices
        .iter()
        .map(|&i| {
            let r = &all.relations[i];
            ReflectedConstraint {
                domain: r.domain,
                lhs: remap_syntax(&r.lhs, &remap),
                relation: r.relation,
                rhs: remap_syntax(&r.rhs, &remap),
                evidence: r.evidence.clone(),
            }
        })
        .collect();
    let names = kept_indices.iter().map(|&i| all.names[i].clone()).collect();
    let ranges = all
        .ranges
        .iter()
        .filter_map(|r| {
            let atom = remap[r.atom.index()]?;
            Some(WordRange {
                atom,
                top: r.top,
                nat_term: Rc::clone(&r.nat_term),
                width: r.width,
                word_term: Rc::clone(&r.word_term),
            })
        })
        .collect();
    Some(Collected {
        atoms,
        relations,
        names,
        skipped: Vec::new(),
        ranges,
    })
}

/// Prepare collected relations numerically for Omega/CutSat without rendering proofs yet.
fn prepare_collected(collected: Collected) -> Result<PreparedSystem, String> {
    let Collected { atoms, mut relations, ranges, .. } = collected;
    for range in ranges {
        relations.push(ReflectedConstraint {
            domain: Domain::NatEmbedded,
            lhs: AffineSyntax::Add {
                left: Box::new(AffineSyntax::Atom { index: range.atom }),
                right: Box::new(AffineSyntax::Const { value: 1 }),
            },
            relation: Relation::Le,
            rhs: AffineSyntax::Const { value: range.top },
            evidence: Evidence::WordRange {
                nat_term: range.nat_term,
                width: range.width,
                word_term: range.word_term,
            },
        });
    }
    let divisions = atoms
        .iter_with_ids()
        .filter_map(|(index, atom)| atom.division.clone().map(|division| (index, division)))
        .collect::<Vec<_>>();
    for (index, division) in divisions {
        let quotient = AffineSyntax::Atom { index };
        let product = AffineSyntax::Scale {
            factor: division.divisor,
            factor_on_left: false,
            inner: Box::new(quotient),
        };
        let magnitude = division
            .divisor
            .checked_abs()
            .ok_or("Omega cannot reconstruct the minimum `i128` divisor")?;
        let (lower_ev, upper_ev) = if division.natural {
            let divisor_pred = division
                .divisor
                .checked_sub(1)
                .ok_or("Omega positive natural divisor predecessor overflowed")?;
            (
                Evidence::NatDivLower {
                    dividend: Rc::clone(&division.dividend_term),
                    divisor_pred,
                },
                Evidence::NatDivUpper {
                    dividend: division.dividend_term,
                    divisor_pred,
                },
            )
        } else {
            (
                Evidence::IntDivLower {
                    dividend: Rc::clone(&division.dividend_term),
                    divisor: division.divisor,
                },
                Evidence::IntDivUpper {
                    dividend: division.dividend_term,
                    divisor: division.divisor,
                },
            )
        };
        let domain = if division.natural {
            Domain::NatEmbedded
        } else {
            Domain::Int
        };
        relations.push(ReflectedConstraint {
            domain,
            lhs: product.clone(),
            relation: Relation::Le,
            rhs: division.dividend.clone(),
            evidence: lower_ev,
        });
        relations.push(ReflectedConstraint {
            domain,
            lhs: AffineSyntax::Add {
                left: Box::new(division.dividend),
                right: Box::new(AffineSyntax::Const { value: 1 }),
            },
            rhs: AffineSyntax::Add {
                left: Box::new(product),
                right: Box::new(AffineSyntax::Const { value: magnitude }),
            },
            relation: Relation::Le,
            evidence: upper_ev,
        });
    }
    let mut assumptions = Vec::with_capacity(relations.len() + atoms.iter().len());
    let mut disequalities = Vec::new();
    for constraint in relations {
        let left_lin = eval_linear(&constraint.lhs)?;
        let right_lin = eval_linear(&constraint.rhs)?;
        let linear = left_lin
            .checked_sub(&right_lin)
            .map_err(|failure| failure.to_string())?;
        let upper = right_lin
            .constant
            .checked_sub(left_lin.constant)
            .ok_or("Omega bound arithmetic overflowed")?;
        match constraint.relation {
            Relation::Eq => {
                assumptions.push(PreparedAssumption::Relation {
                    constraint,
                    coeffs: linear.coeffs,
                    interval: Interval::exact(upper),
                });
            }
            Relation::Le => {
                assumptions.push(PreparedAssumption::Relation {
                    constraint,
                    coeffs: linear.coeffs,
                    interval: Interval::upper(upper),
                });
            }
            Relation::Ne => {
                disequalities.push(PreparedAssumption::Relation {
                    constraint,
                    coeffs: linear.coeffs,
                    interval: Interval::exact(upper),
                });
            }
            _ => return Err("Omega reflected a non-canonical affine relation".into()),
        }
    }
    for (index, atom) in atoms.iter_with_ids() {
        if !atom.is_nat {
            continue;
        }
        let idx = index.index();
        assumptions.push(PreparedAssumption::AtomNonneg {
            index: idx,
            nat_term: Rc::clone(&atom.term),
            coeffs: LinearExpr::atom(idx).coeffs,
            interval: Interval::lower(0),
        });
    }
    let atom_count = atoms.iter().len();
    Ok(PreparedSystem {
        assumptions,
        disequalities,
        atoms: Some(atoms),
        explicit_atoms: None,
        atom_count,
    })
}

/// Materialize one [`PreparedAssumption`] as a text [`InitialAssumption`] (lazy CutSat / quotation fallback).
fn materialize_assumption_source(
    elab: &Elaborator,
    cx: &Cx,
    assumption: &PreparedAssumption,
    atoms_source: &str,
    atoms: Option<&AtomTable<ReflectedAtom>>,
) -> Result<InitialAssumption, String> {
    match assumption {
        PreparedAssumption::Relation { constraint, .. } => {
            let atoms = atoms.ok_or("Omega source fallback missing atom table")?;
            let left = normalize_syntax(elab, cx, &constraint.lhs, atoms_source, atoms)?;
            let right = normalize_syntax(elab, cx, &constraint.rhs, atoms_source, atoms)?;
            let upper = right
                .linear
                .constant
                .checked_sub(left.linear.constant)
                .ok_or("Omega bound arithmetic overflowed")?;
            let row_source = format!("omega::sub_coeffs({}, {})", left.row_source, right.row_source);
            let evidence = constraint.evidence.to_source(elab, cx)?;
            match constraint.relation {
                Relation::Eq => {
                    let equality = format!(
                        "omega::normalized_eq_value({}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                        left.source, right.source,
                        int(left.linear.constant), int(right.linear.constant),
                        left.row_source, right.row_source,
                        atoms_source, left.proof, right.proof, evidence,
                    );
                    Ok(InitialAssumption {
                        row_source: row_source.clone(),
                        lower: Some(format!(
                            "omega::lower_of_eq({}, {}, {}, {})",
                            row_source, atoms_source, int(upper), equality,
                        )),
                        upper: Some(format!(
                            "omega::upper_of_eq({}, {}, {}, {})",
                            row_source, atoms_source, int(upper), equality,
                        )),
                        exact: Some(equality),
                        disequality: None,
                    })
                }
                Relation::Le => {
                    let proof = format!(
                        "omega::normalized_le_upper({}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                        left.source, right.source,
                        int(left.linear.constant), int(right.linear.constant),
                        left.row_source, right.row_source,
                        atoms_source, left.proof, right.proof, evidence,
                    );
                    Ok(InitialAssumption {
                        row_source,
                        lower: None,
                        upper: Some(proof),
                        exact: None,
                        disequality: None,
                    })
                }
                Relation::Ne => {
                    let proof = format!(
                        "omega::normalized_ne_value({}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                        left.source, right.source,
                        int(left.linear.constant), int(right.linear.constant),
                        left.row_source, right.row_source,
                        atoms_source, left.proof, right.proof, evidence,
                    );
                    Ok(InitialAssumption {
                        row_source,
                        lower: None,
                        upper: None,
                        exact: None,
                        disequality: Some(proof),
                    })
                }
                _ => Err("Omega reflected a non-canonical affine relation".into()),
            }
        }
        PreparedAssumption::AtomNonneg { index, nat_term, .. } => {
            let nat_src = nat_term_source(elab, cx, nat_term)?;
            Ok(InitialAssumption {
                row_source: format!("omega::basis({index}, {atoms_source})"),
                lower: Some(format!(
                    "omega::atom_nonnegative({}, {}, int::Int::zero_le_ofNat({}))",
                    index, atoms_source, nat_src,
                )),
                upper: None,
                exact: None,
                disequality: None,
            })
        }
        PreparedAssumption::ExplicitDot { name, row_source, interval, .. } => {
            Ok(InitialAssumption {
                row_source: row_source.clone(),
                lower: interval.lower.map(|_| name.clone()),
                upper: interval.upper.map(|_| name.clone()),
                exact: None,
                disequality: None,
            })
        }
    }
}

/// Materialize one [`PreparedAssumption`] directly into a kernel [`BoundTermProof`].
fn materialize_assumption_term(
    b: &mut crate::omega_term::OmegaTermBuilder<'_>,
    assumption: &PreparedAssumption,
    atoms_tm: &Rc<Term>,
    atom_int_terms: &[Rc<Term>],
) -> Result<BoundTermProof, String> {
    match assumption {
        PreparedAssumption::Relation { constraint, interval, .. } => {
            let left = normalize_syntax_term(b, &constraint.lhs, atoms_tm, atom_int_terms)?;
            let right = normalize_syntax_term(b, &constraint.rhs, atoms_tm, atom_int_terms)?;
            let upper = right
                .linear
                .constant
                .checked_sub(left.linear.constant)
                .ok_or("Omega bound arithmetic overflowed")?;
            let row = b.call("omega::sub_coeffs", &[Rc::clone(&left.row), Rc::clone(&right.row)])?;
            let ev = constraint.evidence.to_term(b)?;
            let lc = b.int_lit(left.linear.constant);
            let rc = b.int_lit(right.linear.constant);
            match constraint.relation {
                Relation::Eq => {
                    let equality = b.call(
                        "omega::normalized_eq_value",
                        &[
                            left.term,
                            right.term,
                            lc,
                            rc,
                            left.row,
                            right.row,
                            Rc::clone(atoms_tm),
                            left.proof,
                            right.proof,
                            ev,
                        ],
                    )?;
                    let val_tm = b.int_lit(upper);
                    let lower_tm = b.call(
                        "omega::lower_of_eq",
                        &[Rc::clone(&row), Rc::clone(atoms_tm), Rc::clone(&val_tm), Rc::clone(&equality)],
                    )?;
                    let upper_tm = b.call(
                        "omega::upper_of_eq",
                        &[Rc::clone(&row), Rc::clone(atoms_tm), val_tm, Rc::clone(&equality)],
                    )?;
                    Ok(BoundTermProof {
                        row,
                        interval: *interval,
                        lower: Some(lower_tm),
                        upper: Some(upper_tm),
                        exact: Some(equality),
                    })
                }
                Relation::Le => {
                    let proof = b.call(
                        "omega::normalized_le_upper",
                        &[
                            left.term,
                            right.term,
                            lc,
                            rc,
                            left.row,
                            right.row,
                            Rc::clone(atoms_tm),
                            left.proof,
                            right.proof,
                            ev,
                        ],
                    )?;
                    Ok(BoundTermProof {
                        row,
                        interval: *interval,
                        lower: None,
                        upper: Some(proof),
                        exact: None,
                    })
                }
                _ => Err("Omega assumption cannot be a disequality".into()),
            }
        }
        PreparedAssumption::AtomNonneg { index, nat_term, interval, .. } => {
            let idx_tm = b.nat_lit(*index as Z);
            let row = b.call("omega::basis", &[Rc::clone(&idx_tm), Rc::clone(atoms_tm)])?;
            let nonneg = b.call("int::Int::zero_le_ofNat", &[Rc::clone(nat_term)])?;
            let proof = b.call(
                "omega::atom_nonnegative",
                &[idx_tm, Rc::clone(atoms_tm), nonneg],
            )?;
            Ok(BoundTermProof {
                row,
                interval: *interval,
                lower: Some(proof),
                upper: None,
                exact: None,
            })
        }
        PreparedAssumption::ExplicitDot { proof_term, row_term, interval, .. } => {
            Ok(BoundTermProof {
                row: Rc::clone(row_term),
                interval: *interval,
                lower: interval.lower.map(|_| Rc::clone(proof_term)),
                upper: interval.upper.map(|_| Rc::clone(proof_term)),
                exact: None,
            })
        }
    }
}

pub(crate) fn int(value: Z) -> String {
    int_ctor(value)
}

fn literal_int_nonzero(value: Z) -> Result<String, String> {
    if value > 0 {
        return Ok(format!("omega::positive_int_nonzero({})", nat_lit(value - 1)));
    }
    if value < 0 {
        let payload = value
            .checked_neg()
            .and_then(|magnitude| magnitude.checked_sub(1))
            .ok_or("Omega cannot reconstruct the minimum `i128` divisor")?;
        return Ok(format!("omega::negative_int_nonzero({})", nat_lit(payload)));
    }
    Err("Omega requested a nonzero proof for zero".into())
}

/// A row at its atoms' full length. `Coeffs` drops trailing zeros, but the
/// rows it is compared with (`basis`, `scale` of a parent) keep one entry per
/// atom, and `dot` of a shorter row is not definitionally the same once a
/// dropped atom is neutral (`0 * x` does not reduce).
pub(crate) fn coeffs_source(coeffs: &Coeffs, atom_count: usize) -> String {
    let values = coeffs.as_slice();
    (0..atom_count.max(values.len()))
        .rev()
        .fold("list::Nil".to_string(), |tail, index| {
            format!("list::Cons({}, {tail})", int(values.get(index).copied().unwrap_or(0)))
        })
}

fn int_ctor(value: Z) -> String {
    if value >= 0 {
        format!("int::OfNat({})", nat_lit(value))
    } else {
        let payload = value.checked_neg().unwrap_or(Z::MAX) - 1;
        format!("int::NegSucc({})", nat_lit(payload))
    }
}

/// A natural constant as source: the numeral it is, at any size
/// (docs/language/wide-numerals-design.md). Before numerals were unbounded, a value
/// past a `u64` was spelled over its top word one byte at a time.
pub(crate) fn nat_lit(value: Z) -> String {
    debug_assert!(value >= 0, "a natural constant is nonnegative");
    value.to_string()
}

/// The value of a [`nat_lit`] spelling with its whitespace removed.
fn nat_lit_value(source: &str) -> Option<Z> {
    source.parse::<Z>().ok().filter(|value| *value >= 0)
}

pub(crate) fn literal_lt_proof(lower: Z, upper: Z) -> Result<String, String> {
    if lower >= upper {
        return Err(format!(
            "Omega cannot prove the false literal order {lower} < {upper}"
        ));
    }
    if lower >= 0 {
        return Ok(format!(
            "omega::nat_lt_to_int({}, {}, trivial)",
            nat_lit(lower), nat_lit(upper)
        ));
    }
    let lower_payload = lower
        .checked_neg()
        .and_then(|value| value.checked_sub(1))
        .ok_or("Omega cannot reconstruct the minimum `i128` literal")?;
    if upper >= 0 {
        return Ok(format!(
            "int::Int::negsucc_lt_ofnat({}, {})",
            nat_lit(lower_payload), nat_lit(upper)
        ));
    }
    let upper_payload = upper
        .checked_neg()
        .and_then(|value| value.checked_sub(1))
        .ok_or("Omega cannot reconstruct the minimum `i128` literal")?;
    Ok(format!(
        "int::Int::negsucc_lt_of_lt({}, {}, trivial)",
        nat_lit(lower_payload), nat_lit(upper_payload)
    ))
}

fn parent<'a>(
    proofs: &'a [Option<BoundProof>],
    id: DerivationId,
) -> Result<&'a BoundProof, String> {
    proofs
        .get(id)
        .and_then(Option::as_ref)
        .ok_or_else(|| format!("Omega certificate parent {id} was not reconstructed"))
}

/// The first `≠` fact as a two-way split. `cutsat_read_equalities` skips
/// equation disequalities: CutSat already had them (`Relation::Ne`).
fn split_disequality(elab: &Elaborator, cx: &Cx, facts: &[LocalFact], cutsat_read_equalities: bool) -> Result<Option<Certificate>, String> {
    // Prioritize disequalities that share at least one free variable with
    // `__omega_negated_goal` (when present) before unrelated ones in scope.
    let goal_vars = facts
        .iter()
        .find(|f| f.name == "__omega_negated_goal")
        .map(|f| free_vars_of_type(&f.ty));
    let mut order: Vec<usize> = (0..facts.len()).collect();
    if let Some(gvars) = &goal_vars {
        order.sort_by_key(|&i| {
            let fvars = free_vars_of_type(&facts[i].ty);
            if fvars.is_empty() || !fvars.is_disjoint(gvars) { 0u8 } else { 1u8 }
        });
    }
    for idx in order {
        let fact = &facts[idx];
        let name = &fact.name;
        let ty = &fact.ty;
        let Some(domain) = negated_domain(elab, cx, ty) else {
            continue;
        };
        let decoded = crate::inductive::decoded(&domain);
        let disequality = name;
        if cutsat_read_equalities
            && (equality_args(elab, cx, &decoded).is_some() || nat_equality_args(elab, cx, &decoded).is_some())
        {
            continue;
        }
        if elab.emits_at_forms() {
            if let Some((left, right)) = equality_args(elab, cx, &decoded)
                && elab.key_of("omega::diseq_elim").is_some()
                && elab.key_of("int::Int::Lt").is_some()
            {
                return Ok(Some(Certificate {
                    atoms: None,
                    guards: None,
                    body: CertBody::DirectGoal(DirectGoalStep::IntDiseqElim {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(&fact.term),
                    }),
                    source: String::new(),
                    report: wrapper_report("omega::diseq_elim", 1),
                }));
            }
            if let Some((left, right)) = nat_equality_args(elab, cx, &decoded)
                && elab.key_of("omega::nat_diseq_elim").is_some()
                && elab.key_of("nat::Nat::Lt").is_some()
            {
                return Ok(Some(Certificate {
                    atoms: None,
                    guards: None,
                    body: CertBody::DirectGoal(DirectGoalStep::NatDiseqElim {
                        left: Rc::clone(left),
                        right: Rc::clone(right),
                        proof: Rc::clone(&fact.term),
                    }),
                    source: String::new(),
                    report: wrapper_report("omega::nat_diseq_elim", 1),
                }));
            }
        }
        let try_spell = |r: Result<String, String>| -> Result<Option<String>, String> {
            match r {
                Ok(s) => Ok(Some(s)),
                Err(e) if e.contains("could not spell") => Ok(None),
                Err(e) => Err(e),
            }
        };
        let (left, right, disequality, lemma) =
            if let Some((left, right)) = equality_args(elab, cx, &decoded) {
                let (Some(l), Some(r)) = (try_spell(int_term_source(elab, cx, left))?, try_spell(int_term_source(elab, cx, right))?) else { continue };
                (l, r, disequality.clone(), "omega::diseq_elim")
            } else if let Some((left, right)) = nat_equality_args(elab, cx, &decoded) {
                let (Some(l), Some(r)) = (try_spell(nat_term_source(elab, cx, left))?, try_spell(nat_term_source(elab, cx, right))?) else { continue };
                (l, r, disequality.clone(), "omega::nat_diseq_elim")
            } else if let Some((divisor, dividend)) = int_divides_args(elab, &domain) {
                let (Some(divisor), Some(dividend)) = (try_spell(int_term_source(elab, cx, divisor))?, try_spell(int_term_source(elab, cx, dividend))?) else { continue };
                (
                    format!("int::Int::mod({dividend}, {divisor})"),
                    int(0),
                    disequality.clone(),
                    "omega::diseq_elim",
                )
            } else if let Some((divisor, dividend)) = nat_divides_args(elab, &domain) {
                let (Some(divisor), Some(dividend)) = (try_spell(nat_term_source(elab, cx, divisor))?, try_spell(nat_term_source(elab, cx, dividend))?) else { continue };
                let remainder = format!("nat::Nat::mod({dividend}, {divisor})");
                (
                    remainder,
                    "0".to_string(),
                    disequality.clone(),
                    "omega::nat_diseq_elim",
                )
            } else {
                continue;
            };
        let source = format!(
            "{lemma}({}, {}, {disequality}, (__omega_diseq_left: {} < {}) ⊢ __omega_diseq_branch, (__omega_diseq_right: {} < {}) ⊢ __omega_diseq_branch)",
            left, right, left, right, right, left,
        );
        return Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: OmegaReport {
                atoms: 0,
                atom_labels: Vec::new(),
                assumptions: 0,
                reachable_derivations: 0,
                total_derivations: 0,
                discarded_derivations: 0,
                logical_splits: 1,
                stats: crate::omega::Stats::default(),
                used_lemmas: vec![lemma],
                residual: Vec::new(),
                cutsat: None,
                phases: OmegaPhases::default(),
            },
        }));
    }
    Ok(None)
}

/// The binders a connective split names start with this, then a hash of
/// the split fact's name: a branch's own splits skip a fact one of its
/// ancestors split already (§29).
const SPLIT_BINDER: &str = "__omega_split_";

/// How many facts may be split inside one another: each doubles the runs.
const CONNECTIVE_SPLITS: usize = 4;

fn split_key(name: &str) -> String {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    name.hash(&mut hasher);
    format!("{:x}", hasher.finish())
}

fn split_connective(elab: &Elaborator, cx: &Cx, facts: &[LocalFact]) -> Result<Option<Certificate>, String> {
    let split: std::collections::HashSet<&str> = facts
        .iter()
        .filter_map(|f| f.name.strip_prefix(SPLIT_BINDER)?.split('_').next())
        .collect();
    if split.len() >= CONNECTIVE_SPLITS {
        return Ok(None);
    }
    // Prioritize connectives that share at least one free variable with
    // `__omega_negated_goal` (when present) before unrelated ones in scope.
    let goal_vars = facts
        .iter()
        .find(|f| f.name == "__omega_negated_goal")
        .map(|f| free_vars_of_type(&f.ty));
    let mut order: Vec<usize> = (0..facts.len()).collect();
    if let Some(gvars) = &goal_vars {
        order.sort_by_key(|&i| {
            let fvars = free_vars_of_type(&facts[i].ty);
            if fvars.is_empty() || !fvars.is_disjoint(gvars) { 0u8 } else { 1u8 }
        });
    }
    for idx in order {
        let fact = &facts[idx];
        let name = &fact.name;
        let ty = &fact.ty;
        let key = split_key(name);
        if split.contains(key.as_str()) {
            continue;
        }
        let (a, b) = (format!("{SPLIT_BINDER}{key}_l"), format!("{SPLIT_BINDER}{key}_r"));
        let branch = "__omega_connective_branch";
        let (source, lemma) = if let Some(tag) = elab.display_tag_of(ty)
            && matches!(tag.name.as_str(), "And" | "Or")
        {
            match tag.name.as_str() {
                "And" => (format!("omega::and_elim_false({name}, {a} {b} ⊢ {branch})"), "omega::and_elim_false"),
                _ => (
                    format!("omega::or_elim_false({name}, {a} ⊢ {branch}, {b} ⊢ {branch})"),
                    "omega::or_elim_false",
                ),
            }
        } else if let Some(domain) = negated_domain(elab, cx, ty) {
            match goal_connective(elab, cx, &domain) {
                Some(GoalConnective::Or(..)) => {
                    (format!("omega::not_or_elim_false({name}, {a} {b} ⊢ {branch})"), "omega::not_or_elim_false")
                }
                Some(GoalConnective::And(left, right)) => {
                    let Some(em) = excluded_middle(elab, cx, &left, 0)? else { continue };
                    // Each branch's assumption typed where its conjunct
                    // spells, so neither of the lemma's implicits rests on
                    // reading `{name}`'s type back through `¬`, `∧` and the
                    // definitions around them
                    // (issues/omega-not-and-and-bv-omega-induct-shadow.md).
                    let typed = |binder: &str, side: &Type| match elab.spell_type_source(cx, side) {
                        Some(spelled) => format!("({binder}: ¬({spelled}))"),
                        None => binder.to_string(),
                    };
                    (
                        format!("omega::not_and_elim_false({em}, {name}, {} ⊢ {branch}, {} ⊢ {branch})", typed(&a, &left), typed(&b, &right)),
                        "omega::not_and_elim_false",
                    )
                }
                Some(GoalConnective::Not(inner)) => {
                    let Some(em) = excluded_middle(elab, cx, &inner, 0)? else { continue };
                    (format!("omega::not_not_elim_false({em}, {name}, {a} ⊢ {branch})"), "omega::not_not_elim_false")
                }
                _ => continue,
            }
        } else if let Some(GoalConnective::Implies(domain)) = goal_connective(elab, cx, ty)
            && let Some(em) = excluded_middle(elab, cx, &domain, 0)?
        {
            (format!("omega::imp_elim_false({em}, {name}, {a} ⊢ {branch}, {b} ⊢ {branch})"), "omega::imp_elim_false")
        } else {
            continue;
        };
        return Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: OmegaReport {
                atoms: 0,
                atom_labels: Vec::new(),
                assumptions: 0,
                reachable_derivations: 0,
                total_derivations: 0,
                discarded_derivations: 0,
                logical_splits: 1,
                stats: crate::omega::Stats::default(),
                used_lemmas: vec![lemma],
                residual: Vec::new(),
                cutsat: None,
                phases: OmegaPhases::default(),
            },
        }));
    }
    Ok(None)
}

/// The prefix of the facts a subtraction split binds: `__omega_sub{k}_case`
/// (`b <= a` or `a < b`) and `__omega_sub{k}_eq` (`(a - b) + b = a` or
/// `a - b = 0`), `k` counting the splits already around the goal.
const SUB_CASE: &str = "__omega_sub";

/// Subtraction splits one goal may sit under: each doubles the branches, and
/// a case equation whose subtraction no longer spells as it did when split
/// would otherwise be split again forever.
const SUB_SPLIT_LIMIT: usize = 6;

/// The truncated subtractions `a - b` at `Nat` that `tm` reads through the
/// arithmetic around them, outermost first; a binder's body is not entered.
fn nat_subtractions(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut Vec<Rc<Term>>) {
    if let Term::Succ(inner) = &**tm {
        return nat_subtractions(elab, cx, inner, out);
    }
    if named_args(elab, tm, "nat::Nat::sub").is_some_and(|args| args.len() == 2) {
        out.push(Rc::clone(tm));
    }
    // A field of a call is read as what was put there, as reflection reads
    // it (issues/omega-field-of-record-valued-call.md).
    if is_field_read(elab, tm) {
        if let Some(field) = field_as_put(elab, cx, tm) {
            nat_subtractions(elab, cx, &field, out);
        }
        return;
    }
    let (head, args) = app_spine(tm);
    if matches!(head, Term::GlobalTm { .. }) {
        for arg in &args {
            nat_subtractions(elab, cx, arg, out);
        }
        // A definition the reflection opens at open arguments is read as
        // its body, and so is any subtraction in it: `dist(a, b)` is
        // `(b + 4 - a) % 4`.
        if !NAT_PRIMITIVES.iter().any(|name| named_args(elab, tm, name).is_some())
            && !args.iter().any(|arg| is_ctor_value(arg) || matches!(&***arg, Term::NatLit(_)))
            && let Some(body) = open_arithmetic_body(elab, cx, tm, 1)
        {
            nat_subtractions(elab, cx, &body, out);
        }
    }
}

/// A truncated subtraction `a - b` a fact reads as an atom, split into its two
/// cases by `omega::nat_sub_elim`, Lean's `omega`'s split: `b <= a` with
/// `(a - b) + b = a`, or `a < b` with `a - b = 0`. Each branch is `omega`
/// again with the case's two facts beside the rest, so the subtraction stays
/// one atom that both now constrain. The fact nearest the goal is asked
/// first; a subtraction a case equation already names is settled.
fn split_nat_subtraction(elab: &Elaborator, cx: &Cx, facts: &[LocalFact]) -> Result<Option<Certificate>, String> {
    if elab.key_of("omega::nat_sub_elim").is_none() {
        return Ok(None);
    }
    let case_equations: Vec<_> = facts
        .iter()
        .filter(|f| f.name.starts_with(SUB_CASE) && f.name.ends_with("_eq"))
        .collect();
    if case_equations.len() >= SUB_SPLIT_LIMIT {
        return Ok(None);
    }
    let k = case_equations.len();
    if elab.emits_at_forms()
        && elab.key_of("nat::Nat::Le").is_some()
        && elab.key_of("nat::Nat::Lt").is_some()
        && elab.key_of("nat::Nat::sub").is_some()
        && elab.key_of("nat::Nat::add").is_some()
    {
        let term_subtractions = |fact: &LocalFact| {
            let mut found = Vec::new();
            if let Some((_, left, right)) = fact.integral_sides(elab, cx) {
                let mut terms = Vec::new();
                nat_subtractions(elab, cx, left, &mut terms);
                nat_subtractions(elab, cx, right, &mut terms);
                for tm in terms {
                    if let Some(args) = named_args(elab, &tm, "nat::Nat::sub")
                        && args.len() == 2
                    {
                        found.push((Rc::clone(&tm), Rc::clone(args[0]), Rc::clone(args[1])));
                    }
                }
            }
            found
        };
        let settled: Vec<Rc<Term>> = case_equations
            .iter()
            .filter_map(|f| term_subtractions(f).into_iter().next())
            .map(|(tm, _, _)| tm)
            .collect();
        for fact in facts.iter().rev() {
            let Some((_, a, b)) = term_subtractions(fact)
                .into_iter()
                .rev()
                .find(|(tm, _, _)| !settled.iter().any(|s| terms_same_atom(s, tm)))
            else {
                continue;
            };
            return Ok(Some(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::NatSubElim { k, a, b }),
                source: String::new(),
                report: wrapper_report("omega::nat_sub_elim", 1),
            }));
        }
        return Ok(None);
    }
    let spelled_subtractions = |fact: &LocalFact| {
        let mut found = Vec::new();
        if let Some((_, left, right)) = fact.integral_sides(elab, cx) {
            let mut terms = Vec::new();
            nat_subtractions(elab, cx, left, &mut terms);
            nat_subtractions(elab, cx, right, &mut terms);
            found.extend(terms.into_iter().filter_map(|tm| {
                let args = named_args(elab, &tm, "nat::Nat::sub")?;
                Some((
                    nat_term_source(elab, cx, &tm).ok()?,
                    nat_term_source(elab, cx, args[0]).ok()?,
                    nat_term_source(elab, cx, args[1]).ok()?,
                ))
            }));
        }
        found
    };
    let settled: std::collections::HashSet<String> = case_equations
        .iter()
        .filter_map(|f| spelled_subtractions(f).into_iter().next())
        .map(|(source, _, _)| source)
        .collect();
    for fact in facts.iter().rev() {
        // Split the innermost unsettled subtraction first so nested chains like
        // `(a - 1) - b` close dead branches immediately without re-splitting
        // the inner subtraction in both arms.
        let Some((_, minuend, subtrahend)) =
            spelled_subtractions(fact).into_iter().rev().find(|(source, _, _)| !settled.contains(source))
        else {
            continue;
        };
        let source = format!(
            "omega::nat_sub_elim({minuend}, {subtrahend}, \
             {SUB_CASE}{k}_case {SUB_CASE}{k}_eq ⊢ omega, \
             {SUB_CASE}{k}_case {SUB_CASE}{k}_eq ⊢ omega)",
        );
        return Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("omega::nat_sub_elim", 1),
        }));
    }
    Ok(None)
}

/// The case facts an `Int::toNat` split binds (`__omega_tonat{k}_case`,
/// `__omega_tonat{k}_eq`).
const TO_NAT_CASE: &str = "__omega_tonat";

/// The `x.toNat()` reads in `tm`, outermost first, through any application
/// and an Int constructor's payload (`OfNat(x.toNat())`); a binder's body is
/// not entered.
fn int_to_nats(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut Vec<Rc<Term>>) {
    if let Term::Succ(inner) = &**tm {
        return int_to_nats(elab, cx, inner, out);
    }
    if let Some((_, inner)) = int_ctor_payload(elab, tm) {
        return int_to_nats(elab, cx, inner, out);
    }
    if named_args(elab, tm, "int::Int::toNat").is_some_and(|args| args.len() == 1) {
        out.push(Rc::clone(tm));
    }
    // A field of a call is read as what was put there, as reflection reads
    // it (issues/omega-field-of-record-valued-call.md).
    if is_field_read(elab, tm) {
        if let Some(field) = field_as_put(elab, cx, tm) {
            int_to_nats(elab, cx, &field, out);
        }
        return;
    }
    let (head, args) = app_spine(tm);
    if !matches!(head, Term::Lam { .. }) {
        for arg in args {
            int_to_nats(elab, cx, arg, out);
        }
    }
}

/// An `x.toNat()` a fact reads as an atom, split into its two cases by
/// `omega::int_to_nat_elim`, as `split_nat_subtraction` splits `a - b`:
/// `0 <= x` with `OfNat(x.toNat()) = x`, or `x < 0` with `x.toNat() = 0`.
/// Each branch is `omega` again, so the read stays one Nat atom that the
/// case ties to the integer `x`. A read a case equation names is settled.
fn split_int_to_nat(elab: &Elaborator, cx: &Cx, facts: &[LocalFact]) -> Result<Option<Certificate>, String> {
    if elab.key_of("omega::int_to_nat_elim").is_none() {
        return Ok(None);
    }
    let spelled_reads = |fact: &LocalFact| {
        let mut found = Vec::new();
        if let Some((_, left, right)) = fact.integral_sides(elab, cx) {
            let mut terms = Vec::new();
            int_to_nats(elab, cx, left, &mut terms);
            int_to_nats(elab, cx, right, &mut terms);
            found.extend(terms.into_iter().filter_map(|tm| {
                let args = named_args(elab, &tm, "int::Int::toNat")?;
                Some((nat_term_source(elab, cx, &tm).ok()?, int_term_source(elab, cx, args[0]).ok()?))
            }));
        }
        found
    };
    let case_equations: Vec<_> = facts
        .iter()
        .filter(|f| f.name.starts_with(TO_NAT_CASE) && f.name.ends_with("_eq"))
        .collect();
    if case_equations.len() >= SUB_SPLIT_LIMIT {
        return Ok(None);
    }
    let settled: std::collections::HashSet<String> = case_equations
        .iter()
        .filter_map(|f| spelled_reads(f).into_iter().next())
        .map(|(source, _)| source)
        .collect();
    let k = case_equations.len();
    for fact in facts.iter().rev() {
        let Some((_, x)) = spelled_reads(fact).into_iter().find(|(source, _)| !settled.contains(source)) else {
            continue;
        };
        let source = format!(
            "omega::int_to_nat_elim({x}, \
             {TO_NAT_CASE}{k}_case {TO_NAT_CASE}{k}_eq ⊢ omega, \
             {TO_NAT_CASE}{k}_case {TO_NAT_CASE}{k}_eq ⊢ omega)",
        );
        return Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("omega::int_to_nat_elim", 1),
        }));
    }
    Ok(None)
}

/// The case facts a `max`/`min` split binds (`__omega_mm{k}_case`, the
/// order of the two arguments, and `__omega_mm{k}_eq`, which of them the read
/// is).
const MAX_MIN_CASE: &str = "__omega_mm";

/// The `max`/`min` reads omega splits, at `Nat` and `Int`: the definition,
/// whether its arguments are integers, and the lemma that splits it.
const MAX_MIN_READS: [(&str, bool, &str); 4] = [
    ("nat::Nat::max", false, "omega::nat_max_elim"),
    ("nat::Nat::min", false, "omega::nat_min_elim"),
    ("int::Int::max", true, "omega::int_max_elim"),
    ("int::Int::min", true, "omega::int_min_elim"),
];

/// The `max`/`min` reads in `tm` (each with its `MAX_MIN_READS` row),
/// outermost first, through any application and an Int constructor's payload;
/// a binder's body is not entered.
fn max_min_reads(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut Vec<(Rc<Term>, usize)>) {
    if let Term::Succ(inner) = &**tm {
        return max_min_reads(elab, cx, inner, out);
    }
    if let Some((_, inner)) = int_ctor_payload(elab, tm) {
        return max_min_reads(elab, cx, inner, out);
    }
    if let Some(row) = MAX_MIN_READS
        .iter()
        .position(|(name, _, _)| named_args(elab, tm, name).is_some_and(|args| args.len() == 2))
    {
        out.push((Rc::clone(tm), row));
    }
    // A field of a call is reflected as what was put there (`s.take(k).len`
    // is `s.len.min(k)`), so a read put there is split like a written one
    // (issues/omega-field-of-record-valued-call.md).
    if is_field_read(elab, tm) {
        if let Some(field) = field_as_put(elab, cx, tm) {
            max_min_reads(elab, cx, &field, out);
        }
        return;
    }
    let (head, args) = app_spine(tm);
    if !matches!(head, Term::Lam { .. }) {
        for arg in args {
            max_min_reads(elab, cx, arg, out);
        }
    }
}

/// A `a.max(b)` or `a.min(b)` a fact reads as an atom, at `Nat` or `Int`,
/// split by its `omega::*_elim` lemma into the order of its arguments: `a <=
/// b` with the read equal to `b` (`max`) or `a` (`min`), or `b <= a` with the
/// other. Each branch is `omega` again, so the read stays one atom that the
/// case's equation names; the certificate cites the `max_eq_*`/`min_eq_*`
/// theorems and never unfolds the definition. A read a case equation names is
/// settled (issues/omega-reads-min-max.md, design §20).
fn split_max_min(elab: &Elaborator, cx: &Cx, facts: &[LocalFact]) -> Result<Option<Certificate>, String> {
    let spelled_reads = |fact: &LocalFact| {
        let mut found = Vec::new();
        if let Some((_, left, right)) = fact.integral_sides(elab, cx) {
            let mut terms = Vec::new();
            max_min_reads(elab, cx, left, &mut terms);
            max_min_reads(elab, cx, right, &mut terms);
            found.extend(terms.into_iter().filter_map(|(tm, row)| {
                let (name, int, _) = MAX_MIN_READS[row];
                let args = named_args(elab, &tm, name)?;
                let spell = |tm: &Rc<Term>| if int { int_term_source(elab, cx, tm) } else { nat_term_source(elab, cx, tm) };
                Some((spell(&tm).ok()?, row, spell(args[0]).ok()?, spell(args[1]).ok()?))
            }));
        }
        found
    };
    let case_equations: Vec<_> = facts
        .iter()
        .filter(|f| f.name.starts_with(MAX_MIN_CASE) && f.name.ends_with("_eq"))
        .collect();
    if case_equations.len() >= SUB_SPLIT_LIMIT {
        return Ok(None);
    }
    let settled: std::collections::HashSet<String> = case_equations
        .iter()
        .filter_map(|f| spelled_reads(f).into_iter().next())
        .map(|(source, _, _, _)| source)
        .collect();
    let k = case_equations.len();
    for fact in facts.iter().rev() {
        let Some((_, row, a, b)) =
            spelled_reads(fact).into_iter().find(|(source, _, _, _)| !settled.contains(source))
        else {
            continue;
        };
        let lemma = MAX_MIN_READS[row].2;
        if elab.key_of(lemma).is_none() {
            continue;
        }
        let source = format!(
            "{lemma}({a}, {b}, \
             {MAX_MIN_CASE}{k}_case {MAX_MIN_CASE}{k}_eq ⊢ omega, \
             {MAX_MIN_CASE}{k}_case {MAX_MIN_CASE}{k}_eq ⊢ omega)",
        );
        return Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report(lemma, 1),
        }));
    }
    Ok(None)
}

/// The facts a division split binds (`__omega_dm{k}_case`, the divisor's
/// case, then `__omega_dm{k}_mod`, the remainder's first fact, which names
/// the pair the split settled, and the rest).
const DIVMOD_CASE: &str = "__omega_dm";

/// The Nat `x % n` and `x / n` reads in `tm` whose divisor is not a literal,
/// outermost first, each as its dividend and divisor; through any
/// application, as `nat_subtractions` reads, and a binder's body is not
/// entered. A literal divisor's reads are reflected with their facts already.
fn nat_open_divisions(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut Vec<(Rc<Term>, Rc<Term>)>) {
    if let Term::Succ(inner) = &**tm {
        return nat_open_divisions(elab, cx, inner, out);
    }
    for name in ["nat::Nat::mod", "nat::Nat::div"] {
        if let Some(args) = named_args(elab, tm, name)
            && let [dividend, divisor] = args.as_slice()
            && nat_term_source(elab, cx, divisor).is_ok_and(|source| integer_source(&source).is_none())
        {
            out.push((Rc::clone(dividend), Rc::clone(divisor)));
        }
    }
    if is_field_read(elab, tm) {
        if let Some(field) = field_as_put(elab, cx, tm) {
            nat_open_divisions(elab, cx, &field, out);
        }
        return;
    }
    let (head, args) = app_spine(tm);
    if matches!(head, Term::GlobalTm { .. }) {
        for arg in args {
            nat_open_divisions(elab, cx, arg, out);
        }
    }
}

/// A Nat `x % n` or `x / n` a fact reads as an atom, its divisor not a
/// literal, split by `omega::nat_divmod_elim` into the divisor's two cases:
/// `n = 0` with `x % n = x` and `x / n = 0`, or `0 < n` with `x % n < n`,
/// `x % n <= x` and `x / n <= x`; both with `x / n * n + x % n = x` (the
/// product one atom more). Each branch is `omega` again, so both reads stay atoms that
/// the case's facts constrain, and a goal that closes without them never
/// pays for them; a `0 < n` or `n ≠ 0` in scope refutes the zero branch at
/// once. A pair a case fact already names is settled
/// (issues/omega-nonliteral-div-mod-facts.md, design §25).
fn split_nat_division(elab: &Elaborator, cx: &Cx, facts: &[LocalFact]) -> Result<Option<Certificate>, String> {
    const LEMMA: &str = "omega::nat_divmod_elim";
    if elab.key_of(LEMMA).is_none() {
        return Ok(None);
    }
    let spelled_pairs = |fact: &LocalFact| {
        let mut found = Vec::new();
        if let Some((_, left, right)) = fact.integral_sides(elab, cx) {
            let mut pairs = Vec::new();
            nat_open_divisions(elab, cx, left, &mut pairs);
            nat_open_divisions(elab, cx, right, &mut pairs);
            found.extend(pairs.into_iter().filter_map(|(dividend, divisor)| {
                Some((nat_term_source(elab, cx, &dividend).ok()?, nat_term_source(elab, cx, &divisor).ok()?))
            }));
        }
        found
    };
    let settling: Vec<_> = facts
        .iter()
        .filter(|f| f.name.starts_with(DIVMOD_CASE) && f.name.ends_with("_mod"))
        .collect();
    if settling.len() >= SUB_SPLIT_LIMIT {
        return Ok(None);
    }
    let settled: std::collections::HashSet<(String, String)> =
        settling.iter().filter_map(|f| spelled_pairs(f).into_iter().next()).collect();
    let k = settling.len();
    for fact in facts.iter().rev() {
        let Some((x, n)) = spelled_pairs(fact).into_iter().find(|pair| !settled.contains(pair)) else {
            continue;
        };
        let p = format!("{DIVMOD_CASE}{k}");
        let source = format!(
            "{LEMMA}({x}, {n}, \
             {p}_case {p}_mod {p}_div {p}_link ⊢ omega, \
             {p}_case {p}_mod {p}_mod_le {p}_div_le {p}_link ⊢ omega)",
        );
        return Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report(LEMMA, 1),
        }));
    }
    Ok(None)
}

/// The names a Bool-guard round binds (`split_bool_guards`): its parts
/// (`__omega_guard{k}_{i}`, read in the round, never again), the guards it
/// leaves for the next round (`__omega_open{k}_{i}`), and the facts it binds
/// at their definition's unfolding (`__omega_unfold{k}_{i}`).
const GUARD_PART: &str = "__omega_guard";
const GUARD_OPEN: &str = "__omega_open";
const GUARD_UNFOLD: &str = "__omega_unfold";

/// Guard rounds one goal may sit under: a round reads every guard in scope,
/// so another is only for what it left open.
const GUARD_ROUND_LIMIT: usize = 6;

/// Branches one round's disjunctions may make, `||` proved true and `&&`
/// proved false; a disjunction past them is left open for the next round,
/// which only a branch that fails without it reaches.
const GUARD_BRANCHES: usize = 8;

/// One connective off a Bool guard (`b` in `b.IsTrue()`).
pub(crate) enum GuardShape<'a> {
    And(&'a Rc<Term>, &'a Rc<Term>),
    Or(&'a Rc<Term>, &'a Rc<Term>),
    Not(&'a Rc<Term>),
    /// `n.leb(m)`, read as `n <= m`, at `Nat` or (`true`) `Int`.
    Leb(bool),
    /// `n.same(m)`, read as `n = m` (`!n.same(m)` as `n ≠ m`), at `Nat` or
    /// (`true`) `Int`.
    Same(bool),
    /// A word's comparison bit, `a.unsigned_lt_bit(b)`, `a.unsigned_le_bit(b)`
    /// or `a.eq_bit(b)`: the `bitvec_omega::guard_*` rule that reads it as
    /// the comparison of the values when it holds, and the one when it does
    /// not (issues/omega-if-bit-word-comparison.md). Only where
    /// `bitvec_omega` is loaded; elsewhere such a bit is an `Atom`.
    Word(&'static str, &'static str),
    /// A variable, a call or a field: the atom `omega::bit(b)`, unless a definition
    /// unfolds it to a connective (`unfold_guard`).
    Atom,
    /// Anything else (a stuck `match`): not read.
    Other,
}

pub(crate) fn guard_shape<'a>(elab: &Elaborator, b: &'a Rc<Term>) -> GuardShape<'a> {
    let args = |name| named_args(elab, b, name);
    if let Some(args) = args("bool::Bool::and") && let [x, y] = args.as_slice() {
        return GuardShape::And(x, y);
    }
    if let Some(args) = args("bool::Bool::or") && let [x, y] = args.as_slice() {
        return GuardShape::Or(x, y);
    }
    if let Some(args) = args("bool::Bool::not") && let [x] = args.as_slice() {
        return GuardShape::Not(x);
    }
    for (int, leb, same) in [(false, "nat::Nat::leb", "nat::Nat::same"), (true, "int::Int::leb", "int::Int::same")] {
        if args(leb).is_some_and(|args| args.len() == 2) {
            return GuardShape::Leb(int);
        }
        if args(same).is_some_and(|args| args.len() == 2) {
            return GuardShape::Same(int);
        }
    }
    for (test, holds, fails) in [
        ("bitvec::BitVec::unsigned_lt_bit", "bitvec_omega::guard_lt", "bitvec_omega::guard_not_lt"),
        ("bitvec::BitVec::unsigned_le_bit", "bitvec_omega::guard_le", "bitvec_omega::guard_not_le"),
        ("bitvec::BitVec::eq_bit", "bitvec_omega::guard_eq", "bitvec_omega::guard_not_eq"),
    ] {
        if args(test).is_some_and(|args| args.len() == 3) && elab.key_of(holds).is_some() {
            return GuardShape::Word(holds, fails);
        }
    }
    match app_spine(b).0 {
        Term::GlobalTm { .. } | Term::Var(_) => GuardShape::Atom,
        _ if is_field_read(elab, b) => GuardShape::Atom,
        _ => GuardShape::Other,
    }
}

/// Whether a guard has a connective or a comparison under its negations.
fn guard_reads_by_structure(elab: &Elaborator, b: &Rc<Term>) -> bool {
    match guard_shape(elab, b) {
        GuardShape::Not(x) => guard_reads_by_structure(elab, x),
        GuardShape::And(..) | GuardShape::Or(..) | GuardShape::Leb(_) | GuardShape::Same(_) | GuardShape::Word(..) => true,
        GuardShape::Atom | GuardShape::Other => false,
    }
}

/// `b` in a fact `b.IsTrue()`.
pub(crate) fn is_true_arg<'a>(elab: &Elaborator, ty: &'a Type) -> Option<&'a Rc<Term>> {
    let Type::El { tm, .. } = ty else {
        return None;
    };
    let args = named_args(elab, tm, "bool::Bool::IsTrue")?;
    let [b] = args.as_slice() else {
        return None;
    };
    Some(b)
}

/// A guard whose head is a Bool definition, unfolded one reduct at a time to
/// the first with a connective at its head (`F.canonical(mag, bexp)` through
/// its `let`s to its `&&` chain), under any negations; `None` when it has one
/// already or never reaches one. As §11 unfolds a defined proposition.
pub(crate) fn unfold_guard(elab: &Elaborator, cx: &Cx, b: &Rc<Term>) -> Option<Rc<Term>> {
    match guard_shape(elab, b) {
        GuardShape::Not(x) => Some(with_arg_at(b, 0, &unfold_guard(elab, cx, x)?)),
        GuardShape::Atom if head_is_global(b) && !is_ctor_value(b) => {
            let oracle = elab.goal_oracle();
            oracle.unfold(&cx.gamma, b, Unfold::Proposition).map(Rc::new).find(|reduct| {
                matches!(
                    guard_shape(elab, reduct),
                    GuardShape::And(..) | GuardShape::Or(..) | GuardShape::Not(_) | GuardShape::Leb(_) | GuardShape::Same(_) | GuardShape::Word(..)
                )
            })
        }
        _ => None,
    }
}

/// `(b, v)` for a fact `b = True` (`v`) or `b = False` at `Bool`: what a
/// `match h: n.leb(m) { … }` arm binds, read as the guard `b.IsTrue()` or
/// `(!b).IsTrue()` (issues/decreases-measure-record-field-unspelled.md).
/// Either way round, `True = b` as `b = True` (`flipped`), what a test
/// written `True = x.unsigned_lt_bit(y)` states. A side that is itself a
/// literal is no guard.
pub(crate) fn bool_equation(elab: &Elaborator, cx: &Cx, ty: &Type) -> Option<(Rc<Term>, bool, bool)> {
    let decoded = crate::inductive::decoded(ty);
    let Type::Id { ty, lhs, rhs, .. } = &*decoded else {
        return None;
    };
    if elab.display_type(cx, ty) != "Bool" {
        return None;
    }
    let literal = |t: &Term| match elab.spell_term_clean(cx, t).as_deref() {
        Some("True") => Some(true),
        Some("False") => Some(false),
        _ => None,
    };
    match (literal(lhs), literal(rhs)) {
        (None, Some(value)) => Some((Rc::clone(lhs), value, false)),
        (Some(value), None) => Some((Rc::clone(rhs), value, true)),
        _ => None,
    }
}

/// A guard a round reads: `evidence` proves `term.IsTrue()` when `positive`
/// and `(!term).IsTrue()` otherwise; `negated` evidence proves
/// `¬term.IsTrue()` instead.
#[derive(Clone)]
struct GuardItem {
    evidence: String,
    term: Rc<Term>,
    positive: bool,
    negated: bool,
    /// `evidence` is the equation `term = True` (`positive`) or
    /// `term = False`, what a `match h: b { … }` arm binds.
    equation: bool,
}

struct GuardEmitter<'a> {
    elab: &'a Elaborator,
    cx: &'a Cx,
    round: usize,
    fresh: usize,
    rules: Vec<&'static str>,
}

impl GuardEmitter<'_> {
    fn name(&mut self, prefix: &str) -> String {
        let name = format!("{prefix}{}_{}", self.round, self.fresh);
        self.fresh += 1;
        name
    }

    fn rule(&mut self, rule: &'static str) -> &'static str {
        if !self.rules.contains(&rule) {
            self.rules.push(rule);
        }
        rule
    }

    fn item(evidence: &str, term: &Rc<Term>, positive: bool) -> GuardItem {
        GuardItem { evidence: evidence.to_string(), term: Rc::clone(term), positive, negated: false, equation: false }
    }

    /// The guards in `items`, the first taken apart and the rest after it,
    /// as one source term that ends in `omega` at every branch; at most
    /// `budget` branches.
    fn emit(&mut self, mut items: Vec<GuardItem>, budget: usize) -> String {
        if items.is_empty() {
            return "omega".to_string();
        }
        let item = items.remove(0);
        let h = item.evidence.clone();
        let then = |front: Vec<GuardItem>, rest: &[GuardItem]| front.into_iter().chain(rest.iter().cloned()).collect::<Vec<_>>();
        if item.equation {
            let x = self.name(GUARD_PART);
            let body = self.emit(then(vec![Self::item(&x, &item.term, item.positive)], &items), budget);
            let rule = if item.positive { "omega::guard_eq_true" } else { "omega::guard_eq_false" };
            return format!("{}({h}, {x} ⊢ {body})", self.rule(rule));
        }
        if item.negated {
            let x = self.name(GUARD_PART);
            let body = self.emit(then(vec![Self::item(&x, &item.term, false)], &items), budget);
            return format!("{}({h}, {x} ⊢ {body})", self.rule("omega::guard_negated"));
        }
        match (item.positive, guard_shape(self.elab, &item.term)) {
            (true, GuardShape::And(a, b)) => {
                let (x, y) = (self.name(GUARD_PART), self.name(GUARD_PART));
                let body = self.emit(then(vec![Self::item(&x, a, true), Self::item(&y, b, true)], &items), budget);
                format!("{}({h}, {x} {y} ⊢ {body})", self.rule("omega::guard_and"))
            }
            (false, GuardShape::Or(a, b)) => {
                let (x, y) = (self.name(GUARD_PART), self.name(GUARD_PART));
                let body = self.emit(then(vec![Self::item(&x, a, false), Self::item(&y, b, false)], &items), budget);
                format!("{}({h}, {x} {y} ⊢ {body})", self.rule("omega::guard_nor"))
            }
            (positive, GuardShape::Or(a, b) | GuardShape::And(a, b)) if budget >= 2 => {
                let (x, y) = (self.name(GUARD_PART), self.name(GUARD_PART));
                let left = self.emit(then(vec![Self::item(&x, a, positive)], &items), budget / 2);
                let right = self.emit(then(vec![Self::item(&y, b, positive)], &items), budget / 2);
                let rule = if positive { "omega::guard_or" } else { "omega::guard_nand" };
                format!("{}({h}, {x} ⊢ {left}, {y} ⊢ {right})", self.rule(rule))
            }
            (true, GuardShape::Not(a)) => {
                self.emit(then(vec![Self::item(&h, a, false)], &items), budget)
            }
            (false, GuardShape::Not(a)) => {
                let x = self.name(GUARD_PART);
                let body = self.emit(then(vec![Self::item(&x, a, true)], &items), budget);
                format!("{}({h}, {x} ⊢ {body})", self.rule("omega::guard_not_not"))
            }
            (positive, GuardShape::Leb(int)) => {
                let x = self.name(GUARD_PART);
                let body = self.emit(items, budget);
                let rule = match (int, positive) {
                    (false, true) => "omega::guard_leb",
                    (false, false) => "omega::guard_not_leb",
                    (true, true) => "omega::guard_int_leb",
                    (true, false) => "omega::guard_int_not_leb",
                };
                format!("{}({h}, {x} ⊢ {body})", self.rule(rule))
            }
            (positive, GuardShape::Same(int)) => {
                let x = self.name(GUARD_PART);
                let body = self.emit(items, budget);
                let rule = match (int, positive) {
                    (false, true) => "omega::guard_same",
                    (false, false) => "omega::guard_not_same",
                    (true, true) => "omega::guard_int_same",
                    (true, false) => "omega::guard_int_not_same",
                };
                format!("{}({h}, {x} ⊢ {body})", self.rule(rule))
            }
            (positive, GuardShape::Word(holds, fails)) => {
                let x = self.name(GUARD_PART);
                let body = self.emit(items, budget);
                format!("{}({h}, {x} ⊢ {body})", self.rule(if positive { holds } else { fails }))
            }
            (positive, GuardShape::Atom) if unfold_guard(self.elab, self.cx, &item.term).is_none() => {
                let x = self.name(GUARD_PART);
                let body = self.emit(items, budget);
                let rule = if positive { "omega::guard_bit" } else { "omega::guard_not_bit" };
                format!("{}({h}, {x} ⊢ {body})", self.rule(rule))
            }
            // A disjunction past the budget, or a definition to unfold: the
            // next round reads it, where it is a fact in scope.
            (_, GuardShape::Or(..) | GuardShape::And(..) | GuardShape::Atom) => {
                let x = self.name(GUARD_OPEN);
                let body = self.emit(items, budget);
                format!("{}({h}, {x} ⊢ {body})", self.rule("omega::guard_open"))
            }
            (_, GuardShape::Other) => self.emit(items, budget),
        }
    }
}

/// The Bool guards among the facts, read by their structure
/// (issues/omega-reads-bool-guards.md, design §17): a fact `b.IsTrue()` or
/// `¬b.IsTrue()` is taken apart by the `omega::guard_*` rules, `&&` into
/// both sides, `||` into two branches, `!` by its operand's opposite rule,
/// `n.leb(m)` into `n <= m` (`!n.leb(m)` into `m < n`), `n.same(m)` into
/// `n = m` (`!n.same(m)` into `n ≠ m`), at `Nat` and at `Int`, a word's
/// `unsigned_lt_bit`, `unsigned_le_bit` or `eq_bit` into the comparison of
/// its operands' `toNat`s (`bitvec_omega::guard_*`), and any
/// other Bool into the atom
/// `bit(b)`, `1` or `0`. A guard whose head is a definition is
/// read at its unfolding, a fact bound beside the original
/// (`GuardRound::aliases`). Every guard in scope is read in one round, ending
/// in `omega` at each branch; the facts it reads are settled for the omegas
/// inside it, and what it leaves open is the next round's. A round is
/// written only when some guard has a connective or a comparison to read:
/// a context of bare Bool atoms is left as it was.
fn split_bool_guards(elab: &Elaborator, cx: &Cx, facts: &[LocalFact]) -> Result<Option<Certificate>, String> {
    if elab.key_of("omega::guard_and").is_none() {
        return Ok(None);
    }
    let (round, settled) = {
        let rounds = elab.scope.omega_settled_guards.borrow();
        let settled: std::collections::HashSet<String> = rounds.iter().flatten().cloned().collect();
        (rounds.len(), settled)
    };
    if round >= GUARD_ROUND_LIMIT {
        return Ok(None);
    }
    let mut items = Vec::new();
    let mut aliases = Vec::new();
    let mut settles = Vec::new();
    let mut readable = false;
    for fact in facts {
        if fact.name.starts_with(GUARD_PART) || fact.name.starts_with(GUARD_UNFOLD) || settled.contains(&fact.name) {
            continue;
        }
        if let Some(b) = is_true_arg(elab, &fact.ty) {
            let (evidence, b) = match unfold_guard(elab, cx, b) {
                Some(unfolded) => {
                    let Type::El { level, tm } = &fact.ty else { unreachable!() };
                    let name = format!("{GUARD_UNFOLD}{round}_{}", aliases.len());
                    aliases.push(GuardAlias {
                        name: name.clone(),
                        term: Rc::clone(&fact.term),
                        ty: Type::El { level: level.clone(), tm: with_arg_at(tm, 0, &unfolded) },
                        level: fact.level.clone(),
                    });
                    (name, unfolded)
                }
                None => (fact.name.clone(), Rc::clone(b)),
            };
            readable |= guard_reads_by_structure(elab, &b);
            items.push(GuardItem { evidence, term: b, positive: true, negated: false, equation: false });
            settles.push(fact.name.clone());
        } else if let Some(domain) = negated_domain(elab, cx, &fact.ty)
            && let Some(b) = is_true_arg(elab, &domain)
        {
            readable |= guard_reads_by_structure(elab, b) || unfold_guard(elab, cx, b).is_some();
            items.push(GuardItem { evidence: fact.name.clone(), term: Rc::clone(b), positive: false, negated: true, equation: false });
            settles.push(fact.name.clone());
        } else if let Some((b, value, flipped)) = bool_equation(elab, cx, &fact.ty) {
            readable |= guard_reads_by_structure(elab, &b) || unfold_guard(elab, cx, &b).is_some();
            let evidence = if flipped { format!("sym({})", fact.name) } else { fact.name.clone() };
            items.push(GuardItem { evidence, term: b, positive: value, negated: false, equation: true });
            settles.push(fact.name.clone());
        }
    }
    // Bare atoms alone: one fact `r.IsTrue()` beside `¬r.IsTrue()` still
    // meets as `bit(r)`; a single one has nothing to meet.
    if !readable && items.len() < 2 {
        return Ok(None);
    }
    let mut emitter = GuardEmitter { elab, cx, round, fresh: 0, rules: Vec::new() };
    let source = emitter.emit(items, GUARD_BRANCHES);
    let mut report = wrapper_report("omega::guard_and", 0);
    report.used_lemmas = emitter.rules;
    Ok(Some(Certificate {
        atoms: None,
        guards: Some(GuardRound { aliases, settles }),
        body: CertBody::Expr(parse_generated_expr(&source)?),
        source,
        report,
    }))
}

/// What CutSat said about a reflection Omega's real shadow left satisfiable.
enum CutAnswer {
    /// The certificate source, its reachable and total node counts, and the
    /// search's stats.
    Certificate(String, usize, usize, crate::cutsat::Stats),
    /// An integer point satisfying every reflected fact, `≠` included.
    Model(Vec<Z>),
    /// A budget ran out.
    Unknown,
}

/// CutSat over the facts Omega reflected, when Omega's real shadow left
/// them satisfiable: runs purely numerically first, and renders source proofs
/// only for assumptions referenced by a contradiction.
fn reconstruct_cutsat(
    elab: &Elaborator,
    cx: &Cx,
    system: &PreparedSystem,
    atoms_source: &str,
) -> Result<CutAnswer, String> {
    enum CutSlot {
        Upper(usize),
        Lower(usize, Z),
        Diseq(usize),
    }
    let mut problem = CutProblem::new();
    let mut slots: Vec<CutSlot> = Vec::new();
    for (idx, fact) in system.assumptions.iter().enumerate() {
        let row = Affine {
            constant: 0,
            coeffs: AffineCoeffs::new(fact.coeffs().as_slice().to_vec()),
        };
        let iv = fact.interval();
        if let Some(upper) = iv.upper {
            problem
                .assume_le(row.checked_sub(&Affine::constant(upper)).map_err(|f| f.to_string())?, slots.len())
                .map_err(|failure| failure.to_string())?;
            slots.push(CutSlot::Upper(idx));
        }
        if let Some(lower) = iv.lower {
            problem
                .assume_le(Affine::constant(lower).checked_sub(&row).map_err(|f| f.to_string())?, slots.len())
                .map_err(|failure| failure.to_string())?;
            slots.push(CutSlot::Lower(idx, lower));
        }
    }
    for (idx, fact) in system.disequalities.iter().enumerate() {
        let row = Affine {
            constant: 0,
            coeffs: AffineCoeffs::new(fact.coeffs().as_slice().to_vec()),
        };
        let value = fact.interval().upper.ok_or("CutSat: a reflected disequality has no value")?;
        problem
            .assume_ne(row.checked_sub(&Affine::constant(value)).map_err(|f| f.to_string())?, slots.len())
            .map_err(|failure| failure.to_string())?;
        slots.push(CutSlot::Diseq(idx));
    }
    let (problem, outcome) = timed(
        |p| &mut p.cutsat_search_ns,
        crate::stats::Timer::OmegaCutsat,
        || problem.solve(CutLimits::default()),
    )
    .map_err(|failure| failure.to_string())?;
    let (root, reachable, stats) = match outcome {
        CutOutcome::Contradiction { root, reachable, stats } => (root, reachable, stats),
        CutOutcome::Model { values, .. } => return Ok(CutAnswer::Model(values)),
        CutOutcome::ResourceLimit { .. } => return Ok(CutAnswer::Unknown),
    };
    let render_started = std::time::Instant::now();
    // Only materialize source proofs for assumptions actually cited by the contradiction.
    let mut needed = vec![false; slots.len()];
    for &id in &reachable {
        match problem.derivations().nodes()[id] {
            crate::cutsat::Derivation::Assumption { index, .. }
            | crate::cutsat::Derivation::DiseqAssumption { index }
            | crate::cutsat::Derivation::DvdAssumption { index } => {
                if let Some(flag) = needed.get_mut(index) {
                    *flag = true;
                }
            }
            _ => {}
        }
    }
    let mut cached_assumptions: Vec<Option<InitialAssumption>> = vec![None; system.assumptions.len()];
    let mut proofs = vec![String::new(); slots.len()];
    for (slot_idx, slot) in slots.iter().enumerate() {
        if !needed[slot_idx] {
            continue;
        }
        proofs[slot_idx] = match *slot {
            CutSlot::Upper(i) => {
                if cached_assumptions[i].is_none() {
                    cached_assumptions[i] = Some(materialize_assumption_source(
                        elab,
                        cx,
                        &system.assumptions[i],
                        atoms_source,
                        system.atoms.as_ref(),
                    )?);
                }
                cached_assumptions[i]
                    .as_ref()
                    .and_then(|a| a.upper.clone())
                    .ok_or("CutSat: a reflected upper bound has no proof")?
            }
            CutSlot::Lower(i, lower) => {
                if cached_assumptions[i].is_none() {
                    cached_assumptions[i] = Some(materialize_assumption_source(
                        elab,
                        cx,
                        &system.assumptions[i],
                        atoms_source,
                        system.atoms.as_ref(),
                    )?);
                }
                let a = cached_assumptions[i].as_ref().unwrap();
                let proof = a
                    .lower
                    .as_ref()
                    .ok_or("CutSat: a reflected lower bound has no proof")?;
                format!(
                    "omega::lower_to_negated_upper({}, {atoms_source}, {}, {proof})",
                    a.row_source,
                    int(lower),
                )
            }
            CutSlot::Diseq(i) => {
                let a = materialize_assumption_source(
                    elab,
                    cx,
                    &system.disequalities[i],
                    atoms_source,
                    system.atoms.as_ref(),
                )?;
                a.disequality
                    .ok_or("CutSat: a reflected disequality has no proof")?
            }
        };
    }
    let source = crate::cutsat_cert::certificate(problem.derivations(), root, &reachable, &proofs, system.atom_count, atoms_source)?;
    let render_ns = render_started.elapsed().as_nanos() as u64;
    crate::stats::add(crate::stats::Timer::OmegaRender, render_ns);
    add_phase(|p| &mut p.render_ns, render_ns);
    Ok(CutAnswer::Certificate(
        source,
        reachable.len(),
        problem.derivations().nodes().len(),
        stats,
    ))
}

/// A goal's connective, as the goal frontend takes it apart (§29): `∧`
/// and `∨` with their operands, `↔`, `¬`, and an arrow between
/// propositions omega reads.
enum GoalConnective {
    And(Type, Type),
    Or(Type, Type),
    Iff,
    Not(Type),
    Implies(Type),
}

fn goal_connective(elab: &Elaborator, cx: &Cx, ty: &Type) -> Option<GoalConnective> {
    let contracted = crate::spelling::beta_head_ty(ty);
    let ty = contracted.as_ref().unwrap_or(ty);
    if let Some(tag) = elab.display_tag_of(ty) {
        match tag.name.as_str() {
            "And" | "logic::And" | "Or" | "logic::Or" => {
                let targs = crate::inductive::Inductives(elab).display_targs(cx, ty, &tag)?;
                let [(left, _), (right, _)] = <[(Type, Level); 2]>::try_from(targs).ok()?;
                return Some(if tag.name.ends_with("And") {
                    GoalConnective::And(left, right)
                } else {
                    GoalConnective::Or(left, right)
                });
            }
            "Iff" | "logic::Iff" => return Some(GoalConnective::Iff),
            _ => {}
        }
    }
    if let Some(domain) = negated_domain(elab, cx, ty) {
        return Some(GoalConnective::Not(domain));
    }
    // A non-dependent arrow between propositions omega reads.
    if let Type::Pi { dom, dom_level, cod, .. } = ty {
        let mut below = cx.clone();
        below.push("_".into(), (**dom).clone(), dom_level.clone());
        let cod = crate::strengthen_ty(&below.gamma, cod, 1)?;
        let reads = |t: &Type| {
            reads_as_relation(elab, cx, t)
                || is_true_arg(elab, t).is_some()
                || negated_domain(elab, cx, t).is_some()
                || elab.display_tag_of(t).is_some_and(|tag| {
                    matches!(tag.name.as_str(), "And" | "logic::And" | "Or" | "logic::Or" | "Iff" | "logic::Iff")
                })
        };
        if reads(dom)
            && (reads(&cod) || elab.display_type(cx, &cod) == "False" || goal_connective(elab, cx, &cod).is_some())
        {
            return Some(GoalConnective::Implies((**dom).clone()));
        }
    }
    None
}

/// The most omega runs a goal's propositional structure may ask for:
/// distributing `∧` under `∨` multiplies them.
const GOAL_CLAUSES: usize = 16;

/// How many omega runs the goal frontend makes of `ty`: a conjunction the
/// sum of its sides', a disjunction the product.
fn goal_clauses(elab: &Elaborator, cx: &Cx, ty: &Type, depth: usize) -> usize {
    if depth > 16 {
        return usize::MAX;
    }
    match goal_connective(elab, cx, ty) {
        Some(GoalConnective::And(left, right)) => {
            goal_clauses(elab, cx, &left, depth + 1).saturating_add(goal_clauses(elab, cx, &right, depth + 1))
        }
        Some(GoalConnective::Or(left, right)) => {
            goal_clauses(elab, cx, &left, depth + 1).saturating_mul(goal_clauses(elab, cx, &right, depth + 1))
        }
        Some(GoalConnective::Iff) => 2,
        _ => 1,
    }
}

/// `P ∨ ¬P` for a proposition omega reads, spelled: a relation's or a
/// guard's from its sides, a connective's from its operands'. `None` when
/// some part has no decision this frontend writes.
fn excluded_middle(elab: &Elaborator, cx: &Cx, ty: &Type, depth: usize) -> Result<Option<String>, String> {
    if depth > 16 {
        return Ok(None);
    }
    let contracted = crate::spelling::beta_head_ty(ty);
    let ty = contracted.as_ref().unwrap_or(ty);
    let decoded = crate::inductive::decoded(ty);
    let sides = |lemma: &str, (left, right): (String, String)| Ok(Some(format!("omega::{lemma}({left}, {right})")));
    if let Some((left, right)) = equality_args(elab, cx, ty).or_else(|| equality_args(elab, cx, &decoded)) {
        return sides("int_eq_em", (int_term_source(elab, cx, left)?, int_term_source(elab, cx, right)?));
    }
    if let Some((left, right)) = nat_equality_args(elab, cx, ty).or_else(|| nat_equality_args(elab, cx, &decoded)) {
        return sides("nat_eq_em", (nat_term_source(elab, cx, left)?, nat_term_source(elab, cx, right)?));
    }
    if let Some((left, right)) = strict_relation_args(elab, ty) {
        return sides("int_lt_em", (int_term_source(elab, cx, left)?, int_term_source(elab, cx, right)?));
    }
    if let Some((left, right)) = relation_args(elab, ty) {
        return sides("int_le_em", (int_term_source(elab, cx, left)?, int_term_source(elab, cx, right)?));
    }
    if let Some((left, right)) = nat_strict_relation_args(elab, ty) {
        return sides("nat_lt_em", (nat_term_source(elab, cx, left)?, nat_term_source(elab, cx, right)?));
    }
    if let Some((left, right)) = nat_relation_args(elab, ty) {
        return sides("nat_le_em", (nat_term_source(elab, cx, left)?, nat_term_source(elab, cx, right)?));
    }
    if let Some(guard) = is_true_arg(elab, ty) {
        let Some(guard) = elab.spell_term_source(cx, guard) else {
            return Ok(None);
        };
        return Ok(Some(format!("omega::guard_em({guard})")));
    }
    let both = |lemma: &str, left: &Type, right: &Type| -> Result<Option<String>, String> {
        let (Some(left), Some(right)) =
            (excluded_middle(elab, cx, left, depth + 1)?, excluded_middle(elab, cx, right, depth + 1)?)
        else {
            return Ok(None);
        };
        Ok(Some(format!("omega::{lemma}({left}, {right})")))
    };
    match goal_connective(elab, cx, ty) {
        Some(GoalConnective::And(left, right)) => both("em_and", &left, &right),
        Some(GoalConnective::Or(left, right)) => both("em_or", &left, &right),
        Some(GoalConnective::Not(inner)) => {
            Ok(excluded_middle(elab, cx, &inner, depth + 1)?.map(|inner| format!("omega::em_not({inner})")))
        }
        _ => Ok(None),
    }
}

/// One step of the goal frontend's propositional reduction (§29), or `None`
/// for a goal that is no connective it takes apart here (`∧` is the
/// caller's). Each step's `omega`s are the reduced goals, each a run of its
/// own with what the step assumed in scope; a binder is named by its depth so
/// that nested steps' assumptions do not shadow each other.
fn goal_connective_step(elab: &Elaborator, cx: &Cx, expected: &Type) -> Result<Option<Certificate>, String> {
    let Some(connective) = goal_connective(elab, cx, expected) else {
        return Ok(None);
    };
    let bound = format!("__omega_assumed_{}", cx.names.len());
    let done = |source: String, lemma: &'static str, splits: usize| -> Result<Option<Certificate>, String> {
        Ok(Some(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report(lemma, splits),
        }))
    };
    let (left, right) = match connective {
        GoalConnective::And(..) => return Ok(None),
        GoalConnective::Iff => return done("logic::Iff(mp := omega, mpr := omega)".into(), "logic::Iff", 0),
        // `¬` of a connective, or an arrow: the run reads the assumption
        // as a fact, splitting a disjunction (`split_connective`).
        GoalConnective::Not(_) | GoalConnective::Implies(_) => return done(format!("λ {bound} => omega"), "λ", 0),
        GoalConnective::Or(left, right) => (left, right),
    };
    let clauses = goal_clauses(elab, cx, expected, 0);
    if clauses > GOAL_CLAUSES {
        let count = if clauses == usize::MAX { "too many".to_string() } else { clauses.to_string() };
        return Err(format!(
            "Omega would split the disjunction `{}` into {count} goals, past its bound of {GOAL_CLAUSES}; split it by hand",
            elab.display_type(cx, expected),
        ));
    }
    // A disjunct that decides, left first: assume it false (or, negated,
    // assume what it negates) and prove the other.
    for (side, on_left) in [(&left, true), (&right, false)] {
        let shape = goal_connective(elab, cx, side);
        if let Some(GoalConnective::Not(inner)) = &shape
            && let Some(em) = excluded_middle(elab, cx, inner, 0)?
        {
            let lemma = if on_left { "omega::not_or_of_imp" } else { "omega::or_not_of_imp" };
            return done(format!("{lemma}({em}, {bound} ⊢ omega)"), lemma, 1);
        }
        if shape.is_none()
            && let Some(em) = excluded_middle(elab, cx, side, 0)?
        {
            let lemma = if on_left { "omega::or_of_not_left" } else { "omega::or_of_not_right" };
            return done(format!("{lemma}({em}, {bound} ⊢ omega)"), lemma, 1);
        }
    }
    // Neither does: distribute a conjunction, reassociate a disjunction.
    match goal_connective(elab, cx, &left) {
        Some(GoalConnective::And(..)) => return done("omega::and_or_of(omega, omega)".into(), "omega::and_or_of", 0),
        Some(GoalConnective::Or(..)) => return done("omega::or_or_of(omega)".into(), "omega::or_or_of", 0),
        _ => {}
    }
    if let Some(GoalConnective::And(..)) = goal_connective(elab, cx, &right) {
        return done("omega::or_and_of(omega, omega)".into(), "omega::or_and_of", 0);
    }
    Err(format!(
        "Omega decides neither side of the disjunction `{}`: it reads `∨`, `∧`, `¬`, `→` and `↔` of `Int`/`Nat` relations and Bool guards",
        elab.display_type(cx, expected)
    ))
}

/// Fast syntactic check for terms that `omega` splits via case elimination
/// (`Nat::sub`, `Int::toNat`, `max`/`min`, `Nat::div`/`mod`). Used to decide
/// whether an equality goal should refute `¬(a = b)` once (sharing all case
/// splits across both directions) instead of splitting `a <= b` and `b <= a`
/// up front via `le_antisym`.
fn has_split_op(elab: &Elaborator, tm: &Rc<Term>) -> bool {
    const OPS: [&str; 8] = [
        "nat::Nat::sub",
        "int::Int::toNat",
        "nat::Nat::max",
        "nat::Nat::min",
        "int::Int::max",
        "int::Int::min",
        "nat::Nat::div",
        "nat::Nat::mod",
    ];
    if let Term::Succ(inner) = &**tm {
        return has_split_op(elab, inner);
    }
    if OPS.iter().any(|op| named_args(elab, tm, op).is_some()) {
        return true;
    }
    let (head, args) = app_spine(tm);
    if !matches!(head, Term::Lam { .. }) {
        for arg in args {
            if has_split_op(elab, arg) {
                return true;
            }
        }
    }
    false
}

pub(crate) fn reconstruct(
    elab: &Elaborator,
    cx: &Cx,
    expected: &Type,
    allow_disequality_split: bool,
    allow_connective_split: bool,
    allow_cutsat: bool,
) -> Result<Certificate, String> {
    let decoded_expected = crate::inductive::decoded(expected);
    if elab
        .display_tag_of(expected)
        .is_some_and(|tag| tag.name == "And")
    {
        let source = "logic::And(left := omega, right := omega)".to_string();
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("logic::And", 0),
        });
    }
    if let Some((divisor, dividend)) = int_divides_args(elab, expected) {
        let divisor = int_term_source(elab, cx, divisor)?;
        let dividend = int_term_source(elab, cx, dividend)?;
        let remainder = format!("int::Int::mod({dividend}, {divisor})");
        let source = format!(
            "int::Int::le_antisym({}, int::OfNat(0), omega, omega)",
            remainder
        );
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("int::Int::le_antisym", 0),
        });
    }
    if let Some((divisor, dividend)) = nat_divides_args(elab, expected) {
        let divisor = nat_term_source(elab, cx, divisor)?;
        let dividend = nat_term_source(elab, cx, dividend)?;
        let remainder = format!("nat::Nat::mod({dividend}, {divisor})");
        let source = format!("nat::Nat::le_antisym({}, 0, omega, omega)", remainder);
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("nat::Nat::le_antisym", 0),
        });
    }
    if let Some((left_tm, right_tm)) =
        equality_args(elab, cx, expected).or_else(|| equality_args(elab, cx, &decoded_expected))
    {
        if (has_split_op(elab, left_tm) || has_split_op(elab, right_tm))
            && elab.key_of("logic::or_resolve").is_some()
            && elab.key_of("omega::int_eq_em").is_some()
        {
            let left = int_term_source(elab, cx, left_tm)?;
            let right = int_term_source(elab, cx, right_tm)?;
            let source = format!(
                "logic::or_resolve(omega::int_eq_em({}, {}), __omega_negated_goal ⊢ omega)",
                left, right,
            );
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::Expr(parse_generated_expr(&source)?),
                source,
                report: wrapper_report("omega::int_eq_em", 0),
            });
        }
        if elab.emits_at_forms() && elab.key_of("int::Int::le_antisym").is_some() && elab.key_of("int::Int::Le").is_some() {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::IntEq {
                    left: Rc::clone(left_tm),
                    right: Rc::clone(right_tm),
                }),
                source: String::new(),
                report: wrapper_report("int::Int::le_antisym", 0),
            });
        }
        let left = int_term_source(elab, cx, left_tm)?;
        let right = int_term_source(elab, cx, right_tm)?;
        let source = format!("int::Int::le_antisym({}, {}, omega, omega)", left, right);
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("int::Int::le_antisym", 0),
        });
    }
    if let Some((left_tm, right_tm)) = nat_equality_args(elab, cx, expected)
        .or_else(|| nat_equality_args(elab, cx, &decoded_expected))
    {
        if (has_split_op(elab, left_tm) || has_split_op(elab, right_tm))
            && elab.key_of("logic::or_resolve").is_some()
            && elab.key_of("omega::nat_eq_em").is_some()
        {
            let left = nat_term_source(elab, cx, left_tm)?;
            let right = nat_term_source(elab, cx, right_tm)?;
            let source = format!(
                "logic::or_resolve(omega::nat_eq_em({}, {}), __omega_negated_goal ⊢ omega)",
                left, right,
            );
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::Expr(parse_generated_expr(&source)?),
                source,
                report: wrapper_report("omega::nat_eq_em", 0),
            });
        }
        if elab.emits_at_forms() && elab.key_of("nat::Nat::le_antisym").is_some() && elab.key_of("nat::Nat::Le").is_some() {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::NatEq {
                    left: Rc::clone(left_tm),
                    right: Rc::clone(right_tm),
                }),
                source: String::new(),
                report: wrapper_report("nat::Nat::le_antisym", 0),
            });
        }
        let left = nat_term_source(elab, cx, left_tm)?;
        let right = nat_term_source(elab, cx, right_tm)?;
        let source = format!("nat::Nat::le_antisym({}, {}, omega, omega)", left, right);
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("nat::Nat::le_antisym", 0),
        });
    }
    if let Some((left_tm, right_tm)) = strict_relation_args(elab, expected) {
        if elab.emits_at_forms() && elab.key_of("int::Int::lt_of_not_le").is_some() && elab.key_of("int::Int::Le").is_some() {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::IntLt {
                    left: Rc::clone(left_tm),
                    right: Rc::clone(right_tm),
                }),
                source: String::new(),
                report: wrapper_report("int::Int::lt_of_not_le", 0),
            });
        }
        let left = int_term_source(elab, cx, left_tm)?;
        let right = int_term_source(elab, cx, right_tm)?;
        let source = format!(
            "int::Int::lt_of_not_le({}, {}, (__omega_negated_goal: int::Int::Le({}, {})) ⊢ omega)",
            left, right, right, left,
        );
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("int::Int::lt_of_not_le", 0),
        });
    }
    if let Some((left_tm, right_tm)) = relation_args(elab, expected) {
        if elab.emits_at_forms()
            && elab.key_of("int::Int::le_of_not_lt").is_some()
            && elab.key_of("int::Int::Le").is_some()
            && elab.key_of("int::Int::add").is_some()
            && crate::omega_term::OmegaTemplates::get(elab).is_some()
        {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::IntLe {
                    left: Rc::clone(left_tm),
                    right: Rc::clone(right_tm),
                }),
                source: String::new(),
                report: wrapper_report("int::Int::le_of_not_lt", 0),
            });
        }
        let left = int_term_source(elab, cx, left_tm)?;
        let right = int_term_source(elab, cx, right_tm)?;
        let source = format!(
            "int::Int::le_of_not_lt({}, {}, (__omega_negated_goal: int::Int::Le(int::Int::add({}, int::OfNat(1)), {})) ⊢ omega)",
            right, left, right, left,
        );
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("int::Int::le_of_not_lt", 0),
        });
    }
    if let Some((left_tm, right_tm)) = nat_strict_relation_args(elab, expected) {
        if elab.emits_at_forms()
            && elab.key_of("omega::nat_lt_of_not_not_lt").is_some()
            && elab.key_of("nat::Nat::Lt").is_some()
        {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::NatLt {
                    left: Rc::clone(left_tm),
                    right: Rc::clone(right_tm),
                }),
                source: String::new(),
                report: wrapper_report("omega::nat_lt_of_not_not_lt", 0),
            });
        }
        let left = nat_term_source(elab, cx, left_tm)?;
        let right = nat_term_source(elab, cx, right_tm)?;
        let source = format!(
            "omega::nat_lt_of_not_not_lt({}, {}, (__omega_negated_goal: logic::Not(nat::Nat::Lt({}, {}))) ⊢ omega)",
            left, right, left, right,
        );
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("omega::nat_lt_of_not_not_lt", 0),
        });
    }
    if let Some((left_tm, right_tm)) = nat_relation_args(elab, expected) {
        if elab.emits_at_forms()
            && elab.key_of("omega::nat_le_of_not_not_le").is_some()
            && elab.key_of("nat::Nat::Le").is_some()
        {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::NatLe {
                    left: Rc::clone(left_tm),
                    right: Rc::clone(right_tm),
                }),
                source: String::new(),
                report: wrapper_report("omega::nat_le_of_not_not_le", 0),
            });
        }
        let left = nat_term_source(elab, cx, left_tm)?;
        let right = nat_term_source(elab, cx, right_tm)?;
        let source = format!(
            "omega::nat_le_of_not_not_le({}, {}, (__omega_negated_goal: logic::Not(nat::Nat::Le({}, {}))) ⊢ omega)",
            left, right, left, right,
        );
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("omega::nat_le_of_not_not_le", 0),
        });
    }
    // A negated relation (`¬(a <= b)`, `a ≠ b`): assume it and refute the
    // assumption, which the recursive invocation reads as a context fact.
    if let Some(domain) = negated_domain(elab, cx, expected)
        && (reads_as_relation(elab, cx, &domain) || is_true_arg(elab, &domain).is_some())
    {
        if elab.emits_at_forms() {
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::DirectGoal(DirectGoalStep::Negated { dom: domain }),
                source: String::new(),
                report: wrapper_report("λ", 0),
            });
        }
        let source = "λ __omega_assumed => omega".to_string();
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::Expr(parse_generated_expr(&source)?),
            source,
            report: wrapper_report("λ", 0),
        });
    }
    // A propositional combination of what the lines above read: `∨`, `↔`,
    // `→`, and `¬` of a connective (docs/tactics/omega-measure-reduction-design.md §29).
    if let Some(certificate) = goal_connective_step(elab, cx, expected)? {
        return Ok(certificate);
    }
    // `True`, which a disjunct or a conjunct of one may be.
    let expected_is_empty = matches!(expected, Type::Empty { .. })
        || matches!(expected, Type::El { tm, .. } if matches!(&**tm, Term::TmEmpty { .. }));
    let expected_is_unit = matches!(expected, Type::Unit { .. })
        || matches!(expected, Type::El { tm, .. } if matches!(&**tm, Term::TmUnit { .. }));
    if expected_is_unit || (!expected_is_empty && elab.display_type(cx, expected) == "True") {
        return Ok(Certificate {
            atoms: None,
            guards: None,
            body: CertBody::DirectGoal(DirectGoalStep::Trivial),
            source: String::new(),
            report: wrapper_report("trivial", 0),
        });
    }
    if !expected_is_empty && elab.display_type(cx, expected) != "False" {
        // A goal a definition unfolds to (`counts_advance([c], next, s)` is
        // `c(next) <= Succ(c(s))`, and `counts_advance(Nil, …)` is `True`):
        // unfold its head step by step until it is a goal this frontend
        // reads, stopping there rather than at weak head normal form, which
        // would unfold `Le` itself into its recursor. `True` closes outright.
        if let Type::El { level, tm } = expected {
            let oracle = elab.goal_oracle();
            for reduct in oracle.unfold(&cx.gamma, tm, Unfold::Proposition) {
                if matches!(&reduct, Term::TmUnit { .. }) {
                    let source = "trivial".to_string();
                    return Ok(Certificate {
                        atoms: None,
                        guards: None,
                        body: CertBody::Expr(parse_generated_expr(&source)?),
                        source,
                        report: wrapper_report("trivial", 0),
                    });
                }
                let unfolded = Type::El { level: level.clone(), tm: Rc::new(reduct) };
                let reads = elab.display_tag_of(&unfolded).is_some_and(|tag| tag.name == "And")
                    || goal_connective(elab, cx, &unfolded).is_some()
                    || reads_as_relation(elab, cx, &unfolded)
                    || elab.display_type(cx, &unfolded) == "False";
                if reads {
                    // The definition's arguments arrive as passed: a count
                    // `λ s => s.lines` applied, a projection of a pair. An
                    // equation is decoded first, so its sides are simplified.
                    let unfolded = crate::inductive::decoded(&unfolded);
                    let unfolded = crate::goal_combinators::simplify_goal(elab, cx, &unfolded);
                    return reconstruct(elab, cx, &unfolded, allow_disequality_split, allow_connective_split, allow_cutsat);
                }
            }
        }
        // A guard goal that does not compute to a verdict: assume its
        // negation, which a guard round reads as a fact.
        if is_true_arg(elab, expected).is_some() && elab.key_of("omega::guard_goal").is_some() {
            let source = "omega::guard_goal(__omega_negated_goal ⊢ omega)".to_string();
            return Ok(Certificate {
                atoms: None,
                guards: None,
                body: CertBody::Expr(parse_generated_expr(&source)?),
                source,
                report: wrapper_report("omega::guard_goal", 0),
            });
        }
        return Err(format!(
            "Omega currently expects `False` or an affine `Int`/`Nat` relation goal, got `{}`",
            elab.display_type(cx, expected)
        ));
    }

    let prev_eval = EVAL_LARGE_POWERS.with(|c| c.replace(false));
    let prev_saw = SAW_LARGE_POWER.with(|c| c.replace(false));
    let first = reconstruct_false(
        elab,
        cx,
        allow_disequality_split,
        allow_connective_split,
        allow_cutsat,
    );
    let saw_large = SAW_LARGE_POWER.with(|c| c.get());
    let res = match first {
        Ok(cert) => Ok(cert),
        Err(ref e) if e == crate::omega_term::OMEGA_ATOMS_RESTART => first,
        Err(_) if saw_large && !prev_eval => {
            EVAL_LARGE_POWERS.with(|c| c.set(true));
            reconstruct_false(
                elab,
                cx,
                allow_disequality_split,
                allow_connective_split,
                allow_cutsat,
            )
        }
        Err(e) => Err(e),
    };
    EVAL_LARGE_POWERS.with(|c| c.set(prev_eval));
    SAW_LARGE_POWER.with(|c| c.set(prev_saw || saw_large));
    res
}

fn reconstruct_false(
    elab: &Elaborator,
    cx: &Cx,
    allow_disequality_split: bool,
    allow_connective_split: bool,
    allow_cutsat: bool,
) -> Result<Certificate, String> {
    take_stopped();
    let all_facts = timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || {
        local_fact_entries_with(elab, cx, false)
    });
    let flags = (allow_disequality_split, allow_connective_split, allow_cutsat);
    // Never fire disequality/connective splits during partial relevance layers:
    // splitting an unrelated `Or` / `¬(A ∧ B)` before widening to all facts
    // explodes the proof tree and wastes whole solver rounds.
    let layer_flags = (false, false, allow_cutsat);
    for pre_keep in syntactic_pre_layers(elab, &all_facts) {
        let Ok(Some(pre_collected)) = timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || {
            collect_ordinary(elab, cx, &all_facts, Some(&pre_keep))
        }) else {
            continue;
        };
        let Ok(pre_system) = timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || {
            prepare_collected(pre_collected)
        }) else {
            continue;
        };
        match refute_prepared(elab, cx, &all_facts, layer_flags, pre_system, false) {
            Ok(certificate) => return Ok(certificate),
            Err(e) if e == crate::omega_term::OMEGA_ATOMS_RESTART => return Err(e),
            Err(_) => {}
        }
    }
    let ordinary = timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || {
        collect_ordinary(elab, cx, &all_facts, None)
    })?;
    let skipped = ordinary.as_ref().map(|all| all.skipped.clone()).unwrap_or_default();
    let system = if let Some(all) = ordinary {
        // The facts nearest the goal first, widening; every fact only if no
        // layer refutes it (see `relevant_layers`). Only the last attempt
        // records a failure: it is the one that answers.
        for keep in relevant_layers(&all) {
            let Some(relevant) = timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || {
                subset_collected(&all, &keep)
            })
            else {
                continue;
            };
            let sub_system = timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || {
                prepare_collected(relevant)
            })?;
            match refute_prepared(elab, cx, &all_facts, layer_flags, sub_system, false) {
                Ok(certificate) => return Ok(certificate),
                Err(e) if e == crate::omega_term::OMEGA_ATOMS_RESTART => return Err(e),
                Err(_) => {}
            }
        }
        timed(|p| &mut p.reflect_ns, crate::stats::Timer::OmegaReflect, || prepare_collected(all))?
    } else {
            let mut explicit = Vec::new();
            for fact in &all_facts {
                if let Ok(Some(fact)) = reflect_assumption(elab, cx, fact) {
                    explicit.push(fact);
                }
            }
            let Some(first) = explicit.first() else {
                if let Some(certificate) = split_bool_guards(elab, cx, &all_facts)? {
                    return Ok(certificate);
                }
                if allow_disequality_split && let Some(certificate) = split_disequality(elab, cx, &all_facts, false)? {
                    return Ok(certificate);
                }
                if allow_connective_split && let Some(certificate) = split_connective(elab, cx, &all_facts)? {
                    return Ok(certificate);
                }
                let locals = all_facts
                    .iter()
                    .map(|fact| format!("{}: {}", fact.name, elab.display_type(cx, &fact.ty)))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(format!(
                    "Omega found no integer constraints among [{locals}]"
                ));
            };
            if explicit.iter().any(|fact| *fact.atoms != *first.atoms) {
                return Err(
                    "Omega's explicit certificate frontend requires one shared atom row".into(),
                );
            }
            let explicit_atoms = (Rc::clone(&first.atoms), first.atoms_source.clone());
            let atom_count = explicit
                .iter()
                .map(|fact| fact.coeffs.as_slice().len())
                .max()
                .unwrap_or(0);
            let assumptions = explicit
                .into_iter()
                .map(|fact| PreparedAssumption::ExplicitDot {
                    name: fact.name,
                    proof_term: fact.term,
                    row_term: fact.coeffs_term,
                    row_source: fact.coeffs_source,
                    coeffs: fact.coeffs,
                    interval: fact.interval,
                })
                .collect();
            PreparedSystem {
                assumptions,
                disequalities: Vec::new(),
                atoms: None,
                explicit_atoms: Some(explicit_atoms),
                atom_count,
            }
        };
    let stops = take_stopped();
    refute_prepared(elab, cx, &all_facts, flags, system, true).map_err(|error| {
        if error == crate::omega_term::OMEGA_ATOMS_RESTART {
            return error;
        }
        let error = if skipped.is_empty() { error } else {
            format!("{error}; skipped unspellable facts [{}]", skipped.join(", "))
        };
        if stops.is_empty() { error } else {
            format!("{error}; left as atoms by a bound [{}]", stops.join(", "))
        }
    })
}

fn parent_term<'a>(
    proofs: &'a [Option<BoundTermProof>],
    id: DerivationId,
) -> Result<&'a BoundTermProof, String> {
    proofs
        .get(id)
        .and_then(Option::as_ref)
        .ok_or_else(|| format!("Omega derivation {id} was referenced before reconstruction"))
}

/// Emit a direct kernel [`Term`] certificate for an Omega contradiction without
/// text rendering, reparsing, or surface re-elaboration.
fn emit_direct_term(
    elab: &Elaborator,
    cx: &Cx,
    system: &PreparedSystem,
    problem: &Problem,
    derivation: DerivationId,
    reachable_derivations: &[DerivationId],
    stats: crate::omega::Stats,
) -> Result<Option<Certificate>, String> {
    let Some(mut b) = crate::omega_term::OmegaTermBuilder::new(elab) else {
        return Ok(None);
    };
    let render_started = std::time::Instant::now();
    let (atoms_tm, atom_int_terms) = if let Some(atoms) = &system.atoms {
        let int_terms: Vec<Rc<Term>> = atoms
            .iter()
            .map(|a| {
                if a.is_nat {
                    b.of_nat(&a.term)
                } else {
                    Rc::clone(&a.term)
                }
            })
            .collect();
        let list_tm = b.int_list(&int_terms);
        let slot_tm = b.allocate_atoms_slot(cx, list_tm)?;
        (slot_tm, int_terms)
    } else if let Some((atoms_tm, _)) = &system.explicit_atoms {
        (Rc::clone(atoms_tm), Vec::new())
    } else {
        return Ok(None);
    };

    let atom_count = system.atom_count;
    let mut proofs: Vec<Option<BoundTermProof>> = vec![None; problem.dag.nodes().len()];
    for &id in reachable_derivations {
        let raw_fact = problem.replay(id).map_err(|failure| failure.to_string())?;
        let fact = problem
            .project_fact(&raw_fact)
            .map_err(|failure| failure.to_string())?;
        let mut proof = match problem.dag.nodes()[id] {
            Derivation::Assumption { index } => {
                let assumption = system
                    .assumptions
                    .get(index)
                    .ok_or_else(|| format!("Omega assumption {index} was not reflected"))?;
                materialize_assumption_term(&mut b, assumption, &atoms_tm, &atom_int_terms)?
            }
            Derivation::Positivize { parent: source } => {
                let src = parent_term(&proofs, source)?;
                let src_row = Rc::clone(&src.row);
                let src_iv = src.interval;
                let src_lower = src.lower.clone();
                let src_upper = src.upper.clone();
                let neg1 = b.int_lit(-1);
                let row = b.call("omega::scale", &[neg1, Rc::clone(&src_row)])?;
                let (lower, upper) = match (src_iv.lower, src_iv.upper) {
                    (None, Some(bound)) => {
                        let b_tm = b.int_lit(bound);
                        let u = src_upper.ok_or("Omega positivization lost its upper proof")?;
                        let l = b.call(
                            "omega::upper_to_negated_lower",
                            &[src_row, Rc::clone(&atoms_tm), b_tm, u],
                        )?;
                        (Some(l), None)
                    }
                    (Some(bound), None) => {
                        let b_tm = b.int_lit(bound);
                        let l = src_lower.ok_or("Omega positivization lost its lower proof")?;
                        let u = b.call(
                            "omega::lower_to_negated_upper",
                            &[src_row, Rc::clone(&atoms_tm), b_tm, l],
                        )?;
                        (None, Some(u))
                    }
                    (Some(lo), Some(hi)) => {
                        let hi_tm = b.int_lit(hi);
                        let lo_tm = b.int_lit(lo);
                        let u_p = src_upper.ok_or("Omega positivization lost its upper proof")?;
                        let l_p = src_lower.ok_or("Omega positivization lost its lower proof")?;
                        let new_l = b.call(
                            "omega::upper_to_negated_lower",
                            &[Rc::clone(&src_row), Rc::clone(&atoms_tm), hi_tm, u_p],
                        )?;
                        let new_u = b.call(
                            "omega::lower_to_negated_upper",
                            &[src_row, Rc::clone(&atoms_tm), lo_tm, l_p],
                        )?;
                        (Some(new_l), Some(new_u))
                    }
                    (None, None) => return Err("Omega cannot positivize an unbounded row".into()),
                };
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower,
                    upper,
                    exact: None,
                }
            }
            Derivation::DivideGcd {
                parent: source,
                divisor,
            } => {
                let src = parent_term(&proofs, source)?;
                let src_row = Rc::clone(&src.row);
                let src_iv = src.interval;
                let src_lower = src.lower.clone();
                let src_upper = src.upper.clone();
                let row = b.coeffs_list(&fact.coeffs, atom_count);
                let div_nat = b.nat_lit(divisor);
                let div_int = b.int_lit(divisor);
                let nonneg = b.call("int::Int::zero_le_ofNat", &[div_nat])?;
                let decomp = b.list_refl(&src_row);
                let lower = match (src_iv.lower, fact.interval.lower) {
                    (Some(original), Some(rounded)) => {
                        let before = rounded
                            .checked_sub(1)
                            .ok_or("Omega GCD lower predecessor overflowed")?;
                        let threshold = divisor
                            .checked_mul(before)
                            .ok_or("Omega GCD lower threshold overflowed")?;
                        let orig_tm = b.int_lit(original);
                        let rnd_tm = b.int_lit(rounded);
                        let thr_pf = b.literal_lt_proof(threshold, original)?;
                        let bound = src_lower.ok_or("Omega GCD division lost its lower proof")?;
                        Some(b.call(
                            "omega::divide_lower",
                            &[
                                Rc::clone(&src_row),
                                Rc::clone(&row),
                                Rc::clone(&atoms_tm),
                                Rc::clone(&div_int),
                                orig_tm,
                                rnd_tm,
                                Rc::clone(&decomp),
                                Rc::clone(&nonneg),
                                thr_pf,
                                bound,
                            ],
                        )?)
                    }
                    (None, None) => None,
                    _ => return Err("Omega GCD division changed lower-bound presence".into()),
                };
                let upper = match (src_iv.upper, fact.interval.upper) {
                    (Some(original), Some(rounded)) => {
                        let after = rounded
                            .checked_add(1)
                            .ok_or("Omega GCD upper successor overflowed")?;
                        let threshold = divisor
                            .checked_mul(after)
                            .ok_or("Omega GCD upper threshold overflowed")?;
                        let orig_tm = b.int_lit(original);
                        let rnd_tm = b.int_lit(rounded);
                        let thr_pf = b.literal_lt_proof(original, threshold)?;
                        let bound = src_upper.ok_or("Omega GCD division lost its upper proof")?;
                        Some(b.call(
                            "omega::divide_upper",
                            &[
                                src_row,
                                Rc::clone(&row),
                                Rc::clone(&atoms_tm),
                                div_int,
                                orig_tm,
                                rnd_tm,
                                decomp,
                                nonneg,
                                thr_pf,
                                bound,
                            ],
                        )?)
                    }
                    (None, None) => None,
                    _ => return Err("Omega GCD division changed upper-bound presence".into()),
                };
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower,
                    upper,
                    exact: None,
                }
            }
            Derivation::Balanced { parent: source, .. } => {
                let source_proof = parent_term(&proofs, source)?;
                let source_fact = problem
                    .replay(source)
                    .and_then(|fact| problem.project_fact(&fact))
                    .map_err(|failure| failure.to_string())?;
                if source_fact.coeffs != fact.coeffs || source_fact.interval != fact.interval {
                    return Err(format!(
                        "Omega balanced projection did not erase to its parent: {:?} {:?} versus {:?} {:?}",
                        source_fact.coeffs, source_fact.interval, fact.coeffs, fact.interval,
                    ));
                }
                source_proof.clone()
            }
            Derivation::Intersect { left, right } => {
                let l = parent_term(&proofs, left)?;
                let r = parent_term(&proofs, right)?;
                let lower = match fact.interval.lower {
                    Some(bound) if l.interval.lower == Some(bound) => l.lower.clone(),
                    Some(bound) if r.interval.lower == Some(bound) => r.lower.clone(),
                    Some(bound) => return Err(format!("Omega could not source lower bound {bound}")),
                    None => None,
                };
                let upper = match fact.interval.upper {
                    Some(bound) if l.interval.upper == Some(bound) => l.upper.clone(),
                    Some(bound) if r.interval.upper == Some(bound) => r.upper.clone(),
                    Some(bound) => return Err(format!("Omega could not source upper bound {bound}")),
                    None => None,
                };
                BoundTermProof {
                    row: Rc::clone(&l.row),
                    interval: fact.interval,
                    lower,
                    upper,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if fact.interval.is_exact() => {
                let l = parent_term(&proofs, left)?;
                let r = parent_term(&proofs, right)?;
                let l_row = Rc::clone(&l.row);
                let r_row = Rc::clone(&r.row);
                let left_value = l
                    .interval
                    .lower
                    .filter(|v| l.interval.upper == Some(*v))
                    .ok_or("Omega exact combination has a non-exact left parent")?;
                let right_value = r
                    .interval
                    .lower
                    .filter(|v| r.interval.upper == Some(*v))
                    .ok_or("Omega exact combination has a non-exact right parent")?;
                let value = fact
                    .interval
                    .lower
                    .ok_or("Omega exact combination lost its value")?;
                let left_eq = l
                    .exact
                    .clone()
                    .ok_or("Omega exact combination lost its left equality proof")?;
                let right_eq = r
                    .exact
                    .clone()
                    .ok_or("Omega exact combination lost its right equality proof")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let row = b.call(
                    "omega::combo",
                    &[Rc::clone(&ls_tm), Rc::clone(&l_row), Rc::clone(&rs_tm), Rc::clone(&r_row)],
                )?;
                let lv_tm = b.int_lit(left_value);
                let rv_tm = b.int_lit(right_value);
                let exact_tm = b.call(
                    "omega::exact_combo",
                    &[ls_tm, rs_tm, l_row, r_row, Rc::clone(&atoms_tm), lv_tm, rv_tm, left_eq, right_eq],
                )?;
                let val_tm = b.int_lit(value);
                let lower_tm = b.call(
                    "omega::lower_of_eq",
                    &[Rc::clone(&row), Rc::clone(&atoms_tm), Rc::clone(&val_tm), Rc::clone(&exact_tm)],
                )?;
                let upper_tm = b.call(
                    "omega::upper_of_eq",
                    &[Rc::clone(&row), Rc::clone(&atoms_tm), val_tm, Rc::clone(&exact_tm)],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: Some(upper_tm),
                    exact: Some(exact_tm),
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0
                && right_scale < 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let ll = l.interval.lower.ok_or("Omega two-sided combination lost its left lower value")?;
                let lu = l.interval.upper.ok_or("Omega two-sided combination lost its left upper value")?;
                let rl = r.interval.lower.ok_or("Omega two-sided combination lost its right lower value")?;
                let ru = r.interval.upper.ok_or("Omega two-sided combination lost its right upper value")?;
                let mag = right_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let mag_tm = b.int_lit(mag);
                let row = b.call("omega::combo", &[Rc::clone(&ls_tm), Rc::clone(&l.row), rs_tm, Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(left_scale)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(mag)])?;
                let lower_tm = b.call(
                    "omega::lower_upper_combo",
                    &[
                        Rc::clone(&ls_tm), Rc::clone(&mag_tm),
                        Rc::clone(&l.row), Rc::clone(&r.row),
                        Rc::clone(&atoms_tm), b.int_lit(ll), b.int_lit(ru),
                        Rc::clone(&ha), Rc::clone(&hb),
                        l.lower.ok_or("Omega two-sided combination lost its left lower proof")?,
                        r.upper.ok_or("Omega two-sided combination lost its right upper proof")?,
                    ],
                )?;
                let upper_tm = b.call(
                    "omega::lower_upper_upper_combo",
                    &[
                        ls_tm, mag_tm,
                        l.row, r.row,
                        Rc::clone(&atoms_tm), b.int_lit(rl), b.int_lit(lu),
                        ha, hb,
                        l.upper.ok_or("Omega two-sided combination lost its left upper proof")?,
                        r.lower.ok_or("Omega two-sided combination lost its right lower proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0
                && right_scale > 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let ll = l.interval.lower.ok_or("Omega two-sided combination lost its left lower value")?;
                let lu = l.interval.upper.ok_or("Omega two-sided combination lost its left upper value")?;
                let rl = r.interval.lower.ok_or("Omega two-sided combination lost its right lower value")?;
                let ru = r.interval.upper.ok_or("Omega two-sided combination lost its right upper value")?;
                let mag = left_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let mag_tm = b.int_lit(mag);
                let row = b.call("omega::combo", &[ls_tm, Rc::clone(&l.row), Rc::clone(&rs_tm), Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(mag)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(right_scale)])?;
                let lower_tm = b.call(
                    "omega::upper_lower_lower_combo",
                    &[
                        Rc::clone(&mag_tm), Rc::clone(&rs_tm),
                        Rc::clone(&l.row), Rc::clone(&r.row),
                        Rc::clone(&atoms_tm), b.int_lit(rl), b.int_lit(lu),
                        Rc::clone(&ha), Rc::clone(&hb),
                        l.upper.ok_or("Omega two-sided combination lost its left upper proof")?,
                        r.lower.ok_or("Omega two-sided combination lost its right lower proof")?,
                    ],
                )?;
                let upper_tm = b.call(
                    "omega::upper_lower_combo",
                    &[
                        mag_tm, rs_tm,
                        l.row, r.row,
                        Rc::clone(&atoms_tm), b.int_lit(ll), b.int_lit(ru),
                        ha, hb,
                        l.lower.ok_or("Omega two-sided combination lost its left lower proof")?,
                        r.upper.ok_or("Omega two-sided combination lost its right upper proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0 && right_scale < 0 && fact.interval.upper.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let lv = l.interval.lower.ok_or("Omega combination has no lower value")?;
                let uv = r.interval.upper.ok_or("Omega combination has no upper value")?;
                let mag = right_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let mag_tm = b.int_lit(mag);
                let row = b.call("omega::combo", &[Rc::clone(&ls_tm), Rc::clone(&l.row), rs_tm, Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(left_scale)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(mag)])?;
                let lower_tm = b.call(
                    "omega::lower_upper_combo",
                    &[
                        ls_tm, mag_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(lv), b.int_lit(uv), ha, hb,
                        l.lower.ok_or("Omega combination is missing its lower proof")?,
                        r.upper.ok_or("Omega combination is missing its upper proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale > 0 && fact.interval.upper.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let uv = l.interval.upper.ok_or("Omega equality combination has no upper value")?;
                let lv = r.interval.lower.ok_or("Omega equality combination has no lower value")?;
                let mag = left_scale.checked_neg().ok_or("Omega equality combination scale overflowed")?;
                let rs_tm = b.int_lit(right_scale);
                let ls_tm = b.int_lit(left_scale);
                let mag_tm = b.int_lit(mag);
                let row = b.call("omega::combo", &[Rc::clone(&rs_tm), Rc::clone(&r.row), ls_tm, Rc::clone(&l.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(right_scale)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(mag)])?;
                let lower_tm = b.call(
                    "omega::lower_upper_combo",
                    &[
                        rs_tm, mag_tm, r.row, l.row, Rc::clone(&atoms_tm),
                        b.int_lit(lv), b.int_lit(uv), ha, hb,
                        r.lower.ok_or("Omega equality combination is missing its lower proof")?,
                        l.upper.ok_or("Omega equality combination is missing its upper proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale > 0 && fact.interval.lower.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let lv = l.interval.lower.ok_or("Omega upper equality combination has no lower value")?;
                let uv = r.interval.upper.ok_or("Omega upper equality combination has no upper value")?;
                let mag = left_scale.checked_neg().ok_or("Omega upper equality combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let mag_tm = b.int_lit(mag);
                let row = b.call("omega::combo", &[ls_tm, Rc::clone(&l.row), Rc::clone(&rs_tm), Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(mag)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(right_scale)])?;
                let upper_tm = b.call(
                    "omega::upper_lower_combo",
                    &[
                        mag_tm, rs_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(lv), b.int_lit(uv), ha, hb,
                        l.lower.ok_or("Omega upper equality combination is missing its lower proof")?,
                        r.upper.ok_or("Omega upper equality combination is missing its upper proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: None,
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0
                && right_scale < 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let a = left_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let b_val = right_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let a_tm = b.int_lit(a);
                let b_tm = b.int_lit(b_val);
                let row = b.call("omega::combo", &[ls_tm, Rc::clone(&l.row), rs_tm, Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(a)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(b_val)])?;
                let lu = l.interval.upper.ok_or("Omega negative combination lost its left upper value")?;
                let ru = r.interval.upper.ok_or("Omega negative combination lost its right upper value")?;
                let ll = l.interval.lower.ok_or("Omega negative combination lost its left lower value")?;
                let rl = r.interval.lower.ok_or("Omega negative combination lost its right lower value")?;
                let lower_tm = b.call(
                    "omega::lower_neg_combo",
                    &[
                        Rc::clone(&a_tm), Rc::clone(&b_tm),
                        Rc::clone(&l.row), Rc::clone(&r.row),
                        Rc::clone(&atoms_tm), b.int_lit(lu), b.int_lit(ru),
                        Rc::clone(&ha), Rc::clone(&hb),
                        l.upper.ok_or("Omega negative combination lost its left upper proof")?,
                        r.upper.ok_or("Omega negative combination lost its right upper proof")?,
                    ],
                )?;
                let upper_tm = b.call(
                    "omega::upper_neg_combo",
                    &[
                        a_tm, b_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(ll), b.int_lit(rl), ha, hb,
                        l.lower.ok_or("Omega negative combination lost its left lower proof")?,
                        r.lower.ok_or("Omega negative combination lost its right lower proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale < 0 && fact.interval.upper.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let a = left_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let b_val = right_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let a_tm = b.int_lit(a);
                let b_tm = b.int_lit(b_val);
                let row = b.call("omega::combo", &[ls_tm, Rc::clone(&l.row), rs_tm, Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(a)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(b_val)])?;
                let lu = l.interval.upper.ok_or("Omega negative combination lost its left upper value")?;
                let ru = r.interval.upper.ok_or("Omega negative combination lost its right upper value")?;
                let lower_tm = b.call(
                    "omega::lower_neg_combo",
                    &[
                        a_tm, b_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(lu), b.int_lit(ru), ha, hb,
                        l.upper.ok_or("Omega negative combination lost its left upper proof")?,
                        r.upper.ok_or("Omega negative combination lost its right upper proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale < 0 && fact.interval.lower.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let a = left_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let b_val = right_scale.checked_neg().ok_or("Omega combination scale overflowed")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let a_tm = b.int_lit(a);
                let b_tm = b.int_lit(b_val);
                let row = b.call("omega::combo", &[ls_tm, Rc::clone(&l.row), rs_tm, Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(a)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(b_val)])?;
                let ll = l.interval.lower.ok_or("Omega negative combination lost its left lower value")?;
                let rl = r.interval.lower.ok_or("Omega negative combination lost its right lower value")?;
                let upper_tm = b.call(
                    "omega::upper_neg_combo",
                    &[
                        a_tm, b_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(ll), b.int_lit(rl), ha, hb,
                        l.lower.ok_or("Omega negative combination lost its left lower proof")?,
                        r.lower.ok_or("Omega negative combination lost its right lower proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: None,
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0
                && right_scale > 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let row = b.call("omega::combo", &[Rc::clone(&ls_tm), Rc::clone(&l.row), Rc::clone(&rs_tm), Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(left_scale)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(right_scale)])?;
                let ll = l.interval.lower.ok_or("Omega bounded combination lost its left endpoint")?;
                let rl = r.interval.lower.ok_or("Omega bounded combination lost its right endpoint")?;
                let lu = l.interval.upper.ok_or("Omega bounded combination lost its left endpoint")?;
                let ru = r.interval.upper.ok_or("Omega bounded combination lost its right endpoint")?;
                let lower_tm = b.call(
                    "omega::lower_combo",
                    &[
                        Rc::clone(&ls_tm), Rc::clone(&rs_tm),
                        Rc::clone(&l.row), Rc::clone(&r.row),
                        Rc::clone(&atoms_tm), b.int_lit(ll), b.int_lit(rl),
                        Rc::clone(&ha), Rc::clone(&hb),
                        l.lower.ok_or("Omega bounded combination lost its left proof")?,
                        r.lower.ok_or("Omega bounded combination lost its right proof")?,
                    ],
                )?;
                let upper_tm = b.call(
                    "omega::upper_combo",
                    &[
                        ls_tm, rs_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(lu), b.int_lit(ru), ha, hb,
                        l.upper.ok_or("Omega bounded combination lost its left proof")?,
                        r.upper.ok_or("Omega bounded combination lost its right proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0 && right_scale > 0 && fact.interval.upper.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let lv = l.interval.lower.ok_or("Omega positive combination has no left lower value")?;
                let rv = r.interval.lower.ok_or("Omega positive combination has no right lower value")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let row = b.call("omega::combo", &[Rc::clone(&ls_tm), Rc::clone(&l.row), Rc::clone(&rs_tm), Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(left_scale)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(right_scale)])?;
                let lower_tm = b.call(
                    "omega::lower_combo",
                    &[
                        ls_tm, rs_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(lv), b.int_lit(rv), ha, hb,
                        l.lower.ok_or("Omega positive combination is missing its left lower proof")?,
                        r.lower.ok_or("Omega positive combination is missing its right lower proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: Some(lower_tm),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0 && right_scale > 0 && fact.interval.lower.is_none() => {
                let l = parent_term(&proofs, left)?.clone();
                let r = parent_term(&proofs, right)?.clone();
                let lv = l.interval.upper.ok_or("Omega positive combination has no left upper value")?;
                let rv = r.interval.upper.ok_or("Omega positive combination has no right upper value")?;
                let ls_tm = b.int_lit(left_scale);
                let rs_tm = b.int_lit(right_scale);
                let row = b.call("omega::combo", &[Rc::clone(&ls_tm), Rc::clone(&l.row), Rc::clone(&rs_tm), Rc::clone(&r.row)])?;
                let ha = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(left_scale)])?;
                let hb = b.call("int::Int::zero_le_ofNat", &[b.nat_lit(right_scale)])?;
                let upper_tm = b.call(
                    "omega::upper_combo",
                    &[
                        ls_tm, rs_tm, l.row, r.row, Rc::clone(&atoms_tm),
                        b.int_lit(lv), b.int_lit(rv), ha, hb,
                        l.upper.ok_or("Omega positive combination is missing its left upper proof")?,
                        r.upper.ok_or("Omega positive combination is missing its right upper proof")?,
                    ],
                )?;
                BoundTermProof {
                    row,
                    interval: fact.interval,
                    lower: None,
                    upper: Some(upper_tm),
                    exact: None,
                }
            }
            Derivation::Constant {
                parent: source,
                impossible,
            } if impossible => {
                let src = parent_term(&proofs, source)?;
                BoundTermProof {
                    row: Rc::clone(&src.row),
                    interval: fact.interval,
                    lower: src.lower.clone(),
                    upper: src.upper.clone(),
                    exact: src.exact.clone(),
                }
            }
            ref unsupported => {
                return Err(format!(
                    "Omega proof reconstruction does not yet support derivation {unsupported:?}"
                ));
            }
        };
        if proof.interval.is_exact() && proof.exact.is_none() {
            let value = proof.interval.lower.ok_or("Omega exact proof lost its value")?;
            let val_tm = b.int_lit(value);
            let l_pf = proof.lower.clone().ok_or("Omega exact proof lost its lower bound")?;
            let u_pf = proof.upper.clone().ok_or("Omega exact proof lost its upper bound")?;
            proof.exact = Some(b.call(
                "omega::eq_of_bounds",
                &[Rc::clone(&proof.row), Rc::clone(&atoms_tm), val_tm, l_pf, u_pf],
            )?);
        }
        proofs[id] = Some(proof);
    }

    let result_tm = if let Derivation::Constant {
        parent: source_id,
        impossible: true,
    } = problem.dag.nodes()[derivation]
    {
        let constant = parent_term(&proofs, source_id)?.clone();
        let dot_zeros = b.call("omega::dot_zeros", &[Rc::clone(&atoms_tm)])?;
        if let Some(lower) = constant.interval.lower.filter(|lower| *lower > 0) {
            let l_tm = b.int_lit(lower);
            let l_pf = constant.lower.ok_or("Omega constant contradiction lost its lower proof")?;
            let pos = b.literal_lt_proof(0, lower)?;
            b.call(
                "omega::impossible_constant_lower",
                &[constant.row, atoms_tm, l_tm, l_pf, dot_zeros, pos],
            )?
        } else if let Some(upper) = constant.interval.upper.filter(|upper| *upper < 0) {
            let u_tm = b.int_lit(upper);
            let u_pf = constant.upper.ok_or("Omega constant contradiction lost its upper proof")?;
            let neg = b.literal_lt_proof(upper, 0)?;
            b.call(
                "omega::impossible_constant_upper",
                &[constant.row, atoms_tm, u_tm, u_pf, dot_zeros, neg],
            )?
        } else {
            return Err("Omega constant contradiction still contains zero".into());
        }
    } else {
        let root = parent_term(&proofs, derivation)?.clone();
        let lower = root.interval.lower.ok_or("Omega contradiction has no lower bound")?;
        let upper = root.interval.upper.ok_or("Omega contradiction has no upper bound")?;
        if upper >= lower {
            return Err("Omega contradiction did not contain crossed bounds".into());
        }
        let lower_proof = root.lower.ok_or("Omega contradiction lost its lower proof")?;
        let upper_proof = root.upper.ok_or("Omega contradiction lost its upper proof")?;
        let l_tm = b.int_lit(lower);
        let u_tm = b.int_lit(upper);
        let dot_tm = b.call("omega::dot", &[root.row, atoms_tm])?;
        let trans = b.call(
            "int::Int::le_trans",
            &[Rc::clone(&l_tm), dot_tm, Rc::clone(&u_tm), lower_proof, upper_proof],
        )?;
        let lt_pf = b.literal_lt_proof(upper, lower)?;
        b.call("int::Int::not_lt_of_ge", &[l_tm, u_tm, trans, lt_pf])?
    };

    let render_ns = render_started.elapsed().as_nanos() as u64;
    crate::stats::add(crate::stats::Timer::OmegaRender, render_ns);
    add_phase(|p| &mut p.render_ns, render_ns);
    let used_lemmas = b.used_lemmas();
    let atom_labels = system.atom_labels(elab, cx);
    Ok(Some(Certificate {
        atoms: None,
        guards: None,
        body: CertBody::Direct(result_tm),
        source: String::new(),
        report: OmegaReport {
            atoms: atom_count,
            atom_labels,
            assumptions: system.assumptions.len() + system.disequalities.len(),
            reachable_derivations: reachable_derivations.len(),
            total_derivations: problem.dag.nodes().len(),
            discarded_derivations: problem
                .dag
                .nodes()
                .len()
                .saturating_sub(reachable_derivations.len()),
            logical_splits: 0,
            stats,
            used_lemmas,
            residual: Vec::new(),
            cutsat: None,
            phases: OmegaPhases::default(),
        },
    }))
}

/// Omega's search and certificate over one prepared system, with the splits it
/// falls back to. `record_failure` is off for an attempt that has a retry
/// behind it.
fn refute_prepared(
    elab: &Elaborator,
    cx: &Cx,
    all_facts: &[LocalFact],
    (allow_disequality_split, allow_connective_split, allow_cutsat): (bool, bool, bool),
    system: PreparedSystem,
    record_failure: bool,
) -> Result<Certificate, String> {
    let atom_count = system.atom_count;

    let mut problem = Problem::new();
    for fact in &system.assumptions {
        problem
            .assume(fact.coeffs().as_slice().to_vec(), fact.interval())
            .map_err(|failure| failure.to_string())?;
    }
    let (problem, outcome) = timed(|p| &mut p.omega_search_ns, crate::stats::Timer::OmegaSearch, || problem.solve())
        .map_err(|failure| failure.to_string())?;
    let Outcome::Contradiction {
        derivation,
        reachable_derivations,
        stats,
    } = &outcome
    else {
        let Outcome::NoContradiction { residual, stats } = &outcome else {
            unreachable!()
        };
        let cut_answer = if allow_cutsat && system.atoms.is_some() {
            reconstruct_cutsat(elab, cx, &system, ATOMS)?
        } else {
            CutAnswer::Unknown
        };
        let cut_model = match &cut_answer {
            CutAnswer::Model(values) => Some(values.clone()),
            _ => None,
        };
        if let CutAnswer::Certificate(source, cut_reachable, cut_total, cut_stats) = cut_answer {
            let expr = parse_generated_expr(&source)
                .map_err(|error| format!("{error}\n  generated CutSat source: {source}"))?;
            let used_lemmas = reconstruction_lemmas(&source);
            let atoms_literal = if source.contains(ATOMS) {
                system
                    .atoms
                    .as_ref()
                    .map(|atoms| atom_list_source(elab, cx, atoms))
                    .transpose()?
            } else {
                None
            };
            let atom_labels = system.atom_labels(elab, cx);
            return Ok(Certificate {
                atoms: atoms_literal,
                guards: None,
                body: CertBody::Expr(expr),
                source,
                report: OmegaReport {
                    atoms: atom_count,
                    atom_labels,
                    assumptions: system.assumptions.len() + system.disequalities.len(),
                    reachable_derivations: 0,
                    total_derivations: problem.dag.nodes().len(),
                    discarded_derivations: problem.dag.nodes().len(),
                    logical_splits: cut_stats.splits,
                    stats: *stats,
                    used_lemmas,
                    residual: Vec::new(),
                    cutsat: Some(CutSatReport {
                        reachable_derivations: cut_reachable,
                        total_derivations: cut_total,
                        stats: cut_stats,
                    }),
                    phases: OmegaPhases::default(),
                },
            });
        }
        // Bool guards first, and only in the attempt that answers: a round
        // reads every guard at once, and the splits below read its parts
        // inside it.
        if record_failure && let Some(certificate) = split_bool_guards(elab, cx, all_facts)? {
            return Ok(certificate);
        }
        // A CutSat model already satisfies every `=`/`≠` it was given, so
        // splitting one of those would only re-find it; other disequality
        // shapes (`¬(d ∣ e)`) still split.
        if allow_disequality_split
            && let Some(certificate) = split_disequality(elab, cx, all_facts, cut_model.is_some())?
        {
            return Ok(certificate);
        }
        if allow_connective_split && let Some(certificate) = split_connective(elab, cx, all_facts)? {
            return Ok(certificate);
        }
        // Last, so a goal that closes today closes as it did; and only in the
        // attempt that answers, since its branches read every fact anyway.
        if record_failure && let Some(certificate) = split_nat_subtraction(elab, cx, all_facts)? {
            return Ok(certificate);
        }
        if record_failure && let Some(certificate) = split_int_to_nat(elab, cx, all_facts)? {
            return Ok(certificate);
        }
        if record_failure && let Some(certificate) = split_max_min(elab, cx, all_facts)? {
            return Ok(certificate);
        }
        if record_failure && let Some(certificate) = split_nat_division(elab, cx, all_facts)? {
            return Ok(certificate);
        }
        if !record_failure {
            // Intermediate relevance layer: the caller ignores this error and
            // widens to the next layer, so skip formatting every local's type.
            return Err(String::new());
        }
        let atom_labels = system.atom_labels(elab, cx);
        let reflected_debug = system
            .assumptions
            .iter()
            .chain(system.disequalities.iter())
            .map(|fact| format!("{:?} {:?}", fact.coeffs(), fact.interval()))
            .collect::<Vec<_>>()
            .join(", ");
        let local_types = all_facts
            .iter()
            .map(|fact| format!("{}: {}", fact.name, elab.display_type(cx, &fact.ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let residual = residual
            .iter()
            .map(|fact| {
                let coefficients = fact.coeffs.as_slice().to_vec();
                let lower = fact.interval.lower;
                let upper = fact.interval.upper;
                OmegaResidualConstraint {
                    rendered: render_residual(&coefficients, lower, upper, &atom_labels),
                    coefficients,
                    lower,
                    upper,
                }
            })
            .collect::<Vec<_>>();
        let residual_display = residual
            .iter()
            .map(|constraint| constraint.rendered.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let total_derivations = problem.dag.nodes().len();
        if record_failure {
            elab.record_omega_failure_report(OmegaReport {
                atoms: atom_count,
                atom_labels: atom_labels.clone(),
                assumptions: system.assumptions.len() + system.disequalities.len(),
                reachable_derivations: 0,
                total_derivations,
                discarded_derivations: total_derivations,
                logical_splits: 0,
                stats: *stats,
                used_lemmas: Vec::new(),
                residual,
                cutsat: None,
                phases: OmegaPhases::default(),
            });
        }
        let model_display = cut_model
            .map(|values| {
                let point = atom_labels
                    .iter()
                    .zip(values.iter().chain(std::iter::repeat(&0)))
                    .map(|(atom, value)| format!("{atom} = {value}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("; CutSat's integer model [{point}]")
            })
            .unwrap_or_default();
        return Err(format!(
            "Omega's real shadow found no contradiction{model_display}; atoms [{}]; residual [{residual_display}]; locals [{local_types}]; reflected [{reflected_debug}]",
            atom_labels.join(", "),
        ));
    };
    let derivation = *derivation;
    let reachable_derivations = reachable_derivations.clone();

    // Fast path: emit kernel Term directly without rendering, reparsing, or surface elaboration.
    if let Some(cert) = emit_direct_term(
        elab,
        cx,
        &system,
        &problem,
        derivation,
        &reachable_derivations,
        *stats,
    )? {
        return Ok(cert);
    }

    // Fallback (e.g. under quotation where `@` forms are disallowed): materialize source text.
    let atoms_source = match &system.explicit_atoms {
        Some((_, src)) => src.clone(),
        None => ATOMS.to_string(),
    };
    let atoms_literal = match &system.atoms {
        Some(atoms) => Some(atom_list_source(elab, cx, atoms)?),
        None => None,
    };
    let atom_labels = system.atom_labels(elab, cx);
    let mut reflected_cache: Vec<Option<InitialAssumption>> = vec![None; system.assumptions.len()];
    for &id in &reachable_derivations {
        if let Derivation::Assumption { index } = problem.dag.nodes()[id] {
            if reflected_cache.get(index).is_some_and(Option::is_none) {
                reflected_cache[index] = Some(materialize_assumption_source(
                    elab,
                    cx,
                    &system.assumptions[index],
                    &atoms_source,
                    system.atoms.as_ref(),
                )?);
            }
        }
    }
    let assumption_count = system.assumptions.len() + system.disequalities.len();

    let mut proofs: Vec<Option<BoundProof>> = vec![None; problem.dag.nodes().len()];
    let mut bindings = Vec::new();
    for &id in &reachable_derivations {
        let raw_fact = problem.replay(id).map_err(|failure| failure.to_string())?;
        let fact = problem
            .project_fact(&raw_fact)
            .map_err(|failure| failure.to_string())?;
        let mut proof = match problem.dag.nodes()[id] {
            Derivation::Assumption { index } => {
                let source = reflected_cache
                    .get(index)
                    .and_then(Option::as_ref)
                    .ok_or_else(|| format!("Omega assumption {index} was not reflected"))?;
                let (lower, upper, exact) = if let Some(equality) = &source.exact {
                    let value = fact
                        .interval
                        .lower
                        .filter(|value| fact.interval.upper == Some(*value))
                        .ok_or("Omega exact assumption lost its value")?;
                    let name = format!("__omega_exact_{id}");
                    bindings.push(format!("let {name} = {equality};"));
                    (
                        Some(format!(
                            "omega::lower_of_eq({}, {}, {}, {})",
                            source.row_source,
                            atoms_source,
                            int(value),
                            name,
                        )),
                        Some(format!(
                            "omega::upper_of_eq({}, {}, {}, {})",
                            source.row_source,
                            atoms_source,
                            int(value),
                            name,
                        )),
                        Some(name),
                    )
                } else {
                    (source.lower.clone(), source.upper.clone(), None)
                };
                BoundProof {
                    row_source: source.row_source.clone(),
                    interval: fact.interval,
                    lower,
                    upper,
                    exact,
                }
            }
            Derivation::Positivize { parent: source } => {
                let source = parent(&proofs, source)?;
                let row_source = format!("omega::scale({}, {})", int(-1), source.row_source);
                let (lower, upper) = match (source.interval.lower, source.interval.upper) {
                    (None, Some(bound)) => (
                        Some(format!(
                            "omega::upper_to_negated_lower({}, {}, {}, {})",
                            source.row_source,
                            atoms_source,
                            int(bound),
                            source
                                .upper
                                .as_ref()
                                .ok_or("Omega positivization lost its upper proof")?,
                        )),
                        None,
                    ),
                    (Some(bound), None) => (
                        None,
                        Some(format!(
                            "omega::lower_to_negated_upper({}, {}, {}, {})",
                            source.row_source,
                            atoms_source,
                            int(bound),
                            source
                                .lower
                                .as_ref()
                                .ok_or("Omega positivization lost its lower proof")?,
                        )),
                    ),
                    (Some(lower), Some(upper)) => (
                        Some(format!(
                            "omega::upper_to_negated_lower({}, {}, {}, {})",
                            source.row_source,
                            atoms_source,
                            int(upper),
                            source
                                .upper
                                .as_ref()
                                .ok_or("Omega positivization lost its upper proof")?,
                        )),
                        Some(format!(
                            "omega::lower_to_negated_upper({}, {}, {}, {})",
                            source.row_source,
                            atoms_source,
                            int(lower),
                            source
                                .lower
                                .as_ref()
                                .ok_or("Omega positivization lost its lower proof")?,
                        )),
                    ),
                    (None, None) => return Err("Omega cannot positivize an unbounded row".into()),
                };
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower,
                    upper,
                    exact: None,
                }
            }
            Derivation::DivideGcd {
                parent: source,
                divisor,
            } => {
                let source = parent(&proofs, source)?;
                let row_source = coeffs_source(&fact.coeffs, atom_count);
                let nonnegative = format!("int::Int::zero_le_ofNat({})", nat_lit(divisor));
                let lower = match (source.interval.lower, fact.interval.lower) {
                    (Some(original), Some(rounded)) => {
                        let before = rounded
                            .checked_sub(1)
                            .ok_or("Omega GCD lower predecessor overflowed")?;
                        let threshold = divisor
                            .checked_mul(before)
                            .ok_or("Omega GCD lower threshold overflowed")?;
                        Some(format!(
                            "omega::divide_lower({}, {}, {}, {}, {}, {}, refl, {}, {}, {})",
                            source.row_source,
                            row_source,
                            atoms_source,
                            int(divisor),
                            int(original),
                            int(rounded),
                            nonnegative,
                            literal_lt_proof(threshold, original)?,
                            source
                                .lower
                                .as_ref()
                                .ok_or("Omega GCD division lost its lower proof")?,
                        ))
                    }
                    (None, None) => None,
                    _ => return Err("Omega GCD division changed lower-bound presence".into()),
                };
                let upper = match (source.interval.upper, fact.interval.upper) {
                    (Some(original), Some(rounded)) => {
                        let after = rounded
                            .checked_add(1)
                            .ok_or("Omega GCD upper successor overflowed")?;
                        let threshold = divisor
                            .checked_mul(after)
                            .ok_or("Omega GCD upper threshold overflowed")?;
                        Some(format!(
                            "omega::divide_upper({}, {}, {}, {}, {}, {}, refl, {}, {}, {})",
                            source.row_source,
                            row_source,
                            atoms_source,
                            int(divisor),
                            int(original),
                            int(rounded),
                            nonnegative,
                            literal_lt_proof(original, threshold)?,
                            source
                                .upper
                                .as_ref()
                                .ok_or("Omega GCD division lost its upper proof")?,
                        ))
                    }
                    (None, None) => None,
                    _ => return Err("Omega GCD division changed upper-bound presence".into()),
                };
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower,
                    upper,
                    exact: None,
                }
            }
            Derivation::Balanced { parent: source, .. } => {
                let source_proof = parent(&proofs, source)?;
                let source_fact = problem
                    .replay(source)
                    .and_then(|fact| problem.project_fact(&fact))
                    .map_err(|failure| failure.to_string())?;
                if source_fact.coeffs != fact.coeffs || source_fact.interval != fact.interval {
                    return Err(format!(
                        "Omega balanced projection did not erase to its parent: {:?} {:?} versus {:?} {:?}",
                        source_fact.coeffs, source_fact.interval, fact.coeffs, fact.interval,
                    ));
                }
                source_proof.clone()
            }
            Derivation::Intersect { left, right } => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let lower = match fact.interval.lower {
                    Some(bound) if left.interval.lower == Some(bound) => left.lower.clone(),
                    Some(bound) if right.interval.lower == Some(bound) => right.lower.clone(),
                    Some(bound) => {
                        return Err(format!("Omega could not source lower bound {bound}"));
                    }
                    None => None,
                };
                let upper = match fact.interval.upper {
                    Some(bound) if left.interval.upper == Some(bound) => left.upper.clone(),
                    Some(bound) if right.interval.upper == Some(bound) => right.upper.clone(),
                    Some(bound) => {
                        return Err(format!("Omega could not source upper bound {bound}"));
                    }
                    None => None,
                };
                BoundProof {
                    row_source: left.row_source.clone(),
                    interval: fact.interval,
                    lower,
                    upper,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if fact.interval.is_exact() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let left_value = left
                    .interval
                    .lower
                    .filter(|value| left.interval.upper == Some(*value))
                    .ok_or("Omega exact combination has a non-exact left parent")?;
                let right_value = right
                    .interval
                    .lower
                    .filter(|value| right.interval.upper == Some(*value))
                    .ok_or("Omega exact combination has a non-exact right parent")?;
                let value = fact
                    .interval
                    .lower
                    .ok_or("Omega exact combination lost its value")?;
                let left_eq = left
                    .exact
                    .as_ref()
                    .ok_or("Omega exact combination lost its left equality proof")?;
                let right_eq = right
                    .exact
                    .as_ref()
                    .ok_or("Omega exact combination lost its right equality proof")?;
                let name = format!("__omega_exact_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let expression = format!(
                    "omega::exact_combo({}, {}, {}, {}, {}, {}, {}, {}, {})",
                    int(left_scale),
                    int(right_scale),
                    left.row_source,
                    right.row_source,
                    atoms_source,
                    int(left_value),
                    int(right_value),
                    left_eq,
                    right_eq,
                );
                bindings.push(format!("let {name} = {expression};"));
                BoundProof {
                    row_source: row_source.clone(),
                    interval: fact.interval,
                    lower: Some(format!(
                        "omega::lower_of_eq({}, {}, {}, {})",
                        row_source,
                        atoms_source,
                        int(value),
                        name,
                    )),
                    upper: Some(format!(
                        "omega::upper_of_eq({}, {}, {}, {})",
                        row_source,
                        atoms_source,
                        int(value),
                        name,
                    )),
                    exact: Some(name),
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0
                && right_scale < 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let left_lower = left
                    .interval
                    .lower
                    .ok_or("Omega two-sided combination lost its left lower value")?;
                let left_upper = left
                    .interval
                    .upper
                    .ok_or("Omega two-sided combination lost its left upper value")?;
                let right_lower = right
                    .interval
                    .lower
                    .ok_or("Omega two-sided combination lost its right lower value")?;
                let right_upper = right
                    .interval
                    .upper
                    .ok_or("Omega two-sided combination lost its right upper value")?;
                let magnitude = right_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let lower_name = format!("__omega_generated_{id}_lower");
                bindings.push(format!(
                    "let {lower_name} = omega::lower_upper_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(left_scale), int(magnitude), left.row_source, right.row_source,
                    atoms_source, int(left_lower), int(right_upper), nat_lit(left_scale), nat_lit(magnitude),
                    left.lower.as_ref().ok_or("Omega two-sided combination lost its left lower proof")?,
                    right.upper.as_ref().ok_or("Omega two-sided combination lost its right upper proof")?,
                ));
                let upper_name = format!("__omega_generated_{id}_upper");
                bindings.push(format!(
                    "let {upper_name} = omega::lower_upper_upper_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(left_scale), int(magnitude), left.row_source, right.row_source,
                    atoms_source, int(right_lower), int(left_upper), nat_lit(left_scale), nat_lit(magnitude),
                    left.upper.as_ref().ok_or("Omega two-sided combination lost its left upper proof")?,
                    right.lower.as_ref().ok_or("Omega two-sided combination lost its right lower proof")?,
                ));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(lower_name),
                    upper: Some(upper_name),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0
                && right_scale > 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let left_lower = left
                    .interval
                    .lower
                    .ok_or("Omega two-sided combination lost its left lower value")?;
                let left_upper = left
                    .interval
                    .upper
                    .ok_or("Omega two-sided combination lost its left upper value")?;
                let right_lower = right
                    .interval
                    .lower
                    .ok_or("Omega two-sided combination lost its right lower value")?;
                let right_upper = right
                    .interval
                    .upper
                    .ok_or("Omega two-sided combination lost its right upper value")?;
                let magnitude = left_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let lower_name = format!("__omega_generated_{id}_lower");
                bindings.push(format!(
                    "let {lower_name} = omega::upper_lower_lower_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(magnitude), int(right_scale), left.row_source, right.row_source,
                    atoms_source, int(right_lower), int(left_upper), nat_lit(magnitude), nat_lit(right_scale),
                    left.upper.as_ref().ok_or("Omega two-sided combination lost its left upper proof")?,
                    right.lower.as_ref().ok_or("Omega two-sided combination lost its right lower proof")?,
                ));
                let upper_name = format!("__omega_generated_{id}_upper");
                bindings.push(format!(
                    "let {upper_name} = omega::upper_lower_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(magnitude), int(right_scale), left.row_source, right.row_source,
                    atoms_source, int(left_lower), int(right_upper), nat_lit(magnitude), nat_lit(right_scale),
                    left.lower.as_ref().ok_or("Omega two-sided combination lost its left lower proof")?,
                    right.upper.as_ref().ok_or("Omega two-sided combination lost its right upper proof")?,
                ));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(lower_name),
                    upper: Some(upper_name),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0 && right_scale < 0 && fact.interval.upper.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let lower = left
                    .lower
                    .as_ref()
                    .ok_or("Omega combination is missing its lower proof")?;
                let upper = right
                    .upper
                    .as_ref()
                    .ok_or("Omega combination is missing its upper proof")?;
                let l = left
                    .interval
                    .lower
                    .ok_or("Omega combination has no lower value")?;
                let u = right
                    .interval
                    .upper
                    .ok_or("Omega combination has no upper value")?;
                let magnitude = right_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let name = format!("__omega_generated_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let expression = format!(
                    "omega::lower_upper_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {})",
                    int(left_scale),
                    int(magnitude),
                    left.row_source,
                    right.row_source,
                    atoms_source,
                    int(l),
                    int(u),
                    nat_lit(left_scale),
                    nat_lit(magnitude),
                    lower,
                    upper,
                );
                bindings.push(format!("let {name} = {expression};"));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(name),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale > 0 && fact.interval.upper.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let upper = left
                    .upper
                    .as_ref()
                    .ok_or("Omega equality combination is missing its upper proof")?;
                let lower = right
                    .lower
                    .as_ref()
                    .ok_or("Omega equality combination is missing its lower proof")?;
                let u = left
                    .interval
                    .upper
                    .ok_or("Omega equality combination has no upper value")?;
                let l = right
                    .interval
                    .lower
                    .ok_or("Omega equality combination has no lower value")?;
                let magnitude = left_scale
                    .checked_neg()
                    .ok_or("Omega equality combination scale overflowed")?;
                let name = format!("__omega_generated_{id}");
                // The certificate row is commuted so it matches the existing
                // positive-lower/negative-upper theorem. Its concrete
                // coefficients are the same row replayed by the solver.
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(right_scale),
                    right.row_source,
                    int(left_scale),
                    left.row_source,
                );
                let expression = format!(
                    "omega::lower_upper_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {})",
                    int(right_scale),
                    int(magnitude),
                    right.row_source,
                    left.row_source,
                    atoms_source,
                    int(l),
                    int(u),
                    nat_lit(right_scale),
                    nat_lit(magnitude),
                    lower,
                    upper,
                );
                bindings.push(format!("let {name} = {expression};"));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(name),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale > 0 && fact.interval.lower.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let lower = left
                    .lower
                    .as_ref()
                    .ok_or("Omega upper equality combination is missing its lower proof")?;
                let upper = right
                    .upper
                    .as_ref()
                    .ok_or("Omega upper equality combination is missing its upper proof")?;
                let l = left
                    .interval
                    .lower
                    .ok_or("Omega upper equality combination has no lower value")?;
                let u = right
                    .interval
                    .upper
                    .ok_or("Omega upper equality combination has no upper value")?;
                let magnitude = left_scale
                    .checked_neg()
                    .ok_or("Omega upper equality combination scale overflowed")?;
                let name = format!("__omega_generated_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let expression = format!(
                    "omega::upper_lower_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {})",
                    int(magnitude),
                    int(right_scale),
                    left.row_source,
                    right.row_source,
                    atoms_source,
                    int(l),
                    int(u),
                    nat_lit(magnitude),
                    nat_lit(right_scale),
                    lower,
                    upper,
                );
                bindings.push(format!("let {name} = {expression};"));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: None,
                    upper: Some(name),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0
                && right_scale < 0
                && fact.interval.lower.is_some()
                && fact.interval.upper.is_some() =>
            {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let a = left_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let b = right_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let lower_name = format!("__omega_generated_{id}_lower");
                bindings.push(format!(
                    "let {lower_name} = omega::lower_neg_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(a), int(b), left.row_source, right.row_source, atoms_source,
                    int(left.interval.upper.ok_or("Omega negative combination lost its left upper value")?),
                    int(right.interval.upper.ok_or("Omega negative combination lost its right upper value")?),
                    nat_lit(a), nat_lit(b),
                    left.upper.as_ref().ok_or("Omega negative combination lost its left upper proof")?,
                    right.upper.as_ref().ok_or("Omega negative combination lost its right upper proof")?,
                ));
                let upper_name = format!("__omega_generated_{id}_upper");
                bindings.push(format!(
                    "let {upper_name} = omega::upper_neg_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(a), int(b), left.row_source, right.row_source, atoms_source,
                    int(left.interval.lower.ok_or("Omega negative combination lost its left lower value")?),
                    int(right.interval.lower.ok_or("Omega negative combination lost its right lower value")?),
                    nat_lit(a), nat_lit(b),
                    left.lower.as_ref().ok_or("Omega negative combination lost its left lower proof")?,
                    right.lower.as_ref().ok_or("Omega negative combination lost its right lower proof")?,
                ));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(lower_name),
                    upper: Some(upper_name),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale < 0 && fact.interval.upper.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let a = left_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let b = right_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let name = format!("__omega_generated_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                bindings.push(format!(
                    "let {name} = omega::lower_neg_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(a), int(b), left.row_source, right.row_source, atoms_source,
                    int(left.interval.upper.ok_or("Omega negative combination lost its left upper value")?),
                    int(right.interval.upper.ok_or("Omega negative combination lost its right upper value")?),
                    nat_lit(a), nat_lit(b),
                    left.upper.as_ref().ok_or("Omega negative combination lost its left upper proof")?,
                    right.upper.as_ref().ok_or("Omega negative combination lost its right upper proof")?,
                ));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(name),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale < 0 && right_scale < 0 && fact.interval.lower.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let a = left_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let b = right_scale
                    .checked_neg()
                    .ok_or("Omega combination scale overflowed")?;
                let name = format!("__omega_generated_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                bindings.push(format!(
                    "let {name} = omega::upper_neg_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                    int(a), int(b), left.row_source, right.row_source, atoms_source,
                    int(left.interval.lower.ok_or("Omega negative combination lost its left lower value")?),
                    int(right.interval.lower.ok_or("Omega negative combination lost its right lower value")?),
                    nat_lit(a), nat_lit(b),
                    left.lower.as_ref().ok_or("Omega negative combination lost its left lower proof")?,
                    right.lower.as_ref().ok_or("Omega negative combination lost its right lower proof")?,
                ));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: None,
                    upper: Some(name),
                    exact: None,
                }
            }
            // Two bounded rows can combine into a bounded interval that
            // is not exact. Reconstruct each endpoint independently.
            Derivation::Combo { left, left_scale, right, right_scale }
                if left_scale > 0 && right_scale > 0
                    && fact.interval.lower.is_some() && fact.interval.upper.is_some() =>
            {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let row_source = format!("omega::combo({}, {}, {}, {})",
                    int(left_scale), left.row_source, int(right_scale), right.row_source);
                let mut endpoints = Vec::new();
                for lower in [true, false] {
                    let (lv, rv, lp, rp, lemma) = if lower {
                        (left.interval.lower, right.interval.lower, &left.lower, &right.lower, "lower_combo")
                    } else {
                        (left.interval.upper, right.interval.upper, &left.upper, &right.upper, "upper_combo")
                    };
                    let name = format!("__omega_generated_{id}_{}", if lower { "lower" } else { "upper" });
                    bindings.push(format!(
                        "let {name} = omega::{lemma}({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {});",
                        int(left_scale), int(right_scale), left.row_source, right.row_source, atoms_source,
                        int(lv.ok_or("Omega bounded combination lost its left endpoint")?),
                        int(rv.ok_or("Omega bounded combination lost its right endpoint")?),
                        nat_lit(left_scale), nat_lit(right_scale),
                        lp.as_ref().ok_or("Omega bounded combination lost its left proof")?,
                        rp.as_ref().ok_or("Omega bounded combination lost its right proof")?,
                    ));
                    endpoints.push(name);
                }
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(endpoints[0].clone()),
                    upper: Some(endpoints[1].clone()),
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0 && right_scale > 0 && fact.interval.upper.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let left_lower = left
                    .lower
                    .as_ref()
                    .ok_or("Omega positive combination is missing its left lower proof")?;
                let right_lower = right
                    .lower
                    .as_ref()
                    .ok_or("Omega positive combination is missing its right lower proof")?;
                let l = left
                    .interval
                    .lower
                    .ok_or("Omega positive combination has no left lower value")?;
                let r = right
                    .interval
                    .lower
                    .ok_or("Omega positive combination has no right lower value")?;
                let name = format!("__omega_generated_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let expression = format!(
                    "omega::lower_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {})",
                    int(left_scale),
                    int(right_scale),
                    left.row_source,
                    right.row_source,
                    atoms_source,
                    int(l),
                    int(r),
                    nat_lit(left_scale),
                    nat_lit(right_scale),
                    left_lower,
                    right_lower,
                );
                bindings.push(format!("let {name} = {expression};"));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: Some(name),
                    upper: None,
                    exact: None,
                }
            }
            Derivation::Combo {
                left,
                left_scale,
                right,
                right_scale,
            } if left_scale > 0 && right_scale > 0 && fact.interval.lower.is_none() => {
                let left = parent(&proofs, left)?;
                let right = parent(&proofs, right)?;
                let left_upper = left
                    .upper
                    .as_ref()
                    .ok_or("Omega positive combination is missing its left upper proof")?;
                let right_upper = right
                    .upper
                    .as_ref()
                    .ok_or("Omega positive combination is missing its right upper proof")?;
                let l = left
                    .interval
                    .upper
                    .ok_or("Omega positive combination has no left upper value")?;
                let r = right
                    .interval
                    .upper
                    .ok_or("Omega positive combination has no right upper value")?;
                let name = format!("__omega_generated_{id}");
                let row_source = format!(
                    "omega::combo({}, {}, {}, {})",
                    int(left_scale),
                    left.row_source,
                    int(right_scale),
                    right.row_source,
                );
                let expression = format!(
                    "omega::upper_combo({}, {}, {}, {}, {}, {}, {}, int::Int::zero_le_ofNat({}), int::Int::zero_le_ofNat({}), {}, {})",
                    int(left_scale),
                    int(right_scale),
                    left.row_source,
                    right.row_source,
                    atoms_source,
                    int(l),
                    int(r),
                    nat_lit(left_scale),
                    nat_lit(right_scale),
                    left_upper,
                    right_upper,
                );
                bindings.push(format!("let {name} = {expression};"));
                BoundProof {
                    row_source,
                    interval: fact.interval,
                    lower: None,
                    upper: Some(name),
                    exact: None,
                }
            }
            Derivation::Constant {
                parent: source,
                impossible,
            } if impossible => {
                let source = parent(&proofs, source)?;
                BoundProof {
                    row_source: source.row_source.clone(),
                    interval: fact.interval,
                    lower: source.lower.clone(),
                    upper: source.upper.clone(),
                    exact: source.exact.clone(),
                }
            }
            ref unsupported => {
                return Err(format!(
                    "Omega proof reconstruction does not yet support derivation {unsupported:?}"
                ));
            }
        };
        if proof.interval.is_exact() && proof.exact.is_none() {
            let value = proof
                .interval
                .lower
                .ok_or("Omega exact proof lost its value")?;
            let name = format!("__omega_exact_{id}");
            bindings.push(format!(
                "let {name} = omega::eq_of_bounds({}, {}, {}, {}, {});",
                proof.row_source,
                atoms_source,
                int(value),
                proof
                    .lower
                    .as_ref()
                    .ok_or("Omega exact proof lost its lower bound")?,
                proof
                    .upper
                    .as_ref()
                    .ok_or("Omega exact proof lost its upper bound")?,
            ));
            proof.exact = Some(name);
        }
        proofs[id] = Some(proof);
    }

    if let Derivation::Constant {
        parent: source_id,
        impossible: true,
    } = problem.dag.nodes()[derivation]
    {
        let constant = parent(&proofs, source_id)?;
        let result = if let Some(lower) = constant.interval.lower.filter(|lower| *lower > 0) {
            format!(
                "omega::impossible_constant_lower({}, {}, {}, {}, omega::dot_zeros({}), {})",
                constant.row_source,
                atoms_source,
                int(lower),
                constant
                    .lower
                    .as_ref()
                    .ok_or("Omega constant contradiction lost its lower proof")?,
                atoms_source,
                literal_lt_proof(0, lower)?,
            )
        } else if let Some(upper) = constant.interval.upper.filter(|upper| *upper < 0) {
            format!(
                "omega::impossible_constant_upper({}, {}, {}, {}, omega::dot_zeros({}), {})",
                constant.row_source,
                atoms_source,
                int(upper),
                constant
                    .upper
                    .as_ref()
                    .ok_or("Omega constant contradiction lost its upper proof")?,
                atoms_source,
                literal_lt_proof(upper, 0)?,
            )
        } else {
            return Err("Omega constant contradiction still contains zero".into());
        };
        let source = if bindings.is_empty() {
            result
        } else {
            format!("{{ {} {} }}", bindings.join(" "), result)
        };
        let expr = parse_generated_expr(&source)
            .map_err(|error| format!("{error}\n  generated Omega source: {source}"))?;
        let used_lemmas = reconstruction_lemmas(&source);
        return Ok(Certificate {
            atoms: source.contains(ATOMS).then_some(atoms_literal).flatten(),
            guards: None,
            body: CertBody::Expr(expr),
            source,
            report: OmegaReport {
                atoms: atom_count,
                atom_labels: atom_labels.clone(),
                assumptions: assumption_count,
                reachable_derivations: reachable_derivations.len(),
                total_derivations: problem.dag.nodes().len(),
                discarded_derivations: problem
                    .dag
                    .nodes()
                    .len()
                    .saturating_sub(reachable_derivations.len()),
                logical_splits: 0,
                stats: *stats,
                used_lemmas,
                residual: Vec::new(),
                cutsat: None,
                phases: OmegaPhases::default(),
            },
        });
    }

    let root = parent(&proofs, derivation)?;
    let lower = root
        .interval
        .lower
        .ok_or("Omega contradiction has no lower bound")?;
    let upper = root
        .interval
        .upper
        .ok_or("Omega contradiction has no upper bound")?;
    if upper >= lower {
        return Err("Omega contradiction did not contain crossed bounds".into());
    }
    let lower_proof = root
        .lower
        .as_ref()
        .ok_or("Omega contradiction lost its lower proof")?;
    let upper_proof = root
        .upper
        .as_ref()
        .ok_or("Omega contradiction lost its upper proof")?;
    let row = &root.row_source;
    let trans = format!(
        "int::Int::le_trans({}, omega::dot({}, {}), {}, {}, {})",
        int(lower),
        row,
        atoms_source,
        int(upper),
        lower_proof,
        upper_proof,
    );
    let result = format!(
        "int::Int::not_lt_of_ge({}, {}, {}) ({})",
        int(lower),
        int(upper),
        trans,
        literal_lt_proof(upper, lower)?,
    );
    let source = if bindings.is_empty() {
        result
    } else {
        format!("{{ {} {} }}", bindings.join(" "), result)
    };
    let expr = parse_generated_expr(&source)
        .map_err(|error| format!("{error}\n  generated Omega source: {source}"))?;
    let used_lemmas = reconstruction_lemmas(&source);
    Ok(Certificate {
        atoms: source.contains(ATOMS).then_some(atoms_literal).flatten(),
        guards: None,
        body: CertBody::Expr(expr),
        source,
        report: OmegaReport {
            atoms: atom_count,
            atom_labels,
            assumptions: assumption_count,
            reachable_derivations: reachable_derivations.len(),
            total_derivations: problem.dag.nodes().len(),
            discarded_derivations: problem
                .dag
                .nodes()
                .len()
                .saturating_sub(reachable_derivations.len()),
            logical_splits: 0,
            stats: *stats,
            used_lemmas,
            residual: Vec::new(),
            cutsat: None,
            phases: OmegaPhases::default(),
        },
    })
}

/// Whether `ty` compares words or mentions the `toNat` of one: where a stuck `omega` has
/// `bv_omega` to fall back on.
pub(crate) fn mentions_word(elab: &Elaborator, ty: &Type) -> bool {
    fn go(elab: &Elaborator, tm: &Rc<Term>) -> bool {
        if named_args(elab, tm, "bitvec::BitVec::toNat").is_some() {
            return true;
        }
        if let Term::Succ(inner) = &**tm {
            return go(elab, inner);
        }
        crate::spelling::app_spine(tm).1.into_iter().any(|arg| go(elab, arg))
    }
    let compares = |tm: &Rc<Term>| {
        [
            "bitvec::BitVec::unsigned_lt",
            "bitvec::BitVec::unsigned_le",
            "bitvec::BitVec::unsigned_lt_bit",
            "bitvec::BitVec::unsigned_le_bit",
            "bitvec::BitVec::eq_bit",
        ]
        .iter()
        .any(|name| named_args(elab, tm, name).is_some())
    };
    match ty {
        Type::El { tm, .. } => compares(tm) || go(elab, tm),
        Type::Id { lhs, rhs, .. } => compares(lhs) || compares(rhs) || go(elab, lhs) || go(elab, rhs),
        _ => false,
    }
}

/// Whether `omega` reads `ty` as a fact: a Nat order or equation.
pub(crate) fn is_nat_relation(elab: &Elaborator, cx: &Cx, ty: &Type) -> bool {
    match ty {
        Type::El { tm, .. } => ["nat::Nat::Le", "nat::Nat::Lt"].iter().any(|name| named_args(elab, tm, name).is_some()),
        Type::Id { ty, .. } => elab.display_type(cx, ty) == "Nat",
        _ => false,
    }
}

/// The goal with each term that does not spell read as a reduct that does:
/// a call whose definition steps to a local (`s.put(i, v, inside := …).len()`
/// of a `Bytes(n)` is `n`), or a field of a value built in place (`b.next.lo`
/// where `b` is a constructor's payload, after `Pass::Keeps` steps: it is
/// the `lo` the value was built with).
pub(crate) fn aliased_goal(elab: &Elaborator, cx: &Cx, expected: &Type) -> Option<Type> {
    fn collect(elab: &Elaborator, cx: &Cx, tm: &Rc<Term>, out: &mut Vec<(Term, Term)>) -> bool {
        if elab.spell_term_source(cx, tm).is_some() {
            return true;
        }
        if let Term::Succ(inner) = &**tm {
            return collect(elab, cx, inner, out);
        }
        let (head, args) = crate::spelling::app_spine(tm);
        let call = matches!(head, Term::GlobalTm { .. }) && !args.is_empty();
        let oracle = elab.goal_oracle();
        if call && let Some(local) = oracle.unfold_to(&cx.gamma, tm, Unfold::WordShape, |reduct| matches!(reduct, Term::Var(_)).then_some(reduct)) {
            out.push(((**tm).clone(), local));
            return true;
        }
        let mark = out.len();
        let mut all = true;
        for arg in &args {
            all &= collect(elab, cx, arg, out);
        }
        if call && all && out.len() > mark {
            return true;
        }
        let mut first = None;
        let reduct = oracle
            .unfold_to(&cx.gamma, tm, Unfold::WordShape, |reduct| {
                if elab.spell_term_source(cx, &reduct).is_none() {
                    return None;
                }
                if matches!(crate::spelling::app_spine(&reduct).0, Term::GlobalTm { .. } | Term::Var(_) | Term::NatLit(_) | Term::Zero) {
                    return Some(reduct);
                }
                first.get_or_insert(reduct);
                None
            })
            .or(first);
        match reduct {
            Some(reduct) => {
                out.truncate(mark);
                out.push(((**tm).clone(), reduct));
                true
            }
            None => false,
        }
    }
    let mut pairs = Vec::new();
    match expected {
        Type::El { tm, .. } => {
            collect(elab, cx, tm, &mut pairs);
        }
        Type::Id { lhs, rhs, .. } => {
            collect(elab, cx, lhs, &mut pairs);
            collect(elab, cx, rhs, &mut pairs);
        }
        _ => {}
    }
    if pairs.is_empty() {
        return None;
    }
    let pairs: Vec<(Term, Term)> = pairs.into_iter().map(|(pat, local)| (pat, local.shift_local(1))).collect();
    Some(expected.abstract_local_with_all(&pairs)?.inst_top(0, &Term::TmNat))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_parser_accepts_structural_nat_literals() {
        assert_eq!(integer_source("0"), Some(0));
        assert_eq!(integer_source("Succ(Succ(Succ(0)))"), Some(3));
        assert_eq!(integer_source(" Succ( Succ(0) ) "), Some(2));
        assert_eq!(integer_source("Succ(x)"), None);
        assert_eq!(integer_source("Succ(0))"), None);
    }

    #[test]
    fn coefficient_parser_accepts_only_the_generated_list_grammar() {
        assert_eq!(
            coefficient_source("Cons(3, Cons(-1, Nil))"),
            Some(vec![3, -1])
        );
        assert_eq!(
            coefficient_source("Cons(OfNat(3), Cons(NegSucc(0), Nil))"),
            Some(vec![3, -1])
        );
        assert_eq!(
            coefficient_source("list::Cons(int::OfNat(3), list::Cons(int::NegSucc(0), list::Nil))"),
            Some(vec![3, -1])
        );
        assert_eq!(coefficient_source("Nil"), Some(vec![]));
        assert_eq!(coefficient_source("Cons(1, Nil<int::Int>)"), Some(vec![1]));
        assert_eq!(coefficient_source("list::Nil<A -> B>"), Some(vec![]));
        assert_eq!(coefficient_source("Nil<int::Int"), None);
        assert_eq!(coefficient_source("Cons(x, Nil)"), None);
        assert_eq!(coefficient_source("Cons(1, Nil) junk"), None);
    }

    #[test]
    fn a_constant_past_a_numeral_token_is_spelled_as_its_numeral_and_read_back() {
        let word = Z::from(u64::MAX);
        assert_eq!(nat_lit(word), "18446744073709551615");
        assert_eq!(nat_lit(word + 1), "18446744073709551616");
        for value in [0, 7, word, word + 1, word * 3 + 5, Z::MAX - 1, Z::MAX / 3] {
            let compact: String = nat_lit(value).chars().filter(|c| !c.is_whitespace()).collect();
            assert_eq!(nat_lit_value(&compact), Some(value), "{value}");
            assert_eq!(integer_source(&int_ctor(value)), Some(value), "{value}");
            assert_eq!(integer_source(&int_ctor(-value - 1)), Some(-value - 1), "{value}");
            assert_eq!(
                coefficient_source(&format!("list::Cons({}, list::Cons({}, list::Nil))", int_ctor(value), int_ctor(-value - 1))),
                Some(vec![value, -value - 1]),
                "{value}"
            );
        }
        // A spelling that is not a numeral is not a constant.
        assert_eq!(nat_lit_value("nat::Nat::add(nat::Nat::mul(1,256),0)"), None);
        assert_eq!(nat_lit_value("-1"), None);
    }

    #[test]
    fn residual_rendering_is_source_level_and_stable() {
        let labels = vec!["x".into(), "ignored".into(), "f(y)".into()];
        assert_eq!(
            render_residual(&[-1, 0, 3], Some(-2), Some(8), &labels),
            "-2 <= -x + 3 * f(y) <= 8"
        );
        assert_eq!(
            render_residual(&[0, 1], Some(4), Some(4), &labels),
            "ignored = 4"
        );
        assert_eq!(
            render_residual(&[0, 0, 0, -2], None, Some(7), &labels),
            "-2 * aux[0] <= 7"
        );
    }

    #[test]
    fn pugh_certificate_writes_each_reachable_node_once() {
        let mut problem = CutProblem::new();
        let mut proofs = Vec::new();
        for (coefficients, lower, upper) in [
            (vec![11, 13], 27, 45),
            (vec![7, -9], -10, 4),
            (vec![1, 0], -16, 16),
            (vec![0, 1], -16, 16),
        ] {
            let row = Affine {
                constant: 0,
                coeffs: AffineCoeffs::new(coefficients),
            };
            problem
                .assume_le(Affine::constant(lower).checked_sub(&row).unwrap(), proofs.len())
                .unwrap();
            proofs.push(format!("__pugh_{}", proofs.len()));
            problem
                .assume_le(row.checked_sub(&Affine::constant(upper)).unwrap(), proofs.len())
                .unwrap();
            proofs.push(format!("__pugh_{}", proofs.len()));
        }
        let (problem, outcome) = problem.solve(CutLimits::default()).unwrap();
        let CutOutcome::Contradiction { root, reachable, .. } = outcome else {
            panic!("Pugh system did not contradict")
        };
        let source = crate::cutsat_cert::certificate(problem.derivations(), root, &reachable, &proofs, 2, ATOMS)
            .unwrap();
        // One `have` per reachable node, and no nested `omega` to re-derive one.
        assert_eq!(source.matches("have __cut_n").count(), reachable.len());
        assert!(!source.contains("omega)") && !source.contains("⊢ omega"));
        assert!(source.contains("omega::cut_cooper_"));
    }
}
