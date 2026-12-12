//! Public diagnostics emitted by elaboration.
//!
//! Keeping these API types separate from the elaborator makes the boundary
//! explicit: diagnostics contain source data and rendered kernel values, never
//! live elaboration state.

use heather_kernel::typing::TypeError;
use heather_syntax::{ParseError, Span};

use crate::lint::Lint;
use crate::resolve;

#[derive(Debug, Clone)]
pub enum ElabError {
    Parse(ParseError),
    /// A surface-level elaboration failure (unbound name, unsupported form,
    /// arity mismatch, missing motive, …).
    Elab {
        msg: String,
        span: Span,
    },
    /// The kernel rejected an elaborated declaration.
    Kernel {
        decl: String,
        span: Span,
        err: TypeError,
        note: Option<String>,
        /// Whether a site the elaborator recorded explains the refusal.
        site: KernelSite,
    },
    /// Goals raised in a block that no `on` statement discharged.
    UnsolvedGoals {
        decl: String,
        goals: Vec<GoalReport>,
    },
    /// A solver parameter whose goal could not be resolved.
    Resolution {
        goal: String,
        span: Span,
        trace: Vec<resolve::TraceLine>,
    },
    /// Internal control flow for argument-slot abstraction.
    ArgSlotEscape {
        span: Span,
    },
}

/// What said *where* a [`ElabError::Kernel`] refusal is
/// (`issues/elab-accepts-conjunction-for-equation.md`).
///
/// The elaborator records, the gate decides: every place the elaborator puts
/// a term at a type it did not itself compare records a candidate (a checking
/// mismatch, an inferred argument's owed check, a written `refl`, a
/// `decide`), and when the gate refuses, the first candidate that decides the
/// refusal is where it is reported. A conversion refusal that no candidate
/// decides is therefore never the user's mistake alone: some route compared
/// nothing and recorded nothing. That is the class this tells apart, so a
/// test can refuse to pin one ([`KernelSite::Unrecorded`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelSite {
    /// A recorded site decided the refusal; the error's span is that site.
    Recorded,
    /// A conversion refusal (`NotConvertible`, `HeadMismatch`) of a
    /// declaration's own body or statement that no recorded site decides.
    /// The span is the declaration's; the kernel's locator names the term
    /// it refused, and both types, in the note when they spell.
    Unrecorded,
    /// Not a claim this makes: another kind of refusal (fuel, levels, scope),
    /// or a construction nothing records sites for (a generated definition,
    /// a `meta fn`).
    Other,
}

/// One entry of the unsolved-goal listing.
#[derive(Debug, Clone)]
pub struct GoalReport {
    pub name: String,
    pub statement: String,
    pub context: Vec<(String, String)>,
    pub origin: Option<String>,
    pub source: Option<GoalSource>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GoalSource {
    Argument {
        callee: String,
        parameter: String,
    },
    ApplyImplicit {
        callee: String,
        parameter: String,
        parameter_index: usize,
        apply_span: Span,
    },
}

/// Diagnostics get a small, independent reduction allowance.
pub(crate) const DISPLAY_DECODE_STEPS: usize = 32;

/// The reduction allowance for a written `refl`'s mismatch note
/// (`issues/elab-refl-accepts-match-eta-kernel-rejects.md`). Deliberately far
/// below the kernel's own budget: the note repeats work the gate is about to
/// do, so it may only pay for the disagreements that are cheap to decide.
pub(crate) const REFL_NOTE_FUEL: u64 = 1 << 12;

/// The steps `trivial` may spend reading its expected type before leaving it
/// to the gate (`issues/closed-verdict-evaluated-twice.md`): enough for any
/// type that is `True` as written or one definition away, far below what a
/// closed verdict over a computation costs, which the kernel then runs once.
pub(crate) const VERDICT_READ_STEPS: u64 = 1 << 12;

/// Maximum stuck positions considered during goal motive synthesis.
pub(crate) const STUCK_CANDIDATES: u32 = 64;

/// The lowering selected for an indexed inductive declaration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IndexedRoute {
    /// Route 1 (`docs/inductives/inductive-indexed-lowering.md`).
    One,
    /// The `IWf` route (`docs/kernel/iwf-former-design.md` §8).
    Iwf,
    /// The `IWf` route with a recursive function field, lowered on `W`
    /// (`docs/kernel/iwf-infinitary-design.md`).
    IwfW,
}

#[derive(Debug, Clone)]
pub struct LintFix {
    pub span: Span,
    pub replacement: String,
}

#[derive(Debug, Clone)]
pub struct Warning {
    pub lint: Lint,
    pub msg: String,
    pub span: Span,
    pub fix: Option<LintFix>,
}

impl Warning {
    pub fn render(&self, src: &str) -> String {
        let (line, col) = line_col(src, self.span.start);
        format!("{line}:{col}: warning: {}", self.msg)
    }

    pub fn render_snippet(&self, src: &str, file: &str) -> String {
        headed(&format!("warning[{}]", self.code()), &self.msg, self.span, src, file)
    }
}

fn headed(severity: &str, msg: &str, span: Span, src: &str, file: &str) -> String {
    let (line, col) = line_col(src, span.start);
    format!(
        "{severity}: {msg}\n  --> {file}:{line}:{col}\n{}",
        snippet(src, span)
    )
}

fn snippet(src: &str, span: Span) -> String {
    let offset = span.start.min(src.len());
    let line_start = src[..offset].rfind('\n').map_or(0, |nl| nl + 1);
    let line_end = src[offset..].find('\n').map_or(src.len(), |nl| offset + nl);
    let text = &src[line_start..line_end];
    let (line, _) = line_col(src, span.start);
    let col = src[line_start..offset].chars().count();
    let line_rest = text.chars().count().saturating_sub(col);
    let span_chars = src[offset..span.end.clamp(offset, src.len())]
        .chars()
        .count();
    let width = span_chars.clamp(1, line_rest.max(1));
    let num = line.to_string();
    let pad = " ".repeat(num.len());
    format!(
        "{pad} |\n{num} | {text}\n{pad} | {}{}\n",
        " ".repeat(col),
        "^".repeat(width),
    )
}

/// One-based line and column of a byte offset. Columns count characters,
/// as the caret line under a snippet does (and as rustc's do), so a line
/// with `→` before the span is not reported a column too far; an offset
/// inside a character is that character's.
pub(crate) fn line_col(src: &str, offset: usize) -> (usize, usize) {
    let mut at = offset.min(src.len());
    while !src.is_char_boundary(at) {
        at -= 1;
    }
    let upto = &src[..at];
    let line = upto.matches('\n').count() + 1;
    let start = upto.rfind('\n').map_or(0, |nl| nl + 1);
    (line, upto[start..].chars().count() + 1)
}
