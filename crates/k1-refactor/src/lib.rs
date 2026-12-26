#![forbid(unsafe_code)]
//! Shared semantic navigation and refactoring engine for Heather (K1).
//!
//! Powers both `heather-k1-lsp` (`references`, `prepareRename`, `rename`) and
//! `heather-k1-cli` (`heather find-usages`, `heather rename`) from one exact,
//! elaborator-backed core.

pub mod rename;
pub mod resolve;
pub mod scope;
pub mod usages;
pub mod workspace;

pub use rename::{
    apply_edits_to_str, plan_batch_rename, plan_prefix_rename, plan_rename, validate_ident,
    validate_path,
};
pub use resolve::{PrecomputedInfo, prepare_rename, resolve_target};
pub use usages::find_usages_resolved;
pub use workspace::{
    DeclInfo, FileEntry, ImportInfo, WorkspaceSnapshot, byte_to_line_col, line_col_to_byte,
};

use heather_syntax_v2::Span;
use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

/// Kind of a declared global symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclKind {
    Fn,
    Method,
    Theorem,
    Axiom,
    Struct,
    Inductive,
    Coinductive,
    Class,
    Constructor,
    Field,
    Constant,
}

impl DeclKind {
    pub fn is_type(self) -> bool {
        matches!(
            self,
            Self::Struct | Self::Inductive | Self::Coinductive | Self::Class
        )
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Fn => "fn",
            Self::Method => "method",
            Self::Theorem => "theorem",
            Self::Axiom => "axiom",
            Self::Struct => "struct",
            Self::Inductive => "inductive",
            Self::Coinductive => "coinductive",
            Self::Class => "class",
            Self::Constructor => "constructor",
            Self::Field => "field",
            Self::Constant => "constant",
        }
    }
}

/// How a user or editor addresses a symbol to inspect or rename.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TargetSpec {
    /// 1-indexed `file:line:col` location (CLI).
    Location {
        path: PathBuf,
        line: usize,
        col: usize,
    },
    /// Exact UTF-8 byte offset in `path` (LSP).
    ByteOffset { path: PathBuf, offset: u32 },
    /// Symbolic name such as `List::len` or `std::data::list::list::List::len`,
    /// with optional `--in <file-or-module>` filter.
    SymbolPath {
        path: String,
        in_filter: Option<String>,
    },
}

/// Resolved identity of a local or global symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedTarget {
    Local {
        path: PathBuf,
        decl_span: Span,
        def_span: Span,
        name: String,
    },
    Global {
        path: PathBuf,
        module: String,
        qualified: String,
        short: String,
        ns_prefix: String,
        header_qualifier: Option<String>,
        owner: Option<String>,
        owner_qualified: Option<String>,
        kind: DeclKind,
        full_span: Span,
        qualified_name_span: Span,
        name_span: Span,
        private: bool,
        bare_ctor: bool,
        has_equation: bool,
        first_explicit_param_type: Option<String>,
        explicit_param_count: usize,
    },
}

/// Classification of one exact usage site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UsageKind {
    Declaration,
    Reference,
    DotMember,
    FieldInit,
    FieldPattern,
    ImportSelection,
    NamespaceHeader,
    QualifierPrefix,
    Comment,
}

impl UsageKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Declaration => "declaration",
            Self::Reference => "reference",
            Self::DotMember => "dot_member",
            Self::FieldInit => "field_init",
            Self::FieldPattern => "field_pattern",
            Self::ImportSelection => "import_selection",
            Self::NamespaceHeader => "namespace_header",
            Self::QualifierPrefix => "qualifier_prefix",
            Self::Comment => "comment",
        }
    }
}

/// One exact occurrence of a symbol in a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Usage {
    pub path: PathBuf,
    /// Leaf identifier span (highlighted by `find-usages` / LSP `references`).
    pub span: Span,
    /// Full qualified path span when part of a path like `Foo::bar`.
    pub full_span: Span,
    pub kind: UsageKind,
}

/// Result of `find_usages`.
#[derive(Clone, Debug, Default)]
pub struct UsageReport {
    pub target: Option<ResolvedTarget>,
    pub usages: Vec<Usage>,
    pub warnings: Vec<String>,
}

/// Options for `find_usages`.
#[derive(Clone, Debug)]
pub struct FindOptions {
    pub include_declaration: bool,
    pub allow_errors: bool,
}

impl Default for FindOptions {
    fn default() -> Self {
        Self {
            include_declaration: true,
            allow_errors: false,
        }
    }
}

/// Options for rename planning.
#[derive(Clone, Debug, Default)]
pub struct RenameOptions {
    /// Rewrite `f(x, y)` / `T::f(x, y)` into `x.f(y)` when moving into a type namespace.
    pub to_method: bool,
    /// Rewrite unambiguous occurrences in `//` line comments.
    pub comments: bool,
    /// Fall back to syntactic/module-graph resolution with warnings on broken files.
    pub allow_errors: bool,
}

/// Result of `prepare_rename`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareRename {
    pub span: Span,
    pub placeholder: String,
    pub target: ResolvedTarget,
}

/// One UTF-8 byte-span text replacement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextEdit {
    pub span: Span,
    pub new_text: String,
}

/// Summary statistics for a [`RefactorPlan`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RenameSummary {
    pub targets_renamed: usize,
    pub files_modified: usize,
    pub edits_count: usize,
    pub dot_calls_rewritten: usize,
    pub comments_updated: usize,
}

/// Pure, non-mutating refactoring plan produced by `plan_rename` / `plan_batch_rename`.
/// Files are never modified until [`RefactorPlan::apply`] is called.
#[derive(Clone, Debug, Default)]
pub struct RefactorPlan {
    pub edits: BTreeMap<PathBuf, Vec<TextEdit>>,
    pub warnings: Vec<String>,
    pub summary: RenameSummary,
}

/// Errors produced by target resolution, usage search, or rename planning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefactorError {
    InvalidTarget(String),
    InvalidNewName(String),
    NotFound(String),
    AmbiguousTarget(String),
    BrokenFile { path: PathBuf, message: String },
    ConflictingEdits { path: PathBuf, first: Span, second: Span },
    Io(String),
}

impl fmt::Display for RefactorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidTarget(m)
            | Self::InvalidNewName(m)
            | Self::NotFound(m)
            | Self::AmbiguousTarget(m)
            | Self::Io(m) => f.write_str(m),
            Self::BrokenFile { message, .. } => f.write_str(message),
            Self::ConflictingEdits { path, first, second } => write!(
                f,
                "{}: conflicting edits at {}..{} and {}..{}",
                path.display(),
                first.start,
                first.end,
                second.start,
                second.end
            ),
        }
    }
}

impl std::error::Error for RefactorError {}

/// High-level exact workspace `find_usages`.
pub fn find_usages(
    snapshot: &mut WorkspaceSnapshot,
    spec: &TargetSpec,
    opts: &FindOptions,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<UsageReport, RefactorError> {
    let (target, mut warnings) = resolve_target(snapshot, spec, opts.allow_errors, precomputed)?;
    let mut report = find_usages_resolved(
        snapshot,
        &target,
        opts.include_declaration,
        opts.allow_errors,
        precomputed,
    )?;
    warnings.extend(report.warnings);
    warnings.sort();
    warnings.dedup();
    report.warnings = warnings;
    Ok(report)
}
