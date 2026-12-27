#![forbid(unsafe_code)]
//! Declaration-local, elaboration experiment.
mod blame;
mod block;
mod leave;
mod condition;
mod loops;
mod kept;
mod lend;
pub use lend::Lends;
mod bridge;
pub mod derive_wire;
mod derive_show;
mod format;
mod decreases;
mod tactics;
mod plainer;
mod scope;
mod given;
pub use given::ReachableCall;
mod goals;
mod print;
mod read_back;
mod hooks;
pub mod tac_host;
pub use read_back::ReadBack;
pub use hooks::TacticProducer;
pub use defaults::default_tactic;
mod omega;
mod defaults;
mod bounds;
mod methods;
mod pointwise;
mod surface;
mod text;
mod primitive;
mod ask;
mod calls;
mod brackets;
pub use brackets::{Called, LENIENT, RECEIVERS, Warning, Wrong, strict};
mod bars;
mod cast;
mod conversion;
mod instance;
mod recursion;
pub mod registry;
pub mod sha;
mod linked;
mod declared;
mod guess;
mod operators;
mod notation;
mod sets;
mod two_types;
mod registrations;
mod hydration;
mod info;
mod stop;
pub use stop::Stop;
pub use hydration::{BlockForm, Form, Imports, Learned, LeftOut, MEMBER, Slots};
pub use info::{
    GoalAt, InfoItem, InfoKind, TypeAt, global_at, goal_at, local_def_at, local_occurrences,
    member_at, member_info_at, type_at,
};
pub use linked::OPERATOR_PRELUDE;
pub use registry::{RegistryDelta, RegistryReads};
mod levels;
mod missing;
mod names;
mod named;
pub use names::Access;
use heather_trace as trace;
use heather_k1::hash::HashMap;
use names::Names;
mod nominal;
mod values;
mod arms;
pub use nominal::parents;
mod side;
mod solve;
use heather_k1 as k;
use heather_syntax_v2::{
    self as s, Binary, Expr as X, ExprId as Index, Item, Mode, Pattern, SymId,
};
use instance::Trie;
use k1_arena::check::{CoIndDecl, Decl, IndBlock};
use nominal::{Family, Rest, Telescope};
use solve::{Arena, ExprId as E, Node::*};
use std::{borrow::Cow};

pub use s::Span;

#[derive(Clone, Debug, Eq)]
pub struct Error {
    pub span: Span,
    pub message: String,
    resource: bool,
    /// Text for the reader in place of `message`, naming the terms involved.
    shown: Option<Box<str>>,
    /// Whether it is about what a declaration states. See [Module::stating].
    stating: bool,
}
const HOLE: &str = "unsolved hole `";
const REJECTED: &str = "K1 rejected declaration";
const HAS_HOLE: &str = "this declaration has a hole";

// `message` is the stable reason. The shown text depends on local names.
impl PartialEq for Error {
    fn eq(&self, other: &Self) -> bool {
        (self.span, &self.message, self.resource) == (other.span, &other.message, other.resource)
    }
}
impl Error {
    pub fn is_resource_error(&self) -> bool { self.resource }
    /// Whether this is about a hole that someone wrote, such as `?goal`.
    pub fn is_hole(&self) -> bool { self.message.starts_with(HOLE) }
    /// Whether this says no more than that there was a hole. See [Module::list_holes].
    pub fn is_from_hole(&self) -> bool { self.is_hole() || [HAS_HOLE, solve::UNSOLVED].contains(&&*self.message) }

    /// The cases that one proof fails in, as one error.
    fn each(by: &str, failed: Vec<(String, Box<Error>)>, of: usize, what: &str) -> Option<Box<Error>> {
        let count = failed.len();
        let text = |e: &Error| e.shown.as_deref().unwrap_or(&e.message).replace('\n', "\n    ");
        let mut failed = failed.into_iter();
        let (case, mut first) = failed.next()?;
        let mut all = format!("{by} fails in {count} of {of} {what}\n  {case}\n    {}", text(&first));
        for (case, e) in failed { all += &format!("\n  {case}\n    {}", text(&e)); }
        first.shown = Some(all.into());
        Some(first)
    }

    /// Whether the declaration has to begin again, with what a tactic needs.
    fn wants_more(&self) -> bool { [tactics::SYNC, hooks::SYNC, omega::MISSING_ARITHMETIC, hydration::VACANT].contains(&&*self.message) }

    fn kernel(e: k::Error, message: &'static str) -> Box<Self> {
        let resource = matches!(e, k::Error::Fuel | k::Error::Depth | k::Error::Overflow);
        // A limit decides nothing, so do not call the declaration rejected.
        let shown = (resource && message.starts_with("K1 ")).then(|| {
            let (limit, advice) = match e {
                _ if message == LONG_CERTIFICATE => ("ran out of steps",
                    "The tactic found a proof, but it is too long. Prove part of the goal as a lemma. For `bv_decide`, try smaller words"),
                k::Error::Fuel => ("ran out of steps", "Prove it in smaller steps, or avoid `Refl()` on a large computation"),
                k::Error::Depth => ("reached its nesting limit", "Split it into smaller declarations"),
                _ => ("reached a size limit", "Split it into smaller declarations"),
            };
            format!("the kernel {limit} before it could decide this declaration. It may still be correct. {advice}").into()
        });
        Box::new(Self { resource, shown, ..message.into() })
    }

    fn at(mut self: Box<Self>, span: Span) -> Box<Self> {
        if self.span.end == 0 { self.span = span; }
        self
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.shown.as_deref().unwrap_or(&self.message) {
            "fuel" | "depth" | "arena overflow" | "meta overflow" | "level overflow"
            | "expression overflow" | "index overflow" =>
                write!(f, "elaboration exceeded its limit ({}). Split the declaration into smaller steps", self.message),
            message => f.write_str(message),
        }
    }
}
impl std::error::Error for Error {}
impl From<&'static str> for Error {
    fn from(message: &'static str) -> Self {
        Self {
            span: Span { start: 0, end: 0 },
            resource: matches!(message, "fuel" | "depth" | "arena overflow" | "meta overflow"
                | "level overflow" | "expression overflow" | "index overflow"),
            message: message.into(),
            shown: None,
            stating: false,
        }
    }
}
// Keep successful solver calls small. Only the public boundary moves
// diagnostics out of their boxes.
impl From<&'static str> for Box<Error> {
    #[cold]
    fn from(message: &'static str) -> Self { Box::new(Error::from(message)) }
}
type Result<T> = std::result::Result<T, Box<Error>>;
const PAIR: &str = "std::core::pair";
/// `A × B`, the type of a pair. The parser makes it a call.
const PRODUCT: &str = "×";
const MISSING: &str = "missing arm";
const NOT_A_PART: &str = "expected recursive child";

fn strip_groups(ast: &s::Ast<'_>, mut id: Index) -> Index {
    while let X::Group(x) = ast[id].kind { id = x }
    id
}

fn strip_wrappers(ast: &s::Ast<'_>, mut id: Index) -> Index {
    loop {
        id = match &ast[id].kind {
            X::Group(x) => *x,
            X::Block(ss, Some(x)) if ss.is_empty() => *x,
            _ => return id,
        };
    }
}

fn ensure(ok: bool, error: &'static str) -> Result<()> {
    if ok { Ok(()) } else { Err(error.into()) }
}

/// A number written in decimal, or with a 0x, 0o or 0b prefix.
fn literal(text: &str) -> Result<Vec<u64>> {
    let (base, digits) = match text.as_bytes() {
        [b'0', b'x' | b'X', ..] => (16, &text[2..]),
        [b'0', b'b' | b'B', ..] => (2, &text[2..]),
        [b'0', b'o' | b'O', ..] => (8, &text[2..]),
        _ => (10, text),
    };
    ensure(!digits.split('_').any(str::is_empty), "bad natural")?;
    ensure(digits.len() <= 20_000, "Nat literal overflow")?;
    k1_arena::nat::parse(&digits.replace('_', ""), base).ok_or_else(|| "bad natural".into())
}
/// The same, where only a machine word makes sense.
fn natural(text: &str) -> Result<u64> {
    match literal(text)?[..] {
        [] => Ok(0),
        [n] => Ok(n),
        _ => Err("Nat literal overflow".into()),
    }
}

const GAS: u64 = 10_000_000;
/// For what the fast kernel has checked, in the tactics' own view of it. Nearly
/// all definitions take a tenth of this. Tactics do without the body of others.
const VIEW_GAS: u64 = 1_000_000;
/// What a declaration may cost when it has a machine-made certificate. Saved
/// modules are replayed with the same limit.
const CERTIFICATE_GAS: u64 = 100_000_000;
const LONG_CERTIFICATE: &str = "K1 ran out of steps in a certificate";
/// A type root can be shared by declarations with different universe arities.
#[derive(Debug, Clone, Copy)]
pub struct CheckedTerm {
    pub decl: Decl,
    pub univ_params: u16,
}

#[derive(Debug, Clone)]
pub enum Checked {
    Term(CheckedTerm),
    Block(IndBlock),
    Coind(Box<CoIndDecl>),
}
impl Checked {
    /// How many slots it takes.
    fn width(&self) -> usize {
        match self {
            Checked::Term(_) => 1,
            Checked::Coind(b) => 2 + b.fields.len(),
            Checked::Block(b) if b.eta => 2 + b.members[0].ctors[0].fields.len(),
            Checked::Block(b) => b.members.iter().map(|m| 2 + m.ctors.len()).sum(),
        }
    }
}
#[derive(Default)]
struct Scratch {
    arena: Arena,
    ctx: Vec<(Option<SymId>, E)>,
    memo: Vec<Option<k1_arena::ExprId>>,
    children: Vec<Child>,
}

// Keep parameter labels in the existing modes allocation for named
// implicit arguments. Most identifiers fit the same inline key as globals.
#[derive(Clone)]
struct Parameter {
    mode: Mode,
    name: Option<Label>,
}
impl Parameter {
    fn named(mode: Mode, name: &str) -> Self {
        Self { mode, name: Some(Names::inline(name).map_or_else(|| Label::Long(name.into()), Label::Inline)) }
    }
}
#[derive(Clone)]
enum Label {
    Inline([u8; 12]),
    Long(Box<str>),
}
impl Parameter {
    fn unnamed(mode: Mode) -> Self { Self { mode, name: None } }
    fn matches(&self, name: &str) -> bool {
        match &self.name {
            Some(Label::Inline(key)) => Names::inline(name).as_ref() == Some(key),
            Some(Label::Long(s)) => &**s == name,
            None => false,
        }
    }
    fn label(&self) -> Option<&str> {
        match self.name.as_ref()? {
            Label::Inline(key) => Some(Names::spelling(key)),
            Label::Long(s) => Some(s),
        }
    }
}

pub struct Module {
    grind: tactics::grind::Index,
    registrations: registrations::Entries,
    producers: hooks::Producers,
    // Imported slots that were filled after later ones, in that order.
    late: Vec<u32>,
    derivations: derive_wire::Prefix,
    /// The type that `generate show` writes an instance for right now.
    generating: Option<u32>,
    tactics: Option<Box<omega::State>>,
    guesses: std::cell::RefCell<guess::Guesses>,
    /// The classes that say how a term is read, taken apart.
    ways: std::cell::RefCell<HashMap<u32, std::sync::Arc<tactics::reading::Ways>>>,
    intern: bool,
    auto_intern: bool,
    scratch: Option<Box<Scratch>>,
    // The solver evaluates in this while the module is borrowed. That leaves
    // it exactly as it was.
    db: std::cell::RefCell<k1_arena::Arena>,
    nat: k1_arena::ExprId,
    vars: [k1_arena::ExprId; 8],
    arities: HashMap<u32, u16>,
    bars: bars::Known,
    names: Names,
    /// The loops in functions, and their equations.
    loops: heather_k1::hash::HashSet<u32>,
    scope: String,
    defaults: HashMap<u32, Vec<defaults::DefaultArg>>,
    /// The functions and fields that take something as `&mut`.
    lends: HashMap<u32, Lends>,
    /// How to call each function that has a declaration in a source.
    called: HashMap<u32, Called>,
    warnings: std::cell::RefCell<Vec<Warning>>,
    /// The equation of each function that a measure defines.
    equations: HashMap<u32, u32>,
    // Sorted (first constructor, family) ranges for named calls.
    constructors: Vec<(u32, u32)>,
    modes: HashMap<u32, Vec<Parameter>>,
    count: usize,
    definitions: Vec<Option<k1_arena::ExprId>>,
    families: HashMap<u32, Family>,
    has_parents: bool,
    recursors: HashMap<u32, u32>,
    /// The recursor of `Acc`, on which `decreases` rests. It is no family here,
    /// so only the kernel computes it.
    along_measures: Option<u32>,
    observations: HashMap<u32, (u32, bool)>,
    instances: Trie,
    delta: RegistryDelta,
    reads: std::cell::RefCell<RegistryReads>,
    head_names: std::cell::RefCell<HashMap<u32, String>>,
    links: HashMap<String, (u32, String)>,
    // Operators that the module being replayed knows nothing of.
    unlinked: Vec<String>,
    // Classes that declare operators, and functions with a symbol.
    operator_classes: Vec<u32>,
    notations: Vec<(&'static str, u32)>,
    /// Those of both that a replayed module doesn't know, and instances.
    unknown: heather_k1::hash::HashSet<u32>,
    /// What is declared as `priv`. See [Module::knows].
    private: heather_k1::hash::HashSet<u32>,
    // Compare types the kernel would otherwise compare, to locate a rejection.
    explaining: bool,
    // Format type mismatches and kernel rejections even with imports on demand.
    format_on_demand: bool,
    /// Whether an error left that out. See [Self::told_less].
    told_less: std::cell::Cell<bool>,
    /// What isn't there because its declaration failed. See [Self::leave_out].
    missing: missing::Missing,
    /// The holes found so far, if someone wants all of them. See [Self::list_holes].
    holes: Option<std::cell::RefCell<Vec<Error>>>,
    // Record on-demand editor info (goals, types, block scopes). Off by default.
    record_info: bool,
    info: std::cell::RefCell<Vec<InfoItem>>,
    stop: Option<Stop>,
    steps: u64,
    /// Whether the type expected of a call fills holes before its arguments
    /// are checked. See [Self::retry_forward].
    forward: std::cell::Cell<bool>,
    /// Whether a hole was filled by taking the arguments of two calls as equal,
    /// and whether that is allowed. See [Self::retry_certain].
    presumed: std::cell::Cell<bool>,
    /// Whether a default ran a tactic, which the source here doesn't mention.
    asked: std::cell::Cell<bool>,
    certain: std::cell::Cell<bool>,
    /// Whether another try is for the statement too. See [Self::stating].
    restate: bool,
    /// How the declaration that is being made calls itself, if not in the arms
    /// of a `match` that is its whole body.
    plan: Option<recursion::Plan>,
    /// Look whether a measure works, and declare nothing.
    dry: bool,
    /// What is guessed about the loops of this declaration. See [Self::retry_kept].
    kept: std::cell::RefCell<kept::Found>,
    /// A refusal that belongs where the source of a function is, and the
    /// expressions of the function that is looked at for that.
    blamed: std::cell::RefCell<Option<blame::Blamed>>,
    /// What `read` says about code that could have been better.
    remarks: std::cell::RefCell<Vec<String>>,
    written: std::cell::RefCell<Option<blame::Written>>,
}
impl Default for Module {
    fn default() -> Self {
        // Generated signatures are mostly unique. Avoid indexing and logging
        // their nodes twice (kernel scratch, then signature promotion).
        Self { auto_intern: true, ..Self::with_interning(false) }
    }
}
impl Module {
    /// Select sharing before any caller can retain arena IDs. For long
    /// computations, sharing also bounds conversion work in the kernel.
    pub fn with_interning(intern: bool) -> Self {
        let mut db = k1_arena::Arena::new(intern);
        for i in 0..2 {
            db.intern_level(&k::LevelExpr::constant(i)).unwrap();
        }
        Self {
            grind: Default::default(),
            late: vec![],
            scratch: None,
            registrations: Default::default(),
            producers: Default::default(),
            tactics: None,
            guesses: Default::default(),
            ways: Default::default(),
            intern,
            auto_intern: false,
            // A de Bruijn index is syntax. Its type is still checked in
            // the current context, even when the node itself is shared.
            vars: std::array::from_fn(|i| db.var(i as u32).unwrap()),
            nat: db.make(k1_arena::Tag::Nat, &[]).unwrap(),
            arities: HashMap::default(),
            bars: Default::default(),
            db: db.into(),
            names: Names::default(),
            loops: Default::default(),
            scope: String::new(),
            defaults: HashMap::default(),
            lends: HashMap::default(),
            called: HashMap::default(),
            warnings: Default::default(),
            equations: HashMap::default(),
            constructors: vec![],
            modes: HashMap::default(),
            count: 0,
            definitions: vec![],
            families: HashMap::default(),
            has_parents: false,
            recursors: HashMap::default(),
            along_measures: None,
            observations: HashMap::default(),
            instances: Trie::default(),
            derivations: Default::default(),
            generating: None,
            delta: RegistryDelta::default(),
            reads: Default::default(),
            head_names: Default::default(),
            links: HashMap::default(),
            unlinked: vec![],
            operator_classes: vec![],
            notations: vec![],
            unknown: Default::default(),
            private: Default::default(),
            explaining: false,
            format_on_demand: false,
            told_less: Default::default(),
            missing: Default::default(),
            holes: None,
            record_info: false,
            info: Default::default(),
            stop: None,
            steps: 0,
            forward: Default::default(),
            presumed: std::cell::Cell::new(false),
            asked: std::cell::Cell::new(false),
            certain: Default::default(),
            restate: false,
            plan: None,
            dry: false,
            kept: Default::default(),
            blamed: Default::default(),
            remarks: Default::default(),
            written: Default::default(),
        }
    }
}
impl Module {
    pub fn modifier<'a>(ast: &'a s::Ast<'_>, id: s::DeclId) -> Option<&'a str> {
        ast.syntax.iter().find_map(|item| match item {
            s::Surface::Modifier(root, name) if *root == id => Some(ast[name.kind]),
            _ => None,
        })
    }

    /// The same as [Self::extend_with] for syntax that can change on the way. It
    /// is as before afterwards. Use this to elaborate a file one declaration at
    /// a time: the others copy the file if a declaration in it has class bounds.
    pub fn extend_in_place(&mut self, ast: &mut s::Ast<'_>, accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        let mut tree = Cow::Owned(std::mem::take(ast));
        let result = self.extend_tree(&mut tree, accept);
        *ast = tree.into_owned();
        result
    }

    /// Make what comes next run out of steps as soon as this asks for it.
    pub fn stop_when(&mut self, stop: Option<Stop>) { self.stop = stop; }

    pub fn set_format_on_demand(&mut self, on: bool) { self.format_on_demand = on; }

    /// Whether an error since the last call said less than it can with
    /// [Self::set_format_on_demand]. Most errors with imports on demand only
    /// mean that one is missing, and formatting them takes long.
    pub fn told_less(&self) -> bool { self.told_less.take() }

    fn tells_all(&self) -> bool {
        let all = !self.on_demand() || self.format_on_demand;
        if !all { self.told_less.set(true) }
        all
    }

    /// Go on after a hole, as if a value was there, and keep what it says. A
    /// declaration with a hole still fails.
    pub fn list_holes(&mut self, on: bool) { self.holes = on.then(Default::default); }

    /// The holes since the last call, each once.
    pub fn take_holes(&mut self) -> Vec<Error> {
        let mut found: Vec<Error> = vec![];
        // A declaration can be tried in several ways. The last one knows most.
        for e in self.holes.as_mut().map(|h| std::mem::take(h.get_mut())).unwrap_or_default().into_iter().rev() {
            if !found.iter().any(|old| old.span == e.span) { found.push(e) }
        }
        found
    }

    pub fn set_recording_info(&mut self, on: bool) {
        self.record_info = on;
        self.info.get_mut().clear();
    }

    pub fn take_info(&mut self) -> Vec<InfoItem> {
        std::mem::take(self.info.get_mut())
    }

    fn push_info_item(&self, item: InfoItem) {
        self.info.borrow_mut().push(item);
    }

    fn extend_info(&self, items: Vec<InfoItem>) {
        self.info.borrow_mut().extend(items);
    }

    pub fn arena(&self) -> std::cell::Ref<'_, k1_arena::Arena> {
        self.db.borrow()
    }
    /// What a declaration computes to, as far as its outermost constructor.
    pub fn evaluate(&mut self, id: u32, fuel: &mut k::Fuel) -> k::Result<k::Expr> {
        let universes = self.arity(id);
        self.db.get_mut().evaluate(universes, &[], &k::Node::Const(id, vec![]).expr(), fuel)
    }
    pub fn len(&self) -> usize {
        self.count
    }
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }
    /// Steps that elaboration and the kernel took so far. They are the same on
    /// every machine. Tactics that work outside the solver aren't counted.
    pub fn steps(&self) -> (u64, u64) { (self.steps, self.db.borrow().steps) }
    /// Optional reference representation for differential tests.
    pub fn reference(&self, term: CheckedTerm) -> k::Decl {
        self.reference_input(&Checked::Term(term), term.univ_params).expect("checked root")
    }
    fn arity(&self, id: u32) -> u16 {
        self.arities.get(&id).copied().unwrap_or(0)
    }
    fn record_params(&mut self, ids: std::ops::Range<u32>, n: u16) {
        if n != 0 { self.arities.extend(ids.map(|i| (i, n))); }
    }
    fn register(&mut self, name: &str, id: u32, modes: Vec<Parameter>) {
        self.names.insert(name, id);
        if !modes.is_empty() {
            self.modes.insert(id, modes);
        }
    }
    pub fn extend(&mut self, ast: &s::Ast<'_>) -> std::result::Result<(), Error> {
        self.extend_with(ast, drop)
    }
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        let mut ast = Cow::Borrowed(ast);
        if ast.has_sections() { ast.to_mut().splice_sections(); }
        if let Some((span, message)) = ast.unread().into_iter().next() { return Err(Error { span, message, .."unread form".into() }) }
        self.extend_tree(&mut ast, accept)
    }

    fn extend_tree(&mut self, ast: &mut Cow<'_, s::Ast<'_>>, mut accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        if let Some(e) = ast.errors.first() {
            return Err(Error { span: e.span, .."parse error".into() });
        }
        if ast.has_sections() { ast.to_mut().splice_sections(); }
        if ast.has_rules() { ast.to_mut().add_rules(); }
        // Reuse small working sets across incremental edits and namespace
        // boundaries. No scratch ID is visible after the next reset.
        self.grind.begin(ast, self.count);
        let roots = ast.roots.clone();
        let mut scratch = self.scratch.take().unwrap_or_default();
        scratch.arena.levels.stop = self.stop.clone();
        // A file can introduce prerequisites before its first omega proof.
        // Stage their IDs too: switching arenas after publication is unsafe.
        if self.auto_intern && self.is_empty()
            && ((ast.symbols.contains(&"omega")
                && omega::requested(ast, Span { start: 0, end: u32::MAX }).omega)
                || decreases::has_decreases(ast))
        {
            let mut candidate = Self::with_interning(true);
            candidate.grind.begin(ast, 0);
            candidate.producers.clone_from(&self.producers);
            candidate.names.clone_from(&self.names);
            candidate.scope.clone_from(&self.scope);
            candidate.record_info = self.record_info;
            candidate.holes = self.holes.is_some().then(Default::default);
            candidate.stop = self.stop.clone();
            candidate.format_on_demand = self.format_on_demand;
            candidate.dry = self.dry;
            candidate.explaining = self.explaining;
            candidate.missing = self.missing.clone();
            let mut staged = vec![];
            let result = candidate.items(ast, &roots, &mut |d| staged.push(d), &mut scratch);
            self.steps += scratch.arena.levels.take_steps();
            candidate.steps = self.steps;
            if candidate.tactics.as_ref().is_some_and(|state| state.omega.is_some() || state.decreases.is_some()) {
                let prev_told = self.told_less.get();
                let prev_holes = self.holes.take().map(std::cell::RefCell::into_inner);
                let prev_info = std::mem::take(self.info.get_mut());
                let prev_warnings = std::mem::take(self.warnings.get_mut());
                let prev_remarks = std::mem::take(self.remarks.get_mut());
                *self = candidate;
                self.told_less.set(self.told_less.get() || prev_told);
                if let (Some(dst), Some(mut src)) = (&mut self.holes, prev_holes) {
                    src.extend(std::mem::take(dst.get_mut()));
                    *dst.get_mut() = src;
                }
                if !prev_info.is_empty() {
                    let mut all = prev_info;
                    all.extend(std::mem::take(self.info.get_mut()));
                    *self.info.get_mut() = all;
                }
                if !prev_warnings.is_empty() {
                    let mut all = prev_warnings;
                    all.extend(std::mem::take(self.warnings.get_mut()));
                    *self.warnings.get_mut() = all;
                }
                if !prev_remarks.is_empty() {
                    let mut all = prev_remarks;
                    all.extend(std::mem::take(self.remarks.get_mut()));
                    *self.remarks.get_mut() = all;
                }
                if scratch.arena.small() && scratch.memo.capacity() <= 1024 && scratch.children.capacity() <= 1024 {
                    self.scratch = Some(scratch);
                }
                staged.into_iter().for_each(accept);
                return result.map_err(|e| *e);
            }
            if staged.is_empty() {
                self.told_less.set(self.told_less.get() || candidate.told_less.get());
                self.asked.set(self.asked.get() || candidate.asked.get());
                if let (Some(dst), Some(src)) = (&mut self.holes, candidate.holes) { dst.get_mut().extend(src.into_inner()); }
                self.info.get_mut().extend(candidate.info.into_inner());
                self.warnings.get_mut().extend(candidate.warnings.into_inner());
                self.remarks.get_mut().extend(candidate.remarks.into_inner());
                let reads = candidate.reads.into_inner();
                self.reads.get_mut().classes.extend(reads.classes);
                self.reads.get_mut().tables.extend(reads.tables);
                self.missing = candidate.missing;
                self.names = candidate.names;
                if scratch.arena.small() && scratch.memo.capacity() <= 1024 && scratch.children.capacity() <= 1024 {
                    self.scratch = Some(scratch);
                }
                return result.map_err(|e| *e);
            }
            // Rebuild any accepted prefix in the original arena on failure.
        }
        let _phase = trace::phase("elaborate");
        let result = self.items(ast, &roots, &mut accept, &mut scratch);
        self.steps += scratch.arena.levels.take_steps();
        if scratch.arena.small() && scratch.memo.capacity() <= 1024 && scratch.children.capacity() <= 1024 {
            self.scratch = Some(scratch);
        }
        result.map_err(|e| *e)
    }

    /// Header prefixes are keyed by occurrence, including the source span.
    pub fn qualifier<'a>(ast: &'a s::Ast<'_>, id: s::DeclId) -> &'a [s::Name] {
        let h = match &ast[id].kind.item {
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
            | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => h,
            _ => return &[],
        };
        ast.syntax.iter().find_map(|s| match s {
            s::Surface::Qualifier(n, path) if *n == h.name => Some(path.as_slice()),
            _ => None,
        }).unwrap_or_default()
    }

    /// Report the definitions that the kernel opened since the last call.
    pub(crate) fn count_opened(&self, doing: &'static str) {
        if !trace::watched() { return }
        let Some(found) = k1_arena::tally::take() else { return };
        // The arithmetic that tactics install has no names.
        let made = |id| match self.entry(id) {
            Ok(k::Decl::Def { ty, univ_params, .. }) => format!("#{id} made by a tactic: {}", self.kernel_term(&ty, univ_params, None, vec![], None)),
            _ => format!("#{id}"),
        };
        let name = |id| self.display_name(id).unwrap_or_else(|| match self.arith_op(id) {
            Some(op) => format!("#{id} made by a tactic: {op}"),
            None => made(id),
        });
        trace::opened(doing, found.steps, found.opened.iter().map(|(&id, &k1_arena::tally::Cost { times, steps, time })| (name(id), trace::Opened { times, steps, time })));
    }

    /// What to call a declaration in a list of costs.
    fn title(&self, ast: &s::Ast<'_>, root: s::DeclId) -> String {
        let named = |h: &s::Header| format!("{}{}", self.scope, ast[h.name.kind]);
        match &ast[root].kind.item {
            Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
            | Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..) => named(h),
            Item::Mutual(ids) => ids.first().map_or_else(String::new, |&id| self.title(ast, id)),
            _ => "(other)".into(),
        }
    }

    fn items(
        &mut self, ast: &mut Cow<'_, s::Ast<'_>>, roots: &[s::DeclId],
        accept: &mut dyn FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        if roots.len() > 1 {
            self.names.reserve(roots.len());
        }
        let mut published = Vec::new();
        for &root in roots {
            let start = self.scope.len();
            if let Item::Namespace(n, children) = &ast[root].kind.item {
                self.scope.push_str(ast[n.kind]);
                self.scope.push_str("::");
                let children = children.clone();
                let result = self.items(ast, &children, accept, scratch);
                self.scope.truncate(start);
                result.map_err(|e| e.at(ast[root].span))?;
                continue
            }
            let mut emit = |d: Checked| {
                published.push(d.clone());
                accept(d)
            };
            for n in Self::qualifier(ast, root) {
                self.scope.push_str(ast[n.kind]);
                self.scope.push_str("::");
            }
            self.guesses.get_mut().clear();
            self.presumed.set(false);
            self.asked.set(false);
            self.plan = None;
            let expansion = match self.expand_bounds(ast, root) {
                Ok(expansion) => expansion,
                Err(e) => { self.scope.truncate(start); return Err(e) }
            };
            let first = self.count as u32;
            let outer = trace::watched();
            let mut timed = trace::declaration(|| self.title(ast, root));
            let steps = (scratch.arena.levels.steps(), self.db.get_mut().steps);
            let watched = !outer && trace::watched();
            if watched { k1_arena::tally::start() }
            let result = self.elaborate(ast, root, &mut emit, scratch);
            if watched { self.count_opened("other"); k1_arena::tally::stop() }
            timed.steps(scratch.arena.levels.steps() - steps.0, self.db.get_mut().steps.saturating_sub(steps.1));
            if Self::modifier(ast, root) == Some("priv") { self.private.extend(first..self.count as u32); }
            let result = result.and_then(|()| self.mark_spec(ast, root));
            self.scope.truncate(start);
            expansion.undo(ast);
            result.map_err(|e| self.blame(ast, e).at(ast[root].span))?;
            self.derivations.append(first, &mut published);
        }
        Ok(())
    }

    /// Elaborate a declaration, in the usual way and then in others.
    fn elaborated(&mut self, ast: &s::Ast<'_>, root: s::DeclId, accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        let started = if let Err(e) = self.fresh_parts(ast, root) { Err(e) } else if self.begins_with_tactics(ast, root) { Err(hooks::SYNC.into()) } else { self.item(ast, root, accept, scratch) };
        let result = started
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e))
            .or_else(|e| if self.cant_read(&e) { Err(e) } else { self.retry_forward(ast, root, accept, scratch, e) })
            .or_else(|e| if self.cant_read(&e) { Err(e) } else { self.retry_certain(ast, root, accept, scratch, e) })
            .or_else(|e| if self.cant_read(&e) { Err(e) } else { self.retry_kept(ast, root, accept, scratch, e) })
            .or_else(|e| self.explain(ast, root, accept, scratch, e));
        self.forget_kept();
        result
    }

    /// What `read` says about the loops that it could have made better code for, and why it didn't.
    pub fn remarks(&self) -> Vec<String> { self.remarks.borrow().clone() }

    /// Whether `read` refused the function that it is about. The other ways only differ in how the
    /// declaration here is elaborated, so they must not lead to other code.
    fn cant_read(&self, e: &Error) -> bool { self.blamed.borrow().as_ref().is_some_and(|b| b.message == e.message) }

    /// Arguments are checked from left to right, and what is expected of a
    /// call comes last. If that leaves a hole or meets a type that isn't known
    /// yet, start with what is expected instead.
    ///
    /// Several threads can check a module, and all but one take a theorem as it is
    /// stated. So whatever can be stated gets this second try, with a proof or without.
    #[cold]
    fn retry_forward(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        if self.forward.get() || original.is_lost() || !original.stating && !matches!(ast[root].kind.item, Item::Theorem(..) | Item::Fn(..)) { return Err(original) }
        (*self.forward.get_mut(), self.restate) = (true, original.stating);
        let result = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        (*self.forward.get_mut(), self.restate) = (false, false);
        result.map_err(|_| original)
    }

    /// `f(?a)` can equal `f(b)` for other values of `?a` than `b`. If a proof
    /// fails after `b` was chosen, try again without such choices.
    #[cold]
    fn retry_certain(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        if !self.presumed.get() || matches!(ast[root].kind.item, Item::Namespace(..))
            || original.resource && original.message == LONG_CERTIFICATE { return Err(original) }
        (*self.certain.get_mut(), self.restate) = (true, original.stating);
        let result = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        (*self.certain.get_mut(), self.restate) = (false, false);
        // If a hole has no other answer than the guess that the kernel refused,
        // the hole is what to look at.
        result.map_err(|again| if original.message == REJECTED && again.is_hole() { again } else { original })
    }

    /// The kernel rejects a whole declaration. Elaborate it again, comparing
    /// every type here, to report the expression at fault.
    #[cold]
    fn explain(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, rejected: Box<Error>,
    ) -> Result<()> {
        // Nothing asks the kernel about a declaration with a hole, so something
        // else in it can be wrong too.
        let hole = self.holes.is_some() && rejected.is_from_hole();
        if !hole && (rejected.message != REJECTED || rejected.resource) || !self.tells_all() {
            return Err(rejected);
        }
        self.explaining = true;
        let again = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        self.explaining = false;
        if hole { return again.map_err(|found| if found.is_from_hole() || found.message == kept::AGAIN { rejected } else { found }) }
        again.map_err(|found| match found.shown {
            Some(_) => Box::new(Error { message: rejected.message, ..*found }),
            None => rejected,
        })
    }

    /// Elaborate what a declaration states. Another try is for its proof, so the
    /// statement is read as it was the first time, unless that is what failed.
    /// It could be written differently otherwise, depending on the proof, and
    /// whoever takes the theorem as stated knows nothing of that.
    fn stating<T>(&self, read: impl FnOnce() -> Result<T>) -> Result<T> {
        let ways = [&self.forward, &self.certain];
        let set = ways.map(|way| way.replace(self.restate && way.get()));
        let result = read();
        for (way, set) in ways.into_iter().zip(set) { way.set(set); }
        result.map_err(|e| Box::new(Error { stating: true, ..*e }))
    }

    /// Whether a `?` was found in this declaration.
    fn has_holes(&self) -> bool { self.holes.as_ref().is_some_and(|found| !found.borrow().is_empty()) }

    fn item_once(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        let warnings = self.warnings.get_mut().len();
        let result = if !trace::watched() {
            self.item_now(ast, root, accept, scratch)
        } else {
            let _whole = trace::span("the whole declaration", None, String::new);
            let result = self.item_now(ast, root, accept, scratch);
            if let Err(e) = &result { trace::annotate(e.message.to_string(), 0, trace::Outcome::Failed, 0) }
            result
        };
        if result.is_err() { self.warnings.get_mut().truncate(warnings); }
        result
    }
    fn item_now(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        let item = &ast[root].kind.item;
        match item {
            Item::Axiom(..) if let Some(request) = derive_wire::request(ast, root)? => {
                return self.generate(ast, request, accept, scratch).map_err(|e| e.at(ast[root].span))
            }
            Item::Register(table, path) => return self.register_entry(ast, root, *table, path),
            Item::LinkedDesignation(op, path) => return self.link(ast, root, *op, path),
            _ => {}
        }
        let Scratch { arena, ctx, memo, children } = scratch;
        arena.reset();
        ctx.clear();
        memo.clear();
        children.clear();
        if matches!(
            item,
            Item::Mutual(_) | Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..)
        ) {
            if let Item::Mutual(ids) = item && ast.is_recursion(root) { return self.together(ast, ids, accept, scratch) }
            ensure(!ast[root].kind.instance, "instance block")?;
            let cp = self.db.get_mut().checkpoint();
            if let Some(members) = ast.arguments_of(root) {
                return self.arguments(ast, root, members, accept, scratch).inspect_err(|_| {
                    self.db.get_mut().rewind(cp).expect("unpublished block");
                })
            }
            let block = self.block(ast, item, arena, ctx, accept).inspect_err(|_| {
                self.db.get_mut().rewind(cp).expect("unpublished block");
            })?;
            accept(block);
            return Ok(());
        }
        // An axiom with a measure is a theorem whose proof was left out.
        if !matches!(item, Item::Axiom(..)) && let Some(measure) = decreases::measure_for(ast, root) {
            return match item {
                Item::Fn(h, t, b) | Item::Theorem(h, t, b) => {
                    self.decreases_fn(ast, root, h, *t, *b, measure, accept, scratch)
                }
                _ => Err(Box::<Error>::from("only a function or a theorem can have `decreases`").at(ast[measure].span)),
            };
        }
        let (h, t, b) = match item {
            Item::Fn(h, t, b) | Item::Theorem(h, t, b) => (h, *t, Some(*b)),
            Item::Axiom(h, t) => (h, *t, None),
            _ => return Err("unsupported declaration".into()),
        };
        let anonymous = ast[root].kind.instance && ast[h.name.kind] == "instance"
            && ast.syntax.iter().any(|s| matches!(s, s::Surface::Instance(id) if *id == root));
        let name = if anonymous && let Some(target) = self.generating { format!("{}::show", self.global_name(target)).into() }
            else if anonymous { format!("$instance{}", self.len()).into() }
            else { self.qualified(ast[h.name.kind]) };
        if self.written.get_mut().is_none() { self.fresh(&name).map_err(|e| e.at(h.name.span))?; }
        arena.levels.bind(ast, &[h])?;
        let mut el = Elab::new(ast, self, arena, ctx, children);
        el.naming = (!anonymous).then_some((h.name.kind, "declaration"));
        let instance = ast[root].kind.instance;
        let function = matches!(item, Item::Fn(..));
        let module = el.module;
        let defaults = module.stating(|| el.header(h, function && !instance))?;
        let (ty, body, lends, key, mut found) = el.run_and_harvest(|el| {
            let lends = if function { Lends::of(ast, &h.params, t) } else { None };
            let ty = module.stating(|| {
                let mut ty = if function { el.ty(t, 0)?.0 } else { el.claimed(t, &h.params)? };
                if let Some(lends) = &lends {
                    ty = el.returned(ty, lends.answers(), &el.lent_params(&h.params))?;
                    el.own = Some((h.name.kind, lends.clone()));
                }
                if !function { el.settle_statement()?; }
                if !el.unfilled.is_empty() { el.fill_statement()?; }
                el.a.finish_statement(module)?;
                Ok(ty)
            })?;
            if let Some((_, what)) = &mut el.naming { *what = if function { "function" } else { "theorem" }; }
            if el.module.record_info { el.note_header(h, ty); }
            el.proving = matches!(item, Item::Theorem(..));
            // Only a direct match body can use its minors as the
            // function's recursive results. Nested computations cannot.
            let plan = el.module.plan;
            if let Some(body) = b {
                let tail = strip_wrappers(ast, body);
                el.recursive_defaults = &defaults;
                el.function = match ast[tail].kind {
                    _ if plan.is_some() => Some((h, body)),
                    X::Match(scrutinee, ..) => Some((h, scrutinee)),
                    _ => None,
                };
            }
            let whole = |el: &mut Elab<'_, '_>, i| match plan {
                Some(recursion::Plan::Cases(p)) => el.by_cases(p, i, ty),
                None => el.check_body(i, ty, &h.params, lends.as_ref()),
            };
            // An import can come without its body.
            let mut body = if anonymous && let Some(i) = b {
                let X::Call(_, fields) = &ast[i].kind else { return Err("instance fields".into()) };
                Some(el.dictionary(ty, fields)?)
            } else if let Some(i) = b && !function && let Some(x) = el.changing_proof(i, ty, &h.params)? {
                Some(x)
            } else if let Some(i) = b {
                Some(match el.undoing(|r| r.as_ref().is_err_and(|e| e.message == NOT_A_PART), |el| whole(el, i))? {
                    Ok(x) => x,
                    Err(e) if e.message == NOT_A_PART => {
                        el.deep = true;
                        el.recursive_parent = None;
                        whole(el, i)?
                    }
                    Err(e) => return Err(e),
                })
            } else { None };
            let resolved = el.resolve();
            let holes = !el.passed.is_empty();
            el.describe_passed();
            resolved?;
            el.settle_kept(holes)?;
            el.all_filled()?;
            el.link_universes()?;
            if let (Some(parent), Some(term)) = (el.recursive_parent, body) {
                let term = el.a.zonk(term)?;
                body = Some(el.a.close_recursive_fold(el.module, term, parent)?);
            }
            let key = if instance {
                ensure(
                    h.params.iter().all(|p| p.kind.mode != Mode::Explicit),
                    "explicit instance argument",
                )?;
                let t = el.a.zonk(ty)?;
                Some(el.a.key(el.module, t)?)
            } else {
                None
            };
            el.a.settle_links(el.module)?;
            let found = std::mem::take(&mut el.loops);
            Ok((ty, body, lends, key, found))
        })?;
        let univ_params = arena.levels.generalize()?;
        if matches!(item, Item::Theorem(..)) { arena.settle_proof(ty)?; }
        arena.finish()?;
        let mut named = match (item, b) {
            (Item::Fn(..), Some(b)) if !instance => self.named_loops(ast, h, &name, b, &mut found, arena)?,
            _ => vec![],
        };
        if let Some(mut written) = self.written.take() {
            let loops: Vec<_> = named.iter().filter_map(|l| Some((l.found.term, self.names.get(&l.name)?, ast[l.found.stmt].span))).collect();
            let end = written.finish(self, ast, arena, &loops);
            *self.written.get_mut() = Some(written);
            return Err(end)
        }
        let ty = arena.zonk(ty)?;
        let mut body = body.map(|x| arena.zonk(x)).transpose()?;
        if !named.is_empty() {
            let same = &mut loops::Settled::default();
            for loops::Named { found, .. } in &mut named {
                for x in [&mut found.term, &mut found.ty, &mut found.equation.0, &mut found.equation.1] { *x = arena.settled(*x, same, 0)? }
            }
            body = body.map(|x| arena.settled(x, same, 0)).transpose()?;
        }
        self.settled()?;
        let cp = self.db.get_mut().checkpoint();
        let exporting = trace::phase("export");
        let inputs = (|| {
            let loops = self.export_loops(&named, arena, memo, univ_params)?;
            let defaults = self.export_defaults(ast, h, arena, defaults.clone(), memo, univ_params)?;
            let mut export = |x| arena.export(self, x, memo, 0);
            let mut ty = export(ty)?;
            let mut body = body.map(export).transpose()?;
            // Export each domain independently of the depth of the telescope.
            for &(_, dom) in ctx.iter().rev() {
                let dom = arena.zonk(dom)?;
                let dom = arena.export(self, dom, memo, 0)?;
                ty = self.db.get_mut().make(k1_arena::Tag::Pi, &[dom, ty])?;
                if let Some(x) = body {
                    body = Some(self.db.get_mut().make(k1_arena::Tag::Lam, &[dom, x])?);
                }
            }
            Ok((ty, body, defaults, loops))
        })();
        let (ty, body, defaults, loops) = match if self.has_holes() { Err(HAS_HOLE.into()) } else { inputs } {
            Ok(pair) => pair,
            Err(e) => {
                self.db.get_mut().rewind(cp).expect("unpublished inputs");
                return Err(e);
            }
        };
        let decl = match body {
            Some(b) if matches!(item, Item::Fn(..)) => Decl::Def(ty, b),
            Some(b) => Decl::Theorem(ty, b),
            None => Decl::Axiom(ty),
        };
        let checked = Checked::Term(CheckedTerm { decl, univ_params });
        drop(exporting);
        let checking = trace::phase_of(trace::KERNEL, "declarations");
        let id = if !loops.is_empty() || self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
            self.publish(univ_params, &loops, &checked, arena.fuel, accept)
                .map(|range| range.start)
                .inspect_err(|e| if self.db.get_mut().rewind(cp).is_err() { panic!("the copy had no error, but here part of the batch is in: {e:?}") })
        } else {
            self.db.get_mut().add_checked(cp, univ_params, decl, arena.fuel)
        };
        drop(checking);
        self.count_opened("declarations");
        let id = id.map_err(|e| {
                let msg = if e == k::Error::Depth {
                    "K1 depth limit exceeded checking declaration"
                } else if e == k::Error::Fuel && arena.fuel == CERTIFICATE_GAS {
                    LONG_CERTIFICATE
                } else { REJECTED };
                Error::kernel(e, msg).at(b.map_or(ast[t].span, |i| ast[i].span))
            })?;
        if univ_params != 0 {
            self.arities.insert(id, univ_params);
        }
        self.count = id as usize + 1;
        self.register_loops(id, univ_params, named);
        if matches!(item, Item::Theorem(..)) {
            self.grind.publish(self.db.get_mut(), id, ty);
        }
        if let Decl::Def(_, body) = decl { self.unfolds(id, body); }
        // An axiom can be a theorem that another thread proves, so it has what a theorem has.
        let modes = decreases::modes(ast, h);
        if let Some(key) = key {
            self.add_instance(key, id, modes.iter().map(|p|p.mode).collect());
        }
        self.register(&name, id, modes);
        self.declare_notation(ast, h, id)?;
        if !defaults.is_empty() { self.defaults.insert(id, defaults); }
        if let Some(lends) = lends { self.lends.insert(id, lends); }
        if function { self.called.insert(id, Called::of(ast, h)); }
        accept(checked);
        Ok(())
    }

    /// The body that a definition unfolds to.
    fn unfolds(&mut self, id: u32, body: k1_arena::ExprId) {
        let i = id as usize;
        if self.definitions.len() <= i { self.definitions.resize(i + 1, None); }
        self.definitions[i] = Some(body);
    }

    fn add_instance(&mut self, key: Vec<instance::Head>, id: u32, modes: Vec<Mode>) {
        let heads = key.iter().map(|&h| self.head_name(h)).collect::<Vec<_>>();
        let (priority, specificity) = self.instances.insert(key, id, modes);
        self.delta.instances.push(registry::InstanceRow {
            class_sym: heads[0].clone(), heads: heads[1..].to_vec(), decl_id: id, priority, specificity,
        });
    }
}

#[derive(Clone)]
struct InferredType {
    term: E,
    level: u32,
    ctx: std::rc::Rc<Vec<(Option<SymId>, E)>>,
}

// Absolute context positions. Use the resolved scrutinee even when
// parentheses or a pattern binder hide the original parameter name.
#[derive(Clone)]
struct Child {
    parameter: usize,
    field: usize,
    ih: usize,
    varied: u64,
    // How many arguments the field takes before it is a smaller value.
    arity: usize,
    // For a function that collects the results at all parts: where in the
    // hypothesis those for this field are, `true` for a second component.
    below: Option<Vec<bool>>,
}

/// An argument that waits for its type. The hole stands for it meanwhile.
#[derive(Clone)]
struct Late {
    source: Index,
    ty: E,
    hole: E,
    depth: usize,
    /// See [scope::Unfilled::proof].
    proof: bool,
    // Why the first try failed, and how much of the type was unknown then.
    failed: Option<(Box<Error>, usize)>,
}

struct Elab<'a, 'b> {
    ast: &'a s::Ast<'a>,
    module: &'b Module,
    function: Option<(&'a s::Header, Index)>,
    /// The parameter for whose constructors the body is elaborated.
    cases: Option<recursion::Cases>,
    /// The parts of a pattern `(errors: e, out: o)`, in the order of the type.
    ordered: HashMap<s::PatId, std::rc::Rc<[s::PatId]>>,
    /// The declaration that is being made: its name, and what it is once its type is known.
    naming: Option<(SymId, &'static str)>,
    // Whether it calls itself on parts of parts.
    deep: bool,
    recursive_defaults: &'b [(usize, defaults::Given)],
    recursive_parent: Option<u32>,
    late: Vec<Late>,
    /// Whether the goal around this place still has to say what is unknown in it.
    waiting: bool,
    /// Whether what fails here is tried again once more is known.
    again: bool,
    /// While [Self::look_for_receiver] reads an argument once more.
    looking: bool,
    /// The sides of proofs by `Refl()` in such a place, with the types of the
    /// context, to be matched when nothing else fills them.
    guesses: Vec<ask::Sides>,
    /// Holes that nothing filled so far. A later argument of a call around
    /// them still can.
    unfilled: Vec<scope::Unfilled>,
    /// Whether what is checked here is only there to prove something, so that
    /// nothing can depend on which proof it is.
    proving: bool,
    /// Whether `_` may stay open, for a tactic that takes it as a variable.
    open_holes: bool,
    /// Nothing else will say what is still unknown, so a tuple is a `Pair`.
    guessing: bool,
    /// The type expected of the call that is elaborated next, if that comes
    /// before its arguments, and whether that holds for any kind of call.
    aim: Option<(E, bool)>,
    /// The call that is read again from its goal. See [Self::led_by_goal].
    led: Option<Index>,
    children: &'b mut Vec<Child>,
    // The matches around this place, one entry for each constructor.
    splits: Vec<nominal::Split>,
    a: &'b mut Arena,
    lets: Vec<(Option<SymId>, usize, E, E)>,
    /// While a tactic runs, the proofs in bars that it sees.
    first: Option<bars::First>,
    pending: Vec<instance::Goal>,
    inferred: Vec<InferredType>,
    locals: Vec<usize>,
    // Context positions of what the conditions around this place said.
    facts: Vec<usize>,
    // The function being defined, if by a measure. Its callback is a fact too.
    measured: Option<decreases::Measured<'a>>,
    // The loops found so far, inner ones before those around them.
    loops: Vec<loops::Found>,
    // The conditions chosen by, each with the types of its context.
    choices: Vec<(Box<[E]>, condition::Condition)>,
    // What this function itself lends, by its name.
    own: Option<(SymId, Lends)>,
    // The calls of this statement that lent something, with the depth of the
    // context and their answers.
    ran: Vec<(Index, usize, (E, E))>,
    // The `&mut` arguments and the head of the call that is running.
    open: Vec<Index>,
    // How the arms of the matches around this place end.
    ends: Vec<(Index, std::rc::Rc<leave::Ended<'a>>)>,
    // What this place can leave: the function, and the loops in it that can
    // end early. Nothing in a function without `return` or `?`.
    targets: Vec<leave::Target>,
    // Where a match put a variable that it generalized, by context position.
    moved: Vec<(usize, usize)>,
    // The names of the equations in `match h: x { … }` around this place.
    equations: Vec<SymId>,
    // Where the context has the equations of the arms around this place, and
    // which come from a `match` that doesn't name them.
    arms: Vec<(usize, bool)>,
    // The names declared with `mut`.
    vars: Vec<SymId>,
    // The operators that the class being declared gives a meaning to, with the
    // context positions of their fields. Its later fields can use them.
    symbols: Vec<(String, usize)>,
    /// The parameters written `op as ⋄`, or with an operator, by context position.
    signs: Vec<(&'static str, usize)>,
    // What decides the types of names bound to numbers.
    guessed: Vec<guess::Guess>,
    /// The types of what stands below an `apply`, with the depth of their context.
    below: Vec<(s::StmtId, (E, usize))>,
    /// The next term to check is an argument, and what it leaves open can wait
    /// for the arguments after it.
    leaves: bool,
    /// Holes that were passed, to say more about them at the end.
    passed: Vec<tactics::Passed>,
    /// Where the context has the argument of an operator on functions.
    points: Vec<usize>,
    /// Operands that are no functions, found out for the operator around them.
    values: heather_k1::hash::HashSet<Index>,
    /// Where the context has the variables of a loop as a round starts.
    starts: Vec<(usize, SymId)>,
    /// Where it has the proofs of what the loops around this place keep, and
    /// what those before it kept.
    kept_at: Vec<kept::Known>,
    after: Vec<kept::After>,
    /// Where the context has a variable in place of what such a loop gave.
    results: Vec<usize>,
    /// A guess is tried, and nobody reads why it fails.
    guessing_kept: bool,
    /// There are many more guesses, so `omega` has one try for each.
    one_try: bool,
    /// An entry in scope that the tactics don't see then.
    unread: Option<usize>,
    /// What `omega` read there last.
    read_before: std::cell::RefCell<Option<tactics::facts::Read>>,
    notes: Vec<info::RawNote>,
    /// Binder source spans keyed by `ctx` depth (populated only when `record_info`).
    ctx_spans: Vec<(usize, SymId, s::Span)>,
    /// Binder source spans keyed by `lets` index (populated only when `record_info`).
    let_spans: Vec<(usize, SymId, s::Span)>,
    block_end: u32,
    ctx: &'b mut Vec<(Option<SymId>, E)>,
}
impl<'a, 'b> Elab<'a, 'b> {
    /// At the start of a declaration, with nothing found yet.
    fn new(ast: &'a s::Ast<'a>, module: &'b Module, a: &'b mut Arena, ctx: &'b mut Vec<(Option<SymId>, E)>, children: &'b mut Vec<Child>) -> Self {
        Self {
            ast, module, a, ctx, children,
            splits: vec![],
            symbols: vec![],
            signs: vec![],
            notes: vec![],
            ctx_spans: vec![],
            let_spans: vec![],
            block_end: 0,
            function: None,
            cases: None,
            ordered: HashMap::default(),
            naming: None,
            deep: false,
            recursive_defaults: &[],
            recursive_parent: None,
            late: vec![],
            waiting: false,
            again: false,
            looking: false,
            guesses: vec![],
            unfilled: vec![],
            proving: false,
            open_holes: false,
            guessing: false,
            aim: None,
            led: None,
            lets: vec![],
            first: None,
            pending: vec![],
            inferred: vec![],
            locals: vec![],
            facts: vec![],
            measured: None,
            loops: vec![],
            choices: vec![],
            own: None,
            ran: vec![],
            open: vec![],
            ends: vec![],
            targets: vec![],
            moved: vec![],
            equations: vec![],
            arms: vec![],
            vars: vec![],
            guessed: vec![],
            below: vec![],
            leaves: false,
            passed: vec![],
            starts: vec![],
            kept_at: vec![],
            after: vec![],
            results: vec![],
            guessing_kept: false,
            one_try: false,
            unread: None,
            read_before: Default::default(),
            points: vec![],
            values: heather_k1::hash::HashSet::default(),
        }
    }
}
impl<'a> Elab<'a, '_> {
    fn params(&mut self, ps: &[s::Node<s::Param>], d: usize) -> Result<u32> {
        self.parameters(ps, d, false)
    }
    fn parameters(&mut self, ps: &[s::Node<s::Param>], d: usize, mutable: bool) -> Result<u32> {
        let start = self.ctx.len();
        ensure(start + ps.len() <= 256, "telescope too long")?;
        let mut level = 0;
        for p in ps {
            let name = Some(p.kind.name.kind);
            ensure(
                (matches!(p.kind.mode, Mode::Explicit | Mode::Implicit | Mode::Annotated | Mode::Inst)
                    || mutable && p.kind.mode == Mode::Mut)
                    && !self.ctx[start..].iter().any(|x| x.0 == name),
                "bad parameter",
            )?;
            let lent = self.marked(p.kind.ty);
            if lent.is_some() {
                let why = if !mutable { if d == 0 { "only a `fn` takes `&mut`. Leave it out here" } else {
                        "`&mut` goes on a parameter of a `fn`, or in the type of a field that is a function. Here, take the value and return the new one" } }
                    else if p.kind.mode == Mode::Mut { "`&mut` lets the body change this parameter, so leave out the `mut` before it" }
                    else if p.kind.mode != Mode::Explicit { "only an explicit parameter can be `&mut`" }
                    else { "" };
                if !why.is_empty() { return Err(tactics::err(why).at(self.ast[p.kind.ty].span)) }
            }
            let (a, l) = if matches!(self.ast[p.kind.ty].kind, X::InferredSort) {
                let u = self.a.levels.generic(p.kind.name.kind)?;
                (self.a.put(Sort(u))?, self.a.levels.add(u, 1)?)
            } else { self.ty(lent.unwrap_or(p.kind.ty), d + 1)? };
            if p.kind.mode == Mode::Inst {
                self.locals.push(self.ctx.len())
            }
            self.ctx.push((name, a));
            if self.module.record_info {
                self.bind_ctx_span(self.ctx.len() - 1, p.kind.name.kind, p.kind.name.span);
            }
            self.declare_sign_of(p.kind.name)?;
            level = self.a.levels.max(level, l)?;
        }
        Ok(level)
    }
    fn ty(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        self.ty_inner(i, d).map_err(|e| e.at(self.ast[i].span))
    }
    fn ty_inner(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        if self.marked(i).is_some() {
            return Err(tactics::err("`&mut` isn't part of a type here. It goes on a parameter of a `fn`, or in the type of a field that is a function"))
        }
        let outer = std::mem::replace(&mut self.proving, false);
        let found = self.infer(i, d + 1);
        self.proving = outer;
        let (x, t) = found?;
        let t = self.a.whnf(self.module, t, d)?;
        let (x, l) = if let Sort(l) = self.a.get(t) { (x, l) } else {
            let claim = self.as_claim(i, x, t, d)?.ok_or("expected type")?;
            (claim, self.carrier_level(claim, d)?)
        };
        // A term checked against this type must see which instances it uses.
        if !self.pending.is_empty() { self.resolve_known()?; }
        Ok((x, l))
    }
    fn check(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        self.check_at(i, t, d, false)
    }
    fn check_at(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        if self.module.record_info { self.note_expected(self.ast[i].span, t); }
        if trace::watched() { return self.traced("check", Some(i), String::new(), |el| el.check_now(i, t, d, body)) }
        self.check_now(i, t, d, body)
    }
    fn check_now(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        if !matches!(self.ast[i].kind, X::Call(..)) || self.module.forward.get() || self.a.open_head(t) { return self.check_once(i, t, d, body) }
        let leaves = self.leaves;
        match self.tried(|el| el.check_once(i, t, d, body))? {
            Err(e) if self.can_lead(i, t, &e)? => self.led_by_goal((i, t), leaves, d, body)?.map_err(|_| e),
            found => found,
        }
    }

    /// Whether to read a call again that failed. Its arguments said what is left
    /// out in it, and then the whole or one of them didn't fit.
    #[cold]
    fn can_lead(&mut self, i: Index, t: E, e: &Error) -> Result<bool> {
        if e.message != "type mismatch" { return Ok(false) }
        let X::Call(_, args) = &self.ast[i].kind else { return Ok(false) };
        let own = args.iter().map(|a| a.kind.value).chain([i]).any(|x| [x, strip_groups(self.ast, x)].iter().any(|&x| self.ast[x].span == e.span));
        // A goal with holes can be compared in part. Whether that was right shows
        // only later, and somebody comes back here then.
        Ok(own && !(self.again && self.a.unsolved(t)? != 0))
    }

    /// `f(_, _, h)`, where the goal says what is left out, and then `h` is checked
    /// against that. With `h: x = y`, a proof of `y <= x` by `le_of_eq(_, _, h)`
    /// takes `h` turned round, which only the goal can tell.
    #[cold]
    fn led_by_goal(&mut self, (i, t): (Index, E), leaves: bool, d: usize, body: bool) -> Result<std::result::Result<E, Box<Error>>> {
        let outer = self.led.replace(i);
        let found = self.tried(|el| {
            el.leaves = leaves;
            el.check_once(i, t, d, body)
        });
        self.led = outer;
        found
    }

    fn check_once(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        let (base, leave) = ((self.late.len(), self.guesses.len()), std::mem::take(&mut self.leaves));
        let x = self.check_inner(i, t, d, body).map_err(|e| e.at(self.ast[i].span));
        if let Ok(x) = x { self.wrote(x, i) }
        if !leave || x.is_err() { return self.close(base, x, d) }
        self.settle(base, true, d)?;
        x
    }

    /// Run `f` as one part of the watched declaration.
    #[cold]
    fn traced<T>(&mut self, name: &'static str, at: Option<Index>, detail: String, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let at = at.map(|i| self.ast[i].span).map(|s| (s.start, s.end));
        let (span, steps) = (trace::span(name, at, || detail), self.a.levels.steps());
        let result = f(self);
        let outcome = if result.is_err() { trace::Outcome::Failed } else { trace::Outcome::Done };
        span.end(outcome, self.a.levels.steps() - steps);
        result
    }

    /// Check an argument. One that needs a type which later arguments or the
    /// goal still have to supply is left open for [Self::settle]. `rest` is the
    /// type of the call after it.
    fn argument(&mut self, mut i: Index, (t, rest): (E, Rest<'_>), d: usize) -> Result<E> {
        while let X::Group(x) = self.ast[i].kind && !self.is_named_goal(i, x) { i = x; }
        let hole = match &self.ast[i].kind {
            X::Hole(None) => self.implicit(t)?,
            X::Lambda(ps, _) if self.awaits_domain(ps, t, d)? => self.a.fresh(self.ctx, t)?,
            _ if self.a.unsolved(t)? == 0 => return self.while_waiting(false, |el| el.check(i, t, d)),
            X::Call(h, args) if args.is_empty() && self.unbound(*h, "Refl") => self.a.fresh(self.ctx, t)?,
            // Not one that a later argument's type mentions: that would be solved
            // for it. The type of the whole call is compared with the goal.
            _ if self.is_open_literal(i, t, d)? && !self.a.arguments_need(rest.rest, d)? => self.a.fresh(self.ctx, t)?,
            // `Some(0)` still has a number that waits for its type.
            _ => match self.while_waiting(true, |el| el.first_tried(|el| { el.leaves = true; el.check(i, t, d) }))? {
                Ok(x) => return Ok(x),
                Err(e) => return self.postpone(i, t, e),
            },
        };
        let proof = self.proving && !self.gives_data(rest);
        self.late.push(Late { source: i, ty: t, hole, depth: self.ctx.len(), proof, failed: None });
        Ok(hole)
    }

    /// Leave an argument until the type of the whole call has been compared
    /// with what is expected.
    fn leave(&mut self, mut source: Index, (ty, rest): (E, Rest<'_>), d: usize) -> Result<E> {
        while let X::Group(x) = self.ast[source].kind && !self.is_named_goal(source, x) { source = x; }
        if self.a.unsolved(ty)? == 0 { return self.argument(source, (ty, rest), d) }
        let hole = if matches!(self.ast[source].kind, X::Hole(None)) { self.implicit(ty)? } else { self.a.fresh(self.ctx, ty)? };
        let proof = self.proving && !self.gives_data(rest);
        self.late.push(Late { source, ty, hole, depth: self.ctx.len(), proof, failed: None });
        Ok(hole)
    }

    /// Compare the type of a call with what is expected, if that says something.
    fn aim_at(&mut self, ty: E, aim: Option<E>) -> Result<()> {
        let Some(aim) = aim else { return Ok(()) };
        if self.a.unsolved(ty)? != 0 { let _ = self.tried(|el| el.equate(ty, aim))?; }
        Ok(())
    }

    /// Check a part of a pair. The other one, whose type is `rest`, can say
    /// what `_` is.
    fn component_of(&mut self, i: Index, (t, rest): (E, E), d: usize) -> Result<E> {
        if matches!(self.ast[i].kind, X::Hole(None)) || self.a.unsolved(t)? != 0 { self.argument(i, (t, rest.into()), d) } else { self.check(i, t, d) }
    }

    fn check_tuple(&mut self, i: Index, xs: &[Index], t: E, d: usize, body: bool) -> Result<E> {
        let mut t = t;
        if let Some(names) = self.ast.labels_of(i) {
            if let Some((own, plain)) = self.a.part_names(self.module, t)? {
                let found: Vec<_> = names.iter().map(|n| self.ast[n.kind]).collect();
                if found != own { return Err(self.other_names(&found.join(", "), &own.join(", ")).at(self.ast[i].span)) }
                t = plain;
            } else {
                let goal = self.a.whnf(self.module, t, d)?;
                if self.library_pair(goal)?.is_none() { return self.check_inferred(i, t, d, body) }
            }
        }
        let mut goal = self.a.built(self.module, t, d)?;
        // `(a, b, c)` is `(a, (b, c))`.
        if xs.len() > 2 {
            if self.library_pair(goal)?.is_none() { return self.check_inferred(i, t, d, body) }
            return self.tuple(i, xs, t, d);
        }
        if self.guessing && self.a.open_head(goal) && let Some(pair) = self.module.known("Pair") {
            let (mut pair, mut ty) = self.global(pair, None)?;
            while let Pi(a, b) = self.a.get(ty) {
                let x = self.implicit(a)?;
                pair = self.a.put(App(pair, x))?;
                ty = self.a.sub(b, x)?;
            }
            self.equate(goal, pair)?;
            goal = pair;
        }
        if let Some((make, first)) = self.library_pair(goal)? {
            let Pi(a, rest) = self.a.get(first) else { return Err("expected a pair".into()) };
            let x = self.component_of(xs[0], (a, rest), d + 1)?;
            let rest = self.a.supply(self.module, rest, x)?;
            let Pi(b, last) = self.a.get(rest) else { return Err("expected a pair".into()) };
            let y = self.component_of(xs[1], (b, last), d + 1)?;
            return self.a.apply(make, &[x, y]);
        }
        let Sigma(a, b) = self.a.get(goal) else {
            // The type of an argument can become known later.
            if self.waiting && self.a.open_head(goal) { return Err("expected Sigma or Pair".into()) }
            return self.check_inferred(i, t, d, body)
        };
        let x = self.component_of(xs[0], (a, b), d + 1)?;
        let b = self.a.supply(self.module, b, x)?;
        let y = self.component_of(xs[1], (b, t), d + 1)?;
        self.a.put(Pair(t, x, y))
    }

    /// `(a, b, c)` as a value of `t`, which has to be `A × (B × C)`.
    fn tuple(&mut self, i: Index, xs: &[Index], t: E, d: usize) -> Result<E> {
        let [first, others @ ..] = xs else { return Err("expected a pair".into()) };
        if others.is_empty() { return self.check(*first, t, d + 1) }
        let goal = self.a.built(self.module, t, d)?;
        let Some((make, ty)) = self.library_pair(goal)? else {
            let ty = self.format_local(t, self.ctx.len());
            return Err(tactics::err(format!("`(a, b, c)` is `(a, (b, c))`, and here the last {} parts have to make one `{ty}`", xs.len())).at(self.ast[i].span))
        };
        let Pi(a, rest) = self.a.get(ty) else { return Err("expected a pair".into()) };
        let x = self.component_of(*first, (a, rest), d + 1)?;
        let rest = self.a.supply(self.module, rest, x)?;
        let Pi(b, _) = self.a.get(rest) else { return Err("expected a pair".into()) };
        let y = self.tuple(i, others, b, d + 1)?;
        self.a.apply(make, &[x, y])
    }

    /// Whether this is a number, or `[a, b]`, of a type that something else has
    /// to tell. It is one of `Nat`, or a list, if nothing does.
    fn is_open_literal(&mut self, i: Index, t: E, d: usize) -> Result<bool> {
        // Looking for a name imports it, so that comes last.
        let others = |el: &Self| el.has_declared() || el.module.library(operators::HOME, "Operator::Literal").is_some();
        let open = if self.only_numbers(i) { others(self) } else { self.only_listed(i) && self.others_from_lists() };
        if !open { return Ok(false) }
        let t = self.a.whnf(self.module, t, d)?;
        Ok(self.a.open_head(t))
    }

    fn while_waiting<T>(&mut self, waiting: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.waiting, waiting);
        let result = f(self);
        self.waiting = outer;
        result
    }

    /// Match the sides noted since `base`, as far as they are still open. Those
    /// for outer calls come last and say more about the holes.
    fn guess(&mut self, base: usize) -> Result<()> {
        if self.guesses.len() > base && !self.module.certain.get() && !self.module.explaining {
            // If this fills only some holes, matching the sides costs more than before.
            let filled = self.tried(|el| {
                ensure(el.a.presume_functions(el.module)?, "nothing to presume")?;
                for i in base..el.guesses.len() {
                    let (_, x, y) = el.guesses[i];
                    ensure(el.a.unsolved(x)? + el.a.unsolved(y)? == 0, "open sides")?;
                }
                Ok(())
            })?;
            if filled.is_ok() { self.module.presumed.set(true); }
        }
        for (scope, x, y) in self.guesses.split_off(base).into_iter().rev() {
            if self.a.unsolved(x)? + self.a.unsolved(y)? == 0 { continue }
            if trace::watched() {
                let n = scope.len();
                let outer = self.a.aside();
                let detail = format!("{} == {}", self.a_line(x, n), self.a_line(y, n));
                self.a.end_aside(outer);
                let _ = self.traced("guess", None, detail, |el| el.tried(|el| el.match_sides(scope, x, y)))?;
            } else {
                let _ = self.tried(|el| el.match_sides(scope, x, y))?;
            }
        }
        Ok(())
    }

    /// Fill the holes in the sides of a proof by evaluation, where nothing else
    /// tells what they are. The kernel compares the sides later, but it can't
    /// fill holes.
    fn match_sides(&mut self, scope: Vec<E>, x: E, y: E) -> Result<()> {
        // An operation that isn't known yet would stop the evaluation.
        if !self.pending.is_empty() { self.resolve_known()?; }
        // Each such proof that is written may cost a declaration's worth.
        self.a.levels.raise(GAS as usize);
        if !self.module.certain.get() && !self.module.explaining {
            let mark = self.a.mark();
            if self.match_at_once(scope.clone(), x, y).unwrap_or(false) {
                self.module.presumed.set(true);
                return Ok(())
            }
            self.a.scope.clear();
            self.a.rollback(mark);
        }
        self.a.expectant = true;
        self.equate_in(scope, x, y)
    }

    /// [Self::match_sides] by one question to the kernel. It evaluates both
    /// sides once, as it does to check them, and says what the holes have to
    /// agree with. Doing it here takes thousands of small steps and questions.
    /// Whether this filled every hole.
    fn match_at_once(&mut self, scope: Vec<E>, x: E, y: E) -> Result<bool> {
        let mut todo = vec![(scope, x, y)];
        let mut asked = 0;
        while let Some((scope, x, y)) = todo.pop() {
            // The kernel leaves functions that are written out unapplied.
            let (x, y) = (self.a.beta(x)?, self.a.beta(y)?);
            if !self.a.has_holes(x) && !self.a.has_holes(y) { continue }
            if self.a.is_flex(x) || self.a.is_flex(y) {
                let (x, y) = self.a.without_last(x, y)?;
                self.equate_in(scope, x, y)?;
                continue
            }
            asked += 1;
            if asked > 32 { return Ok(false) }
            self.a.scope = scope;
            let Some(mut pairs) = self.a.ask_matching(self.module, x, y)? else { return Ok(false) };
            for (_, l, r) in &mut pairs { (*l, *r) = (self.a.beta(*l)?, self.a.beta(*r)?) }
            // Nothing says yet what they wait for.
            if let [(_, l, r)] = pairs[..] && self.a.alike(l, x)? && self.a.alike(r, y)? {
                self.a.expectant = true;
                let scope = std::mem::take(&mut self.a.scope);
                self.equate_in(scope, x, y)?;
                continue
            }
            // Fill the holes that are there before asking about what waits for them.
            pairs.reverse();
            pairs.sort_by_key(|&(_, l, r)| self.a.is_flex(l) || self.a.is_flex(r));
            todo.extend(pairs);
        }
        self.a.scope.clear();
        Ok(self.a.unsolved(x)? + self.a.unsolved(y)? == 0)
    }

    /// Leave an argument that failed for a second try, since its type wasn't
    /// known in full. In `pure(low(_, x))` only the goal tells what `_` is.
    fn postpone(&mut self, source: Index, ty: E, failed: Box<Error>) -> Result<E> {
        let hole = self.a.fresh(self.ctx, ty)?;
        let failed = Some((failed, self.a.unsolved(ty)?));
        self.late.push(Late { source, ty, hole, depth: self.ctx.len(), proof: false, failed });
        Ok(hole)
    }

    /// Run `f`, and undo everything it did if it fails.
    fn tried<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        self.undoing(|x| x.is_err(), f)
    }

    /// Run `f` with at most `limit` steps of fuel, rolling back on any failure
    /// including running out of that slice of fuel.
    fn tried_bounded<T>(&mut self, limit: usize, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        let limit = limit.min(self.a.levels.fuel);
        let kept = self.a.levels.fuel - limit;
        self.a.levels.fuel = limit;
        let result = self.tried(f);
        self.a.levels.fuel += kept;
        match result {
            Err(e) if kept > 0 && e.message == "fuel" && !self.a.levels.stop.as_ref().is_some_and(Stop::asked) => Ok(Err(e)),
            other => other,
        }
    }

    /// [Self::tried], where a failure isn't the last word.
    fn first_tried<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        let outer = std::mem::replace(&mut self.again, true);
        let result = self.tried(f);
        self.again = outer;
        result
    }

    /// Run `f`, and undo everything it did.
    fn peeked<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.undoing(|_| true, f)?
    }

    fn undoing<T>(
        &mut self, undo: impl FnOnce(&Result<T>) -> bool, f: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<std::result::Result<T, Box<Error>>> {
        let mark = self.a.mark();
        // `f` can take entries off these, as well as add some.
        let kept = (self.pending.clone(), self.inferred.clone(), self.late.clone(), self.unfilled.clone(), self.guesses.clone(), self.targets.clone(), self.ordered.clone(), self.values.clone());
        let sizes = [self.ctx.len(), self.lets.len(), self.locals.len(), self.children.len(), self.loops.len(), self.choices.len(),
            self.ran.len(), self.open.len(), self.ends.len(), self.moved.len(), self.vars.len(), self.guessed.len(), self.starts.len(), self.splits.len(), self.notes.len(), self.equations.len(), self.arms.len(), self.passed.len(), self.facts.len(), self.kept_at.len(), self.after.len(),
            self.results.len(), self.points.len(), self.below.len(), self.symbols.len(), self.signs.len(), self.ctx_spans.len(), self.let_spans.len()];
        let (recursive_parent, deep) = (self.recursive_parent, self.deep);
        let had_read = self.read_before.borrow().is_some();
        let written = self.module.written.borrow().as_ref().map_or(0, |w| w.len());
        let warnings = self.module.warnings.borrow().len();
        let remarks = self.module.remarks.borrow().len();
        let holes = self.module.holes.as_ref().map_or(0, |h| h.borrow().len());
        let asked = self.module.asked.get();
        let had_blamed = self.module.blamed.borrow().is_some();
        let (span, steps) = (trace::span("attempt", None, String::new), self.a.levels.steps());
        let result = f(self);
        let undone = undo(&result);
        if span.is_on() {
            let outcome = if result.is_err() { trace::Outcome::Failed } else if undone { trace::Outcome::Undone } else { trace::Outcome::Done };
            span.end(outcome, self.a.levels.steps() - steps);
        }
        let resource = result.as_ref().is_err_and(|e| e.is_resource_error());
        if undone || resource {
            (self.pending, self.inferred, self.late, self.unfilled, self.guesses, self.targets, self.ordered, self.values) = kept;
            self.ctx.truncate(sizes[0]);
            self.lets.truncate(sizes[1]);
            self.locals.truncate(sizes[2]);
            self.children.truncate(sizes[3]);
            self.loops.truncate(sizes[4]);
            self.choices.truncate(sizes[5]);
            self.ran.truncate(sizes[6]);
            self.open.truncate(sizes[7]);
            self.ends.truncate(sizes[8]);
            self.moved.truncate(sizes[9]);
            self.vars.truncate(sizes[10]);
            self.guessed.truncate(sizes[11]);
            self.starts.truncate(sizes[12]);
            self.splits.truncate(sizes[13]);
            self.notes.truncate(sizes[14]);
            if let Some(w) = &mut *self.module.written.borrow_mut() { w.truncate(written); }
            self.module.warnings.borrow_mut().truncate(warnings);
            self.module.remarks.borrow_mut().truncate(remarks);
            if let Some(h) = &self.module.holes { h.borrow_mut().truncate(holes); }
            if !result.as_ref().is_err_and(|e| e.wants_more()) { self.module.asked.set(asked); }
            if !had_blamed { *self.module.blamed.borrow_mut() = None; }
            self.equations.truncate(sizes[15]);
            self.arms.truncate(sizes[16]);
            self.passed.truncate(sizes[17]);
            self.facts.truncate(sizes[18]);
            self.kept_at.truncate(sizes[19]);
            self.after.truncate(sizes[20]);
            self.results.truncate(sizes[21]);
            self.points.truncate(sizes[22]);
            self.below.truncate(sizes[23]);
            self.symbols.truncate(sizes[24]);
            self.signs.truncate(sizes[25]);
            self.ctx_spans.truncate(sizes[26]);
            self.let_spans.truncate(sizes[27]);
            (self.recursive_parent, self.deep) = (recursive_parent, deep);
            if !had_read { *self.read_before.borrow_mut() = None; }
            self.a.rollback(mark);
        }
        if resource { return result.map(Ok) }
        Ok(result)
    }

    // Whether a parameter written without a type still has an unknown one.
    fn awaits_domain(&mut self, ps: &[s::Node<s::Param>], mut t: E, d: usize) -> Result<bool> {
        for p in ps {
            t = self.a.whnf(self.module, t, d)?;
            let Pi(dom, cod) = self.a.get(t) else { return Ok(self.a.open_head(t)) };
            if matches!(self.ast[p.kind.ty].kind, X::Hole(None)) {
                let dom = self.a.whnf(self.module, dom, d)?;
                if self.a.open_head(dom) { return Ok(true) }
            }
            t = cod;
        }
        Ok(false)
    }

    fn close<T>(&mut self, (late, guesses): (usize, usize), result: Result<T>, d: usize) -> Result<T> {
        if self.late.len() == late && (self.waiting || self.guesses.len() == guesses) { return result }
        let result = result.and_then(|x| self.settle((late, guesses), false, d).map(|()| x));
        self.late.truncate(late);
        result
    }

    /// Finish the arguments left open since `base`, those with known types first.
    /// If `leave`, stop where only the call around this one can go on.
    fn settle(&mut self, (base, guesses): (usize, usize), leave: bool, d: usize) -> Result<()> {
        while self.late.len() > base {
            // An argument that failed can wait for what the untried ones find.
            // Plain holes are filled by the others, so they come last.
            let mut best = (6, base);
            for i in base..self.late.len() {
                let Late { source, ty, ref failed, .. } = self.late[i];
                let unknown = failed.as_ref().map(|f| f.1);
                let rank = match (&self.ast[source].kind, unknown) {
                    (_, Some(unknown)) => if self.a.unsolved(ty)? < unknown { 0 } else { 4 },
                    (X::Hole(_), _) => 5,
                    (X::Lambda(ps, _), _) if self.awaits_domain(ps, ty, d)? => 3,
                    _ if self.a.unsolved(ty)? == 0 => 0,
                    _ if self.is_open_literal(source, ty, d)? => 2,
                    _ => 1,
                };
                best = best.min((rank, i));
                if rank == 0 { break; }
            }
            if leave && best.0 >= 2 { return Ok(()) }
            // An instance can say what a lambda takes, or what was missing.
            if matches!(best.0, 3 | 4) && !self.pending.is_empty() && self.resolve_known()? { continue }
            let Late { source, ty, hole, depth, proof, failed } = self.late.remove(best.1);
            let unknown = self.a.unsolved(ty)?;
            if let Some((e, before)) = failed && unknown >= before {
                if self.waiting { return Err(e) }
                // A tactic can look for the proofs that `_` stands for, so put
                // those aside and try it again.
                let holes: Vec<_> = self.late.extract_if(base.., |l| matches!(self.ast[l.source].kind, X::Hole(None))).collect();
                if !holes.is_empty() {
                    for l in holes { self.leave_open(l.source, l.ty, l.hole, l.proof, None); }
                    self.late.push(Late { source, ty, hole, depth, proof, failed: None });
                    continue;
                }
                // All that is left to try is to guess: first what the sides of
                // equations are, and then that a tuple in here is a pair.
                if self.guesses.len() > guesses {
                    self.guess(guesses)?;
                    self.late.push(Late { source, ty, hole, depth, proof, failed: Some((e, before)) });
                    continue;
                }
                if self.guessing { return Err(e) }
                self.guessing = true;
                let value = self.tried(|el| el.check(source, ty, d + 1));
                self.guessing = false;
                let Ok(value) = value? else { return Err(e) };
                self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
                continue;
            }
            ensure(depth == self.ctx.len(), "argument left open under a binder")?;
            if let X::Hole(Some(name)) = self.ast[source].kind { self.pass_hole(name.kind, ty, source)?; continue }
            if matches!(self.ast[source].kind, X::Hole(None)) {
                // It is known if nothing in it is open. Computing it can take long.
                if self.a.unsolved(hole)? == 0 { continue }
                let found = self.a.whnf(self.module, hole, d)?;
                if self.a.open_head(found) { self.leave_open(source, ty, hole, proof, None); }
                continue;
            }
            // The others may still find what is unknown in this type.
            let value = if unknown != 0 {
                match self.while_waiting(self.waiting || self.late.len() > base, |el| el.first_tried(|el| el.check(source, ty, d + 1)))? {
                    Ok(value) => value,
                    Err(e) => {
                        self.late.push(Late { source, ty, hole, depth, proof, failed: Some((e, unknown)) });
                        continue
                    }
                }
            } else { self.while_waiting(false, |el| el.check(source, ty, d + 1))? };
            self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
        }
        if self.waiting { Ok(()) } else { self.guess(guesses) }
    }

    /// Make two terms equal, filling holes. A hole that isn't known well
    /// enough yet leaves an equation for later.
    fn equate(&mut self, x: E, y: E) -> Result<()> {
        let scope = self.ctx.iter().map(|&(_, ty)| ty).collect();
        self.equate_in(scope, x, y)
    }

    fn equate_in(&mut self, scope: Vec<E>, x: E, y: E) -> Result<()> {
        self.a.scope = scope;
        let mark = self.a.mark();
        let mut result = self.a.attempt(self.module, x, y, true);
        if result.is_ok() { result = self.a.discard_steps(&mark); }
        self.a.expectant = false;
        self.a.scope.clear();
        result
    }

    fn check_inner(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        self.a.tick(d)?;
        if matches!(self.ast[i].kind, X::Tuple(_) | X::Nat(_) | X::Binary(..)) && let Some(state) = self.a.kept_state_type(self.module, t) {
            let now = self.check(i, state.plain, d + 1)?;
            return self.state_from(now, state, d)
        }
        if !self.guessed.is_empty() { self.reconsider(i, t, d)? }
        match &self.ast[i].kind {
            X::Path(path) if let [name] = path.as_slice() && self.equations.contains(&name.kind)
                && let Some(x) = self.settled_equation(name.kind, t, d)? => return Ok(x),
            X::Nat(n) if t != E::NAT => if let Some(x) = self.literal_of(self.ast[*n], t, d)? { return Ok(x) },
            X::Str(s) if self.ast[*s].starts_with("b\"") => if let Some(x) = self.bytes_of(self.ast[*s], t, d)? { return Ok(x) },
            X::Binary(..) | X::Unary(s::Unary::Not, _) if let Some((x, _)) = self.tested_bit(i, Some(t), d)? => return Ok(x),
            X::Call(..) if let Some(x) = self.raised(i) => return self.cast(i, x, t, d),
            X::Path(_) | X::Call(..) if let Some(x) = self.made_from_list(i, t, d)? => return Ok(x),
            X::Binary(..) | X::Unary(s::Unary::Neg, _) | X::Call(..) if let Some(x) = self.numeric(i, t, d)? => return Ok(x),
            &X::Unary(s::Unary::Neg, a) if matches!(self.a.get(self.a.solved(t)), Pi(..)) && self.awaits_type(a, d) => {
                let x = self.check(a, t, d + 1)?;
                return Ok(self.negation(x, t, d)?.0)
            }
            // The goal can say what a lambda beside an operator takes.
            &X::Binary(op, a, b) if matches!(self.a.get(self.a.solved(t)), Pi(..)) && self.module.designated(&op).is_none()
                && let Some((x, u)) = self.expected_pointwise(op, a, b, t, d)? => {
                self.equate(u, t).map_err(|e| self.mismatch(e, t, u))?;
                return Ok(x)
            }
            &X::If { cond, capture, yes, no } => return self.conditional((cond, capture, yes, no), Some(t), d + 1).map(|r| r.0),
            X::Path(_) if let Some(name) = self.unbound_tactic(i)
                && self.module.producers.contains_key(name) => return self.by_call(name, &[], t, d + 1),
            X::By(block) => return self.by(*block, t, d + 1),
            X::Hole(None) => return Err(self.hole(None, t)),
            &X::Hole(Some(name)) => { self.pass_hole(name.kind, t, i)?; return self.a.fresh(self.ctx, t) }
            // This call ran before its statement.
            X::Call(..) | X::Try(_) if self.ran.iter().any(|r| r.0 == i) => {}
            &X::Group(x) => {
                if self.is_named_goal(i, x) { self.only_a_proof(i, t)?; }
                return self.check_at(x, t, d + 1, body)
            }
            X::Block(ss, Some(x)) if ss.is_empty() => return self.check_at(*x, t, d + 1, body),
            X::Block(ss, tail) => {
                let prev = std::mem::replace(&mut self.block_end, self.ast[i].span.end);
                let out = self.local_block(ss, *tail, Some(t), &[], d + 1);
                self.block_end = prev;
                return Ok(out?.0);
            }
            X::Tuple(xs) if xs.is_empty() => {
                let goal = self.a.whnf(self.module, t, d)?;
                if let Unit(level) = self.a.get(goal) { return self.a.put(Triv(level)); }
            }
            X::Tuple(xs) if xs.len() > 1 => return self.check_tuple(i, xs, t, d, body),
            X::Call(h, args) if !args.is_empty() && self.unbound(*h, "AnonCtor") => return self.anonymous(args, t, d),
            X::Call(h, args) if matches!(self.ast[*h].kind, X::Hole(None)) && args.iter().any(|a| a.kind.name.is_some()) =>
                return self.expected_record(args, t, d + 1),
            X::Call(h, args) if args.iter().any(|a| a.kind.name.is_some())
                && let Some(value) = self.known_literal(*h, args, t, d)? => return Ok(value),
            X::Call(h, args) if args.is_empty() && self.unbound(*h, "SRefl") => {
                let goal = self.a.whnf(self.module, t, d)?;
                let SEq(a, x, _) = self.a.get(goal) else { return Err("expected strict equality".into()) };
                return self.a.put(SRefl(a, x));
            }
            X::Call(h, args) if args.is_empty() && self.unbound(*h, "Refl") => {
                let mut goal = self.a.whnf(self.module, t, d)?;
                if !self.pending.is_empty() && !matches!(self.a.get(goal), Id(..)) {
                    self.resolve()?;
                    goal = self.a.whnf(self.module, t, d)?;
                }
                let Id(a, x, y) = self.a.get(goal) else {
                    return Err("expected equality".into());
                };
                let open = self.a.unsolved(x)? + self.a.unsolved(y)? != 0;
                let scope = if open { self.ctx.iter().map(|&(_, ty)| ty).collect() } else { vec![] };
                // Such a proof can evaluate a whole table, also if something
                // else fills the holes before the sides are matched.
                if open { self.a.fuel = CERTIFICATE_GAS; }
                if self.waiting && open {
                    self.guesses.push((scope, x, y));
                    let x = self.a.shorter(x, y)?;
                    return self.a.put(Refl(a, x));
                }
                if !open && !self.arms.is_empty() && self.tried(|el| el.equate(x, y))?.is_err() {
                    let (next, steps) = self.arm_steps(t, d)?;
                    if !steps.is_empty() && let Id(a, x, y) = self.a.get(next) && self.tried(|el| el.equate(x, y))?.is_ok() {
                        let same = self.a.put(Refl(a, x))?;
                        return self.step_back(same, &steps)
                    }
                }
                let compared = if open { self.match_sides(scope, x, y) } else if self.module.explaining { self.equate(x, y) } else { Ok(()) };
                if compared.is_err_and(|e| e.message == "type mismatch") {
                    return Err(self.unequal("Refl()", t, x, y, d));
                }
                // K1 decides endpoint conversion, including transparent global unfolding.
                // Either end will do. The other may be a long computation, which K1
                // would then have to compare with itself.
                let x = self.a.shorter(x, y)?;
                return self.a.put(Refl(a, x));
            }
            X::Call(h, args) if let [x] = &args[..] && self.packs(*h) => {
                let goal = self.a.whnf(self.module, t, d)?;
                if let Squash(a) = self.a.get(goal) {
                    let x = self.check(x.kind.value, a, d + 1)?;
                    return self.a.put(MkSquash(a, x))
                }
            }
            X::Lambda(ps, body) if matches!(self.a.get(t), Pi(..))
                || matches!(self.ast[*body].kind, X::By(_))
                || matches!(&self.ast[*body].kind, X::Call(h, args) if args.is_empty()
                    && (self.unbound(*h, "Refl") || self.unbound(*h, "SRefl")))
                || ps.iter().any(|p| matches!(self.ast[p.kind.ty].kind, X::Hole(None)))
                // A name for a function type, as `Deriv(d, f, p)`.
                || self.a.whnf(self.module, t, d).is_ok_and(|t| matches!(self.a.get(t), Pi(..))) => {
                let start = self.ctx.len();
                let mut goal = self.a.said(self.module, t, d)?;
                for p in ps {
                    let head = self.a.whnf(self.module, goal, d)?;
                    let Pi(dom, cod) = self.a.get(head) else { return Err("expected function".into()) };
                    ensure(self.ast[p.kind.name.kind] == "_"
                        || !self.ctx[start..].iter().any(|x| x.0 == Some(p.kind.name.kind)), "bad parameter")?;
                    if matches!(self.ast[p.kind.ty].kind, X::Hole(None)) {
                        ensure(p.kind.mode == Mode::Explicit, "bad parameter")?;
                        self.ctx.push((Some(p.kind.name.kind), dom));
                        if self.module.record_info {
                            self.bind_ctx_span(self.ctx.len() - 1, p.kind.name.kind, p.kind.name.span);
                        }
                    } else {
                        self.params(std::slice::from_ref(p), d)?;
                        // `λ => e`, where the parser put both at the `λ`.
                        let unwritten = self.ast[p.kind.ty].span == p.kind.name.span;
                        let mut given = self.ctx.last().unwrap().1;
                        // The type that messages show for the state of a loop.
                        if let Some(state) = self.a.kept_state_type(self.module, dom) && self.a.kept_state_type(self.module, given).is_none() {
                            self.equate(given, state.plain)?;
                            given = dom;
                            self.ctx.last_mut().unwrap().1 = dom;
                        }
                        if unwritten && self.tried(|el| el.equate(given, dom))?.is_err() {
                            let ty = self.format_local(dom, self.ctx.len() - 1);
                            return Err(tactics::err(format!("`λ =>` makes a function of `Unit`, and this one takes a `{ty}`. If the argument isn't used, write `λ _ =>`"))
                                .at(p.kind.name.span))
                        }
                        self.equate(given, dom)?;
                    }
                    goal = cod;
                }
                let mut x = self.own_body(*body, goal, d + 1)?;
                for &(name, dom) in self.ctx[start..].iter().rev() { x = self.a.binder(Lam(dom, x), name)?; }
                self.ctx.truncate(start);
                self.locals.retain(|&i| i < start);
                return Ok(x);
            }
            X::Call(h, args) if self.name(*h) == Some(":apply") => return self.goals(args, t, d + 1),
            X::Call(h, args) if self.name(*h) == Some(":rw") => return self.rw_step(args, t, d + 1),
            X::Call(h, args) if let Some(steps) = self.steps(*h, args) => {
                let (x, u) = self.calculation(steps, d + 1)?;
                return self.proved(x, u, t);
            }
            X::Call(h, args) => {
                if !self.module.constructors.is_empty()
                    && let Some(x) = self.expected_constructor(*h, args, t, d + 1)?
                {
                    return Ok(x);
                }
                if let Some(name) = self.unbound_tactic(*h) {
                    return self.by_call(name, args, t, d + 1);
                }
            }
            X::Path(path) if let [name] = path.as_slice() && !self.module.constructors.is_empty()
                && self.local(name.kind).is_none() && self.module.lookup(self.ast[name.kind]).is_none_or(|id| self.module.built_by(id).is_some()) => {
                if let Some(x) = self.expected_constructor(i, &[], t, d + 1)? { return Ok(x) }
            }
            X::Corec {
                target,
                init,
                fields,
            } => return self.corec(target, *init, fields, t, d + 1),
            X::Match(..) => {
                return self.cases(i, Some(t), d + 1).map(|r| r.0);
            }
            _ => (),
        }
        if matches!(self.ast[i].kind, X::Path(_) | X::Project(..)) && matches!(self.a.get(t), Pi(..)) && self.is_known(t)? {
            // What calls leave out stays open when the comparison didn't get
            // to it, and K1 would refuse the term.
            let mut left_out = 0;
            let first = self.tried(|el| {
                let x = el.check_inferred(i, t, d, body)?;
                left_out = el.open_arguments(x)?;
                ensure(left_out == 0, "type mismatch")?;
                Ok(x)
            })?;
            let e = match first { Ok(x) => return Ok(x), Err(e) => e };
            if left_out == 0 { left_out = self.peeked(|el| { let (x, _) = el.infer_open(i, d + 1)?; el.open_arguments(x) }).unwrap_or(0); }
            if let Some(x) = self.with_left_out(i, t, left_out, d)? { return Ok(x) }
            if left_out == 0 { return Err(e) }
        }
        self.check_inferred(i, t, d, body)
    }

    /// Whether a type has no holes, once the instances that it asks for are found.
    fn is_known(&mut self, t: E) -> Result<bool> {
        if self.a.unsolved(t)? != 0 && !self.pending.is_empty() { self.resolve_known()?; }
        Ok(self.a.unsolved(t)? == 0)
    }

    fn open_arguments(&mut self, x: E) -> Result<usize> {
        let mut n = 0;
        for arg in self.a.head_args(x).1 { n += usize::from(self.a.unsolved(arg)? != 0); }
        Ok(n)
    }

    /// `f` where a function of all its arguments is expected, also of those
    /// that calls of `f` leave out: `λ x y => f`, with these filled in.
    fn with_left_out(&mut self, i: Index, t: E, left_out: usize, d: usize) -> Result<Option<E>> {
        let (start, mut goal) = (self.ctx.len(), t);
        let mut found = None;
        for _ in 0..left_out {
            goal = self.a.whnf(self.module, goal, d)?;
            let Pi(dom, rest) = self.a.get(goal) else { break };
            self.ctx.push((None, dom));
            goal = rest;
            let filled = self.tried(|el| {
                let x = el.check_inferred(i, goal, d, false)?;
                ensure(el.open_arguments(x)? == 0, "type mismatch")?;
                Ok(x)
            })?;
            if let Ok(mut x) = filled {
                for &(_, dom) in self.ctx[start..].iter().rev() { x = self.a.put(Lam(dom, x))?; }
                found = Some(x);
                break
            }
        }
        self.ctx.truncate(start);
        Ok(found)
    }

    /// Infer what this is, and compare it with what is expected.
    fn check_inferred(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        let led = self.led == Some(i);
        if (led || self.module.forward.get()) && matches!(self.ast[i].kind, X::Call(..)) { self.aim = Some((t, led)); }
        let found = self.infer_open(i, d + 1)?;
        let found = self.with_rest(i, t, found, d)?;
        self.fits_goal(i, found, t, d, body)
    }

    /// Compare what this is with what is expected.
    fn fits_goal(&mut self, i: Index, (x, u): (E, E), t: E, d: usize, body: bool) -> Result<E> {
        if self.crossed(u, t)? && let Some(x) = self.turned_to((x, u), t, d)? { return Ok(x) }
        if let Some(state) = self.a.kept_state_type(self.module, t) && self.a.kept_state_type(self.module, u).is_none() && !self.a.open_head(u) {
            self.equate(u, state.plain).map_err(|e| self.mismatch(e, t, u).at(self.ast[i].span))?;
            return self.state_from(x, state, d)
        }
        if let Some(x) = self.on_states(x, u, t)? { return Ok(x) }
        // A solved declaration body is checked against this exact signature
        // by K1. Avoid normalizing both equality endpoints twice. Nested
        // checks and comparisons that could solve implicits still run here.
        if body && !self.module.explaining && matches!(self.a.get(t), Id(..)) && matches!(self.a.get(u), Id(..))
            && self.arms.is_empty() && self.a.finish().is_ok()
        {
            return Ok(x);
        }
        // An explicit reflexivity proof can have convertible endpoints
        // (e.g. a projection of a constructed record). Check its carrier
        // here and leave endpoint reduction to the kernel. A name says what
        // it proves, so that has to fit.
        if self.module.has_parents && let Global(from, _) = self.a.head_of(u)
            && self.module.families.get(&from).is_some_and(|f| !f.parents.is_empty())
            && let Global(to, _) = self.a.head_of(t) && from != to
            && let Some((parent, ty)) = self.a.inherited(self.module, x, u, |id, _| id == to)? {
            self.equate(ty, t)?;
            return Ok(parent);
        }
        // It may need the operations that instances supply.
        if !self.pending.is_empty() { self.resolve_known()?; }
        self.same_names(u, t).map_err(|e| e.at(self.ast[i].span))?;
        let waiting = self.a.waiting_count();
        let told = !self.pending.is_empty() && self.tried(|el| {
            ensure(el.instances_of_sides(u, t)?, "nothing new")?;
            el.equate(u, t)
        })?.is_ok();
        let mut comparison = if told { Ok(()) } else { self.equate(u, t) };
        if comparison.as_ref().is_err_and(|e| e.message == "type mismatch") && self.resolve_known()? {
            comparison = self.equate(u, t);
        }
        if comparison.is_ok() {
            let (ctx, span) = (&*self.ctx, self.ast[i].span);
            self.a.note_waiting(waiting, || solve::Awaited { span, expected: t, found: u, ctx: ctx.clone() });
        }
        // Nothing around this call can still say which type `≈` is about.
        if comparison.is_ok() && !self.waiting && !self.pending.is_empty() && self.a.types_from_equations(self.module)? { self.resolve_known()?; }
        if comparison.as_ref().is_err_and(|e| e.message == "type mismatch") {
            let goal = self.a.whnf(self.module, t, d)?;
            if matches!(self.a.get(goal), Sort(_)) && let Some(claim) = self.as_claim(i, x, u, d)? {
                let level = self.carrier_level(claim, d)?;
                let sort = self.a.put(Sort(level))?;
                self.equate(sort, goal)?;
                return Ok(claim)
            }
            self.refuse_claim(i, goal)?;
            if let Some(x) = self.fitted(x, u, t, d)? { return Ok(x) }
            if let Some(x) = self.turned_to((x, u), t, d)? { return Ok(x) }
            if let Some(x) = self.across_bars((x, u), t, d)? { return Ok(x) }
        }
        if !matches!(self.ast[i].kind, X::Path(_)) && let Refl(carrier, _) = self.a.get(x)
            && let Id(expected, _, _) = self.a.get(t)
            && comparison.as_ref().is_err_and(|e| e.message == "type mismatch")
        {
            self.equate(carrier, expected)?;
        } else {
            comparison.map_err(|e| {
                let mut e = self.mismatch(e, t, u);
                if e.message == "type mismatch" && self.module.tells_all() && let Some(way) = self.could_go_up(i, t, u) && let Some(shown) = &e.shown {
                    e.shown = Some(format!("{shown}\n{way}").into());
                }
                e
            })?;
        }
        Ok(x)
    }

    /// Find the instances that one side of an equation tells and the other needs. In
    /// `fold(op, xs) == fold_by(op, laws.unit, xs)`, the left side says what `op` is, and only
    /// its laws say what `laws.unit` is. Without them the right side would be unfolded.
    /// Whether there were any.
    fn instances_of_sides(&mut self, u: E, t: E) -> Result<bool> {
        let (u, t) = (self.a.solved(u), self.a.solved(t));
        let (Id(_, a, b), Id(_, x, y)) = (self.a.get(u), self.a.get(t)) else { return Ok(false) };
        for (a, x) in [(a, x), (b, y)] {
            if self.a.unsolved(a)? + self.a.unsolved(x)? == 0 { continue }
            self.a.scope = self.ctx.iter().map(|&(_, ty)| ty).collect();
            let compared = self.a.within(|solver| solver.attempt(self.module, a, x, true));
            self.a.scope.clear();
            if compared.is_ok() && self.resolve_known()? { return Ok(true) }
        }
        Ok(false)
    }

    /// `_(first = x, second = y)`, a value of the record that is expected here.
    fn expected_record(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let goal = self.a.whnf(self.module, goal, d)?;
        let (head, params) = self.a.head_args(goal);
        let family = if let Global(id, _) = head { self.module.families.get(&id).filter(|f| f.eta) } else { None };
        let (Some(family), Global(family_id, ls)) = (family, head) else {
            return Err(self.report_goal("`_(field = …)` needs an expected record type", goal));
        };
        let (ctor, fields) = (family.constructor()?, family.projections.clone());
        for (i, arg) in args.iter().enumerate() {
            let Some(name) = arg.kind.name else { return Err(tactics::err("expected `field = value`").at(arg.span)) };
            let key = self.ast[name.kind];
            if !fields.iter().any(|f| f == key) { return Err(tactics::err(format!("unknown field `{key}`")).at(name.span)) }
            if args[..i].iter().any(|a| a.kind.name.is_some_and(|n| self.ast[n.kind] == key)) {
                return Err(tactics::err(format!("duplicate field `{key}`")).at(name.span));
            }
            if self.module.record_info {
                self.note_member(name.span, family_id);
            }
        }
        let mut x = self.a.put(Global(ctor, ls))?;
        x = self.a.apply(x, &params)?;
        let mut t = self.a.fields(self.module, ctor, ls, &params)?;
        for field in &fields {
            let arg = args.iter().find(|a| a.kind.name.is_some_and(|n| self.ast[n.kind] == field.as_str()))
                .ok_or_else(|| tactics::err(format!("missing required field `{field}`")))?;
            let Pi(dom, rest) = self.a.get(t) else { return Err("bad record fields".into()) };
            let value = self.argument(arg.kind.value, (dom, rest.into()), d)?;
            x = self.a.put(App(x, value))?;
            t = self.a.sub(rest, value)?;
        }
        Ok(x)
    }

    /// The constructor of the library's `Pair` at a type's parameters, with
    /// its type, if the type is one.
    fn library_pair(&mut self, ty: E) -> Result<Option<(E, E)>> {
        let (Global(id, ls), params) = self.a.head_args(ty) else { return Ok(None) };
        if self.module.known("Pair") != Some(id) || params.len() != 2 { return Ok(None) }
        let Some(ctor) = self.module.families.get(&id).filter(|f| f.eta).and_then(|f| f.constructor().ok()) else { return Ok(None) };
        let make = self.a.put(Global(ctor, ls))?;
        let make = self.a.apply(make, &params)?;
        let ty = self.a.fields(self.module, ctor, ls, &params)?;
        Ok(Some((make, ty)))
    }

    // Recover the universe of an already elaborated carrier. A neutral
    // carrier gets its sort from the head signature instantiated at its spine.
    /// A type found for a hole says which universe the hole is in.
    fn link_universes(&mut self) -> Result<()> {
        if self.a.levels.finish().is_ok() { return Ok(()) }
        let depth = self.ctx.len();
        for m in 0..self.a.hole_count() {
            let Some((mut ty, mut value)) = self.a.hole(m)? else { continue };
            while let (Pi(a, b), Lam(_, body)) = (self.a.get(ty), self.a.get(value)) {
                self.ctx.push((None, a));
                (ty, value) = (b, body);
            }
            if let Sort(level) = self.a.get(ty) && !self.a.levels.is_closed(level)?
                && let Ok(actual) = self.carrier_level(value, 0)
            {
                self.a.levels.unify(actual, level)?;
            }
            self.ctx.truncate(depth);
        }
        Ok(())
    }

    fn carrier_level(&mut self, t: E, d: usize) -> Result<u32> {
        self.a.tick(d)?;
        let t = self.a.whnf(self.module, t, d)?;
        match self.a.get(t) {
            Nat => Ok(0),
            Empty(l) | SEmpty(l) | Unit(l) => Ok(l),
            Squash(a) => self.carrier_level(a, d + 1),
            Sort(l) => self.a.levels.add(l, 1),
            Id(a, ..) | SEq(a, ..) => self.carrier_level(a, d + 1),
            Pi(a, b) | Sigma(a, b) => {
                let l = self.carrier_level(a, d + 1)?;
                self.ctx.push((None, a));
                let r = self.carrier_level(b, d + 1);
                self.ctx.pop();
                self.a.levels.max(l, r?)
            }
            _ => {
                let ty = self.neutral_type(t, d + 1)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                match self.a.get(ty) {
                    Sort(l) => Ok(l),
                    _ => Err("expected type".into()),
                }
            }
        }
    }
    fn neutral_type(&mut self, t: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        match self.a.get(t) {
            Var(i) => {
                let (_, ty) = self.ctx.iter().rev().nth(i as usize).ok_or("scope")?;
                self.a.shift(*ty, i + 1)
            }
            Global(id, ls) | Rec(id, ls) => {
                // Pending arithmetic has a checked signature in the staging
                // environment before its slots are committed to the arena.
                if id as usize >= self.module.len() && let Some(state) = &self.module.tactics
                    && state.dispatching && ls == 0 {
                    let ty = &state.env.decl(id)?.ty;
                    return self.a.proof(self.module, ty, &mut HashMap::default(), d);
                }
                let ty = self.module.db.borrow().decl_type(id).map_err(|_| "invalid global")?;
                self.a.import(self.module, ty, ls, d)
            }
            Meta(m) => Ok(self.a.meta_type(m)),
            ElimNat(motive, _, _, x) => self.a.put(App(motive, x)),
            App(f, x) => {
                let ty = self.neutral_type(f, d + 1)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                let Pi(_, b) = self.a.get(ty) else { return Err("expected function".into()) };
                self.a.sub(b, x)
            }
            Fst(pair) | Snd(pair) => {
                let ty = self.neutral_type(pair,d+1)?;
                let ty = self.a.whnf(self.module,ty,d)?;
                let Sigma(a,b) = self.a.get(ty) else { return Err("expected Sigma".into()) };
                if matches!(self.a.get(t), Fst(_)) { return Ok(a) }
                let fst = self.a.put(Fst(pair))?;
                self.a.sub(b,fst)
            }
            _ => Err("expected type".into()),
        }
    }
    fn identity(&mut self, carrier: Option<Index>, x: Index, y: Index, d: usize) -> Result<(E, E)> {
        let (a, x, l) = if let Some(i) = carrier {
            let (a, l) = self.ty(i, d)?;
            (a, self.check(x, a, d)?, l)
        } else if self.second_tells(x, y) && let Ok((y, a)) = self.tried(|el| el.infer(y, d))? {
            let x = self.check(x, a, d)?;
            let level = self.carrier_level(a, d)?;
            return Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(level))?));
        } else {
            let (i, (x, a)) = (x, self.infer(x, d)?);
            // The other side can tell the type of a number.
            if a == E::NAT && self.guess_of(i).is_some() && !self.only_numbers(y) && self.guess_of(y).is_none()
                && let Ok((_, other)) = self.tried(|el| el.infer(y, d))? { self.reconsider(i, other, d)? }
            (a, x, self.carrier_level(a, d)?)
        };
        let y = self.check(y, a, d)?;
        Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(l))?))
    }
    fn infer(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let base = (self.late.len(), self.guesses.len());
        let x = self.infer_open(i, d);
        if let Ok((x, _)) = x { self.wrote(x, i) }
        self.close(base, x, d)
    }

    // Infer, leaving open arguments to a caller that knows the expected type.
    fn infer_open(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let res = if trace::watched() {
            self.traced("infer", Some(i), String::new(), |el| el.infer_inner(i, d).map_err(|e| e.at(el.ast[i].span)))
        } else {
            self.infer_inner(i, d).map_err(|e| e.at(self.ast[i].span))
        };
        let res = match res { Ok((x, ty)) if let Some(state) = self.a.kept_state_type(self.module, ty) => self.variables_of(x, state), res => res };
        if self.module.record_info && let Ok((_, ty)) = &res {
            self.note_inferred(self.ast[i].span, *ty);
        }
        res
    }
    fn infer_inner(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        self.a.tick(d)?;
        let d = d + 1;
        if matches!(self.ast[i].kind, X::Call(..) | X::Try(_)) {
            if !self.ran.is_empty() && let Some(answer) = self.answered(i)? { return Ok(answer) }
            if let Some(place) = self.marked(i) { return self.lent_here(i, place, d) }
        }
        let (x, t) = match &self.ast[i].kind {
            X::By(block) => return self.by_alone(*block, d),
            X::Hole(_) => return Err("unsolved hole (its type is not known here)".into()),
            X::Try(_) => return Err(self.cannot_leave("?")),
            &X::Group(x) => {
                let found = self.infer_open(x, d)?;
                if self.is_named_goal(i, x) { self.only_a_proof(i, found.1)?; }
                return Ok(found)
            }
            X::Block(ss, tail) => {
                let prev = std::mem::replace(&mut self.block_end, self.ast[i].span.end);
                let out = self.local_block(ss, *tail, None, &[], d);
                self.block_end = prev;
                return out;
            }
            X::Match(_, n, ..) if n.is_empty() => {
                return self.cases(i, None, d);
            }
            &X::If { cond, capture, yes, no } => return self.conditional((cond, capture, yes, no), None, d),
            X::Project(..) | X::Generic(..) | X::Universes(..) | X::Unary(s::Unary::Explicit, _) => return self.call(i, &[], false, d),
            X::Sort(None) => (Sort(0), Sort(1)),
            X::Sort(Some(i)) => {
                let l = self.level(*i, d)?;
                (Sort(l), Sort(self.a.levels.add(l, 1)?))
            }
            X::Tuple(xs) if xs.is_empty() => (Triv(0), Unit(0)),
            X::Tuple(xs) if let Some(names) = self.ast.labels_of(i) => return self.named_tuple(xs, names, d),
            X::Tuple(xs) if xs.len() == 2 => {
                let (x, a) = self.infer(xs[0], d)?;
                let (y, b) = self.infer(xs[1], d)?;
                // The library's pair, or the kernel's where that isn't imported.
                if self.module.library(PAIR, "Pair::mk").is_some() { return self.paired((x, a), (y, b)) }
                let b = self.a.shift(b, 1)?;
                let t = self.a.put(Sigma(a, b))?;
                return Ok((self.a.put(Pair(t, x, y))?, t));
            }
            X::Tuple(xs) if xs.len() > 2 && self.module.library(PAIR, "Pair::mk").is_some() => {
                let parts = xs.iter().map(|&x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
                let mut parts = parts.into_iter().rev();
                let last = parts.next().unwrap();
                return parts.try_fold(last, |rest, x| self.paired(x, rest));
            }
            X::Nat(n) => (self.a.number(literal(self.ast[*n])?)?, Nat),
            X::Str(s) => return self.text(self.ast[*s], d),
            X::Format(values, end) => return self.formatted(values, *end, d),
            X::Unary(s::Unary::Not, a) if let Some((class, method)) = self.module.operator("!") => {
                return self.linked_call(class, method, [*a], d);
            }
            X::Binary(op, a, b) if let Some((class, method)) = self.module.designated(op) => {
                return self.linked_call(class, method, [*a, *b], d);
            }
            X::Unary(s::Unary::Neg, a) => return self.negated(*a, None, d),
            &X::Binary(op @ (Binary::Add | Binary::Sub | Binary::Mul | Binary::Div | Binary::Rem | Binary::Lt | Binary::Le
                | Binary::Gt | Binary::Ge | Binary::Divides), a, b) => return self.arithmetic(op, a, b, None, d),
            &X::Binary(Binary::Compose, g, f) => return self.composed(g, f, d),
            &X::Ranged(test) => {
                let t = self.ranged(test, d)?;
                (self.a.get(t), Sort(self.carrier_level(t, d)?))
            }
            X::Binary(Binary::Ne, a, b) => {
                let (eq, sort) = self.identity(None, *a, *b, d)?;
                let empty = self.a.put(Empty(0))?;
                return Ok((self.a.put(Pi(eq, empty))?, sort));
            }
            X::Unary(s::Unary::Not, _) | X::Binary(Binary::And | Binary::Or, ..) => return self.bits(i, d),
            X::Binary(Binary::Arrow, a, b) => {
                let (a, l) = self.ty(*a, d)?;
                let (b, r) = self.ty(*b, d)?;
                (Pi(a, self.a.shift(b, 1)?), Sort(self.a.levels.max(l, r)?))
            }
            &X::Within(family) => return self.within_range(family, d),
            X::Binary(op @ (Binary::Conj | Binary::Disj | Binary::Iff), a, b)
                if let Some(term) = self.connective(*op, *a, *b, d)? => return Ok(term),
            X::Binary(Binary::Iff, a, b) => {
                // Both directions, as a pair.
                let (a, i) = self.ty(*a, d)?;
                let (b, j) = self.ty(*b, d)?;
                let (under_a, under_b) = (self.a.shift(b, 1)?, self.a.shift(a, 1)?);
                let there = self.a.put(Pi(a, under_a))?;
                let back = self.a.put(Pi(b, under_b))?;
                let back = self.a.shift(back, 1)?;
                (Sigma(there, back), Sort(self.a.levels.max(i, j)?))
            }
            X::Binary(Binary::Eq, a, b) => return self.identity(None, *a, *b, d),
            X::Lambda(ps, b) => {
                let n = self.ctx.len();
                self.params(ps, d)?;
                let (mut x, mut t) = self.outside(|el| el.infer(*b, d))?;
                for &(name, a) in self.ctx[n..].iter().rev() {
                    x = self.a.binder(Lam(a, x), name)?;
                    t = self.a.binder(Pi(a, t), name)?;
                }
                self.locals.retain(|&i| i < n);
                self.ctx.truncate(n);
                return Ok((x, t));
            }
            X::Path(_) => return self.call(i, &[], false, d),
            X::Call(h, args) if let Some(steps) = self.steps(*h, args) => return self.calculation(steps, d),
            X::Call(h, args) if self.name(*h) == Some(":rw_in") => return self.rw_hypothesis(args, d + 1),
            X::Call(h, _) if matches!(self.name(*h), Some(":apply" | ":rw")) =>
                return Err(tactics::err(format!("`{}` works on a goal, and nothing here says what to prove", &self.name(*h).unwrap()[1..]))),
            X::Call(h, args) if let [a, b] = args.as_slice()
                && let Some((class, method)) = self.module.designated_call(self.ast, *h) => {
                return self.linked_call(class, method, [a.kind.value, b.kind.value], d);
            }
            X::Call(h, args) if self.has_declared() && let [a, b] = args.as_slice() && self.written_approx(*h) => {
                return match self.similar(a.kind.value, b.kind.value, d)? {
                    Ok(term) => Ok(term),
                    Err(missing) => self.call(*h, args, true, d).map_err(|e| missing.unwrap_or(e)),
                }
            }
            X::Call(h, args) if let [a, b] = args.as_slice() && self.name(*h) == Some("#") => {
                return self.declared_binary("#", a.kind.value, b.kind.value, d);
            }
            X::Call(..) if let Some((symbol, a, b)) = self.bit_operator(i) => return self.bitwise(symbol, a, b, None, d),
            X::Call(..) if self.raised(i).is_some() => return Err(self.nowhere(i)),
            X::Call(..) if let Some(w) = self.notated(i) => return self.notation(i, w, None, d),
            X::Call(h, args) if self.name(*h) == Some(PRODUCT) => return self.product([args[0].kind.value, args[1].kind.value], d),
            X::Call(..) if let Some((xs, at)) = self.element(i) => return self.indexed(xs, at, d),
            X::Call(h, args) if let [a] = args.as_slice() && self.unbound(*h, declared::INVERSE) => {
                let x = self.infer(a.kind.value, d)?;
                return match self.inverse(x, a.kind.value, d)? {
                    Some(found) => Ok(found),
                    None => Err(self.meaningless(declared::INVERSE, x.1)),
                }
            }
            X::Call(h, args) => return self.call(*h, args, true, d),
            _ => return Err("unsupported expression".into()),
        };
        Ok((self.a.put(x)?, self.a.put(t)?))
    }
    fn unbound(&self, i: Index, name: &str) -> bool {
        let X::Path(path) = &self.ast[i].kind else { return false };
        let [head] = path.as_slice() else { return false };
        self.ast[head.kind] == name && self.local(head.kind).is_none()
            && !self.lets.iter().any(|l| l.0 == Some(head.kind))
            && !self.is_own(path) && self.module.lookup(name).is_none()
    }
    /// Whether this is `Squash::mk` of the built-in `Squash`.
    fn packs(&self, i: Index) -> bool {
        let X::Path(path) = &self.ast[i].kind else { return false };
        let [owner, make] = path.as_slice() else { return false };
        self.ast[owner.kind] == "Squash" && self.ast[make.kind] == "mk" && self.module.lookup("Squash").is_none()
    }
    fn unbound_tactic(&self, i: Index) -> Option<&'a str> {
        let X::Path(path) = &self.ast[i].kind else { return None };
        let [head] = path.as_slice() else { return None };
        let name = self.ast[head.kind];
        ((tactics::is_tactic(name) || self.module.producers.contains_key(name))
            && self.unbound(i, name)).then_some(name)
    }

    fn name(&self, i: Index) -> Option<&str> {
        if let X::Path(p) = &self.ast[i].kind
            && p.len() == 1
        {
            Some(self.ast[p[0].kind])
        } else {
            None
        }
    }
    fn local(&self, sym: SymId) -> Option<(usize, E)> {
        self.ctx.iter().rev().enumerate()
            .find_map(|(i, &(name, ty))| (name == Some(sym)).then_some((i, ty)))
    }
}

#[test]
fn omega_interning_respects_failure_and_explicit_choice() {
    let bad = s::parse_file("theorem bad: 0 == 1 { by omega }");
    let good = s::parse_file("theorem good: 0 == 0 { by omega }");
    for (mut module, after_success) in [(Module::default(), true), (Module::with_interning(false), false)] {
        assert!(module.extend(&bad).is_err());
        assert!(module.is_empty());
        assert!(!module.intern);
        module.extend(&good).unwrap();
        assert_eq!(module.intern, after_success);
    }

    let mut module = Module::default();
    let mut batch = vec![];
    let mixed = s::parse_file("axiom a: Nat; theorem bad: 0 == 1 { by omega }");
    assert!(module.extend_with(&mixed, |d| batch.push(d)).is_err());
    assert!(!module.intern);
    assert_eq!(module.len(), 1);
    assert_eq!(module.reference_batch(0, &batch).unwrap().len(), 1);
}

#[test]
fn tried_bounded_rolls_back_all_state_on_fuel_exhaustion() {
    let ast = s::parse_file("axiom a: Nat;");
    let module = Module::default();
    let mut arena = Arena::default();
    arena.reset();
    let (mut ctx, mut children) = (vec![], vec![]);
    let mut el = Elab::new(&ast, &module, &mut arena, &mut ctx, &mut children);
    let initial_fuel = el.a.levels.fuel;
    let initial_holes = el.a.hole_count();

    let res: Result<std::result::Result<(), Box<Error>>> = el.tried_bounded(5, |el| {
        el.ctx.push((None, E::NAT));
        el.lets.push((None, 0, E::NAT, E::NAT));
        el.ordered.insert(s::PatId(0), std::rc::Rc::from([s::PatId(0)]));
        el.values.insert(Index(0));
        el.results.push(0);
        el.points.push(0);
        el.below.push((s::StmtId(0), (E::NAT, 0)));
        el.symbols.push(("+".into(), 0));
        el.signs.push(("+", 0));
        el.recursive_parent = Some(0);
        el.deep = true;
        let span = Span { start: 0, end: 0 };
        el.module.warnings.borrow_mut().push(brackets::Warning { wrong: brackets::Wrong::Missing, head: span, name: span, brackets: span });
        el.module.remarks.borrow_mut().push("speculative remark".into());
        let _ = el.a.fresh(el.ctx, E::NAT)?;
        for _ in 0..20 { el.a.tick(0)?; }
        Ok(())
    });

    let err = res.expect("bounded fuel exhaustion must return Ok(Err(_))").expect_err("must hit fuel");
    assert_eq!(err.message, "fuel");
    assert_eq!(el.a.levels.fuel, initial_fuel - 5, "caller's kept fuel must be restored");
    assert!(el.ctx.is_empty());
    assert!(el.lets.is_empty());
    assert!(el.ordered.is_empty());
    assert!(el.values.is_empty());
    assert!(el.results.is_empty());
    assert!(el.points.is_empty());
    assert!(el.below.is_empty());
    assert!(el.symbols.is_empty());
    assert!(el.signs.is_empty());
    assert_eq!(el.recursive_parent, None);
    assert!(!el.deep);
    assert!(el.module.warnings.borrow().is_empty());
    assert!(el.module.remarks.borrow().is_empty());
    assert_eq!(el.a.hole_count(), initial_holes);
}

#[test]
fn auto_intern_preserves_configuration_and_holes() {
    let stop = Stop::default();
    let good = s::parse_file("theorem good: 0 == 0 { by omega }");
    let mut module = Module::default();
    module.set_recording_info(true);
    module.list_holes(true);
    module.set_format_on_demand(true);
    module.stop_when(Some(stop.clone()));
    module.extend(&good).unwrap();
    assert!(module.intern);
    assert!(module.record_info);
    assert!(module.holes.is_some());
    assert!(module.format_on_demand);
    assert!(module.stop.is_some());
    assert!(!module.take_info().is_empty());

    // When `auto_intern` tries interning on a file with `by omega` and fails
    // before accepting any declaration, recorded holes must still reach the caller.
    let with_hole = s::parse_file("theorem bad: 0 == 0 { ?goal } theorem other: 0 == 0 { by omega }");
    let mut module = Module::default();
    module.list_holes(true);
    module.set_recording_info(true);
    assert!(module.extend(&with_hole).is_err());
    assert!(!module.take_holes().is_empty(), "holes recorded in auto_intern candidate must be preserved");
}
