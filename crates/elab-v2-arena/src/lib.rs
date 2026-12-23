#![forbid(unsafe_code)]
//! Declaration-local, elaboration experiment.
mod block;
mod bridge;
pub mod derive_wire;
mod decreases;
mod tactics;
mod hooks;
pub mod tac_host;
pub use hooks::TacticProducer;
mod omega;
mod defaults;
mod bounds;
mod surface;
mod primitive;
mod ask;
mod calls;
mod conversion;
mod instance;
pub mod registry;
pub mod sha;
mod linked;
mod registrations;
mod hydration;
pub use linked::OPERATOR_PRELUDE;
pub use registry::{RegistryDelta, RegistryReads};
mod levels;
mod names;
pub use names::Access;
use heather_k1::hash::HashMap;
use names::Names;
mod nominal;
pub use nominal::parents;
mod solve;
use heather_k1 as k;
use heather_syntax_v2::{
    self as s, Binary, Expr as X, ExprId as Index, Item, Mode, Pattern, SymId,
};
use instance::Trie;
use k1_arena::check::{CoIndDecl, Decl, IndBlock};
use nominal::Family;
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
}
// `message` is the stable reason. The shown text depends on local names.
impl PartialEq for Error {
    fn eq(&self, other: &Self) -> bool {
        (self.span, &self.message, self.resource) == (other.span, &other.message, other.resource)
    }
}
impl Error {
    pub fn is_resource_error(&self) -> bool { self.resource }

    fn kernel(e: k::Error, message: &'static str) -> Box<Self> {
        let resource = matches!(e, k::Error::Fuel | k::Error::Depth | k::Error::Overflow);
        // A limit decides nothing, so do not call the declaration rejected.
        let shown = (resource && message.starts_with("K1 ")).then(|| {
            let (limit, advice) = match e {
                _ if message == LONG_CERTIFICATE => ("ran out of steps",
                    "`bv_decide` found a proof, but it is too long. Try smaller words, or prove part of the goal as a lemma"),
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
const NOT_A_PART: &str = "expected recursive child";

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
}

pub struct Module {
    grind: tactics::grind::Index,
    demand: Option<Box<hydration::Demand>>,
    registrations: registrations::Entries,
    producers: hooks::Producers,
    derivations: derive_wire::Prefix,
    tactics: Option<Box<omega::State>>,
    intern: bool,
    auto_intern: bool,
    scratch: Option<Box<Scratch>>,
    // The solver evaluates in this while the module is borrowed. That leaves
    // it exactly as it was.
    db: std::cell::RefCell<k1_arena::Arena>,
    nat: k1_arena::ExprId,
    vars: [k1_arena::ExprId; 8],
    arities: HashMap<u32, u16>,
    names: Names,
    importing: bool,
    scope: String,
    defaults: HashMap<u32, Vec<defaults::DefaultArg>>,
    // Sorted (first constructor, family) ranges for named calls.
    constructors: Vec<(u32, u32)>,
    modes: HashMap<u32, Vec<Parameter>>,
    count: usize,
    definitions: Vec<Option<k1_arena::ExprId>>,
    families: HashMap<u32, Family>,
    has_parents: bool,
    recursors: HashMap<u32, u32>,
    observations: HashMap<u32, (u32, bool)>,
    instances: Trie,
    delta: RegistryDelta,
    reads: std::cell::RefCell<RegistryReads>,
    head_names: std::cell::RefCell<HashMap<u32, String>>,
    links: HashMap<String, (u32, String)>,
    // Operators that the module being replayed knows nothing of.
    unlinked: Vec<String>,
    // Compare types the kernel would otherwise compare, to locate a rejection.
    explaining: bool,
    /// Whether the type expected of a call fills holes before its arguments
    /// are checked. See [Self::retry_forward].
    forward: bool,
    /// Whether a hole was filled by taking the arguments of two calls as equal,
    /// and whether that is allowed. See [Self::retry_certain].
    guessed: std::cell::Cell<bool>,
    certain: bool,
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
            demand: None,
            scratch: None,
            registrations: Default::default(),
            producers: Default::default(),
            tactics: None,
            intern,
            auto_intern: false,
            // A de Bruijn index is syntax. Its type is still checked in
            // the current context, even when the node itself is shared.
            vars: std::array::from_fn(|i| db.var(i as u32).unwrap()),
            nat: db.make(k1_arena::Tag::Nat, &[]).unwrap(),
            arities: HashMap::default(),
            db: db.into(),
            names: Names::default(),
            importing: false,
            scope: String::new(),
            defaults: HashMap::default(),
            constructors: vec![],
            modes: HashMap::default(),
            count: 0,
            definitions: vec![],
            families: HashMap::default(),
            has_parents: false,
            recursors: HashMap::default(),
            observations: HashMap::default(),
            instances: Trie::default(),
            derivations: Default::default(),
            delta: RegistryDelta::default(),
            reads: Default::default(),
            head_names: Default::default(),
            links: HashMap::default(),
            unlinked: vec![],
            explaining: false,
            forward: false,
            guessed: std::cell::Cell::new(false),
            certain: false,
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

    /// Replay checked dependencies with module-local unfoldings sealed.
    pub fn extend_import(&mut self, ast: &s::Ast<'_>, accept: impl FnMut(Checked))
        -> std::result::Result<(), Error>
    {
        self.importing = true;
        let result = self.extend_with(ast, accept);
        self.importing = false;
        result
    }

    pub fn arena(&self) -> std::cell::Ref<'_, k1_arena::Arena> {
        self.db.borrow()
    }
    pub fn len(&self) -> usize {
        self.count
    }
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }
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
    pub fn extend_with(&mut self, ast: &s::Ast<'_>, mut accept: impl FnMut(Checked)) -> std::result::Result<(), Error> {
        if let Some(e) = ast.errors.first() {
            return Err(Error { span: e.span, .."parse error".into() });
        }
        // Reuse small working sets across incremental edits and namespace
        // boundaries. No scratch ID is visible after the next reset.
        self.grind.begin(ast, self.count);
        let mut scratch = self.scratch.take().unwrap_or_default();
        // A file can introduce prerequisites before its first omega proof.
        // Stage their IDs too: switching arenas after publication is unsafe.
        if self.auto_intern && self.is_empty()
            && ((ast.symbols.contains(&"omega")
                && omega::requested(ast, Span { start: 0, end: u32::MAX }, false).1)
                || decreases::has_decreases(ast))
        {
            let mut candidate = Self::with_interning(true);
            candidate.importing = self.importing;
            candidate.grind.begin(ast, 0);
            candidate.producers.clone_from(&self.producers);
            let mut staged = vec![];
            let result = candidate.items(ast, &ast.roots, &mut |d| staged.push(d), &mut scratch);
            if candidate.tactics.as_ref().is_some_and(|state| state.omega.is_some() || state.decreases.is_some()) {
                *self = candidate;
                staged.into_iter().for_each(accept);
                return result.map_err(|e| *e);
            }
            if staged.is_empty() {
                return result.map_err(|e| *e);
            }
            // Rebuild any accepted prefix in the original arena on failure.
        }
        let result = self.items(ast, &ast.roots, &mut accept, &mut scratch);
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

    fn items(
        &mut self, ast: &s::Ast<'_>, roots: &[s::DeclId],
        accept: &mut dyn FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        if roots.len() > 1 {
            self.names.reserve(roots.len());
        }
        let mut published = Vec::new();
        let mut expanded = Cow::Borrowed(ast);
        for &root in roots {
            // Child items of a namespace record their own publications.
            let nested = matches!(ast[root].kind.item, Item::Namespace(..));
            let mut emit = |d: Checked| {
                if !nested { published.push(d.clone()) }
                accept(d)
            };
            let start = self.scope.len();
            for n in Self::qualifier(ast, root) {
                self.scope.push_str(ast[n.kind]);
                self.scope.push_str("::");
            }
            self.expand_bounds(&mut expanded, root);
            let ast = &expanded;
            self.guessed.set(false);
            let result = self.item(ast, root, &mut emit, scratch)
                .or_else(|e| self.retry_tactics(ast, root, &mut emit, scratch, e))
                .or_else(|e| self.retry_forward(ast, root, &mut emit, scratch, e))
                .or_else(|e| self.retry_certain(ast, root, &mut emit, scratch, e))
                .or_else(|e| self.explain(ast, root, &mut emit, scratch, e));
            self.scope.truncate(start);
            result.map_err(|e| e.at(ast[root].span))?;
            self.derivations.pending.append(&mut published);
        }
        Ok(())
    }

    /// Arguments are checked from left to right, and what is expected of a
    /// call comes last. If that leaves a hole or meets a type that isn't known
    /// yet, start with what is expected instead.
    #[cold]
    fn retry_forward(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        if self.forward || !matches!(ast[root].kind.item, Item::Theorem(..) | Item::Fn(..)) { return Err(original) }
        self.forward = true;
        let result = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        self.forward = false;
        result.map_err(|_| original)
    }

    /// `f(?a)` can equal `f(b)` for other values of `?a` than `b`. If a proof
    /// fails after `b` was chosen, try again without such choices.
    #[cold]
    fn retry_certain(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        if !self.guessed.get() || matches!(ast[root].kind.item, Item::Namespace(..))
            || original.resource && original.message == LONG_CERTIFICATE { return Err(original) }
        self.certain = true;
        let result = self.item(ast, root, accept, scratch)
            .or_else(|e| self.retry_tactics(ast, root, accept, scratch, e));
        self.certain = false;
        result.map_err(|_| original)
    }

    /// The kernel rejects a whole declaration. Elaborate it again, comparing
    /// every type here, to report the expression at fault.
    #[cold]
    fn explain(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, rejected: Box<Error>,
    ) -> Result<()> {
        if rejected.message != "K1 rejected declaration" || rejected.resource || self.demand.is_some() {
            return Err(rejected);
        }
        self.explaining = true;
        let again = self.item(ast, root, accept, scratch);
        self.explaining = false;
        again.map_err(|found| match found.shown {
            Some(_) => Box::new(Error { message: rejected.message, ..*found }),
            None => rejected,
        })
    }

    fn item(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch,
    ) -> Result<()> {
        let item = &ast[root].kind.item;
        match item {
            Item::Axiom(..) if let Some(request) = derive_wire::request(ast, root)? => {
                return self.generate(request, accept)
            }
            Item::Register(table, path) => return self.register_entry(ast, *table, path),
            Item::LinkedDesignation(op, path) => return self.link(ast, *op, path),
            _ => {}
        }
        if let Item::Namespace(n, children) = item {
            let start = self.scope.len();
            self.scope.push_str(ast[n.kind]);
            self.scope.push_str("::");
            let result = self.items(ast, children, accept, scratch);
            self.scope.truncate(start);
            result?;
            return Ok(());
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
            if let Item::Mutual(ids) = item {
                for &id in ids {
                    if let Some(m) = decreases::measure_for(ast, id) {
                        return Err(Box::new(Error {
                            span: ast[m].span,
                            .."mutual decreases groups are not supported yet".into()
                        }));
                    }
                }
            }
            ensure(!ast[root].kind.instance, "instance block")?;
            let cp = self.db.get_mut().checkpoint();
            let block = self.block(ast, item, arena, ctx, accept).inspect_err(|_| {
                self.db.get_mut().rewind(cp).expect("unpublished block");
            })?;
            accept(block);
            return Ok(());
        }
        if let Some(measure) = decreases::measure_for(ast, root) {
            return match item {
                Item::Fn(h, t, b) => {
                    self.decreases_fn(ast, root, h, *t, *b, measure, accept, scratch)
                }
                Item::Theorem(..) => Err(Box::new(Error {
                    span: ast[measure].span,
                    .."decreases on theorem is not supported yet".into()
                })),
                _ => Err(Box::new(Error {
                    span: ast[measure].span,
                    .."decreases is only supported on fn declarations".into()
                })),
            };
        }
        let (h, t, b) = match item {
            Item::Fn(h, t, b) | Item::Theorem(h, t, b) => (h, *t, Some(*b)),
            Item::Axiom(h, t) => (h, *t, None),
            _ => return Err("unsupported declaration".into()),
        };
        let anonymous = ast[root].kind.instance && ast[h.name.kind] == "instance"
            && ast.syntax.iter().any(|s| matches!(s, s::Surface::Instance(id) if *id == root));
        let name = if anonymous { format!("$instance{}", self.len()).into() }
            else { self.qualified(ast[h.name.kind]) };
        self.fresh(&name).map_err(|e| e.at(h.name.span))?;
        arena.levels.bind(ast, h)?;
        let mut el = Elab {
            ast,
            module: self,
            function: None,
            deep: false,
            recursive_defaults: &[],
            recursive_parent: None,
            late: vec![],
            unfilled: vec![],
            open_holes: false,
            guessing: false,
            aim: None,
            children,
            a: arena,
            ctx,
            lets: vec![],
            pending: vec![],
            inferred: vec![],
            locals: vec![],
        };
        let instance = ast[root].kind.instance;
        let defaults = el.header(h, matches!(item, Item::Fn(..)) && !instance)?;
        let (ty, _) = el.ty(t, 0)?;
        // Only a direct match body can use its minors as the
        // function's recursive results. Nested computations cannot.
        if let Some(body) = b {
            let tail = strip_wrappers(ast, body);
            if let X::Match(scrutinee, ..) = ast[tail].kind {
                el.function = Some((h, scrutinee));
                el.recursive_defaults = &defaults;
            }
        }
        let mut body = if anonymous {
            let Some(X::Call(_, fields)) = b.map(|i| &ast[i].kind) else { return Err("instance fields".into()) };
            Some(el.dictionary(ty, fields)?)
        } else if let Some(i) = b {
            Some(match el.tried(|el| el.check_body(i, ty, &h.params))? {
                Ok(x) => x,
                Err(e) if e.message == NOT_A_PART => {
                    el.deep = true;
                    el.recursive_parent = None;
                    el.check_body(i, ty, &h.params)?
                }
                Err(e) => return Err(e),
            })
        } else { None };
        el.resolve()?;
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
            Some(el.a.key(self, t)?)
        } else {
            None
        };
        let univ_params = arena.levels.generalize()?;
        if matches!(item, Item::Theorem(..)) { arena.settle_proof(ty)?; }
        arena.finish()?;
        let ty = arena.zonk(ty)?;
        let body = body.map(|x| arena.zonk(x)).transpose()?;
        let cp = self.db.get_mut().checkpoint();
        let inputs = (|| {
            let defaults = self.export_defaults(ast, h, arena, defaults, memo, univ_params)?;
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
            Ok((ty, body, defaults))
        })();
        let (ty, body, defaults) = match inputs {
            Ok(pair) => pair,
            Err(e) => {
                self.db.get_mut().rewind(cp).expect("unpublished inputs");
                return Err(e);
            }
        };
        let decl = match body {
            Some(b) if matches!(item, Item::Fn(..)) && !(self.importing
                && matches!(Self::modifier(ast, root), Some("interface" | "priv"))) => Decl::Def(ty, b),
            Some(b) => Decl::Theorem(ty, b),
            None => Decl::Axiom(ty),
        };
        let checked = Checked::Term(CheckedTerm { decl, univ_params });
        let id = if self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
            self.publish(univ_params, &checked, arena.fuel, accept)
                .map(|range| range.start)
                .inspect_err(|_| self.db.get_mut().rewind(cp).expect("unpublished batch"))
        } else {
            self.db.get_mut().add_checked(cp, univ_params, decl, arena.fuel)
        }
            .map_err(|e| {
                let msg = if e == k::Error::Depth {
                    "K1 depth limit exceeded checking declaration"
                } else if e == k::Error::Fuel && arena.fuel == CERTIFICATE_GAS {
                    LONG_CERTIFICATE
                } else { "K1 rejected declaration" };
                Error::kernel(e, msg).at(b.map_or(ast[t].span, |i| ast[i].span))
            })?;
        if univ_params != 0 {
            self.arities.insert(id, univ_params);
        }
        self.count = id as usize + 1;
        if matches!(item, Item::Theorem(..)) {
            self.grind.publish(self.db.get_mut(), id, ty);
        }
        if let Decl::Def(_, body) = decl {
            self.definitions.resize(id as usize, None);
            self.definitions.push(Some(body));
        }
        let modes: Vec<_> =
            if instance || h.params.iter().any(|p| p.kind.mode != Mode::Explicit) {
                h.params.iter().map(|p| {
                    let mode = p.kind.mode.calling();
                    let name = ast[p.kind.name.kind];
                    Parameter { mode, name: Some(Names::inline(name).map_or_else(||Label::Long(name.into()), Label::Inline)) }
                }).collect()
            } else {
                vec![]
            };
        if let Some(key) = key {
            self.add_instance(key, id, modes.iter().map(|p|p.mode).collect());
        }
        self.register(&name, id, modes);
        if !defaults.is_empty() { self.defaults.insert(id, defaults); }
        accept(checked);
        Ok(())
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
    ctx: Vec<(Option<SymId>, E)>,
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
    // The constructor that stands at the field once it is split.
    split: Option<(E, usize)>,
}

#[derive(Clone)]
struct Unfilled {
    source: Index,
    ty: E,
    hole: E,
    ctx: Vec<(Option<SymId>, E)>,
    lets: Vec<(Option<SymId>, usize, E, E)>,
}

/// An argument that waits for its type. The hole stands for it meanwhile.
#[derive(Clone)]
struct Late {
    source: Index,
    ty: E,
    hole: E,
    depth: usize,
    // Why the first try failed, and how much of the type was unknown then.
    failed: Option<(Box<Error>, usize)>,
}

struct Elab<'a, 'b> {
    ast: &'a s::Ast<'a>,
    module: &'b Module,
    function: Option<(&'a s::Header, Index)>,
    // Whether it calls itself on parts of parts.
    deep: bool,
    recursive_defaults: &'b [(usize, E)],
    recursive_parent: Option<u32>,
    late: Vec<Late>,
    /// Holes that their own call left open. A later argument of a call around
    /// it can still fill them.
    unfilled: Vec<Unfilled>,
    /// Whether `_` may stay open, for a tactic that takes it as a variable.
    open_holes: bool,
    /// Nothing else will say what is still unknown, so a tuple is a `Pair`
    /// and an equation ends where the last one that proves it does.
    guessing: bool,
    /// The type expected of the call that is elaborated next.
    aim: Option<E>,
    children: &'b mut Vec<Child>,
    a: &'b mut Arena,
    lets: Vec<(Option<SymId>, usize, E, E)>,
    pending: Vec<instance::Goal>,
    inferred: Vec<InferredType>,
    locals: Vec<usize>,
    ctx: &'b mut Vec<(Option<SymId>, E)>,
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
            let (a, l) = if matches!(self.ast[p.kind.ty].kind, X::InferredSort) {
                let u = self.a.levels.generic(p.kind.name.kind)?;
                (self.a.put(Sort(u))?, self.a.levels.add(u, 1)?)
            } else { self.ty(p.kind.ty, d + 1)? };
            if p.kind.mode == Mode::Inst {
                self.locals.push(self.ctx.len())
            }
            self.ctx.push((name, a));
            level = self.a.levels.max(level, l)?;
        }
        Ok(level)
    }
    fn ty(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        self.ty_inner(i, d).map_err(|e| e.at(self.ast[i].span))
    }
    fn ty_inner(&mut self, i: Index, d: usize) -> Result<(E, u32)> {
        let (x, t) = self.infer(i, d + 1)?;
        let t = self.a.whnf(self.module, t, d)?;
        let Sort(l) = self.a.get(t) else {
            return Err("expected type".into());
        };
        // A term checked against this type must see which instances it uses.
        if !self.pending.is_empty() { self.resolve_known()?; }
        Ok((x, l))
    }
    fn check(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        self.check_at(i, t, d, false)
    }
    fn check_at(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        let base = self.late.len();
        let x = self.check_inner(i, t, d, body).map_err(|e| e.at(self.ast[i].span));
        self.close(base, x, d)
    }

    /// Check an argument, leaving proofs by evaluation to the call it is for.
    fn check_open(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        let base = self.late.len();
        let x = self.check_inner(i, t, d, false).map_err(|e| e.at(self.ast[i].span))?;
        self.settle(base, d, true)?;
        Ok(x)
    }

    /// Check an argument. One that needs a type which later arguments or the
    /// goal still have to supply is left open for [Self::settle].
    fn argument(&mut self, mut i: Index, t: E, d: usize) -> Result<E> {
        while let X::Group(x) = self.ast[i].kind { i = x; }
        let hole = match &self.ast[i].kind {
            X::Hole(None) => self.implicit(t)?,
            X::Lambda(ps, _) if self.awaits_domain(ps, t, d)? => self.a.fresh(self.ctx, t)?,
            _ if self.a.unsolved(t)? == 0 => return self.check(i, t, d),
            X::Call(h, xs) if xs.is_empty() && self.unbound(*h, "Refl") => self.a.fresh(self.ctx, t)?,
            _ => match self.tried(|el| el.check_open(i, t, d))? {
                Ok(x) => return Ok(x),
                Err(e) => return self.postpone(i, t, e),
            },
        };
        self.late.push(Late { source: i, ty: t, hole, depth: self.ctx.len(), failed: None });
        Ok(hole)
    }

    /// Leave an argument until the type of the whole call has been compared
    /// with what is expected.
    fn leave(&mut self, mut source: Index, ty: E, d: usize) -> Result<E> {
        while let X::Group(x) = self.ast[source].kind { source = x; }
        if self.a.unsolved(ty)? == 0 { return self.argument(source, ty, d) }
        let hole = if matches!(self.ast[source].kind, X::Hole(None)) { self.implicit(ty)? } else { self.a.fresh(self.ctx, ty)? };
        self.late.push(Late { source, ty, hole, depth: self.ctx.len(), failed: None });
        Ok(hole)
    }

    /// Compare the type of a call with what is expected, if that says something.
    fn aim_at(&mut self, ty: E, aim: Option<E>) -> Result<()> {
        let Some(aim) = aim else { return Ok(()) };
        if self.a.unsolved(ty)? != 0 { let _ = self.tried(|el| el.equate(ty, aim))?; }
        Ok(())
    }

    /// Check a part of a pair. The other one can say what `_` is.
    fn component_of(&mut self, i: Index, t: E, d: usize) -> Result<E> {
        if matches!(self.ast[i].kind, X::Hole(None)) || self.a.unsolved(t)? != 0 { self.argument(i, t, d) } else { self.check(i, t, d) }
    }

    /// Leave an argument that failed for a second try, since its type wasn't
    /// known in full. In `pure(low(_, x))` only the goal tells what `_` is.
    fn postpone(&mut self, source: Index, ty: E, failed: Box<Error>) -> Result<E> {
        let hole = self.a.fresh(self.ctx, ty)?;
        let failed = Some((failed, self.a.unsolved(ty)?));
        self.late.push(Late { source, ty, hole, depth: self.ctx.len(), failed });
        Ok(hole)
    }

    /// Run `f`, and undo everything it did if it fails.
    fn tried<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<std::result::Result<T, Box<Error>>> {
        self.undoing(|x| x.is_err(), f)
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
        let kept = (self.pending.clone(), self.inferred.clone(), self.late.clone(), self.unfilled.clone());
        let sizes = [self.ctx.len(), self.lets.len(), self.locals.len(), self.children.len()];
        let result = f(self);
        if result.as_ref().is_err_and(|e| e.is_resource_error()) { return result.map(Ok) }
        if undo(&result) {
            (self.pending, self.inferred, self.late, self.unfilled) = kept;
            self.ctx.truncate(sizes[0]);
            self.lets.truncate(sizes[1]);
            self.locals.truncate(sizes[2]);
            self.children.truncate(sizes[3]);
            self.a.rollback(mark);
        }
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

    fn close<T>(&mut self, base: usize, result: Result<T>, d: usize) -> Result<T> {
        if self.late.len() == base { return result }
        let result = result.and_then(|x| self.settle(base, d, false).map(|()| x));
        self.late.truncate(base);
        result
    }

    /// Finish the arguments left open since `base`, those with known types
    /// first. A proof by evaluation gets stuck if it comes before what it
    /// evaluates is known, so `outer` leaves such proofs to the caller.
    fn settle(&mut self, base: usize, d: usize, outer: bool) -> Result<()> {
        while self.late.len() > base {
            let mut best = (4, base);
            for i in base..self.late.len() {
                let Late { source, ty, ref failed, .. } = self.late[i];
                let kind = &self.ast[source].kind;
                let rank = if let &Some((_, unknown)) = failed {
                    if self.a.unsolved(ty)? < unknown { 0 } else { 3 }
                } else {
                    match kind {
                        X::Lambda(ps, _) => if self.awaits_domain(ps, ty, d)? { 3 } else { 0 },
                        // Plain holes are filled by the others.
                        X::Hole(_) => 1,
                        _ if self.a.unsolved(ty)? == 0 => 0,
                        // The expected type is known by now, and the first
                        // arguments tell what the later ones are about.
                        X::Call(h, xs) if self.module.forward && !(xs.is_empty() && self.unbound(*h, "Refl")) => 1,
                        X::Path(_) if self.module.forward => 1,
                        _ => 2,
                    }
                };
                // Of the proofs, those for outer calls come later in the list
                // and say more about the holes.
                if rank < best.0 || rank == 2 && best.0 == 2 { best = (rank, i); }
                if rank == 0 { break; }
            }
            let (rank, next) = best;
            if outer && rank == 2 && self.late[base..].iter().all(|l| l.failed.is_none() && matches!(self.ast[l.source].kind, X::Call(..))) {
                return Ok(());
            }
            let Late { source, ty, hole, depth, failed } = self.late.remove(next);
            if let Some((e, unknown)) = failed && self.a.unsolved(ty)? >= unknown {
                // Nothing else will say what a tuple in here is, so it is a pair.
                if self.guessing { return Err(e) }
                self.guessing = true;
                let value = self.tried(|el| el.check(source, ty, d + 1));
                self.guessing = false;
                let Ok(value) = value? else { return Err(e) };
                self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
                continue;
            }
            ensure(depth == self.ctx.len(), "argument left open under a binder")?;
            if matches!(self.ast[source].kind, X::Hole(_)) {
                let found = self.a.whnf(self.module, hole, d)?;
                if !self.open_holes && self.a.open_head(found) {
                    self.unfilled.push(Unfilled { source, ty, hole, ctx: self.ctx.clone(), lets: self.lets.clone() });
                }
                continue;
            }
            let value = self.check(source, ty, d + 1)?;
            self.equate(hole, value).map_err(|e| e.at(self.ast[source].span))?;
        }
        Ok(())
    }
    /// Make two terms equal, filling holes. A hole that isn't known well
    /// enough yet leaves an equation for later.
    fn equate(&mut self, x: E, y: E) -> Result<()> {
        self.a.scope.clear();
        self.a.scope.extend(self.ctx.iter().map(|&(_, ty)| ty));
        let mark = self.a.mark();
        let mut result = self.a.attempt(self.module, x, y, true);
        if result.is_ok() { result = self.a.discard_steps(&mark); }
        self.a.expectant = false;
        self.a.scope.clear();
        result
    }

    /// Report the first hole that nothing filled.
    fn all_filled(&mut self) -> Result<()> {
        for x in std::mem::take(&mut self.unfilled) {
            let found = self.a.whnf(self.module, x.hole, 0)?;
            if !self.a.open_head(found) { continue }
            *self.ctx = x.ctx;
            self.lets = x.lets;
            return Err(self.hole(None, x.ty).at(self.ast[x.source].span));
        }
        Ok(())
    }
    fn check_inner(&mut self, i: Index, t: E, d: usize, body: bool) -> Result<E> {
        self.a.tick(d)?;
        match &self.ast[i].kind {
            X::Nat(n) if t != E::NAT && self.has_algebra()
                && matches!(self.ast[*n], "0" | "1") && self.a.is_ground(t) => {
                let field = if self.ast[*n] == "0" { "zero" } else { "one" };
                if let Some((v, ty)) = self.arithmetic_field(t, field)? {
                    self.equate(ty, t)?;
                    return Ok(v);
                }
            }
            X::If { cond, capture: None, yes, no } => {
                let (x,ty) = self.infer(*cond,d+1)?;
                let ty = self.a.whnf(self.module,ty,d+1)?;
                let (elim,false_first,_,_) = self.state_elim(ty,t,false,d+1)?;
                let a = self.check(*yes,t,d+1)?;
                let b = self.check(*no,t,d+1)?;
                return self.a.apply(elim,&if false_first { [b,a,x] } else { [a,b,x] })
            }
            X::Path(_) if let Some(name) = self.unbound_tactic(i)
                && self.module.producers.contains_key(name) => return self.by_call(name, &[], t, d + 1),
            X::By(block) => return self.by(*block, t, d + 1),
            X::Hole(name) => return Err(self.hole(name.map(|n| n.kind), t)),
            X::Group(x) => return self.check_at(*x, t, d + 1, body),
            X::Block(ss, Some(x)) if ss.is_empty() => return self.check_at(*x, t, d + 1, body),
            X::Block(ss, tail) => return Ok(self.local_block(ss, *tail, Some(t), &[], d + 1)?.0),
            X::Tuple(xs) if xs.is_empty() => {
                let goal = self.a.whnf(self.module, t, d)?;
                if let Unit(level) = self.a.get(goal) { return self.a.put(Triv(level)); }
            }
            X::Tuple(xs) if xs.len() == 2 => {
                let mut goal = self.a.whnf(self.module, t, d)?;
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
                    let x = self.component_of(xs[0], a, d + 1)?;
                    let rest = self.a.sub(rest, x)?;
                    let Pi(b, _) = self.a.get(rest) else { return Err("expected a pair".into()) };
                    let y = self.component_of(xs[1], b, d + 1)?;
                    return self.a.apply(make, &[x, y]);
                }
                let Sigma(a, b) = self.a.get(goal) else { return Err("expected Sigma or Pair".into()) };
                let x = self.component_of(xs[0], a, d + 1)?;
                let b = self.a.sub(b, x)?;
                let y = self.component_of(xs[1], b, d + 1)?;
                return self.a.put(Pair(t, x, y));
            }
            X::Call(h, args) if matches!(self.ast[*h].kind, X::Hole(None)) && args.iter().any(|a| a.kind.name.is_some()) =>
                return self.expected_record(args, t, d + 1),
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
                // An operation that isn't known yet would stop the evaluation.
                if !self.pending.is_empty() { self.resolve_known()?; }
                // The kernel compares the sides, but only here can they fill holes.
                let open = self.a.unsolved(x)? + self.a.unsolved(y)? != 0;
                self.a.expectant = open;
                if open {
                    // Such a proof can evaluate a whole table to fill them,
                    // so each one that is written may cost a declaration's worth.
                    self.a.fuel = CERTIFICATE_GAS;
                    self.a.levels.fuel += GAS as usize;
                }
                if (self.module.explaining || open)
                    && self.equate(x, y).is_err_and(|e| e.message == "type mismatch") {
                    return Err(self.unequal(t, x, y, d));
                }
                // K1 decides endpoint conversion, including transparent global unfolding.
                return self.a.put(Refl(a, x));
            }
            X::Lambda(ps, body) if matches!(self.a.get(t), Pi(..))
                || matches!(self.ast[*body].kind, X::By(_))
                || matches!(&self.ast[*body].kind, X::Call(h, args) if args.is_empty()
                    && (self.unbound(*h, "Refl") || self.unbound(*h, "SRefl")))
                || ps.iter().any(|p| matches!(self.ast[p.kind.ty].kind, X::Hole(None))) => {
                let start = self.ctx.len();
                let mut goal = t;
                for p in ps {
                    let head = self.a.whnf(self.module, goal, d)?;
                    let Pi(dom, cod) = self.a.get(head) else { return Err("expected function".into()) };
                    ensure(self.ast[p.kind.name.kind] == "_"
                        || !self.ctx[start..].iter().any(|x| x.0 == Some(p.kind.name.kind)), "bad parameter")?;
                    if matches!(self.ast[p.kind.ty].kind, X::Hole(None)) {
                        ensure(self.ctx.len() < 63 && p.kind.mode == Mode::Explicit, "bad parameter")?;
                        self.ctx.push((Some(p.kind.name.kind), dom));
                    } else {
                        self.params(std::slice::from_ref(p), d)?;
                        self.equate(self.ctx.last().unwrap().1, dom)?;
                    }
                    goal = cod;
                }
                let mut x = self.check(*body, goal, d + 1)?;
                for &(_, dom) in self.ctx[start..].iter().rev() { x = self.a.put(Lam(dom, x))?; }
                self.ctx.truncate(start);
                self.locals.retain(|&i| i < start);
                return Ok(x);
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
            X::Match(x, n, motive, arms) => {
                return self.cases((*x, n), arms, *motive, Some(t), d + 1).map(|r| r.0);
            }
            _ => (),
        }
        if self.module.forward && matches!(self.ast[i].kind, X::Call(..)) { self.aim = Some(t); }
        let (x, u) = self.infer_open(i, d + 1)?;
        // A solved declaration body is checked against this exact signature
        // by K1. Avoid normalizing both equality endpoints twice. Nested
        // checks and comparisons that could solve implicits still run here.
        if body && !self.module.explaining && matches!(self.a.get(t), Id(..)) && matches!(self.a.get(u), Id(..))
            && self.a.finish().is_ok()
        {
            return Ok(x);
        }
        // An explicit reflexivity proof can have convertible endpoints
        // (e.g. a projection of a constructed record). Check its carrier
        // here and leave endpoint reduction to the kernel.
        if self.module.has_parents && let Global(from, _) = self.a.head_args(u).0
            && self.module.families.get(&from).is_some_and(|f| !f.parents.is_empty())
            && let Global(to, _) = self.a.head_args(t).0 && from != to
            && let Some((parent, ty)) = self.a.inherited(self.module, x, u, |id, _| id == to)? {
            self.equate(ty, t)?;
            return Ok(parent);
        }
        // A comparison may need the operations that instances supply. When
        // equations already wait for them, each failed one costs another try.
        if !self.pending.is_empty() && self.a.open_count() != 0 { self.resolve_known()?; }
        let mut comparison = self.equate(u, t);
        if comparison.as_ref().is_err_and(|e| e.message == "type mismatch") && self.resolve_known()? {
            comparison = self.equate(u, t);
        }
        if let Refl(carrier, _) = self.a.get(x)
            && let Id(expected, _, _) = self.a.get(t)
            && comparison.as_ref().is_err_and(|e| e.message == "type mismatch")
        {
            self.equate(carrier, expected)?;
        } else {
            comparison.map_err(|e| self.mismatch(e, t, u))?;
        }
        Ok(x)
    }

    /// `_(first = x, second = y)`, a value of the record that is expected here.
    fn expected_record(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        let goal = self.a.whnf(self.module, goal, d)?;
        let (head, params) = self.a.head_args(goal);
        let family = if let Global(id, _) = head { self.module.families.get(&id).filter(|f| f.eta) } else { None };
        let (Some(family), Global(_, ls)) = (family, head) else {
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
        }
        let mut x = self.a.put(Global(ctor, ls))?;
        x = self.a.apply(x, &params)?;
        let mut t = self.a.fields(self.module, ctor, ls, &params)?;
        for field in &fields {
            let arg = args.iter().find(|a| a.kind.name.is_some_and(|n| self.ast[n.kind] == field.as_str()))
                .ok_or_else(|| tactics::err(format!("missing required field `{field}`")))?;
            let Pi(dom, rest) = self.a.get(t) else { return Err("bad record fields".into()) };
            let value = self.argument(arg.kind.value, dom, d)?;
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
        } else if matches!(self.ast[x].kind, X::Nat(_)) && self.has_algebra() {
            let (y, a) = self.infer(y, d)?;
            let x = self.check(x, a, d)?;
            let level = self.carrier_level(a, d)?;
            return Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(level))?));
        } else {
            let (x, a) = self.infer(x, d)?;
            (a, x, self.carrier_level(a, d)?)
        };
        let y = self.check(y, a, d)?;
        Ok((self.a.put(Id(a, x, y))?, self.a.put(Sort(l))?))
    }
    fn infer(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let base = self.late.len();
        let x = self.infer_open(i, d);
        self.close(base, x, d)
    }

    // Infer, leaving open arguments to a caller that knows the expected type.
    fn infer_open(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        self.infer_inner(i, d).map_err(|e| e.at(self.ast[i].span))
    }
    fn infer_inner(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        self.a.tick(d)?;
        let d = d + 1;
        let (x, t) = match &self.ast[i].kind {
            X::By(_) => return Err("tactic needs an expected type".into()),
            X::Hole(_) => return Err("unsolved hole (its type is not known here)".into()),
            X::Group(x) => return self.infer_open(*x, d),
            X::Block(ss, tail) => return self.local_block(ss, *tail, None, &[], d),
            X::Match(x, n, motive, arms) if n.is_empty() => {
                return self.cases((*x, n), arms, *motive, None, d);
            }
            X::If { cond, capture: None, yes, no } => {
                let (x, ty) = self.infer(*cond, d)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                let (a, t) = self.infer(*yes, d)?;
                let b = self.check(*no, t, d)?;
                let t = self.a.zonk(t)?;
                let (elim, false_first, _, _) = self.state_elim(ty, t, false, d)?;
                return Ok((self.a.apply(elim, &if false_first { [b, a, x] } else { [a, b, x] })?, t));
            }
            X::Project(..) | X::Generic(..) | X::Universes(..) | X::Unary(s::Unary::Explicit, _) => return self.call(i, &[], false, d),
            X::Sort(None) => (Sort(0), Sort(1)),
            X::Sort(Some(i)) => {
                let l = self.level(*i, d)?;
                (Sort(l), Sort(self.a.levels.add(l, 1)?))
            }
            X::Tuple(xs) if xs.is_empty() => (Triv(0), Unit(0)),
            X::Tuple(xs) if xs.len() == 2 => {
                let (x, a) = self.infer(xs[0], d)?;
                let (y, b) = self.infer(xs[1], d)?;
                let b = self.a.shift(b, 1)?;
                let t = self.a.put(Sigma(a, b))?;
                return Ok((self.a.put(Pair(t, x, y))?, t));
            }
            X::Nat(n) => (self.a.number(literal(self.ast[*n])?)?, Nat),
            X::Unary(s::Unary::Not, a) if let Some((class, method)) = self.module.operator("!") => {
                return self.linked_call(class, method, [*a], d);
            }
            X::Binary(op, a, b) if let Some((class, method)) = self.module.designated(op) => {
                return self.linked_call(class, method, [*a, *b], d);
            }
            X::Unary(s::Unary::Neg, a) if self.has_algebra() => {
                let (x, carrier) = self.infer(*a, d)?;
                let (neg, _) = self.arithmetic_field(carrier, "neg")?.ok_or("missing negation instance")?;
                return Ok((self.a.put(App(neg, x))?, carrier));
            }
            X::Binary(op @ (Binary::Add | Binary::Sub | Binary::Mul | Binary::Lt | Binary::Le
                | Binary::Gt | Binary::Ge), a, b) if self.has_algebra() => {
                return self.algebra_binary(*op, *a, *b, d);
            }
            X::Binary(Binary::Ne, a, b) => {
                let (eq, sort) = self.identity(None, *a, *b, d)?;
                let empty = self.a.put(Empty(0))?;
                return Ok((self.a.put(Pi(eq, empty))?, sort));
            }
            X::Binary(op @ (Binary::Mul | Binary::Le | Binary::Lt | Binary::Add), a, b)
                if *op != Binary::Add || self.module.operations().is_some() => {
                let i = match op { Binary::Add => 0, Binary::Mul => 1, Binary::Le => 2, _ => 3 };
                return self.nat_operation(i, *a, *b, d);
            }
            X::Binary(Binary::Sub, a, b) if matches!(self.ast[*b].kind,X::Nat(n) if self.ast[n] == "1") => {
                let x = self.check(*a,E::NAT,d)?;
                return self.predecessor(x, d);
            }
            // Structural addition, recursive in the right argument.
            X::Binary(Binary::Add, a, b) => {
                let x = self.check(*a, E::NAT, d)?;
                let y = self.check(*b, E::NAT, d)?;
                let motive = self.a.put(Lam(E::NAT, E::NAT))?;
                let ih = self.a.put(Var(0))?;
                let next = self.a.put(Succ(ih))?;
                let step = self.a.put(Lam(E::NAT, next))?;
                let step = self.a.put(Lam(E::NAT, step))?;
                (ElimNat(motive, x, step, y), Nat)
            }
            X::Binary(Binary::Arrow, a, b) => {
                let (a, l) = self.ty(*a, d)?;
                let (b, r) = self.ty(*b, d)?;
                (Pi(a, self.a.shift(b, 1)?), Sort(self.a.levels.max(l, r)?))
            }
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
                let (mut x, mut t) = self.infer(*b, d)?;
                for &(_, a) in self.ctx[n..].iter().rev() {
                    x = self.a.put(Lam(a, x))?;
                    t = self.a.put(Pi(a, t))?;
                }
                self.locals.retain(|&i| i < n);
                self.ctx.truncate(n);
                return Ok((x, t));
            }
            X::Path(_) => return self.call(i, &[], false, d),
            X::Call(h, args) if let [a, b] = args.as_slice()
                && let Some((class, method)) = self.module.designated_call(self.ast, *h) => {
                return self.linked_call(class, method, [a.kind.value, b.kind.value], d);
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
            && !(self.function.is_some_and(|(h, _)| h.name.kind == head.kind) && !self.children.is_empty())
            && self.module.lookup(name).is_none()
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
    let bad = s::parse_file("theorem bad: 0 == 1 = by omega;");
    let good = s::parse_file("theorem good: 0 == 0 = by omega;");
    for (mut module, after_success) in [(Module::default(), true), (Module::with_interning(false), false)] {
        assert!(module.extend(&bad).is_err());
        assert!(module.is_empty());
        assert!(!module.intern);
        module.extend(&good).unwrap();
        assert_eq!(module.intern, after_success);
    }

    let mut module = Module::default();
    let mut batch = vec![];
    let mixed = s::parse_file("axiom a: Nat; theorem bad: 0 == 1 = by omega;");
    assert!(module.extend_with(&mixed, |d| batch.push(d)).is_err());
    assert!(!module.intern);
    assert_eq!(module.len(), 1);
    assert_eq!(module.reference_batch(0, &batch).unwrap().len(), 1);
}
