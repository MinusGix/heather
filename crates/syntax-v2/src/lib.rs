#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

mod hash;
mod connectives;
mod fmt;
mod lex;
mod parser;
pub mod rules;
mod section;
mod readers;
mod recursion;
mod together;
pub mod unicode_17;
pub use fmt::{format_ast, format_by, format_source};
pub use fmt::Rules;
pub use lex::{Token, Kind, in_name, lex};
pub use parser::{parse_decl, parse_file, parse_imports};

use std::ops::Index;

/// The name of a parameter that was written as a pattern, as in `λ (a, b) => a + b`.
/// The body takes it apart.
pub const PART: &str = "#part";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Index<Span> for str {
    type Output = str;
    fn index(&self, s: Span) -> &str {
        &self[s.start as usize..s.end as usize]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Node<T> {
    pub span: Span,
    pub kind: T,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub span: Span,
    pub expected: &'static str,
    pub found: Kind,
}

impl Error {
    /// Name the offending text as it appears in `source`.
    pub fn describe(&self, source: &str) -> String {
        let found = source.get(self.span.start as usize..self.span.end as usize).unwrap_or_default();
        match (self.expected, found.lines().next().unwrap_or_default().trim()) {
            ("declaration", "import") => "`import` must come before every declaration".into(),
            (expected, "") => format!("expected {expected}, found the end of the file"),
            (expected, found) => format!("expected {expected}, found `{found}`"),
        }
    }
}

/// Only roots are top-level. Mutual members have their own DeclIds.
/// Symbols borrow the input except for desugared heads, whose spans point to the corresponding source syntax.
#[derive(Clone, Debug, Default)]
pub struct Ast<'s> {
    pub roots: Vec<DeclId>,
    pub errors: Vec<Error>,
    pub symbols: Vec<&'s str>,
    pub tokens: Vec<Token>,
    pub decls: Vec<Node<Decl>>,
    pub exprs: Vec<Node<Expr>>,
    /// How many of them the parser made. What is added later comes after
    /// these, wherever its place in the source is.
    pub parsed: usize,
    /// Declaration parameter and field defaults as (parameter type, value) pairs.
    /// Each ungrouped parameter has its own type expression ID.
    pub defaults: Vec<(ExprId, ExprId)>,
    /// Selective imports retain the module path in Item::Import.
    pub selections: Vec<(DeclId, Vec<Name>)>,
    /// The names of the equations in `match h: x`, by the `match`, in order.
    pub equations: Vec<(ExprId, Name)>,
    /// The `match`es that were written as `let (a, b) := v;`, in order.
    pub parts: Vec<ExprId>,
    /// For an `apply` that something below it can leave: a block that first gives what is
    /// below it names, and then writes these there. By the `apply`, in order.
    pub named_first: Vec<(ExprId, ExprId)>,
    /// The names in `(out: a, errors: b)`, by the tuple, in order.
    pub labels: Vec<(ExprId, Vec<Name>)>,
    /// Whether `return` or `e?` is anywhere.
    pub exits: bool,
    /// Sparse syntax annotations for forms without a dedicated core variant.
    pub syntax: Vec<Surface>,
    pub stmts: Vec<Node<Stmt>>,
    pub patterns: Vec<Node<Pattern>>,
    /// Source positions of the constructors whose name is also declared
    /// elsewhere in their namespace, in order. See [Ast::shares_name].
    pub shared: Vec<u32>,
    /// Whether `add_rules` has already expanded `rule theorem` and `register rule`.
    pub(crate) rules_added: bool,
}

impl Ast<'_> {
    /// The expressions of the declaration at this place, as they were parsed.
    /// Those of one declaration are together, and the declarations are in their
    /// order. Within a declaration they are in no order.
    pub fn exprs_of(&self, declaration: Span) -> &[Node<Expr>] { &self.exprs[self.places_of(declaration)] }

    fn places_of(&self, declaration: Span) -> std::ops::Range<usize> {
        let parsed = &self.exprs[..self.parsed];
        let [start, end] = [declaration.start, declaration.end].map(|at| parsed.partition_point(|x| x.span.start < at));
        start..end
    }

    /// `h` in `match h: x { … }` or `if let h: p = x`.
    pub fn equation(&self, id: ExprId) -> Option<Name> {
        self.equations.binary_search_by_key(&id.0, |e| e.0.0).ok().map(|i| self.equations[i].1)
    }

    /// Whether this `match` was written as `let (a, b) := v;`.
    pub fn labels_of(&self, id: ExprId) -> Option<&[Name]> {
        self.labels.binary_search_by_key(&id.0, |x| x.0.0).ok().map(|i| &self.labels[i].1[..])
    }

    /// The block for an `apply` that something below it can leave.
    pub fn names_first(&self, id: ExprId) -> Option<ExprId> {
        self.named_first.binary_search_by_key(&id.0, |x| x.0.0).ok().map(|i| self.named_first[i].1)
    }

    pub fn takes_apart(&self, id: ExprId) -> bool { self.parts.binary_search_by_key(&id.0, |x| x.0).is_ok() }

    /// Whether another declaration beside this constructor's type has the same
    /// name. Such a constructor is published as `Type::name` alone, and one
    /// that no other declaration competes with also by its bare name. `mk`
    /// is the usual name for an only constructor, so it is never bare.
    pub fn shares_name(&self, constructor: Name) -> bool {
        self[constructor.kind] == "mk" || self.shared.binary_search(&constructor.span.start).is_ok()
    }

    /// Whether this declaration was written with `opaque`.
    pub fn is_opaque(&self, id: DeclId) -> bool {
        self.syntax.iter().any(|s| matches!(s, Surface::OpaqueFn(d) if *d == id))
    }

    /// Whether this `struct` or `inductive` was declared `linear`.
    pub fn is_linear(&self, id: DeclId) -> bool {
        self.syntax.iter().any(|s| matches!(s, Surface::Linear(d) if *d == id))
    }

    /// Option B resource mode attached to a parameter type expression, if any.
    pub fn param_resource(&self, ty: ExprId) -> Option<ResourceParam> {
        self.syntax.iter().find_map(|s| match *s {
            Surface::ParamResource(e, res) if e == ty => Some(res),
            _ => None,
        })
    }

    /// Option B return resource mode attached to a `fn` or `extern fn`, if any.
    pub fn return_resource(&self, id: DeclId) -> Option<ResourceReturn> {
        self.syntax.iter().find_map(|s| match *s {
            Surface::ReturnResource(d, res) if d == id => Some(res),
            _ => None,
        })
    }
}

impl<'s> Ast<'s> {
    /// The modifier keyword written before `id` (`priv`, `spec`, `interface`, `rule`, `test`).
    pub fn modifier(&self, id: DeclId) -> Option<&'s str> {
        self.syntax.iter().find_map(|item| match item {
            Surface::Modifier(root, name) if *root == id => Some(self[name.kind]),
            _ => None,
        })
    }

    /// Whether `id` is a `test theorem` declaration.
    pub fn is_test(&self, id: DeclId) -> bool {
        self.modifier(id) == Some("test")
    }

    /// If `id` is an `extern <abi> fn` declaration, returns `(abi, optional_quoted_symbol)`.
    pub fn extern_fn(&self, id: DeclId) -> Option<(Name, Option<Name>)> {
        self.syntax.iter().find_map(|item| match *item {
            Surface::ExternFn(root, abi, symbol) if root == id => Some((abi, symbol)),
            _ => None,
        })
    }
}

/// Unquote a double-quoted string literal (`"..."`) used as an `extern` link symbol name.
pub fn extern_symbol_str(raw: &str) -> Result<&str, &'static str> {
    let inner = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        .ok_or("expected a double-quoted string literal symbol name, e.g. `as \"c_name\"`")?;
    if inner.is_empty() {
        return Err("an `extern` symbol name cannot be empty");
    }
    if inner.contains('\\') || !inner.bytes().all(|b| b.is_ascii_graphic()) {
        return Err("an `extern` symbol name must contain only printable ASCII characters without spaces or escapes");
    }
    Ok(inner)
}

/// `?name: T := value;`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fill {
    /// How many statements of the block come before it.
    pub at: usize,
    pub name: Name,
    pub ty: Option<ExprId>,
    pub value: ExprId,
}

/// Source forms retained alongside the ordinary arena nodes. `readers.rs` says
/// who reads each of them, and refuses those that nobody reads.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Surface {
    Character(ExprId),
    BorrowMut(ExprId),
    ImplicitUnit(DeclId),
    Record(DeclId),
    Induction(ExprId),
    PrefixCapture(ExprId),
    /// `?name`, whose proof comes later in the block. The tree has the proof
    /// here, so that is where it is checked.
    Goal(ExprId, Name),
    /// The proofs of named goals in a block, or after `apply`.
    Fills(ExprId, Vec<Fill>),
    Generate(DeclId),
    GeneratorCall(DeclId),
    CompoundAssign(StmtId, Name),
    /// `[x, ..rest]` or `[x, y]`, which the tree has as `Cons` and `Nil`, and the rest.
    ListPattern(PatId, Option<PatId>),
    /// `C { a, .. }`, or `{ a, .. }` without the constructor.
    BracedPattern(PatId),
    /// A block for `have ⟨x, h⟩ := v;` and what follows it.
    HaveParts(ExprId),
    QuestionHole(ExprId),
    /// The name of a function that is declared with `()`.
    Brackets(Name),
    /// A field written `f(x: A): B`, for `f: ∀ x: A, B`.
    Signature(Name),
    Receiver(Name),
    Extends(DeclId, Vec<(ExprId, Option<Name>)>),
    NamedTuple(ExprId, Vec<Node<Param>>),
    Index(ExprId),
    /// `∑ i < n, f`, or `∑ i <= n, f` if the flag is set.
    Range(ExprId, Name, bool),
    /// `∑ x ∈ s, f`, which is the call `s.sum(λ x => f)`.
    Over(ExprId, Name),
    /// `∀ i < n, P`, which is `∀ i: _, i < n → P`. If the flag isn't set, it is
    /// `∃ i < n, P`, which is `∃ i: _, i < n ∧ P`.
    Each(ExprId, bool),
    /// `(<)`, which is `λ x y => x < y`.
    Sign(ExprId),
    /// `impl Write` in the type of a parameter: the name of the type that it
    /// stands for, which is one of the generics, and what it says after `impl`.
    Opaque(Name, ExprId),
    /// `a ∉ s`, which is the call `¬(a ∈ s)`.
    NotIn(ExprId),
    LoopMeasure(StmtId, ExprId),
    Modifier(DeclId, Name),
    Class(DeclId, Vec<(ExprId, Option<Name>)>),
    /// `prop inductive` or `prop struct`.
    Prop(DeclId),
    /// `linear inductive` or `linear struct`.
    Linear(DeclId),
    /// `prop field:` inside a `struct` or `class`.
    PropField(Name),
    /// Option B resource mode on a parameter type (`&mut steady T`, `merge(p) T`, `unpin T`, `forward T`).
    ParamResource(ExprId, ResourceParam),
    /// Option B resource mode on a function return type (`-> split(p) T`, `-> pin(t) T`, `-> forward(p) T`).
    ReturnResource(DeclId, ResourceReturn),
    /// `opaque fn`.
    OpaqueFn(DeclId),
    /// `extern <abi> fn <name> [as "<sym>"](...) [-> Ret];`.
    ExternFn(DeclId, Name, Option<Name>),
    Instance(DeclId),
    Section(DeclId, Vec<Node<Param>>),
    Definition(DeclId),
    Decreases(DeclId, ExprId),
    /// The outer call in Bind::seq(value, |fresh| match fresh { ... }).
    BindingMatch(ExprId),
    /// The result of an action written as `(<- value)` inside an expression.
    Action(ExprId, ExprId),
    /// The call that runs such an action before the expression around it, and
    /// whether the action is a statement `<- value;` of its own.
    RunFirst(ExprId, bool),
    Calculation(ExprId),
    Qualifier(Name, Path),
    /// The type of the arguments of these functions, which call each other.
    Arguments(DeclId, Vec<DeclId>),
    Alias(Name, Name),
}

/// Option B parameter resource mode written on a function signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceParam {
    /// `&mut steady T` — address-stable mutable borrow permitted while pinned.
    Steady,
    /// `merge(parent) T` — consumes a child handle back into `parent`.
    Merge(Name),
    /// `unpin T` — consumes a pin guard and releases its pin.
    Unpin,
    /// `forward T` — consumes a linear resource to return it unchanged (`-> forward(x) T`).
    Forward,
}

/// Option B return resource mode written after `->` on a function signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceReturn {
    /// `-> split(parent) T` — splits a child resource dependent on `parent`.
    Split(Name),
    /// `-> pin(target) T` — produces a pin guard pinning `target`.
    Pin(Name),
    /// `-> forward(param) T` — returns the obligation forwarded from `param`.
    Forward(Name),
}

macro_rules! index {
    ($id:ident, $field:ident, $ty:ty) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub struct $id(pub u32);

        impl<'s> Index<$id> for Ast<'s> {
            type Output = $ty;
            fn index(&self, id: $id) -> &Self::Output {
                &self.$field[id.0 as usize]
            }
        }
    };
}

index!(SymId, symbols, &'s str);
index!(TokId, tokens, Token);
index!(ExprId, exprs, Node<Expr>);
index!(StmtId, stmts, Node<Stmt>);
index!(DeclId, decls, Node<Decl>);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PatId(pub u32);

impl PatId {
    /// A `_` that isn't in the file.
    pub const WILD: Self = Self(u32::MAX);
}

impl Index<PatId> for Ast<'_> {
    type Output = Node<Pattern>;
    fn index(&self, id: PatId) -> &Self::Output {
        const NOWHERE: &Node<Pattern> = &Node { kind: Pattern::Wild, span: Span { start: 0, end: 0 } };
        if id == PatId::WILD { NOWHERE } else { &self.patterns[id.0 as usize] }
    }
}

pub type Name = Node<SymId>;
pub type Path = Vec<Name>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decl {
    pub public: bool,
    pub instance: bool,
    pub item: Item,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Import(Path),
    Register(Name, Path),
    LinkedDesignation(Name, Path),
    Fn(Header, ExprId, ExprId),
    Theorem(Header, ExprId, ExprId),
    Axiom(Header, ExprId),
    Inductive(Header, Option<ExprId>, Vec<Node<Ctor>>),
    Struct(Header, Option<ExprId>, Vec<Node<Field>>),
    Coinductive(Header, Option<ExprId>, Vec<Node<Field>>),
    Namespace(Name, Vec<DeclId>),
    Mutual(Vec<DeclId>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub name: Name,
    pub universes: Vec<Name>,
    pub params: Vec<Node<Param>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ctor {
    pub name: Name,
    pub params: Vec<Node<Param>>,
    pub result: Option<ExprId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: Name,
    pub value: ExprId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Explicit, Implicit, Inst, Mut,
    /// A generic with a possible class annotation. Flat imports retain the
    /// source modes, so keep this distinct until the carrier sort is known.
    Annotated,
}

impl Mode {
    pub fn calling(self) -> Self {
        match self { Self::Annotated => Self::Implicit, Self::Mut => Self::Explicit, m => m }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub generic: bool,
    pub braced: bool,
    pub mode: Mode,
    pub name: Name,
    pub ty: ExprId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub name: Option<Name>,
    pub value: ExprId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unary { Neg, Not, Explicit }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Binary {
    Arrow, Iff,
    /// `P ∨ Q` and `P ∧ Q`, of propositions.
    Disj, Conj,
    /// `a || b` and `a && b`, of values.
    Or, And,
    Eq, Ne, Lt, Le, Gt, Ge,
    /// `d ∣ n`: `d` divides `n`.
    Divides,
    Add, Sub, Mul, Div, Rem, Then, Compose,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Path(Path),
    Nat(SymId),
    Str(SymId),
    /// `f"…{x}…{y}…"`: the text before each value, and the text at the end. A piece has
    /// its quote or braces, `}…{`.
    Format(Vec<(SymId, ExprId)>, SymId),
    Hole(Option<Name>),
    InferredSort,
    /// The type of `i` in `i < n` or `i ∈ s`, for `∀ i < n, …`.
    Ranged(ExprId),
    /// What `∃ i < n, P` says of `i`, as a function from `i < n` to `P`.
    Within(ExprId),
    /// A declaration by its number. Only the elaborator writes this.
    Known(u32),
    Sort(Option<ExprId>),
    Group(ExprId),
    Tuple(Vec<ExprId>),
    Lambda(Vec<Node<Param>>, ExprId),
    Unary(Unary, ExprId),
    Binary(Binary, ExprId, ExprId),
    /// Type applications retain explicit `::<` for unbounded argument lists.
    Generic(ExprId, Vec<Node<Arg>>, bool),
    Call(ExprId, Vec<Node<Arg>>),
    Universes(ExprId, Vec<ExprId>),
    Project(ExprId, Name),
    Try(ExprId),
    If { cond: ExprId, capture: Option<Name>, yes: ExprId, no: ExprId },
    Match(ExprId, Vec<Name>, Option<ExprId>, Vec<Node<Arm>>),
    Corec { target: Path, init: ExprId, fields: Vec<Node<Field>> },
    Block(Vec<StmtId>, Option<ExprId>),
    By(ExprId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pat: PatId,
    pub ih: Option<Vec<PatId>>,
    pub body: ExprId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Wild,
    Nat(SymId),
    Path(Path, Option<Vec<PatId>>),
    Tuple(Vec<PatId>),
    /// `field := pattern`, only directly inside a constructor. In braces
    /// `field` alone is short for `field := field`.
    Field(Name, PatId),
    /// `..` for all other fields, in the same place.
    Rest,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Binding { Let, Have, Const, Var }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Bind { binding: Binding, name: Name, ty: Option<ExprId>, value: ExprId },
    Assign(ExprId, ExprId),
    Return(Option<ExprId>),
    While(ExprId, ExprId),
    For { iter: ExprId, capture: Name, body: ExprId },
    Defer(StmtId),
    Eval(ExprId),
}
