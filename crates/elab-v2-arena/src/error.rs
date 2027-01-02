use super::*;

#[derive(Clone, Debug, Eq)]
pub struct Error {
    pub span: Span,
    pub message: String,
    pub notes: Vec<(Span, String)>,
    pub(crate) resource: bool,
    /// Text for the reader in place of `message`, naming the terms involved.
    pub(crate) shown: Option<Box<str>>,
    /// Whether it is about what a declaration states. See [Module::stating].
    pub(crate) stating: bool,
}
pub(crate) const HOLE: &str = "unsolved hole `";
pub(crate) const REJECTED: &str = "K1 rejected declaration";
pub(crate) const HAS_HOLE: &str = "this declaration has a hole";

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
    pub(crate) fn each(by: &str, failed: Vec<(String, Box<Error>)>, of: usize, what: &str) -> Option<Box<Error>> {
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
    pub(crate) fn wants_more(&self) -> bool { [tactics::SYNC, hooks::SYNC, omega::MISSING_ARITHMETIC, hydration::VACANT].contains(&&*self.message) }

    pub(crate) fn kernel(e: k::Error, message: &'static str) -> Box<Self> {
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

    pub(crate) fn at(mut self: Box<Self>, span: Span) -> Box<Self> {
        if self.span.end == 0 { self.span = span; }
        self
    }

    pub(crate) fn with_note(mut self: Box<Self>, span: Span, message: impl Into<String>) -> Box<Self> {
        if span.end > 0 {
            self.notes.push((span, message.into()));
        }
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
            notes: Vec::new(),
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
pub(crate) type Result<T> = std::result::Result<T, Box<Error>>;
pub(crate) const PAIR: &str = "std::core::pair";
/// `A × B`, the type of a pair. The parser makes it a call.
pub(crate) const PRODUCT: &str = "×";
pub(crate) const MISSING: &str = "missing arm";
pub(crate) const NOT_A_PART: &str = "expected recursive child";

pub(crate) fn strip_groups(ast: &s::Ast<'_>, mut id: Index) -> Index {
    while let X::Group(x) = ast[id].kind { id = x }
    id
}

pub(crate) fn strip_wrappers(ast: &s::Ast<'_>, mut id: Index) -> Index {
    loop {
        id = match &ast[id].kind {
            X::Group(x) => *x,
            X::Block(ss, Some(x)) if ss.is_empty() => *x,
            _ => return id,
        };
    }
}

pub(crate) fn ensure(ok: bool, error: &'static str) -> Result<()> {
    if ok { Ok(()) } else { Err(error.into()) }
}

/// A number written in decimal, or with a 0x, 0o or 0b prefix.
pub(crate) fn literal(text: &str) -> Result<Vec<u64>> {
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
pub(crate) fn natural(text: &str) -> Result<u64> {
    match literal(text)?[..] {
        [] => Ok(0),
        [n] => Ok(n),
        _ => Err("Nat literal overflow".into()),
    }
}

pub(crate) const GAS: u64 = 10_000_000;
/// What a declaration may cost when it has a machine-made certificate. Saved
/// modules are replayed with the same limit.
pub(crate) const CERTIFICATE_GAS: u64 = 100_000_000;
pub(crate) const LONG_CERTIFICATE: &str = "K1 ran out of steps in a certificate";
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
    pub fn width(&self) -> usize {
        match self {
            Checked::Term(_) => 1,
            Checked::Coind(b) => 2 + b.fields.len(),
            Checked::Block(b) if b.eta => 2 + b.members[0].ctors[0].fields.len(),
            Checked::Block(b) => b.members.iter().map(|m| 2 + m.ctors.len()).sum(),
        }
    }
}
#[derive(Default)]
pub(crate) struct Scratch {
    pub(crate) arena: Arena,
    pub(crate) ctx: Vec<(Option<SymId>, E)>,
    pub(crate) memo: Vec<Option<k1_arena::ExprId>>,
    pub(crate) children: Vec<Child>,
}

// Keep parameter labels in the existing modes allocation for named
// implicit arguments. Most identifiers fit the same inline key as globals.
#[derive(Clone, Debug)]
pub(crate) struct Parameter {
    pub(crate) mode: Mode,
    pub(crate) name: Option<Label>,
}
impl Parameter {
    pub(crate) fn named(mode: Mode, name: &str) -> Self {
        Self { mode, name: Some(Names::inline(name).map_or_else(|| Label::Long(name.into()), Label::Inline)) }
    }
}
#[derive(Clone, Debug)]
pub(crate) enum Label {
    Inline(names::InlineName),
    Long(Box<str>),
}
impl Parameter {
    pub(crate) fn unnamed(mode: Mode) -> Self { Self { mode, name: None } }
    pub(crate) fn matches(&self, name: &str) -> bool {
        match &self.name {
            Some(Label::Inline(key)) => Names::inline(name).as_ref() == Some(key),
            Some(Label::Long(s)) => &**s == name,
            None => false,
        }
    }
    pub(crate) fn label(&self) -> Option<&str> {
        match self.name.as_ref()? {
            Label::Inline(key) => Some(Names::spelling(key)),
            Label::Long(s) => Some(s),
        }
    }
}

