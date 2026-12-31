//! Contextual checks on parsed `Ast::syntax` notes. Always-refused legacy
//! forms are no longer accepted by the parser; only position-dependent checks
//! remain here.
use crate::*;
use crate::hash::HashSet;

/// The names that some notes are about, by where they start.
#[derive(Default)]
struct Places {
    /// Functions and fields, which can be written as an operator.
    operators: HashSet<u32>,
    /// The first parameter that a call writes.
    receivers: HashSet<u32>,
    /// The names of parameters.
    params: HashSet<u32>,
    /// The type expressions of declaration parameters (`fn`/`axiom`/`theorem`).
    param_types: HashSet<ExprId>,
    /// The types in `mutual`, whose names have no scope of their own.
    mutual: HashSet<u32>,
}

impl Places {
    fn of(ast: &Ast<'_>) -> Self {
        let mut found = Self::default();
        if !ast.syntax.iter().any(|note| matches!(note, Surface::Alias(..) | Surface::Receiver(_) | Surface::Qualifier(..) | Surface::ParamResource(..))) { return found }
        for d in &ast.decls {
            match &d.kind.item {
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => {
                    if matches!(d.kind.item, Item::Fn(..)) { found.operators.insert(h.name.span.start); }
                    let first = h.params.iter().find(|p| p.kind.mode.calling() == Mode::Explicit);
                    found.receivers.extend(first.map(|p| p.kind.name.span.start));
                    found.params.extend(h.params.iter().map(|p| p.kind.name.span.start));
                    found.param_types.extend(h.params.iter().map(|p| p.kind.ty));
                }
                Item::Struct(h, _, fields) => {
                    found.params.extend(h.params.iter().map(|p| p.kind.name.span.start));
                    found.operators.extend(std::iter::once(h.name.span.start).chain(fields.iter().map(|f| f.kind.name.span.start)));
                }
                Item::Inductive(h, ..) => {
                    found.params.extend(h.params.iter().map(|p| p.kind.name.span.start));
                    found.operators.insert(h.name.span.start);
                }
                Item::Mutual(ids) => found.mutual.extend(ids.iter().filter_map(|&id| match &ast[id].kind.item {
                    Item::Inductive(h, ..) => Some(h.name.span.start),
                    _ => None,
                })),
                _ => {}
            }
        }
        found
    }
}

impl Ast<'_> {
    /// The forms in the source that nobody reads in their position, and what to
    /// say about each. Ask this once per file, after `splice_sections`.
    pub fn unread(&self) -> Vec<(Span, String)> {
        // A declaration that wasn't parsed can leave notes without a node.
        if !self.errors.is_empty() { return vec![] }
        let places = Places::of(self);
        let mut found: Vec<_> = self.syntax.iter().filter_map(|note| self.refusal(note, &places)).collect();
        found.sort_by_key(|r| r.0.start);
        found
    }

    // A new variant needs a line here: who reads it, or what to write instead.
    fn refusal(&self, note: &Surface, places: &Places) -> Option<(Span, String)> {
        use Surface::*;
        let (span, why) = match *note {
            // The elaborator and the module loader look these up.
            Class(..) | Extends(..) | Instance(_) | Prop(_) | Linear(_) | PropField(_) | ReturnResource(..) | OpaqueFn(_) | ExternFn(..) | Decreases(..) | LoopMeasure(..) | CompoundAssign(..)
            | Generate(_) | GeneratorCall(_) | Index(_) | Range(..) | Arguments(..) | Over(..) | Each(..) | NotIn(_) | Brackets(_) | Sign(_) => return None,
            // `splice_sections` writes these out.
            Section(..) => return None,
            // The tree already means the same. Only the formatter needs these.
            Character(_) | BorrowMut(_) | ImplicitUnit(_) | Record(_) | Definition(_) | Induction(_) | PrefixCapture(_)
            | QuestionHole(_) | Goal(..) | Fills(..) | HaveParts(_) | BindingMatch(_) | Action(..) | RunFirst(..) | Calculation(_) | Signature(_)
            | BracedPattern(_) | ListPattern(..) | NamedTuple(..) | Opaque(..) => return None,

            ParamResource(ty, _) if places.param_types.contains(&ty) => return None,
            ParamResource(ty, res) => {
                let word = match res {
                    ResourceParam::Steady => "steady",
                    ResourceParam::Merge(_) => "merge",
                    ResourceParam::Unpin => "unpin",
                    ResourceParam::Forward => "forward",
                };
                (self[ty].span, format!("`{word}` is only allowed on a function parameter type"))
            }
            Modifier(_, word) => match self[word.kind] {
                "priv" | "interface" | "spec" | "test" => return None,
                _ => (word.span, format!("`{}` is not supported before a declaration. Leave it out", self[word.kind])),
            },
            Qualifier(name, ref path) if places.mutual.contains(&name.span.start) => {
                let scope = path.iter().map(|n| self[n.kind]).collect::<Vec<_>>().join("::");
                (name.span, format!("a type in `mutual` can't be declared as `{scope}::{0}`. Put the block in `namespace {scope} {{ … }}` and write `{0}`", self[name.kind]))
            }
            Qualifier(..) => return None,
            Alias(name, _) if places.operators.contains(&name.span.start) => return None,
            // The elaborator says which symbols a parameter can have.
            Alias(name, _) if places.params.contains(&name.span.start) => return None,
            Alias(_, op) => (op.span, format!("`as {}` has no meaning here. A field of a class can be written as an operator, and so can a function or a parameter. A type can have a sign such as `ℚ`", self[op.kind])),
            // `x.f(y)` puts `x` first.
            Receiver(name) if places.receivers.contains(&name.span.start) => return None,
            Receiver(name) => (name.span, format!("`self {0}` has to be the first parameter, since `x.f(y)` passes `x` first", self[name.kind])),
        };
        Some((span, why))
    }
}
