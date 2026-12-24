//! Who reads each form that the parser notes in `Ast::syntax`. The formatter
//! writes all of them back. The compiler refuses a form that it doesn't read
//! and that would otherwise mean something else than it says.
use crate::*;
use crate::hash::HashSet;

const OWNERSHIP: &str = "ownership is not checked yet";

/// The names that some notes are about, by where they start.
#[derive(Default)]
struct Places {
    /// Functions and fields, which can be written as an operator.
    operators: HashSet<u32>,
    /// The first parameter that a call writes.
    receivers: HashSet<u32>,
    /// The names of parameters.
    params: HashSet<u32>,
    /// The types in `mutual`, whose names have no scope of their own.
    mutual: HashSet<u32>,
}

impl Places {
    fn of(ast: &Ast<'_>) -> Self {
        let mut found = Self::default();
        if !ast.syntax.iter().any(|note| matches!(note, Surface::Alias(..) | Surface::Receiver(_) | Surface::Qualifier(..))) { return found }
        for d in &ast.decls {
            match &d.kind.item {
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => {
                    if matches!(d.kind.item, Item::Fn(..)) { found.operators.insert(h.name.span.start); }
                    let first = h.params.iter().find(|p| p.kind.mode.calling() == Mode::Explicit);
                    found.receivers.extend(first.map(|p| p.kind.name.span.start));
                    found.params.extend(h.params.iter().map(|p| p.kind.name.span.start));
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
    /// The forms in the source that nobody reads, and what to say about each.
    /// Ask this once per file, after `splice_sections`.
    pub fn unread(&self) -> Vec<(Span, String)> {
        // A declaration that wasn't parsed can leave notes without a node.
        if !self.errors.is_empty() { return vec![] }
        let places = Places::of(self);
        // `export import` has the same mark.
        let public = self.decls.iter().filter(|d| d.kind.public && !matches!(d.kind.item, Item::Import(_)))
            .map(|d| (d.span, "`pub` is not supported. Leave it out: every name is public, unless it has `priv`".into()));
        let mut found: Vec<_> = self.syntax.iter().filter_map(|note| self.refusal(note, &places)).chain(public).collect();
        found.sort_by_key(|r| r.0.start);
        found
    }

    // A new variant needs a line here: who reads it, or what to write instead.
    fn refusal(&self, note: &Surface, places: &Places) -> Option<(Span, String)> {
        use Surface::*;
        let (span, why) = match *note {
            // The elaborator and the module loader look these up.
            Class(..) | Extends(..) | Instance(_) | Decreases(..) | LoopMeasure(..) | CompoundAssign(..)
            | Generate(_) | GeneratorCall(_) | Index(_) | Range(..) | Arguments(..) | Over(..) | Each(..) | NotIn(_) | Sign(_) => return None,
            // `splice_sections` writes these out.
            Section(..) => return None,
            // The tree already means the same. Only the formatter needs these.
            Character(_) | BorrowMut(_) | ImplicitUnit(_) | Record(_) | Definition(_) | Induction(_) | PrefixCapture(_)
            | QuestionHole(_) | Goal(..) | Fills(..) | HaveParts(_) | BindingMatch(_) | Action(..) | RunFirst(..) | Calculation(_) | Signature(_)
            | BracedPattern(_) | NamedTuple(..) => return None,

            Modifier(_, word) => match self[word.kind] {
                "priv" | "interface" => return None,
                // `heather build` doesn't export one.
                "spec" => return None,
                _ => (word.span, self.word(word)),
            },
            GeneratorPrefix(_, call) => {
                let head = if let Expr::Call(f, _) = self[call].kind { f } else { call };
                let Expr::Path(path) = &self[head].kind else { unreachable!("the parser takes only a name here") };
                (self[call].span, self.word(path[0]))
            }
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

            Codata(id) => (self[id].span, "`codata` is not supported. Write `coinductive`, which has fields instead of constructors, as in `coinductive Stream { head: Nat, tail: Stream }`".into()),
            DataRepr(id) => (self[id].span, "`datarepr` is not supported".into()),
            Designation(id, _) => (self[id].span, "`designation … at` is not supported. Write an instance of the class that has the operator".into()),
            InferredDef(id) => (self[id].span, "`def` needs a type, as in `def x: Nat = 3;`".into()),
            MetaTarget(_, target) => (self[target].span, "`meta fn … for` is not supported".into()),
            ImportAlias(_, name) => (name.span, format!("`import … as` is not supported. Leave out `as {}` and use the names as they are", self[name.kind])),
            Tactics(id) => (self[id].span, "`import … for tactics` is not supported. Leave out `for tactics`. The import then brings in all names of the module".into()),
            Depth(_, e) => (self[e].span, "`depth` is not supported. Leave it out".into()),
            Unfolding(_, ref path) => (path[0].span, "`unfolding` is not supported. Leave it out".into()),
            Varies(_, name) => (name.span, format!("`varies` is not supported: `{}` is the same in every constructor", self[name.kind])),
            Output(name) => (name.span, format!("`out {0}` is not supported. Write `{0}`: an instance is found by all of its parameters", self[name.kind])),
            Method(name, ..) => (name.span, format!("a field can't be written as a `fn`. Write `{0}(x: A): B` in a class or structure, and `{0} := λ x => …` in an instance", self[name.kind])),
            SpecField(name) => (name.span, format!("`spec` is not supported. Write `{}` without it", self[name.kind])),
            Move(name) => (name.span, format!("`move` is not supported: {OWNERSHIP}. Leave it out")),

            Require(id, _) => (self[id].span, "`require` is not supported. Take the proof as a parameter".into()),
            Invert(id, _) => (self[id].span, "`invert` is not supported. Write `match x { … }`".into()),
            Cases(id, _) => (self[id].span, "`cases` is not supported. Write `match x { … }`".into()),
            Suffices(id, ..) => (self[id].span, "`suffices` is not supported. Prove it first, with `have h: P := …;`".into()),
            LoopInvariant(_, e) => (self[e].span, "`invariant` is not supported. Leave it out, and use a rule such as `Loop::repeat_rule` in a theorem about the loop".into()),
            CodeBind(id) => (self[id].span, "`let code` is not supported".into()),

            ListPattern(id, _) => (self[id].span, "a list pattern is not supported. Write `Nil` or `Cons(x, rest)`".into()),

            DotHole(id) => (self[id].span, "`·` is not supported. Write `λ x => …`, or `_` for a value that can be found".into()),
            Decreasing(_, name) => (name.span, format!("`decreasing {}` is not supported. Leave it out: `omega` looks for the proof in scope", self[name.kind])),
            Within(id) | WithinFor(id, ..) | WithinUntyped(id, _) => (self[id].span, "`within` is not supported".into()),
            OpenRange(id, _) => (self[id].span, "a range without an end is not supported. For a part of a list use `take` and `drop`".into()),
            Injection(id, _) => (self[id].span, "`⟨x |⟩` and `⟨| x⟩` are not supported. Write `Inl(x)` or `Inr(x)`".into()),
            RestUpdate(id) => (self[id].span, "`.. := x` is not supported in an update. Write every field that changes".into()),
            CodeBlock(id) | CodeMatch(id) => (self[id].span, "`code` is not supported".into()),
            Splice(id, _) => (self[id].span, "`$` is not supported".into()),
            ArgumentMode(id) | View(id) => (self[id].span, format!("`move`, `copy` and `&{{…}}` are not supported: {OWNERSHIP}. Leave them out")),
            AllGoals(id) => (self[id].span, "`all_goals` is not supported. Prove each goal by its name, as in `?goal := …;`".into()),
        };
        Some((span, why))
    }

    /// A word before a declaration.
    fn word(&self, word: Name) -> String {
        let word = self[word.kind];
        match word {
            "owned" => format!("`owned fn` is not supported: {OWNERSHIP}. Write `fn`, which can use a value more than once"),
            "runtime" => format!("`runtime fn` is not supported: {OWNERSHIP}. Write `fn`, which `heather build` can compile"),
            "partial" => "`partial fn` is not supported: every function has to end. Write `fn`, with `decreases` where that isn't clear".into(),
            "pkg" => "`pkg` is not supported. Leave it out, or write `priv` for a name that only this file can use".into(),
            "register" => "`register def` is not supported. Write `def`".into(),
            _ => format!("`{word}` is not supported before a declaration. Leave it out"),
        }
    }
}
