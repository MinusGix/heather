use crate::hash::{HashMap, HashSet};
use super::*;
use crate::next::{self, Rules};

#[derive(Default)]
struct Annotations<'a> {
    extra: HashMap<ExprId, &'a Surface>,
    statements: HashMap<StmtId, &'a Surface>,
    braced: HashSet<PatId>,
    fills: HashMap<ExprId, &'a [Fill]>,
    lists: HashMap<PatId, Option<PatId>>,
    moves: HashSet<u32>,
    receivers: HashSet<u32>,
    loops: HashMap<StmtId, ExprId>,
    varies: HashMap<DeclId, Name>,
    forms: HashMap<DeclId, &'a Surface>,
    prefixes: HashMap<DeclId, ExprId>,
    modifiers: HashMap<DeclId, Name>,
    props: HashSet<DeclId>,
    decreases: HashMap<DeclId, ExprId>,
    bindings: HashSet<ExprId>,
    actions: HashMap<ExprId, ExprId>,
    first: HashMap<ExprId, bool>,
    calculations: HashSet<ExprId>,
    worlds: HashSet<ExprId>,
    qualifiers: HashMap<u32, &'a Path>,
    aliases: HashMap<u32, Name>,
    opaque: HashMap<SymId, ExprId>,
    signatures: HashSet<u32>,
    outputs: HashSet<u32>,
    methods: HashMap<u32, &'a Surface>,
    specs: HashSet<u32>,
    brackets: HashSet<u32>,
}

impl<'a> From<&'a [Surface]> for Annotations<'a> {
    fn from(entries: &'a [Surface]) -> Self {
        use Surface::*;
        let mut a = Self::default();
        for entry in entries {
            match *entry {
                GeneratorPrefix(id, e) => { a.prefixes.insert(id, e); }
                Modifier(id, name) => { a.modifiers.insert(id, name); }
                Prop(id) => { a.props.insert(id); }
                Decreases(id, e) => { a.decreases.insert(id, e); }
                Within(id) => { a.worlds.insert(id); }
                Qualifier(n, ref path) => { a.qualifiers.insert(n.span.start, path); }
                Calculation(id) => { a.calculations.insert(id); }
                BindingMatch(id) => { a.bindings.insert(id); }
                Action(id, value) => { a.actions.insert(id, value); }
                RunFirst(id, alone) => { a.first.insert(id, alone); }
                Alias(n, op) => { a.aliases.insert(n.span.start, op); }
                Opaque(n, ty) => { a.opaque.insert(n.kind, ty); }
                Signature(n) => { a.signatures.insert(n.span.start); }
                Output(n) => { a.outputs.insert(n.span.start); }
                Method(n, _, _) => { a.methods.insert(n.span.start, entry); }
                SpecField(n) => { a.specs.insert(n.span.start); }
                BracedPattern(id) => { a.braced.insert(id); }
                Fills(id, ref fills) => { a.fills.insert(id, fills); }
                ListPattern(id, tail) => { a.lists.insert(id, tail); }
                Move(n) => { a.moves.insert(n.span.start); }
                Receiver(n) => { a.receivers.insert(n.span.start); }
                CodeBind(id) | Suffices(id, _, _) | Cases(id, _) |
                LoopInvariant(id, _) | CompoundAssign(id, _) |
                Require(id, _) | Invert(id, _) => { a.statements.insert(id, entry); }
                Character(_) => {} // Literal symbols include their quotes.
                Arguments(..) => {} // Only made after the text is read.
                Brackets(n) => { a.brackets.insert(n.span.start); }
                DotHole(id) | BorrowMut(id) | PrefixCapture(id) | WithinFor(id, _, _) |
                Goal(id, _) | Decreasing(id, _) | Induction(id) | CodeBlock(id) |
                CodeMatch(id) | Injection(id, _) | RestUpdate(id) | HaveParts(id) | WithinUntyped(id, _) |
                QuestionHole(id) | OpenRange(id, _) | ArgumentMode(id) | AllGoals(id) |
                View(id) | NamedTuple(id, _) | Index(id) | Splice(id, _) | Range(id, _, _) | Over(id, _) | Each(id, _) | NotIn(id) | Sign(id) => {
                    a.extra.insert(id, entry);
                }
                Varies(id, n) => { a.varies.insert(id, n); }
                LoopMeasure(id, e) => { a.loops.insert(id, e); }
                ImplicitUnit(id) | DataRepr(id) | Record(id) | Codata(id) | Generate(id) | GeneratorCall(id) | InferredDef(id) |
                MetaTarget(id, _) | ImportAlias(id, _) | Extends(id, _) | Depth(id, _) | Unfolding(id, _) |
                Tactics(id) | Class(id, _) | Instance(id) | Section(id, _) |
                Definition(id) | Designation(id, _) => { a.forms.insert(id, entry); }
            }
        }
        a
    }
}

/// Print complete roots in source order, discarding trivia and failed declarations.
pub fn format_ast(ast: &Ast<'_>) -> String {
    let defaults = ast.defaults.iter().copied().collect();
    let mut p = Printer { ast, defaults, notes: ast.syntax.as_slice().into(), out: String::new(), indent: 0 };
    for &id in &ast.roots {
        p.decl(id);
        p.text("\n");
    }
    p.out
}

struct Printer<'a> {
    notes: Annotations<'a>,
    ast: &'a Ast<'a>,
    defaults: crate::hash::HashMap<ExprId, ExprId>,
    out: String,
    indent: usize,
}

impl<'a> Printer<'a> {
    fn text(&mut self, s: &str) { self.out.push_str(s); }
    fn name(&mut self, n: Name) {
        if let Some(&prefix) = self.notes.qualifiers.get(&n.span.start) {
            self.path(prefix);
            self.text("::");
        }
        self.text(self.ast[n.kind]);
    }

    fn line(&mut self) {
        self.text("\n");
        for _ in 0..self.indent { self.text("    "); }
    }

    fn braces(&mut self, body: impl FnOnce(&mut Self)) {
        self.text("{");
        let start = self.out.len();
        self.indent += 1;
        body(self);
        self.indent -= 1;
        if self.out.len() != start { self.line(); }
        self.text("}");
    }

    fn list<T>(&mut self, xs: &[T], sep: &str, print: impl Fn(&mut Self, &T)) {
        for (i, x) in xs.iter().enumerate() {
            if i != 0 { self.text(sep); }
            print(self, x);
        }
    }

    fn path(&mut self, path: &Path) { self.list(path, "::", |p, &n| p.name(n)); }

    fn annotation(&mut self, ty: Option<ExprId>) {
        if let Some(t) = ty { self.text(": "); self.expr(t); }
    }

    fn params(&mut self, params: &[Node<Param>], lambda: bool) {
        if params.is_empty() { return; }
        self.text(if lambda { "λ (" } else { "(" });
        for (i,n) in params.iter().enumerate() {
            if i != 0 { self.text(", "); }
            if i == 0 || params[i-1].kind.ty != n.kind.ty {
                self.text(match n.kind.mode {
                    Mode::Explicit => "", Mode::Implicit if n.kind.braced => "{",
                    Mode::Implicit | Mode::Annotated => "implicit ", Mode::Inst => "inst ", Mode::Mut => "mut ",
                });
            }
            if self.notes.moves.contains(&n.kind.name.span.start) { self.text("move "); }
            if self.notes.receivers.contains(&n.kind.name.span.start) { self.text("self "); }
            self.name(n.kind.name);
            if let Some(&op) = self.notes.aliases.get(&n.kind.name.span.start) {
                self.text(" as "); self.name(op);
            }
            if params.get(i+1).is_none_or(|next| next.kind.ty != n.kind.ty) {
                self.annotation(Some(n.kind.ty));
                if let Some(&value) = self.defaults.get(&n.kind.ty) {
                    self.text(" := ");
                    self.expr(value);
                }
                if n.kind.braced { self.text("}"); }
            }
        }
        self.text(if lambda { ") => " } else { ")" });
    }

    /// The parameters of a `λ` with patterns among them, and its body.
    fn parameter_patterns(&mut self, params: &[Node<Param>], mut body: ExprId) -> ExprId {
        self.text("λ ");
        for group in params.chunk_by(|a, b| [a, b].iter().all(|p| self.ast[p.kind.name.kind] != PART)) {
            if self.ast[group[0].kind.name.kind] == PART && let Expr::Match(_, _, _, arms) = &self.ast[body].kind {
                match &self.ast[arms[0].kind.pat].kind {
                    Pattern::Tuple(xs) if !xs.iter().any(|&x| matches!(self.ast[x].kind, Pattern::Field(..))) => {
                        self.text("⟨"); self.list(xs, ", ", |p, &x| p.pattern(x)); self.text("⟩");
                    }
                    _ => self.pattern(arms[0].kind.pat),
                }
                body = arms[0].kind.body;
            } else { self.params(group, false); }
            self.text(" ");
        }
        self.text("=> ");
        body
    }

    fn header(&mut self, keyword: &str, h: &Header) {
        self.text(keyword);
        self.name(h.name);
        if let Some(&op) = self.notes.aliases.get(&h.name.span.start) { self.text(" as "); self.name(op); }
        if !h.universes.is_empty() {
            self.text(".[");
            self.list(&h.universes, ", ", |p, &n| p.name(n));
            self.text("]");
        }
        self.parameters(&h.params);
        if h.params.iter().all(|p| p.kind.generic) && self.notes.brackets.contains(&h.name.span.start) { self.text("()"); }
    }

    fn parameters(&mut self, params: &[Node<Param>]) {
        let n = params.partition_point(|p| p.kind.generic);
        if n > 0 {
            // What stands for an `impl` is written where it is used.
            let named: Vec<_> = params[..n].iter().filter(|p| !self.notes.opaque.contains_key(&p.kind.name.kind)).collect();
            if !named.is_empty() { self.text("<"); }
            self.list(&named, ", ", |p, a| {
                if p.notes.outputs.contains(&a.kind.name.span.start) { p.text("out "); }
                p.name(a.kind.name);
                if !matches!(p.ast[a.kind.ty].kind, Expr::InferredSort) {
                    p.annotation(Some(a.kind.ty));
                }
            });
            if !named.is_empty() { self.text(">"); }
        }
        let rest = &params[n..];
        let count = rest.iter().take_while(|p| p.kind.mode == Mode::Inst).count();
        if rest[..count].iter().any(|p| self.ast[p.kind.name.kind] == "$inst") {
            self.requirements(&rest[..count]);
            self.params(&rest[count..], false);
        } else {
            self.params(rest, false);
        }
    }

    fn requirements(&mut self, params: &[Node<Param>]) {
        self.text(" requires ");
        self.list(params, ", ", |p, a| {
            if p.ast[a.kind.name.kind] != "$inst" { p.name(a.kind.name); p.text(": "); }
            p.expr(a.kind.ty);
        });
    }

    fn decl(&mut self, id: DeclId) {
        use Item::*;
        let d = &self.ast[id].kind;
        let form = self.notes.forms.get(&id).copied();
        if d.public { self.text(if matches!(d.item, Import(_)) { "export " } else { "pub " }); }
        if let Some(&e) = self.notes.prefixes.get(&id) { self.expr(e); self.text(" "); }
        if let Some(&name) = self.notes.modifiers.get(&id) { self.name(name); self.text(" "); }
        if self.notes.props.contains(&id) { self.text("prop "); }
        if d.instance && !matches!(form, Some(Surface::Instance(_))) { self.text("inst "); }
        match &d.item {
            Register(table, path) => {
                self.text("register "); self.name(*table); self.text(" "); self.path(path); self.text(";");
            }
            LinkedDesignation(op, path) => {
                self.text("designation "); self.name(*op); self.text(" := "); self.path(path); self.text(";");
            }
            Import(path) => {
                self.text("import "); self.path(path);
                if let Ok(i) = self.ast.selections.binary_search_by_key(&id.0, |(key, _)| key.0) {
                    let names = &self.ast.selections[i].1;
                    self.text("::{");
                    self.list(names, ", ", |p, &n| p.name(n));
                    self.text("}");
                }
                if let Some(Surface::ImportAlias(_, n)) = form { self.text(" as "); self.name(*n); }
                if matches!(form, Some(Surface::Tactics(_))) { self.text(" for tactics"); }
                self.text(";");
            }
            Fn(h, ty, body) if matches!(form, Some(Surface::DataRepr(_))) => {
                self.header("datarepr ", h); self.text(" for "); self.expr(*ty);
                let Expr::Call(_, args) = &self.ast[*body].kind else { unreachable!() };
                self.text(" { R := "); self.expr(args[0].kind.value);
                self.text(", abs := "); self.expr(args[1].kind.value);
                self.text(", mk "); self.name(args[2].kind.name.unwrap());
                self.text(" := "); self.expr(args[2].kind.value); self.text(" }");
            }
            Fn(h, ty, body) if matches!(form, Some(Surface::Instance(_))) => {
                self.text("instance");
                let split = h.params.partition_point(|p| p.span.start < self.ast[*ty].span.start);
                let (before, after) = h.params.split_at(split);
                if after.iter().any(|p| self.ast[p.kind.name.kind] == "$inst") {
                    self.parameters(before);
                    self.text(" "); self.expr(*ty);
                    self.requirements(after);
                } else {
                    self.parameters(&h.params);
                    self.text(" "); self.expr(*ty);
                }
                self.text(" ");
                let Expr::Call(_, args) = &self.ast[*body].kind else { unreachable!() };
                self.braces(|p| for a in args {
                    p.line();
                    let name = a.kind.name.unwrap();
                    if p.method(name) { p.text(" "); }
                    else { p.name(name); p.text(" := "); }
                    p.expr(a.kind.value); p.text(",");
                });
            }
            Fn(h, ty, body) if let Some(Surface::Designation(_, fixity)) = form => {
                self.text("designation"); self.parameters(&h.params);
                if let Some(n) = fixity { self.text(" "); self.name(*n); }
                self.text(" "); self.name(h.name);
                self.text(" at "); self.expr(*ty); self.text(" := "); self.expr(*body);
            }
            Fn(h, ty, body) if matches!(form, Some(Surface::Definition(_) | Surface::InferredDef(_))) => {
                self.header("def ", h);
                if matches!(form, Some(Surface::Definition(_))) { self.annotation(Some(*ty)); }
                self.text(" = "); self.expr(*body); self.text(";");
            }
            Fn(h, ty, body) => {
                self.header("fn ", h);
                if let Some(Surface::MetaTarget(_, e)) = form { self.text(" for "); self.expr(*e); }
                if !matches!(form, Some(Surface::ImplicitUnit(_))) { self.text(" -> "); self.expr(*ty); }
                self.measure(id);
                if let Some(Surface::Depth(_, e)) = form { self.text(" depth "); self.expr(*e); }
                self.text(" "); self.expr(*body);
            }
            Theorem(h, ty, proof) => {
                self.header("theorem ", h);
                if let Some((stmts, claim)) = self.claim(*ty) {
                    self.text(": ");
                    for &s in stmts { self.stmt(s); self.text(" "); }
                    self.expr(claim);
                } else { self.annotation(Some(*ty)); }
                self.measure(id);
                if let Some(Surface::Unfolding(_, path)) = form { self.text(" unfolding "); self.path(path); }
                if matches!(self.ast[*proof].kind, Expr::Block(..))
                    && self.ascription(*proof).is_none()
                {
                    self.text(" "); self.expr(*proof);
                } else {
                    self.text(" { "); self.expr(*proof); self.text(" }");
                }
            }
            Axiom(h, ty) if matches!(form, Some(Surface::Generate(_))) => {
                self.header("generate ", h); self.text("("); self.expr(*ty);
                self.text(");");
            }
            Axiom(_, call) if matches!(form, Some(Surface::GeneratorCall(_))) => {
                self.text("generate "); self.expr(*call); self.text(";");
            }
            Axiom(h, ty) => { self.header("axiom ", h); self.annotation(Some(*ty)); self.text(";"); }
            Inductive(h, ty, ctors) => {
                self.header(if matches!(form, Some(Surface::Codata(_))) { "codata " } else { "inductive " }, h);
                if let Some(&n) = self.notes.varies.get(&id) { self.text(" varies "); self.name(n); }
                self.annotation(*ty); self.text(" ");
                self.braces(|p| for c in ctors {
                    p.line(); p.name(c.kind.name); p.params(&c.kind.params, false);
                    p.annotation(c.kind.result); p.text(",");
                });
            }
            Struct(h, ty, fs) => {
                if let Some(Surface::Class(_, parents) | Surface::Extends(_, parents)) = form {
                    self.header(if matches!(form, Some(Surface::Class(..))) { "class " } else { "record " }, h);
                    if !parents.is_empty() {
                        self.text(" extends "); self.list(parents, ", ", |p, &(e, tag)| {
                            p.expr(e);
                            if let Some(n) = tag { p.text(" as "); p.name(n); }
                        });
                    }
                } else { self.header(if matches!(form, Some(Surface::Record(_))) { "record " } else { "struct " }, h); }
                self.annotation(*ty); self.fields(fs, ": ");
            }
            Coinductive(h, ty, fs) => {
                self.header("coinductive ", h); self.annotation(*ty); self.fields(fs, ": ");
            }
            Namespace(name, ids) => {
                if self.ast[name.kind] == "section" {
                    self.text("section");
                    if let Some(Surface::Section(_, params)) = form { self.parameters(params); }
                    self.text(" ");
                    self.braces(|p| for &id in ids { p.line(); p.decl(id); });
                } else {
                    self.text("namespace ");
                    self.text(self.ast[name.kind]);
                    let (mut cur_form, mut cur_ids) = (form, ids.as_slice());
                    while !matches!(cur_form, Some(Surface::Section(..)))
                        && let [child] = cur_ids
                        && let child_decl = &self.ast[*child].kind
                        && !child_decl.public && !child_decl.instance
                        && !self.notes.prefixes.contains_key(child)
                        && !self.notes.modifiers.contains_key(child)
                        && let Namespace(next, grandkids) = &child_decl.item
                        && self.ast[next.kind] != "section"
                    {
                        self.text("::");
                        self.text(self.ast[next.kind]);
                        cur_form = self.notes.forms.get(child).copied();
                        cur_ids = grandkids.as_slice();
                    }
                    if let Some(Surface::Section(_, params)) = cur_form { self.parameters(params); }
                    self.text(" ");
                    self.braces(|p| for &id in cur_ids { p.line(); p.decl(id); });
                }
            }
            Mutual(ids) => {
                self.text("mutual ");
                self.braces(|p| for &id in ids { p.line(); p.decl(id); });
            }
        }
    }

    fn measure(&mut self, id: DeclId) {
        if let Some(&value) = self.notes.decreases.get(&id) {
            self.text(" decreases "); self.expr(value);
        }
    }

    fn method(&mut self, name: Name) -> bool {
        if self.notes.specs.contains(&name.span.start) { self.text("spec "); }
        if let Some(Surface::Method(_, params, ty)) = self.notes.methods.get(&name.span.start) {
            self.text("fn "); self.name(name); self.parameters(params);
            self.text(" -> "); self.expr(*ty);
            true
        } else { false }
    }

    fn fields(&mut self, fs: &[Node<Field>], sep: &str) {
        self.text(" ");
        self.braces(|p| for f in fs {
            p.line();
            if !p.method(f.kind.name) {
                p.name(f.kind.name);
                if let Some(&op) = p.notes.aliases.get(&f.kind.name.span.start) { p.text(" as "); p.name(op); }
                if p.notes.signatures.contains(&f.kind.name.span.start) && let Expr::Call(_, args) = &p.ast[f.kind.value].kind
                    && let Expr::Lambda(params, ty) = &p.ast[args[0].kind.value].kind {
                    p.params(params, false); p.annotation(Some(*ty));
                } else { p.text(sep); p.expr(f.kind.value); }
            }
            if let Some(&e) = p.defaults.get(&f.kind.value) { p.text(" := "); p.expr(e); }
            p.text(",");
        });
    }

    fn pattern(&mut self, id: PatId) {
        use Pattern::*;
        if let Some(&rest) = self.notes.lists.get(&id) {
            let (mut items, mut at) = (vec![], id);
            while Some(at) != rest && let Path(_, Some(parts)) = &self.ast[at].kind && let [x, more] = parts[..] { items.push(x); at = more; }
            self.text("[");
            self.list(&items, ", ", |p, &x| p.pattern(x));
            if let Some(rest) = rest { self.text(", .."); self.pattern(rest); }
            self.text("]");
            return;
        }
        let args = match &self.ast[id].kind {
            Wild => { self.text("_"); return; }
            Nat(s) => { self.text(self.ast[*s]); return; }
            Rest => { self.text(".."); return; }
            // `a` in braces is short for `a := a`.
            Field(n, inner) if self.ast[*inner].span == n.span => { self.name(*n); return; }
            Field(n, inner) => { self.name(*n); self.text(" := "); self.pattern(*inner); return; }
            Path(path, Some(_)) if self.is_plus(path) => {
                // `m + 2` is `Succ(Succ(m))`.
                let (mut inner, mut n) = (id, 0);
                while let Path(path, Some(xs)) = &self.ast[inner].kind && self.is_plus(path) { inner = xs[0]; n += 1; }
                self.pattern(inner);
                self.text(&format!(" + {n}"));
                return;
            }
            Path(path, args) => { self.path(path); args.as_ref() }
            Tuple(xs) => Some(xs),
        };
        if let Some(xs) = args {
            let braced = self.notes.braced.contains(&id);
            if braced && matches!(self.ast[id].kind, Path(..)) { self.text(" "); }
            self.text(if braced { "{ " } else { "(" });
            let tuple = !braced && matches!(self.ast[id].kind, Tuple(_));
            self.list(xs, ", ", |p, &x| match p.ast[x].kind {
                Field(n, inner) if tuple => { p.name(n); p.text(": "); p.pattern(inner); }
                _ => p.pattern(x),
            });
            self.text(if braced { " }" } else { ")" });
        }
    }

    // Whether a pattern's constructor was written as `+`.
    fn is_plus(&self, path: &[Name]) -> bool {
        let at = self.ast.tokens.partition_point(|t| t.span.start < path[0].span.start);
        self.ast.tokens.get(at).is_some_and(|t| t.span == path[0].span && t.kind == Kind::Plus)
    }

    fn capture(&mut self, n: Name) { self.text(" |"); self.name(n); self.text("|"); }

    fn stmt(&mut self, id: StmtId) {
        use Stmt::*;
        match self.ast[id].kind {
            Bind { name, value, .. } if let Expr::Call(f, args) = &self.ast[value].kind
                && matches!(&self.ast[*f].kind, Expr::Path(p) if self.ast[p[0].kind] == ":rw_in") => {
                self.text("rw("); self.list(&args[..args.len() - 1], ", ", |p, a| p.expr(a.kind.value));
                self.text(") in "); self.name(name);
            }
            Bind { binding, name, ty, value } => {
                self.text(match binding {
                    Binding::Let => "let ", Binding::Have => "have ", Binding::Var => "var ", Binding::Const => "const ",
                });
                if matches!(self.notes.statements.get(&id), Some(Surface::CodeBind(_))) { self.text("code "); }
                self.name(name); self.annotation(ty); self.text(" := "); self.expr(value);
            }
            Assign(x, y) => {
                self.expr(x); self.text(" ");
                if let Some(Surface::CompoundAssign(_, op)) = self.notes.statements.get(&id) { self.name(*op); }
                self.text("= "); self.expr(y);
            }
            Eval(x) => match self.notes.statements.get(&id) {
                Some(Surface::Suffices(_, name, ty)) => {
                    self.text("suffices ");
                    if let Some(n) = name { self.name(*n); self.text(": "); }
                    self.expr(*ty); self.text(" by "); self.expr(x);
                }
                Some(Surface::Cases(_, names)) => {
                    self.text("cases "); self.expr(x);
                    if !names.is_empty() {
                        self.text(" as "); self.list(names, ", ", |p, &n| p.pattern(n));
                    }
                }
                Some(Surface::Require(_, n)) => {
                    self.text("require "); self.name(*n); self.text(": "); self.expr(x);
                }
                Some(Surface::Invert(_, names)) => {
                    self.text("invert "); self.expr(x);
                    if !names.is_empty() {
                        self.text(" as "); self.list(names, ", ", |p, &n| p.name(n));
                    }
                }
                _ => self.expr(x),
            },
            Return(x) => {
                self.text("return");
                if let Some(x) = x { self.text(" "); self.expr(x); }
            }
            While(x, body) => {
                self.text("while "); self.expr(x);
                if let Some(Surface::LoopInvariant(_, e)) = self.notes.statements.get(&id) {
                    self.text(" invariant "); self.expr(*e);
                }
                if let Some(&e) = self.notes.loops.get(&id) { self.text(" decreases "); self.expr(e); }
                self.text(" "); self.expr(body); return;
            }
            For { iter, capture, body } => {
                self.text("for ");
                if self.ast[capture.kind] == "_" { self.text("_ in "); self.expr(iter); }
                else { self.expr(iter); self.capture(capture); }
                self.text(" "); self.expr(body); return;
            }
        }
        self.text(";");
    }

    // The statements that lead up to what a theorem says, where they need no
    // braces.
    fn claim(&self, id: ExprId) -> Option<(&'a [StmtId], ExprId)> {
        let Expr::Block(stmts, Some(claim)) = &self.ast[id].kind else { return None };
        let plain = |&s: &StmtId| !self.notes.statements.contains_key(&s) && match self.ast[s].kind {
            Stmt::Bind { binding, .. } => binding != Binding::Const,
            Stmt::Eval(x) => matches!(self.ast[x].kind, Expr::Call(..)),
            _ => false,
        };
        (!stmts.is_empty() && stmts.iter().all(plain) && self.ascription(id).is_none()
            && self.run_first(*claim).is_none() && !self.notes.extra.contains_key(&id)).then_some((stmts.as_slice(), *claim))
    }

    // The parser reserves the colon name for the scoped let in (e : T).
    fn ascription(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        let Expr::Block(stmts, Some(_)) = &self.ast[id].kind else { return None };
        let [stmt] = stmts.as_slice() else { return None };
        let Stmt::Bind { name, ty: Some(ty), value, .. } = self.ast[*stmt].kind else { return None };
        (self.ast[name.kind] == ":").then_some((value, ty))
    }

    // `a == (Nil: T) -> b` parses `(Nil: T) -> b` as a Pi type unless grouped,
    // since `[]` prints as the identifier `Nil`.
    fn ends_with_ident_ascription(&self, mut id: ExprId) -> bool {
        loop {
            if let Some((value, _)) = self.ascription(id) {
                return matches!(&self.ast[value].kind, Expr::Path(p) if p.len() == 1)
                    || matches!(self.ast[value].kind, Expr::Hole(_));
            }
            id = match &self.ast[id].kind {
                Expr::Binary(_, _, r) | Expr::Unary(_, r) => *r,
                Expr::Call(f, args) if let [_, r] = args.as_slice()
                    && let Expr::Path(p) = &self.ast[*f].kind && let [op] = p.as_slice()
                    && matches!(self.ast[op.kind], "|-" | ".." | "∙" | "⊓" | "⊔" | "<<" | ">>" | "|" | "&" | "⊕" | "^" | "×" | "∈" | "∪" | "∩" | "∖" | "⊆" | "#" | "Same") => r.kind.value,
                _ => return false,
            };
        }
    }

    // Group nodes already record every precedence override. Mirror the parser's
    // explicit stack for unbounded Pratt chains, recursing only on guarded forms.
    // Actions are printed where they stand, not where they run.
    fn run_first(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        if self.notes.first.contains_key(&id)
            && let Expr::Call(_, args) = &self.ast[id].kind
            && let Expr::Lambda(_, body) = self.ast[args[1].kind.value].kind
        { Some((args[0].kind.value, body)) } else { None }
    }

    // The end of a block. After an action it holds the remaining statements.
    fn rest(&mut self, mut id: ExprId) {
        let mut inside = false;
        while let Some((value, body)) = self.run_first(id) {
            if self.notes.first[&id] {
                self.line(); self.text("<- "); self.expr(value); self.text(";");
            }
            (id, inside) = (body, true);
        }
        if matches!(self.notes.extra.get(&id), Some(Surface::HaveParts(_)))
            && let Expr::Block(stmts, Some(parts)) = &self.ast[id].kind
            && let Stmt::Bind { value, .. } = self.ast[stmts[0]].kind
            && let Expr::Match(_, _, _, arms) = &self.ast[*parts].kind
            && let Pattern::Tuple(xs) = &self.ast[arms[0].kind.pat].kind
        {
            self.line(); self.text("have ⟨"); self.list(xs, ", ", |p, &x| p.pattern(x));
            self.text("⟩ := "); self.expr(value); self.text(";");
            (id, inside) = (arms[0].kind.body, true);
            if !matches!(self.ast[id].kind, Expr::Block(..)) || self.notes.extra.contains_key(&id) { return self.rest(id) }
        }
        if let Expr::Call(f, args) = &self.ast[id].kind && let Expr::Path(path) = &self.ast[*f].kind
            && let word @ (":rw" | ":apply") = self.ast[path[0].kind] {
            self.line(); self.text(&word[1..]);
            let mut args = &args[..];
            let mut rest = None;
            if word == ":rw" {
                rest = args.split_off_last().map(|a| a.kind.value);
                self.text("("); self.list(args, ", ", |p, a| p.expr(a.kind.value)); self.text(")");
            } else {
                self.text(" "); self.expr(args[0].kind.value);
                if let Some(last) = args[1..].last() && last.kind.name.is_none() { rest = Some(last.kind.value); }
            }
            self.text(";");
            for fill in self.notes.fills.get(&id).copied().unwrap_or_default() { self.fill(fill); }
            if let Some(rest) = rest { self.block(rest); }
            return
        }
        if inside && matches!(self.ast[id].kind, Expr::Block(..)) { self.block(id); } else { self.line(); self.expr(id); }
    }

    /// The lines of a block, without its braces.
    fn block(&mut self, id: ExprId) {
        let Expr::Block(stmts, tail) = &self.ast[id].kind else { unreachable!() };
        let mut fills = self.notes.fills.get(&id).copied().unwrap_or_default().iter().peekable();
        for (i, &s) in stmts.iter().enumerate() {
            while let Some(fill) = fills.next_if(|f| f.at <= i) { self.fill(fill); }
            self.line(); self.stmt(s);
        }
        while let Some(fill) = fills.next_if(|f| f.at <= stmts.len()) { self.fill(fill); }
        if let Some(x) = tail {
            self.rest(*x);
            if fills.peek().is_some() { self.text(";"); }
        }
        for fill in fills { self.fill(fill); }
    }

    fn fill(&mut self, fill: &Fill) {
        self.line(); self.text("?"); self.name(fill.name); self.annotation(fill.ty);
        self.text(" := "); self.expr(fill.value); self.text(";");
    }

    fn expr(&mut self, id: ExprId) {
        use Expr::*;
        enum Part<'a> { E(ExprId), S(&'a str) }
        use Part::*;
        let mut todo = vec![E(id)];
        while let Some(part) = todo.pop() {
            let id = match part { E(x) => x, S(s) => { self.text(s); continue; } };
            let mark = todo.len();
            let mut id = id;
            while let Some((_, body)) = self.run_first(id) { id = body; }
            let (id, bound) = if self.notes.bindings.contains(&id)
                && let Call(_, args) = &self.ast[id].kind
                && let [value, cont] = args.as_slice()
                && let Lambda(_, body) = self.ast[cont.kind.value].kind
            {
                (body, Some(value.kind.value))
            } else { (id, None) };
            match &self.ast[id].kind {
                Path(_) if let Some(&value) = self.notes.actions.get(&id) => todo.extend([S("<- "), E(value)]),
                Path(path) if let [end] = path.as_slice() && self.ast[end.kind] == ":end" => self.text("_"),
                _ if let Some(Surface::Goal(_, name)) = self.notes.extra.get(&id) => { self.text("?"); self.name(*name); }
                Path(path) if let [name] = path.as_slice() && let Some(&ty) = self.notes.opaque.get(&name.kind) => { self.text("impl "); todo.push(E(ty)); }
                Path(path) => self.path(path),
                Nat(s) | Str(s) => self.text(self.ast[*s]),
                Format(values, end) => {
                    for &(text, value) in values { todo.extend([S(self.ast[text]), E(value)]); }
                    todo.push(S(self.ast[*end]));
                }
                Hole(None) if matches!(self.notes.extra.get(&id), Some(Surface::DotHole(_))) => self.text("·"),
                Hole(None) if matches!(self.notes.extra.get(&id), Some(Surface::QuestionHole(_))) => self.text("?"),
                Hole(None) => self.text("_"),
                Hole(Some(n)) => { self.text("?"); self.name(*n); }
                InferredSort => self.text("Sort(_)"),
                Ranged(_) | Within(_) => self.text("_"),
                Known(_) => self.text("_"),
                Sort(None) => self.text("Sort"),
                Sort(Some(x)) => todo.extend([S("Sort("), E(*x), S(")")]),
                Group(x) if let Some(Surface::Decreasing(_, name)) = self.notes.extra.get(&id) => {
                    todo.extend([E(*x), S(" decreasing "), S(self.ast[name.kind])]);
                }
                Group(x) => todo.extend([S("("), E(*x), S(")")]),
                Tuple(_) if let Some(Surface::NamedTuple(_, params)) = self.notes.extra.get(&id) => {
                    self.params(params, false);
                }
                Tuple(xs) | Universes(_, xs) => {
                    if let Universes(f, _) = self.ast[id].kind {
                        todo.extend([E(f), S(".[")]);
                    } else { self.text("("); }
                    for (i, &x) in xs.iter().enumerate() {
                        if i > 0 { todo.push(S(", ")); }
                        todo.push(E(x));
                    }
                    todo.push(S(match self.ast[id].kind {
                        Universes(..) => "]", _ if xs.len() == 1 => ",)", _ => ")",
                    }));
                }
                Unary(op, x) => {
                    self.text(match op {
                        crate::Unary::Neg => "-", crate::Unary::Not => "!", crate::Unary::Explicit => "@",
                    });
                    todo.push(E(*x));
                }
                Binary(op, l, r) if *op == crate::Binary::Arrow && self.ends_with_ident_ascription(*l) => {
                    todo.extend([S("("), E(*l), S(")"), S(operator(*op)), E(*r)]);
                }
                Binary(op, l, r) => todo.extend([E(*l), S(operator(*op)), E(*r)]),
                Project(x, n) => todo.extend([E(*x), S("."), S(self.ast[n.kind])]),
                Try(x) => todo.extend([E(*x), S("?")]),
                // Only desugared ∃ shares the domain ID with its lambda.
                // Visiting both edges would double output at every nesting level.
                Call(f, args) if !self.notes.extra.contains_key(&id) && let [arg] = args.as_slice()
                    && let Generic(head, types, false) = &self.ast[*f].kind
                    && let [domain] = types.as_slice()
                    && let Lambda(params, body) = &self.ast[arg.kind.value].kind
                    && let [param] = params.as_slice()
                    && param.kind.ty == domain.kind.value
                    && let Path(path) = &self.ast[*head].kind
                    && let [name] = path.as_slice() && self.ast[name.kind] == "Exists" =>
                {
                    self.text("∃ "); self.name(param.kind.name); self.text(": ");
                    todo.extend([E(param.kind.ty), S(", "), E(*body)]);
                }
                Call(f, args) if let Some(form) = self.notes.extra.get(&id) => {
                    let first = E(args[0].kind.value);
                    match form {
                        Surface::CodeBlock(_) => todo.extend([S("code "), first]),
                        Surface::AllGoals(_) => todo.extend([S("all_goals "), first]),
                        Surface::Injection(_, true) => todo.extend([S("⟨| "), first, S("⟩")]),
                        Surface::Injection(_, false) => todo.extend([S("⟨"), first, S(" |⟩")]),
                        Surface::RestUpdate(_) => {
                            todo.extend([first, S(" with { ")]);
                            for (i, a) in args[1..].iter().enumerate() {
                                if i > 0 { todo.push(S(", ")); }
                                if let Some(n) = a.kind.name { todo.extend([S(self.ast[n.kind]), S(" = ")]); }
                                else { todo.push(S(".. := ")); }
                                todo.push(E(a.kind.value));
                            }
                            todo.push(S(" }"));
                        }
                        Surface::WithinUntyped(_, name) => todo.extend([S("within "), first,
                            S(" for "), S(self.ast[name.kind]), S(" "), E(args[1].kind.value)]),
                        Surface::OpenRange(_, true) => todo.extend([S(".."), first]),
                        Surface::OpenRange(_, false) => todo.extend([first, S("..")]),
                        Surface::ArgumentMode(_) => todo.extend([E(*f), S(" "), first]),
                        Surface::View(_) => todo.extend([S("&{"), first, S("} "), E(args[1].kind.value)]),
                        Surface::BorrowMut(_) => todo.extend([S("&mut "), first]),
                        Surface::WithinFor(_, name, ty) => {
                            todo.extend([S("within "), first, S(" for "), S(self.ast[name.kind]),
                                S(": "), E(*ty), S(" "), E(args[1].kind.value)]);
                        }
                        Surface::Splice(_, true) => todo.extend([S("${"), first, S("}")]),
                        Surface::Splice(_, false) => todo.extend([S("$"), first]),
                        Surface::Index(_) => todo.extend([first, S("["), E(args[1].kind.value), S("]")]),
                        Surface::Each(_, all) => {
                            let Lambda(_, inner) = &self.ast[args[0].kind.value].kind else { unreachable!() };
                            let family = match &self.ast[*inner].kind {
                                Within(family) => *family,
                                Call(_, family) => family[0].kind.value,
                                _ => unreachable!(),
                            };
                            let Lambda(params, body) = &self.ast[family].kind else { unreachable!() };
                            todo.extend([S(if *all { "∀ " } else { "∃ " }), E(params[0].kind.ty), S(", "), E(*body)]);
                        }
                        Surface::Over(_, op) => {
                            let Project(from, _) = &self.ast[*f].kind else { unreachable!() };
                            let Lambda(params, body) = &self.ast[args[0].kind.value].kind else { unreachable!() };
                            self.name(*op); self.text(" "); self.name(params[0].kind.name);
                            todo.extend([S(" ∈ "), E(*from), S(", "), E(*body)]);
                        }
                        Surface::NotIn(_) => {
                            let Call(_, ends) = &self.ast[args[0].kind.value].kind else { unreachable!() };
                            todo.extend([E(ends[0].kind.value), S(" ∉ "), E(ends[1].kind.value)]);
                        }
                        Surface::Range(_, op, closed) => {
                            let Lambda(params, body) = &self.ast[args[1].kind.value].kind else { unreachable!() };
                            self.name(*op); self.text(" "); self.name(params[0].kind.name);
                            todo.extend([S(if *closed { " <= " } else { " < " }), first, S(", "), E(*body)]);
                        }
                        _ => unreachable!(),
                    }
                }
                Call(_, args) if self.notes.worlds.contains(&id) => {
                    todo.extend([S("within "), E(args[0].kind.value), S(" "), E(args[1].kind.value)]);
                }
                Call(f, args) if let Path(path) = &self.ast[*f].kind
                    && let [op] = path.as_slice() && self.ast[op.kind] == "&"
                    && let [arg] = args.as_slice() && self.ast[*f].span.start == self.ast[id].span.start => {
                    todo.extend([S(self.ast[op.kind]), S(" "), E(arg.kind.value)]);
                }
                Call(f, args) if let [x] = args.as_slice() && let Path(path) = &self.ast[*f].kind
                    && let [op] = path.as_slice() && self.ast[op.kind] == "|x|" => {
                    todo.extend([S("|"), E(x.kind.value), S("|")]);
                }
                Call(f, args) if let Path(path) = &self.ast[*f].kind
                    && let [op] = path.as_slice()
                    && matches!(self.ast[op.kind], "|-" | "~" | "↑" | ".." | "∙" | "⊓" | "⊔" | "⁻¹" | "ᵀ" | "<-" | "<<" | ">>" | "|" | "&" | "⊕" | "^" | "×" | "∈" | "∪" | "∩" | "∖" | "⊆" | "#") =>
                {
                    let op = self.ast[op.kind];
                    let x = E(args[0].kind.value);
                    match op {
                        "~" | "↑" => todo.extend([S(op), x]),
                        "<-" => todo.extend([S("<- "), x]),
                        "⁻¹" | "ᵀ" => todo.extend([x, S(op)]),
                        _ => todo.extend([x, S(" "), S(op), S(" "), E(args[1].kind.value)]),
                    }
                }
                Call(f, args) if let [a, b] = args.as_slice() && let Path(path) = &self.ast[*f].kind
                    && let [op] = path.as_slice() && self.ast[op.kind] == "Same"
                    && self.ast[a.kind.value].span.end <= op.span.start => {
                    todo.extend([E(a.kind.value), S(" ≈ "), E(b.kind.value)]);
                }
                // `x ⋄ y`, where the head is the name of the parameter `op as ⋄`.
                Call(f, args) if let [a, b] = args.as_slice() && matches!(&self.ast[*f].kind, Path(path) if path.len() == 1)
                    && self.ast[a.kind.value].span.end <= self.ast[*f].span.start && self.ast[*f].span.end - self.ast[*f].span.start == "⋄".len() as u32 => {
                    todo.extend([E(a.kind.value), S(" ⋄ "), E(b.kind.value)]);
                }
                Call(_, args) if self.notes.calculations.contains(&id) => {
                    self.text("calc ");
                    self.braces(|p| {
                        for step in args.as_chunks::<2>().0 {
                            p.line();
                            let start = p.out.len();
                            p.expr(step[0].kind.value);
                            // A step that starts with its relation continues from there.
                            if p.out[start..].starts_with("_ ") { p.out.drain(start..start + 2); }
                            p.text(" := ");
                            p.expr(step[1].kind.value); p.text(",");
                        }
                    });
                }
                Call(f, args) | Generic(f, args, _) => {
                    let generic = matches!(self.ast[id].kind, Generic(..));
                    let open = match self.ast[id].kind {
                        Generic(_,_,true) => "::<", Generic(..) => "<", _ => "(",
                    };
                    todo.extend([E(*f), S(open)]);
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 { todo.push(S(", ")); }
                        if let Some(n) = a.kind.name { todo.extend([S(self.ast[n.kind]), S(" = ")]); }
                        todo.push(E(a.kind.value));
                    }
                    todo.push(S(if generic { ">" } else { ")" }));
                }
                Lambda(ps, x) if ps.iter().any(|p| self.ast[p.kind.name.kind] == PART) => {
                    let body = self.parameter_patterns(ps, *x);
                    todo.push(E(body));
                }
                Lambda(_, x) if matches!(self.notes.extra.get(&id), Some(Surface::Sign(_))) => match &self.ast[*x].kind {
                    Binary(op, ..) => self.text(operator(*op).trim()),
                    Call(f, _) if let Path(name) = &self.ast[*f].kind => self.text(match self.ast[name[0].kind] { "Same" => "≈", "Concat" => "++", name => name }),
                    _ => unreachable!(),
                },
                Lambda(ps, x) => { self.params(ps, true); todo.push(E(*x)); }
                By(x) => { self.text("by "); self.expr(*x); }
                If { cond, capture, yes, no } => {
                    self.text("if ");
                    if let Some(n) = capture && matches!(self.notes.extra.get(&id), Some(Surface::PrefixCapture(_))) {
                        self.name(*n); self.text(": "); self.expr(*cond);
                    } else {
                        self.expr(*cond);
                        if let Some(n) = capture { self.capture(*n); }
                    }
                    self.text(" "); self.expr(*yes); self.text(" else "); self.expr(*no);
                }
                Corec { target, init, fields } => {
                    self.text("corec "); self.path(target); self.text(" "); self.expr(*init);
                    self.fields(fields, " => ");
                }
                Match(x, names, motive, arms) => {
                    self.text(if matches!(self.notes.extra.get(&id), Some(Surface::Induction(_))) {
                        "induct "
                    } else { "match " });
                    if matches!(self.notes.extra.get(&id), Some(Surface::CodeMatch(_))) { self.text("code "); }
                    if bound.is_some() { self.text("<- "); }
                    let x = bound.as_ref().unwrap_or(x);
                    if let Some(n) = self.ast.equation(id) { self.name(n); self.text(": "); }
                    self.expr(*x);
                    if !names.is_empty() {
                        self.text(" generalizing (");
                        self.list(names, ", ", |p, &n| p.name(n)); self.text(")");
                    }
                    if let Some(m) = motive { self.text(" as "); self.expr(*m); }
                    self.text(" ");
                    self.braces(|p| for a in arms {
                        p.line(); p.pattern(a.kind.pat);
                        if let Some(ih) = &a.kind.ih {
                            p.text(" with ("); p.list(ih, ", ", |p, &x| p.pattern(x)); p.text(")");
                        }
                        p.text(" => "); p.expr(a.kind.body); p.text(",");
                    });
                }
                Block(..) if let Some((value, ty)) = self.ascription(id) => {
                    todo.extend([S("("), E(value), S(": "), E(ty), S(")")]);
                }
                Block(stmts, None) if let [s] = stmts[..] && self.ast[s].span == self.ast[id].span => {
                    let Stmt::Return(x) = self.ast[s].kind else { unreachable!() };
                    self.text("return");
                    if let Some(x) = x { self.text(" "); todo.push(E(x)); }
                }
                Block(..) => self.braces(|p| p.block(id)),
            }
            todo[mark..].reverse();
        }
    }
}

fn operator(op: Binary) -> &'static str {
    use Binary::*;
    match op {
        Arrow => " -> ", Iff => " ↔ ", Or => " || ", And => " && ", Disj => " ∨ ", Conj => " ∧ ",
        Eq => " == ", Ne => " != ", Lt => " < ", Le => " <= ", Gt => " > ", Ge => " >= ", Divides => " ∣ ",
        Add => " + ", Sub => " - ", Mul => " * ", Div => " / ", Rem => " % ",
        Then => " ≫ ", Compose => " ∘ ",
    }
}

// Replace tokens, never gaps. Reparse the changed stream before laying it out
// so comments and multiline blocks have the same anchors on the next pass.
fn logical_sugar(source: &str, ast: &Ast<'_>) -> Option<String> {
    use Kind::*;
    if !ast.symbols.iter().any(|s| matches!(*s, "Exists" | "Not")) { return None }
    let ts = &ast.tokens;
    let index = |start| ts.partition_point(|t| t.span.start < start);
    let range = |id: ExprId| index(ast[id].span.start)..index(ast[id].span.end);
    let mut edits = HashMap::default();
    let mut tight = HashSet::default();
    let mut left = HashSet::default();
    // Use the boundary, not just the direct child. In a == Not(b) == c
    // the second comparison follows both the first comparison and Not(b).
    for expr in &ast.exprs {
        match &expr.kind {
            Expr::Binary(op, l, _) => {
                left.insert(ast[*l].span.end);
                if !matches!(op, Binary::Arrow | Binary::Iff | Binary::And | Binary::Or | Binary::Conj | Binary::Disj) {
                    tight.insert(ast[*l].span.end);
                }
            }
            Expr::Call(f, args) if matches!(args.as_slice(), [a, _]
                if ast[a.kind.value].span.end <= ast[*f].span.start) => {
                // Operators such as ≈ and ++ are lowered to calls.
                tight.insert(ast[args[0].kind.value].span.end);
            }
            Expr::Project(x, _) | Expr::Try(x) | Expr::Call(x, _) | Expr::Generic(x, ..)
            | Expr::Universes(x, _) | Expr::Unary(_, x) => { tight.insert(ast[*x].span.end); }
            _ => {}
        }
    }
    for expr in &ast.exprs {
        let Expr::Call(f, args) = &expr.kind else { continue };
        let [arg] = args.as_slice() else { continue };
        if arg.kind.name.is_some() { continue }
        let (head, domain) = match &ast[*f].kind {
            Expr::Generic(h, types, false) if types.len() == 1 && types[0].kind.name.is_none() =>
                (*h, Some(types[0].kind.value)),
            _ => (*f, None),
        };
        let Expr::Path(path) = &ast[head].kind else { continue };
        let [name] = path.as_slice() else { continue };
        let word = ast[name.kind];
        if !matches!(word, "Not" | "Exists") || &source[name.span] != word { continue }
        let start = index(expr.span.start);
        let open = index(ast[*f].span.end);
        let close = index(expr.span.end) - 1;
        if ts[open].kind != LParen || ts[close].kind != RParen || ts[start].span != name.span { continue }
        let x = arg.kind.value;
        let wrap = tight.contains(&expr.span.end) || word == "Exists" && left.contains(&expr.span.end);
        if word == "Not" && domain.is_none() {
            // ¬ binds below arithmetic and comparisons, above conjunction.
            let group = match ast[x].kind {
                Expr::Binary(..) | Expr::Lambda(..) => true,
                Expr::Call(h, _) => ast[h].span.start != ast[x].span.start
                    || left.contains(&expr.span.end) && matches!(&source[ts[open+1].span], "Exists" | "∃"),
                _ => false,
            };
            edits.insert(start, if wrap { "(¬" } else { "¬" });
            edits.insert(open, if group { "(" } else { "" });
            edits.insert(close, match (group, wrap) {
                (true, true) => "))", (false, false) => "", _ => ")",
            });
        } else if word == "Exists" {
            let Expr::Lambda(ps, body) = &ast[x].kind else { continue };
            let [p] = ps.as_slice() else { continue };
            if p.kind.mode != Mode::Explicit { continue }
            let arrow = index(ast[*body].span.start) - 1;
            if &source[ts[open+1].span] != "λ" || ts[open+2].kind != LParen
                || ts[open+4].kind != Colon || ts[arrow].kind != FatArrow || ts[arrow-1].kind != RParen
            { continue }
            // Dropping a different explicit type would change the program.
            if let Some(t) = domain && !ts[range(t)].iter().map(|t| &source[t.span])
                .eq(ts[range(p.kind.ty)].iter().map(|t| &source[t.span])) { continue }
            edits.insert(start, if wrap { "(∃ " } else { "∃ " });
            for j in start+1..=open+2 { edits.insert(j, ""); }
            edits.insert(arrow - 1, "");
            edits.insert(arrow, ", ");
            edits.insert(close, if wrap { ")" } else { "" });
        } else { continue }
        if ts[close-1].kind == Comma { edits.insert(close-1, ""); }
    }
    if edits.is_empty() { return None }
    let mut out = String::with_capacity(source.len());
    let mut end = 0;
    for (i, t) in ts.iter().enumerate() {
        if let Some(s) = edits.get(&i) {
            out.push_str(&source[end..t.span.start as usize]);
            out.push_str(s);
            end = t.span.end as usize;
        }
    }
    out.push_str(&source[end..]);
    Some(out)
}

/// Format a complete file, retaining comments and optional delimiters.
pub fn format_source(source: &str) -> Result<String, Error> { format_by(source, &Rules::ALL) }

/// The same by some of the rules.
pub fn format_by(source: &str, rules: &Rules) -> Result<String, Error> {
    let ast = parse_file(source);
    if let Some(error) = ast.errors.first() {
        return Err(error.clone());
    }
    let rewritten = logical_sugar(source, &ast);
    let source = rewritten.as_deref().unwrap_or(source);
    let ast = if rewritten.is_some() { parse_file(source) } else { ast };
    if let Some(error) = ast.errors.first() { return Err(error.clone()) }
    let connectives = if rules.connectives { crate::connectives::rewrite(source, &ast) } else { None };
    let source = connectives.as_deref().unwrap_or(source);
    let ast = if connectives.is_some() { parse_file(source) } else { ast };
    if let Some(error) = ast.errors.first() { return Err(error.clone()) }
    let mut edits = next::respelled(&ast, source, rules);
    let respelled = (!edits.is_empty()).then(|| {
        edits.sort_by_key(|(span, _)| (span.start, span.end));
        let mut out = String::with_capacity(source.len());
        let mut end = 0;
        for (span, s) in edits {
            out.push_str(&source[end..span.start as usize]);
            out.push_str(&s);
            end = span.end as usize;
        }
        out.push_str(&source[end..]);
        out
    });
    let source = respelled.as_deref().unwrap_or(source);
    let ast = if respelled.is_some() { parse_file(source) } else { ast };
    if let Some(error) = ast.errors.first() { return Err(error.clone()) }
    let inline = inline_blocks(&ast);
    let mut layout = source_layout(source, &ast, &inline, rules);
    let tokens = &ast.tokens;
    let gap = |i: usize| &source[if i == 0 { 0 } else { tokens[i-1].span.end as usize }..tokens[i].span.start as usize];
    let text = |t: Token| if t.kind == Kind::Arrow { "→" } else { &source[t.span] };
    let space = |i: usize, style: Layout| i > 0
        && (style.space.unwrap_or_else(|| space_between(source, tokens[i-1], tokens[i]))
            // `for i in (32: u64)` is no call.
            || rules.mends && tokens[i].kind == Kind::LParen && &source[tokens[i-1].span] == "in");
    let mut at = indentation(tokens, &layout, rules);
    // Where each token starts and ends if the whole file is one line.
    let flat = |layout: &[Layout]| {
        let mut end = 0;
        tokens.iter().enumerate().map(|(i, &t)| {
            let start = end + usize::from(space(i, layout[i]));
            end = start + text(t).chars().count();
            (start, end)
        }).collect::<Vec<_>>()
    };
    if *rules != Rules::NOW {
        if rules.joins { next::join_heads(&ast, source, &mut layout); }
        // How long the line of a head is depends on what is open in it.
        spread(source, tokens, &inline, &mut layout, rules);
        if rules.joins && let Some(limit) = rules.width {
            at = indentation(tokens, &layout, rules);
            let f = flat(&layout);
            next::join_short_rw(&ast, source, &inline, &mut layout, &next::Lengths { flat: &f, at: &at, limit });
        }
        while next::open_more(&ast, source, rules, &mut layout) { spread(source, tokens, &inline, &mut layout, rules); }
        if rules.chains { next::break_chains(&ast, &mut layout); }
        if rules.bodies || rules.heads.is_some() || rules.claims.is_some() || rules.width.is_some() {
            at = indentation(tokens, &layout, rules);
            let flat = flat(&layout);
            next::break_heads(&ast, source, rules, &mut layout, &flat, &at);
        }
        // What one rule opens can make a line too long for another.
        loop {
            spread(source, tokens, &inline, &mut layout, rules);
            if next::open_more(&ast, source, rules, &mut layout) { continue }
            let Some(limit) = rules.tails else { break };
            at = indentation(tokens, &layout, rules);
            let flat = flat(&layout);
            if !next::break_tails(&ast, &mut layout, &next::Lengths { flat: &flat, at: &at, limit }) { break }
        }
        at = indentation(tokens, &layout, rules);
    }
    // A value in `f"…{x}…"` stays on its line.
    let mut values = 0;
    for (token, style) in tokens.iter().zip(&mut layout) {
        if values > 0 { style.lines = 0; }
        match token.kind { Kind::FormatStart => values += 1, Kind::FormatEnd => values -= 1, _ => {} }
    }
    let (missing, extra) = if rules.commas { next::commas(&ast, &layout) } else { Default::default() };
    let mut out = String::with_capacity(source.len());
    for (i, (&token, style)) in tokens.iter().zip(layout).enumerate() {
        // A closing bracket's comments stand inside it.
        let inside = at[i] + usize::from(style.dedent);
        let mut lines = style.lines;
        let edge = i == 0 || opens(tokens[i-1].kind);
        let mut first = true;
        let mut blank = false;
        let mut heading = false;
        // Only gaps can contain comments. In particular, never scan inside
        // strings, byte strings or character literals.
        let mut rest = gap(i).split('\n').enumerate().peekable();
        while let Some((n, line)) = rest.next() {
            let comment = line.trim();
            if comment.is_empty() {
                // The author's blank lines become one, except next to a bracket.
                blank |= n > 0 && rest.peek().is_some() && !(first && edge);
                continue;
            }
            if std::mem::take(&mut blank) || rules.sections && heading { lines = 2; }
            heading = comment.starts_with("// #");
            first = false;
            if n == 0 && i != 0 {
                out.push(' ');
            } else {
                line_break(&mut out, lines.max(1), inside);
                lines = 1;
            }
            out.push_str(comment);
            lines = lines.max(1);
        }
        if token.kind == Kind::Eof { break; }
        if extra.contains(&i) { continue }
        if (blank || rules.sections && heading) && lines > 0 && !style.dedent { lines = 2; }
        if lines > 0 { line_break(&mut out, lines, at[i]); }
        else if space(i, style) { out.push(' '); }
        out.push_str(text(token));
        if missing.contains(&i) { out.push(','); }
    }
    out.push('\n');
    Ok(out)
}

fn line_break(out: &mut String, lines: usize, indent: usize) {
    if !out.is_empty() {
        out.extend(std::iter::repeat_n('\n', lines));
        out.extend(std::iter::repeat_n(' ', 4 * indent));
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Layout {
    pub(crate) lines: usize,
    space: Option<bool>,
    pub(crate) indent: bool,
    pub(crate) dedent: bool,
    /// How much further in a line stands than the brackets around it say. A line that goes on
    /// with what the one above it began has one step.
    pub(crate) steps: usize,
}

pub(crate) fn opens(kind: Kind) -> bool { matches!(kind, Kind::LParen | Kind::LBracket | Kind::LBrace | Kind::LAngle) }
pub(crate) fn closes(kind: Kind) -> bool { matches!(kind, Kind::RParen | Kind::RBracket | Kind::RBrace | Kind::RAngle) }

/// How far each token would be indented if it started a line.
fn indentation(tokens: &[Token], layout: &[Layout], rules: &Rules) -> Vec<usize> {
    let counts = |kind| rules.mends || !matches!(kind, Kind::LAngle | Kind::RAngle);
    // For each open bracket, the indentation of what is in it, and the steps of the current line.
    let mut open = vec![(0, 0)];
    let mut at = Vec::with_capacity(tokens.len());
    for (token, style) in tokens.iter().zip(layout) {
        if closes(token.kind) && counts(token.kind) { open.pop(); }
        else if style.lines > 0 { open.last_mut().unwrap().1 = style.steps; }
        let &(base, steps) = open.last().unwrap();
        let here = base + steps;
        at.push(here);
        if opens(token.kind) && counts(token.kind) { open.push((here + usize::from(style.indent), 0)); }
    }
    at
}

/// Single-statement `{ stmt; expr }` blocks that may stay on one line,
/// mapped from their opening `{` token index to their single `;` token index.
fn inline_blocks(ast: &Ast<'_>) -> HashMap<usize, usize> {
    use Kind::*;
    let tokens = &ast.tokens;
    let index = |start| tokens.partition_point(|t| t.span.start < start);
    let fills: HashSet<ExprId> = ast.syntax.iter().filter_map(|s| match s {
        Surface::Fills(id, fs) if !fs.is_empty() => Some(*id),
        _ => None,
    }).collect();
    let mut blocks = HashMap::default();
    for (n, expr) in ast.exprs.iter().enumerate() {
        let Expr::Block(stmts, Some(_)) = &expr.kind else { continue };
        if stmts.len() > 1 || fills.contains(&ExprId(n as u32)) { continue }
        if let [s] = stmts.as_slice() && matches!(ast[*s].kind, Stmt::While(..) | Stmt::For { .. }) { continue }
        let open = index(expr.span.start);
        let end = index(expr.span.end);
        if end < open + 4 || tokens[open].kind != LBrace || tokens[end - 1].kind != RBrace { continue }
        let close = end - 1;
        let mut depth = 0usize;
        let mut semi = None;
        let mut ok = true;
        for (i, t) in tokens.iter().enumerate().take(close).skip(open + 1) {
            match t.kind {
                LParen | LBracket | LBrace | LAngle => depth += 1,
                RParen | RBracket | RBrace | RAngle => depth = depth.saturating_sub(1),
                Semi if depth == 0 => {
                    if semi.is_some() { ok = false; break }
                    semi = Some(i);
                }
                _ => {}
            }
        }
        if ok && let Some(s) = semi && s + 1 < close {
            blocks.insert(open, s);
        }
    }
    blocks
}

fn source_layout(source: &str, ast: &Ast<'_>, inline: &HashMap<usize, usize>, rules: &Rules) -> Vec<Layout> {
    use Kind::*;
    let tokens = &ast.tokens;
    let mut layout = vec![Layout::default(); tokens.len()];
    let index = |start| tokens.partition_point(|t| t.span.start < start);
    let mut mark = |span: Span, lines| {
        layout[index(span.start)].lines = lines;
    };
    for ids in std::iter::once(&ast.roots).chain(ast.decls.iter().filter_map(|d| match &d.kind.item {
        Item::Namespace(_, ids) | Item::Mutual(ids) => Some(ids),
        _ => None,
    })) {
        let mut importing = false;
        for (n, &id) in ids.iter().enumerate() {
            // Segments of `namespace A::B { … }` share one header line.
            if matches!(ast[id].kind.item, Item::Namespace(..))
                && index(ast[id].span.start).checked_sub(1).is_some_and(|i| tokens[i].kind == Scope) {
                continue;
            }
            let import = matches!(ast[id].kind.item, Item::Import(_));
            mark(ast[id].span, if n == 0 || importing && import { 1 } else { 2 });
            importing = import;
        }
    }
    for decl in &ast.decls {
        match &decl.kind.item {
            Item::Struct(_, _, fields) | Item::Coinductive(_, _, fields) => {
                for field in fields { mark(field.span, 1); }
            }
            Item::Inductive(_, _, variants) => {
                for variant in variants { mark(variant.span, 1); }
            }
            _ => {}
        }
    }
    for note in &ast.syntax {
        if let Surface::Instance(id) = note
            && let Item::Fn(_, _, body) = ast[*id].kind.item
            && let Expr::Call(_, fields) = &ast[body].kind {
            // One field can stay on the line of its instance.
            if let [field] = &fields[..] {
                let i = index(field.span.start);
                if !source[tokens[i-1].span.end as usize..tokens[i].span.start as usize].contains('\n') { continue }
            }
            for field in fields { mark(field.span, 1); }
        }
        if let Surface::Calculation(id) = note && let Expr::Call(_, steps) = &ast[*id].kind {
            for [claim, _] in steps.as_chunks::<2>().0 { mark(claim.span, 1); }
        }
    }
    for stmt in &ast.stmts {
        // What stands below an `apply` that can be left isn't a statement in the source.
        if matches!(stmt.kind, Stmt::Bind { name, .. } if ast[name.kind] == PART) { continue }
        // `(e: T)` is a `let` with a colon for a name. It begins a line only
        // where the author made it.
        let i = index(stmt.span.start);
        if matches!(stmt.kind, Stmt::Bind { name, .. } if ast[name.kind] == ":")
            && (rules.mends || i == 0 || !source[tokens[i-1].span.end as usize..tokens[i].span.start as usize].contains('\n'))
        { continue }
        // A single-statement `{ stmt; expr }` block may stay on one line if authored so.
        if i > 0 && inline.contains_key(&(i - 1)) { continue }
        mark(stmt.span, 1);
    }
    // A loop ends without a semicolon, so nothing else begins a line after it.
    for expr in &ast.exprs {
        if let Expr::Block(stmts, Some(tail)) = &expr.kind && !stmts.is_empty() {
            let span = ast[*tail].span;
            if tokens[index(span.start) - 1].kind == RBrace { mark(span, 1); }
        }
    }
    // Those that lead up to the claim of a theorem stay on its line.
    for decl in &ast.decls {
        if let Item::Theorem(_, ty, _) = decl.kind.item && let Expr::Block(stmts, _) = &ast[ty].kind
            && tokens[index(ast[ty].span.start)].kind != LBrace {
            for &s in stmts { mark(ast[s].span, 0); }
        }
    }
    for expr in &ast.exprs {
        match &expr.kind {
            // The parser also lowers if-let and destructuring into matches.
            Expr::Match(_, _, _, arms) if tokens[index(expr.span.start)].kind == Match => {
                for arm in arms { layout[index(arm.span.start)].lines = 1; }
            }
            // `n (a, b)` are two parameters, and `n(a, b)` is one that has to be an `n`.
            // A `λ` always has a space before its parameters.
            Expr::Lambda(ps, _) => {
                let start = index(expr.span.start);
                let lambda = matches!(&source[tokens[start].span], "λ" | "fun");
                let parts = ps.iter().any(|p| ast[p.kind.name.kind] == PART);
                if !parts && !rules.mends { continue }
                for p in ps {
                    let at = index(p.span.start);
                    if at <= start || !lambda && !parts && at == index(ps[0].span.start) { continue }
                    let group = ast[p.kind.name.kind] != PART && matches!(tokens[at-1].kind, LParen | LBrace);
                    let space = if group { at - 1 } else { at };
                    if space > start { layout[space].space = Some(true); }
                }
            }
            Expr::Binary(Binary::Lt | Binary::Gt | Binary::Sub, lhs, _) => {
                let op = index(ast[*lhs].span.end);
                if matches!(tokens[op].kind, Lt | Gt | Minus) {
                    layout[op].space = Some(true);
                    layout[op+1].space = Some(true);
                }
            }
            _ => {}
        }
    }

    keep_breaks(source, ast, &mut layout, rules);
    spread(source, tokens, inline, &mut layout, rules);
    layout
}

/// A nested match or a comment also opens the enclosing block. Semicolons in array types stay
/// inline, as does a single-statement `{ stmt; expr }` block until something opens it.
fn spread(source: &str, tokens: &[Token], inline: &HashMap<usize, usize>, layout: &mut [Layout], rules: &Rules) {
    use Kind::*;
    let counts = |kind| rules.mends || !matches!(kind, LAngle | RAngle);
    let mut stack: Vec<(usize, bool, Option<usize>)> = Vec::new();
    let mut multiline = false;
    for (i, token) in tokens.iter().enumerate() {
        if i > 0 {
            let prev = tokens[i-1];
            if prev.kind == Semi && let Some(&mut (open, _, ref mut deferred)) = stack.last_mut()
                && tokens[open].kind == LBrace
            {
                if inline.get(&open) == Some(&(i - 1)) {
                    *deferred = Some(i);
                } else {
                    layout[i].lines = layout[i].lines.max(1);
                }
            }
            if source[prev.span.end as usize..token.span.start as usize].contains('/') {
                if let Some(&(open, _, _)) = stack.last() { layout[open].indent = true; }
                multiline = true;
            }
            multiline |= layout[i].lines > 0;
        }
        if opens(token.kind) && counts(token.kind) {
            stack.push((i, multiline, None));
            multiline = false;
        } else if closes(token.kind) && counts(token.kind) {
            let (open, outer, deferred) = stack.pop().unwrap();
            if layout[open].indent || multiline && token.kind == RBrace {
                layout[open].indent = true;
                layout[open+1].lines = 1;
                if let Some(after) = deferred { layout[after].lines = layout[after].lines.max(1); }
                layout[i].dedent = true;
                layout[i].lines = 1;
            }
            multiline |= outer;
        }
    }
}

/// Keep the line breaks that the author made inside a header or an expression.
fn keep_breaks(source: &str, ast: &Ast<'_>, layout: &mut [Layout], rules: &Rules) {
    use Kind::*;
    let counts = |kind| rules.mends || !matches!(kind, LAngle | RAngle);
    let (opens, closes) = (|kind| opens(kind) && counts(kind), |kind| closes(kind) && counts(kind));
    let tokens = &ast.tokens;
    let index = |start| tokens.partition_point(|t| t.span.start < start);
    let blocks: HashSet<usize> = ast.exprs.iter().filter(|e| matches!(e.kind, Expr::Block(..)))
        .map(|e| index(e.span.start)).collect();
    let mut bodies = HashMap::default();
    for decl in &ast.decls {
        if let Item::Fn(_, _, body) | Item::Theorem(_, _, body) = decl.kind.item
            && matches!(ast[body].kind, Expr::Block(..)) {
            bodies.insert(index(ast[body].span.start), index(decl.span.start));
        }
    }
    // The statements that lead up to the claim of a theorem, and the claim.
    let mut claims = HashSet::default();
    for decl in &ast.decls {
        if let Item::Theorem(_, ty, _) = decl.kind.item && let Expr::Block(stmts, tail) = &ast[ty].kind
            && rules.mends && tokens[index(ast[ty].span.start)].kind != LBrace {
            claims.extend(stmts.iter().map(|&s| ast[s].span).chain(tail.map(|e| ast[e].span)).map(|span| index(span.start)));
        }
    }
    let mut open: Vec<usize> = Vec::new();
    // The tokens that a break was kept before, and the brace around each.
    let mut broken: Vec<(usize, usize)> = Vec::new();
    for i in 0..tokens.len() {
        let kind = tokens[i].kind;
        let closing = closes(kind);
        if closing { open.pop(); }
        if let Some(&start) = bodies.get(&i) && kind == LBrace {
            // The brace after a header on several lines stands alone, unless
            // only a block within the header has them.
            // Today only the last break is looked at.
            let look = if rules.mends { broken.len() } else { 1 };
            if broken.iter().rev().take(look).take_while(|b| b.0 > start).any(|b| b.1 <= start) { layout[i].lines = 1; }
        } else if i > 0 && layout[i].lines == 0 && !closing && !matches!(kind, Else | Eof) {
            let before = tokens[i-1];
            let gap = &source[before.span.end as usize..tokens[i].span.start as usize];
            if gap.contains('/') {
                // A comment above the first item opens the list as well.
                if rules.mends && opens(before.kind) { layout[i-1].indent = true; }
            } else if gap.contains('\n') {
                broken.push((i, open.iter().copied().rfind(|&o| tokens[o].kind == LBrace).unwrap_or(0)));
                if opens(before.kind) {
                    layout[i-1].indent = true;
                } else {
                    layout[i].lines = 1;
                    // The next statement, or the next item of an open list.
                    let item = !claims.contains(&i) && match before.kind {
                        Semi => true,
                        RBrace => open.last().is_some_and(|o| blocks.contains(o)),
                        Comma => open.last().is_some_and(|o| layout[*o].indent && !blocks.contains(o)),
                        _ => false,
                    };
                    layout[i].steps = usize::from(!item);
                }
            }
        }
        if opens(kind) { open.push(i); }
    }
}

fn space_between(source: &str, a: Token, b: Token) -> bool {
    use Kind::*;
    let separated = a.span.end != b.span.start;
    match (a.kind, b.kind) {
        // Adjacency disambiguates generics, shifts, ranges and bind arrows.
        // `{{` is a brace in the text.
        (FormatStart | FormatMiddle, LBrace) => true,
        (FormatStart | FormatMiddle, _) | (_, FormatMiddle | FormatEnd) => false,
        (Then | Compose, _) | (_, Then | Compose) => true,
        (_, Lt) | (Lt, Minus) | (Gt, Gt) | (Dot, Dot) | (Pipe, Minus) => separated,
        (Question, Ident) => false,
        (_, Question) => !matches!(a.kind, Ident | RParen | RBracket | Gt | LParen | LBracket | LAngle),
        (_, Comma | Semi | Colon | RParen | RBracket | RAngle | Scope)
        | (LParen | LBracket | LAngle | Scope | At | Not, _) | (LBrace, RBrace) => false,
        (Ident, LParen) if matches!(&source[a.span], "with" | "generalizing" | "as" | "decreases" | "decreasing") => true,
        (Ident | RParen | RBracket | Gt | Sort, LParen) => false,
        (Comma | Semi | Colon | Assign | Define | Arrow | FatArrow | LBrace, _) => true,
        (_, Arrow | FatArrow | RBrace) | (Gt, LBrace) => true,
        (Ident | RParen | RBracket, LBracket) => separated,
        (Dot, _) | (_, Dot) => separated,
        (Lt | Gt | Pipe | Squash | Invalid | Minus, _) | (_, Gt | Pipe | Squash | Invalid) => separated,
        _ => true,
    }
}
