use crate::hash::{HashMap, HashSet};
use crate::*;

#[derive(Default)]
struct Annotations<'a> {
    extra: HashMap<ExprId, &'a Surface>,
    statements: HashMap<StmtId, &'a Surface>,
    braced: HashSet<PatId>,
    fills: HashMap<ExprId, &'a [Fill]>,
    lists: HashMap<PatId, Option<PatId>>,
    receivers: HashSet<u32>,
    loops: HashMap<StmtId, ExprId>,
    forms: HashMap<DeclId, &'a Surface>,
    modifiers: HashMap<DeclId, Name>,
    props: HashSet<DeclId>,
    linears: HashSet<DeclId>,
    prop_fields: HashSet<u32>,
    param_resources: HashMap<ExprId, ResourceParam>,
    return_resources: HashMap<DeclId, ResourceReturn>,
    opaque_fns: HashSet<DeclId>,
    extern_fns: HashMap<DeclId, (Name, Option<Name>)>,
    decreases: HashMap<DeclId, ExprId>,
    bindings: HashSet<ExprId>,
    actions: HashMap<ExprId, ExprId>,
    first: HashMap<ExprId, bool>,
    calculations: HashSet<ExprId>,
    qualifiers: HashMap<u32, &'a Path>,
    aliases: HashMap<u32, Name>,
    opaque: HashMap<SymId, ExprId>,
    signatures: HashSet<u32>,
    brackets: HashSet<u32>,
}

impl<'a> From<&'a [Surface]> for Annotations<'a> {
    fn from(entries: &'a [Surface]) -> Self {
        use Surface::*;
        let mut a = Self::default();
        for entry in entries {
            match *entry {
                Modifier(id, name) => { a.modifiers.insert(id, name); }
                Prop(id) => { a.props.insert(id); }
                Linear(id) => { a.linears.insert(id); }
                PropField(n) => { a.prop_fields.insert(n.span.start); }
                ParamResource(id, res) => { a.param_resources.insert(id, res); }
                ReturnResource(id, res) => { a.return_resources.insert(id, res); }
                OpaqueFn(id) => { a.opaque_fns.insert(id); }
                ExternFn(id, abi, symbol) => { a.extern_fns.insert(id, (abi, symbol)); }
                Decreases(id, e) => { a.decreases.insert(id, e); }
                Qualifier(n, ref path) => { a.qualifiers.insert(n.span.start, path); }
                Calculation(id) => { a.calculations.insert(id); }
                BindingMatch(id) => { a.bindings.insert(id); }
                Action(id, value) => { a.actions.insert(id, value); }
                RunFirst(id, alone) => { a.first.insert(id, alone); }
                Alias(n, op) => { a.aliases.insert(n.span.start, op); }
                Opaque(n, ty) => { a.opaque.insert(n.kind, ty); }
                Signature(n) => { a.signatures.insert(n.span.start); }
                BracedPattern(id) => { a.braced.insert(id); }
                Fills(id, ref fills) => { a.fills.insert(id, fills); }
                ListPattern(id, tail) => { a.lists.insert(id, tail); }
                Receiver(n) => { a.receivers.insert(n.span.start); }
                CompoundAssign(id, _) => { a.statements.insert(id, entry); }
                Character(_) => {} // Literal symbols include their quotes.
                Arguments(..) => {} // Only made after the text is read.
                Brackets(n) => { a.brackets.insert(n.span.start); }
                BorrowMut(id) | PrefixCapture(id) | Goal(id, _) | Induction(id) | HaveParts(id) |
                QuestionHole(id) | NamedTuple(id, _) | Index(id) | Range(id, _, _) | Over(id, _) | Each(id, _) | NotIn(id) | Sign(id) => {
                    a.extra.insert(id, entry);
                }
                LoopMeasure(id, e) => { a.loops.insert(id, e); }
                ImplicitUnit(id) | Record(id) | Generate(id) | GeneratorCall(id) |
                Extends(id, _) | Class(id, _) | Instance(id) | Section(id, _) |
                Definition(id) => { a.forms.insert(id, entry); }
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
            if self.notes.receivers.contains(&n.kind.name.span.start) { self.text("self "); }
            self.name(n.kind.name);
            if let Some(&op) = self.notes.aliases.get(&n.kind.name.span.start) {
                self.text(" as "); self.name(op);
            }
            if params.get(i+1).is_none_or(|next| next.kind.ty != n.kind.ty) {
                self.text(": ");
                if let Some(&res) = self.notes.param_resources.get(&n.kind.ty) {
                    match res {
                        ResourceParam::Steady => {}
                        ResourceParam::Merge(parent) => { self.text("merge("); self.name(parent); self.text(") "); }
                        ResourceParam::Unpin => self.text("unpin "),
                        ResourceParam::Forward => self.text("forward "),
                    }
                }
                self.expr(n.kind.ty);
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
        if d.public { self.text("export "); }
        if let Some(&name) = self.notes.modifiers.get(&id) { self.name(name); self.text(" "); }
        if self.notes.props.contains(&id) { self.text("prop "); }
        if self.notes.linears.contains(&id) { self.text("linear "); }
        if self.notes.opaque_fns.contains(&id) { self.text("opaque "); }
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
                self.text(";");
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
                    p.name(name); p.text(" := ");
                    p.expr(a.kind.value); p.text(",");
                });
            }
            Fn(h, ty, body) if matches!(form, Some(Surface::Definition(_))) => {
                self.header("def ", h);
                self.annotation(Some(*ty));
                self.text(" = "); self.expr(*body); self.text(";");
            }
            Fn(h, ty, body) => {
                self.header("fn ", h);
                if !matches!(form, Some(Surface::ImplicitUnit(_))) {
                    self.text(" -> ");
                    self.return_resource(id);
                    self.expr(*ty);
                }
                self.measure(id);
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
            Axiom(h, ty) if let Some(&(abi, symbol)) = self.notes.extern_fns.get(&id) => {
                self.text("extern "); self.name(abi); self.text(" fn ");
                self.name(h.name);
                if let Some(sym) = symbol { self.text(" as "); self.name(sym); }
                if !h.universes.is_empty() {
                    self.text(".[");
                    self.list(&h.universes, ", ", |p, &n| p.name(n));
                    self.text("]");
                }
                self.parameters(&h.params);
                if h.params.iter().all(|p| p.kind.generic) && self.notes.brackets.contains(&h.name.span.start) { self.text("()"); }
                if !matches!(form, Some(Surface::ImplicitUnit(_))) {
                    self.text(" -> ");
                    self.return_resource(id);
                    self.expr(*ty);
                }
                self.text(";");
            }
            Axiom(h, ty) => { self.header("axiom ", h); self.annotation(Some(*ty)); self.text(";"); }
            Inductive(h, ty, ctors) => {
                self.header("inductive ", h);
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

    fn return_resource(&mut self, id: DeclId) {
        if let Some(&res) = self.notes.return_resources.get(&id) {
            match res {
                ResourceReturn::Split(parent) => { self.text("split("); self.name(parent); self.text(") "); }
                ResourceReturn::Pin(target) => { self.text("pin("); self.name(target); self.text(") "); }
                ResourceReturn::Forward(param) => { self.text("forward("); self.name(param); self.text(") "); }
            }
        }
    }

    fn fields(&mut self, fs: &[Node<Field>], sep: &str) {
        self.text(" ");
        self.braces(|p| for f in fs {
            p.line();
            if p.notes.prop_fields.contains(&f.kind.name.span.start) { p.text("prop "); }
            p.name(f.kind.name);
            if let Some(&op) = p.notes.aliases.get(&f.kind.name.span.start) { p.text(" as "); p.name(op); }
            if p.notes.signatures.contains(&f.kind.name.span.start) && let Expr::Call(_, args) = &p.ast[f.kind.value].kind
                && let Expr::Lambda(params, ty) = &p.ast[args[0].kind.value].kind {
                p.params(params, false); p.annotation(Some(*ty));
            } else { p.text(sep); p.expr(f.kind.value); }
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
                self.name(name); self.annotation(ty); self.text(" := "); self.expr(value);
            }
            Assign(x, y) => {
                self.expr(x); self.text(" ");
                if let Some(Surface::CompoundAssign(_, op)) = self.notes.statements.get(&id) { self.name(*op); }
                self.text("= "); self.expr(y);
            }
            Eval(x) => self.expr(x),
            Return(x) => {
                self.text("return");
                if let Some(x) = x { self.text(" "); self.expr(x); }
            }
            While(x, body) => {
                self.text("while "); self.expr(x);
                if let Some(&e) = self.notes.loops.get(&id) { self.text(" decreases "); self.expr(e); }
                self.text(" "); self.expr(body); return;
            }
            For { iter, capture, body } => {
                self.text("for ");
                if self.ast[capture.kind] == "_" { self.text("_ in "); self.expr(iter); }
                else { self.expr(iter); self.capture(capture); }
                self.text(" "); self.expr(body); return;
            }
            Defer(inner) => {
                self.text("defer ");
                self.stmt(inner);
                return;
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
                Hole(None) if matches!(self.notes.extra.get(&id), Some(Surface::QuestionHole(_))) => self.text("?"),
                Hole(None) => self.text("_"),
                Hole(Some(n)) => { self.text("?"); self.name(*n); }
                InferredSort => self.text("Sort(_)"),
                Ranged(_) | Within(_) => self.text("_"),
                Known(_) => self.text("_"),
                Sort(None) => self.text("Sort"),
                Sort(Some(x)) => todo.extend([S("Sort("), E(*x), S(")")]),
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
                        Surface::BorrowMut(_) => {
                            let steady = matches!(self.notes.param_resources.get(&id), Some(ResourceParam::Steady));
                            todo.extend([S(if steady { "&mut steady " } else { "&mut " }), first]);
                        }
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

