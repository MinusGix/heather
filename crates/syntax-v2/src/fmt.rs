use super::*;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
struct Annotations<'a> {
    extra: HashMap<ExprId, &'a Surface>,
    statements: HashMap<StmtId, &'a Surface>,
    loops: HashMap<StmtId, ExprId>,
    varies: HashMap<DeclId, Name>,
    forms: HashMap<DeclId, &'a Surface>,
    modifiers: HashMap<DeclId, Name>,
    decreases: HashMap<DeclId, ExprId>,
    bindings: HashSet<ExprId>,
    equations: HashMap<ExprId, Name>,
    calculations: HashSet<ExprId>,
    worlds: HashSet<ExprId>,
    qualifiers: HashMap<u32, &'a Path>,
    aliases: HashMap<u32, Name>,
    outputs: HashSet<u32>,
    specs: HashSet<u32>,
}

impl<'a> From<&'a [Surface]> for Annotations<'a> {
    fn from(entries: &'a [Surface]) -> Self {
        use Surface::*;
        let mut a = Self::default();
        for entry in entries {
            match *entry {
                Modifier(id, name) => { a.modifiers.insert(id, name); }
                Decreases(id, e) => { a.decreases.insert(id, e); }
                EquationMatch(id, n) => { a.equations.insert(id, n); }
                Within(id) => { a.worlds.insert(id); }
                Qualifier(n, ref path) => { a.qualifiers.insert(n.span.start, path); }
                Calculation(id) => { a.calculations.insert(id); }
                BindingMatch(id) => { a.bindings.insert(id); }
                Alias(n, op) => { a.aliases.insert(n.span.start, op); }
                Output(n) => { a.outputs.insert(n.span.start); }
                SpecField(n) => { a.specs.insert(n.span.start); }
                Require(id, _) | Invert(id, _) | RecordBind(id, _) => { a.statements.insert(id, entry); }
                Character(_) => {} // Literal symbols include their quotes.
                DotHole(id) | BorrowMut(id) | PrefixCapture(id) | WithinFor(id, _, _) | Obligations(id, _) | Decreasing(id, _) | Induction(id) |
                Index(id) | Splice(id, _) | Range(id, _) => { a.extra.insert(id, entry); }
                Varies(id, n) => { a.varies.insert(id, n); }
                LoopMeasure(id, e) => { a.loops.insert(id, e); }
                ImplicitUnit(id) | DataRepr(id) | Record(id) | Codata(id) | Generate(id) |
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
    defaults: std::collections::HashMap<ExprId, ExprId>,
    out: String,
    indent: usize,
}

impl Printer<'_> {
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
        self.text(if lambda { "|" } else { "(" });
        for (i,n) in params.iter().enumerate() {
            if i != 0 { self.text(", "); }
            if i == 0 || params[i-1].kind.ty != n.kind.ty {
                self.text(match n.kind.mode {
                    Mode::Explicit => "", Mode::Implicit if n.kind.braced => "{",
                    Mode::Implicit => "implicit ", Mode::Inst => "inst ", Mode::Mut => "mut ",
                });
            }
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
        self.text(if lambda { "| " } else { ")" });
    }

    fn header(&mut self, keyword: &str, h: &Header) {
        self.text(keyword);
        self.name(h.name);
        if !h.universes.is_empty() {
            self.text(".[");
            self.list(&h.universes, ", ", |p, &n| p.name(n));
            self.text("]");
        }
        self.parameters(&h.params);
    }

    fn parameters(&mut self, params: &[Node<Param>]) {
        let n = params.partition_point(|p| p.kind.generic);
        if n > 0 {
            self.text("<");
            self.list(&params[..n], ", ", |p, a| {
                if p.notes.outputs.contains(&a.kind.name.span.start) { p.text("out "); }
                p.name(a.kind.name);
                if !matches!(p.ast[a.kind.ty].kind, Expr::InferredSort) {
                    p.annotation(Some(a.kind.ty));
                }
            });
            self.text(">");
        }
        self.params(&params[n..], false);
    }

    fn decl(&mut self, id: DeclId) {
        use Item::*;
        let d = &self.ast[id].kind;
        let form = self.notes.forms.get(&id).copied();
        if d.public { self.text(if matches!(d.item, Import(_)) { "export " } else { "pub " }); }
        if let Some(&name) = self.notes.modifiers.get(&id) { self.name(name); self.text(" "); }
        if d.instance && !matches!(form, Some(Surface::Instance(_))) { self.text("inst "); }
        match &d.item {
            Import(path) => {
                self.text("import "); self.path(path);
                if let Ok(i) = self.ast.selections.binary_search_by_key(&id.0, |(key, _)| key.0) {
                    let names = &self.ast.selections[i].1;
                    self.text("::{");
                    self.list(names, ", ", |p, &n| p.name(n));
                    self.text("}");
                }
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
                self.text("instance"); self.parameters(&h.params);
                self.text(" "); self.expr(*ty); self.text(" ");
                let Expr::Call(_, args) = &self.ast[*body].kind else { unreachable!() };
                self.braces(|p| for a in args {
                    p.line(); p.name(a.kind.name.unwrap()); p.text(" := ");
                    p.expr(a.kind.value); p.text(",");
                });
            }
            Fn(h, ty, body) if let Some(Surface::Designation(_, fixity)) = form => {
                self.text("designation"); self.parameters(&h.params);
                if let Some(n) = fixity { self.text(" "); self.name(*n); }
                self.text(" "); self.name(h.name);
                self.text(" at "); self.expr(*ty); self.text(" := "); self.expr(*body);
            }
            Fn(h, ty, body) if matches!(form, Some(Surface::Definition(_))) => {
                self.header("def ", h); self.annotation(Some(*ty));
                self.text(" = "); self.expr(*body); self.text(";");
            }
            Fn(h, ty, body) => {
                self.header("fn ", h);
                if !matches!(form, Some(Surface::ImplicitUnit(_))) { self.text(" -> "); self.expr(*ty); }
                self.measure(id);
                self.text(" "); self.expr(*body);
            }
            Theorem(h, ty, proof) => {
                self.header("theorem ", h); self.annotation(Some(*ty)); self.measure(id);
                if matches!(self.ast[*proof].kind, Expr::Block(..))
                    && self.ascription(*proof).is_none()
                {
                    self.text(" "); self.expr(*proof);
                } else {
                    // A calculation's opening brace can look like the proof
                    // block following an equality in the goal.
                    self.text(if self.notes.calculations.contains(proof) { " := " } else { " = " });
                    self.expr(*proof); self.text(";");
                }
            }
            Axiom(h, ty) if matches!(form, Some(Surface::Generate(_))) => {
                self.header("generate ", h); self.text("("); self.expr(*ty); self.text(");");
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
                if let Some(Surface::Class(_, parents)) = form {
                    self.header("class ", h);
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
                if let Some(Surface::Section(_, params)) = form {
                    self.text("section"); self.parameters(params);
                } else { self.text("namespace "); self.name(*name); }
                self.text(" ");
                self.braces(|p| for &id in ids { p.line(); p.decl(id); });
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

    fn fields(&mut self, fs: &[Node<Field>], sep: &str) {
        self.text(" ");
        self.braces(|p| for f in fs {
            p.line();
            if p.notes.specs.contains(&f.kind.name.span.start) { p.text("spec "); }
            p.name(f.kind.name); p.text(sep); p.expr(f.kind.value);
            if let Some(&e) = p.defaults.get(&f.kind.value) { p.text(" := "); p.expr(e); }
            p.text(",");
        });
    }

    fn pattern(&mut self, id: PatId) {
        use Pattern::*;
        let args = match &self.ast[id].kind {
            Wild => { self.text("_"); return; }
            Nat(s) => { self.text(self.ast[*s]); return; }
            Path(path, args) => { self.path(path); args.as_ref() }
            Tuple(xs) => Some(xs),
        };
        if let Some(xs) = args {
            self.text("("); self.list(xs, ", ", |p, &x| p.pattern(x)); self.text(")");
        }
    }

    fn capture(&mut self, n: Name) { self.text(" |"); self.name(n); self.text("|"); }

    fn stmt(&mut self, id: StmtId) {
        use Stmt::*;
        match self.ast[id].kind {
            Bind { binding, name, ty, value } => {
                self.text(match binding {
                    Binding::Let => "let ", Binding::Var => "var ", Binding::Const => "const ",
                });
                self.name(name); self.annotation(ty); self.text(" := "); self.expr(value);
            }
            Assign(x, y) => { self.expr(x); self.text(" = "); self.expr(y); }
            Eval(x) => match self.notes.statements.get(&id) {
                Some(Surface::Require(_, n)) => {
                    self.text("require "); self.name(*n); self.text(": "); self.expr(x);
                }
                Some(Surface::Invert(_, names)) => {
                    self.text("invert "); self.expr(x);
                    if !names.is_empty() {
                        self.text(" as "); self.list(names, ", ", |p, &n| p.name(n));
                    }
                }
                Some(Surface::RecordBind(_, fields)) => {
                    self.text("let { ");
                    self.list(fields, ", ", |p, &(f, n)| { p.name(f); p.text(" := "); p.name(n); });
                    self.text(" } := "); self.expr(x);
                }
                _ => self.expr(x),
            },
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
                self.text("for "); self.expr(iter); self.capture(capture);
                self.text(" "); self.expr(body); return;
            }
        }
        self.text(";");
    }

    // The parser reserves the colon name for the scoped let in (e : T).
    fn ascription(&self, id: ExprId) -> Option<(ExprId, ExprId)> {
        let Expr::Block(stmts, Some(_)) = &self.ast[id].kind else { return None };
        let [stmt] = stmts.as_slice() else { return None };
        let Stmt::Bind { name, ty: Some(ty), value, .. } = self.ast[*stmt].kind else { return None };
        (self.ast[name.kind] == ":").then_some((value, ty))
    }

    // Group nodes already record every precedence override. Mirror the parser's
    // explicit stack for unbounded Pratt chains, recursing only on guarded forms.
    fn expr(&mut self, id: ExprId) {
        use Expr::*;
        enum Part<'a> { E(ExprId), S(&'a str) }
        use Part::*;
        let mut todo = vec![E(id)];
        while let Some(part) = todo.pop() {
            let id = match part { E(x) => x, S(s) => { self.text(s); continue; } };
            let mark = todo.len();
            match &self.ast[id].kind {
                Path(path) => self.path(path),
                Nat(s) | Str(s) => self.text(self.ast[*s]),
                Hole(None) if matches!(self.notes.extra.get(&id), Some(Surface::DotHole(_))) => self.text("·"),
                Hole(None) => self.text("_"),
                Hole(Some(n)) => { self.text("?"); self.name(*n); }
                InferredSort => self.text("Sort(_)"),
                Sort(None) => self.text("Sort"),
                Sort(Some(x)) => todo.extend([S("Sort("), E(*x), S(")")]),
                Group(x) if let Some(Surface::Decreasing(_, name)) = self.notes.extra.get(&id) => {
                    todo.extend([E(*x), S(" decreasing "), S(self.ast[name.kind])]);
                }
                Group(x) => todo.extend([S("("), E(*x), S(")")]),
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
                Binary(op, l, r) => todo.extend([E(*l), S(operator(*op)), E(*r)]),
                Project(x, n) => todo.extend([E(*x), S("."), S(self.ast[n.kind])]),
                Try(x) => todo.extend([E(*x), S("?")]),
                // Only desugared ∃ shares the domain ID with its lambda.
                // Visiting both edges would double output at every nesting level.
                Call(f, args) if let [arg] = args.as_slice()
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
                Call(_, args) if let Some(form) = self.notes.extra.get(&id) => {
                    let first = E(args[0].kind.value);
                    match form {
                        Surface::BorrowMut(_) => todo.extend([S("&mut "), first]),
                        Surface::WithinFor(_, name, ty) => {
                            todo.extend([S("within "), first, S(" for "), S(self.ast[name.kind]),
                                S(": "), E(*ty), S(" "), E(args[1].kind.value)]);
                        }
                        Surface::Splice(_, true) => todo.extend([S("${"), first, S("}")]),
                        Surface::Splice(_, false) => todo.extend([S("$"), first]),
                        Surface::Index(_) => todo.extend([first, S("["), E(args[1].kind.value), S("]")]),
                        Surface::Range(_, op) => {
                            let Lambda(params, body) = &self.ast[args[2].kind.value].kind else { unreachable!() };
                            self.name(*op); self.text(" "); self.name(params[0].kind.name);
                            todo.extend([S(" < "), E(args[1].kind.value), S(", "), E(*body)]);
                        }
                        _ => unreachable!(),
                    }
                }
                Call(_, args) if self.notes.worlds.contains(&id) => {
                    todo.extend([S("within "), E(args[0].kind.value), S(" "), E(args[1].kind.value)]);
                }
                Call(f, args) if let Path(path) = &self.ast[*f].kind
                    && let [op] = path.as_slice()
                    && matches!(self.ast[op.kind], "∙" | "⊓" | "⊔" | "⁻¹" | "<-" | "<<" | ">>" | "|" | "&" | "⊕" | "^") =>
                {
                    let op = self.ast[op.kind];
                    let x = E(args[0].kind.value);
                    match op {
                        "<-" => todo.extend([S("<- "), x]),
                        "⁻¹" => todo.extend([x, S(op)]),
                        _ => todo.extend([x, S(" "), S(op), S(" "), E(args[1].kind.value)]),
                    }
                }
                Call(_, args) if self.notes.calculations.contains(&id) => {
                    self.text("calc ");
                    self.braces(|p| {
                        p.line(); p.expr(args[0].kind.value);
                        for step in args[1..].as_chunks::<2>().0 {
                            p.line(); p.name(step[0].kind.name.unwrap()); p.text(" ");
                            p.expr(step[0].kind.value); p.text(" := ");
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
                    if self.notes.bindings.contains(&id) { self.text("<- "); }
                    let equation = self.notes.equations.get(&id).copied();
                    if let Some(n) = equation { self.name(n); } else { self.expr(*x); }
                    if !names.is_empty() {
                        self.text(" generalizing (");
                        self.list(names, ", ", |p, &n| p.name(n)); self.text(")");
                    }
                    if let (Some(_), Some(m)) = (equation, motive) {
                        self.text(": "); self.expr(*x); self.text(" as "); self.expr(*m);
                    } else { self.annotation(*motive); }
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
                Block(stmts, tail) => self.braces(|p| {
                    for &s in stmts { p.line(); p.stmt(s); }
                    if let Some(x) = tail { p.line(); p.expr(*x); }
                    if let Some(Surface::Obligations(_, entries)) = p.notes.extra.get(&id) {
                        for &(decreasing, name, value) in entries {
                            p.line(); p.text(if decreasing { "on decreasing " } else { "on ?" });
                            p.name(name); p.text(" := "); p.expr(value); p.text(";");
                        }
                    }
                }),
            }
            todo[mark..].reverse();
        }
    }
}

fn operator(op: Binary) -> &'static str {
    use Binary::*;
    match op {
        Arrow => " -> ", Iff => " ↔ ", Or => " || ", And => " && ",
        Eq => " == ", Ne => " != ", Lt => " < ", Le => " <= ", Gt => " > ", Ge => " >= ",
        Add => " + ", Sub => " - ", Mul => " * ", Div => " / ", Rem => " % ",
    }
}
