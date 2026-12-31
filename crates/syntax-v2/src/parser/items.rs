use super::*;

impl<'s, const ANGLES: bool> Parser<'s, ANGLES> {
    pub(super) fn declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        self.lifts.clear();
        self.goals.clear();
        self.block_goals = 0;
        let id = self.any_declaration(imports)?;
        // Every body takes the actions inside it, so these have none.
        match self.lifts.first() {
            Some(lift) => error_at(Token { span: self.ast[lift.value].span, kind: LeftArrow },
                "a block, arm or lambda around this action"),
            None => Ok(id),
        }
    }

    pub(super) fn any_declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        let around = self.diamonds.len();
        (self.impls, self.takes_impl) = (Impls::Nowhere, false);
        let result = self.one_declaration(imports);
        self.diamonds.truncate(around);
        result
    }

    pub(super) fn one_declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        let start = self.start();
        let export = self.keyword("export");
        let public = export;
        let registers = |p: &Self| p.word() == "register";
        let mut register = !export && registers(self);
        let modifier = (!register && !export && self.is_modifier()).then(|| self.symbol());
        register |= modifier.is_some_and(|m| self.ast[m.kind] == "priv") && registers(self);
        let mut instance = !export && self.eat(Inst);
        if instance && !matches!(self.kind(), Fn | Theorem | Axiom) {
            return self.error("instance function, theorem or axiom");
        }
        let prop = !register && !export && !instance
            && modifier.is_none_or(|m| self.ast[m.kind] == "priv")
            && self.kind() == Ident && self.word() == "prop";
        if prop {
            self.bump();
            if !matches!(self.kind(), Inductive | Struct) {
                return self.error("`inductive` or `struct` after `prop`");
            }
        }
        let linear = !register && !export && !instance && !prop
            && modifier.is_none_or(|m| self.ast[m.kind] == "priv")
            && self.kind() == Ident && self.word() == "linear";
        if linear {
            self.bump();
            if !matches!(self.kind(), Inductive | Struct) {
                return self.error("`inductive` or `struct` after `linear`");
            }
        }
        let opaque = !register && !export && !instance && !prop && !linear
            && modifier.is_none_or(|m| self.ast[m.kind] == "priv")
            && self.kind() == Ident && self.word() == "opaque";
        if opaque {
            self.bump();
            if self.kind() != Fn {
                return self.error("`fn` after `opaque`");
            }
        }
        let id = DeclId(self.ast.decls.len() as u32);
        if let Some(m) = modifier {
            let valid = match self.ast[m.kind] {
                "spec" => !instance && (self.kind() == Fn || self.word() == "def"),
                "interface" => !instance && self.kind() == Fn,
                "rule" => !instance && self.kind() == Theorem,
                "test" => !instance && self.kind() == Theorem,
                "priv" => register || matches!(self.kind(), Fn | Struct | Inductive | Coinductive | Theorem | Axiom)
                    || matches!(self.word(), "record" | "class" | "def" | "instance" | "designation" | "extern"),
                _ => false,
            };
            if !valid { return self.error("declaration after modifier"); }
            self.ast.syntax.push(Surface::Modifier(id, m));
        }
        if prop { self.ast.syntax.push(Surface::Prop(id)); }
        if linear { self.ast.syntax.push(Surface::Linear(id)); }
        if opaque { self.ast.syntax.push(Surface::OpaqueFn(id)); }
        let item = match self.kind() {
            Import | Ident if imports && (export || (!public && self.kind() == Import)) => {
                self.import(id)?
            }
            _ if export => return self.error("exported import"),
            Namespace | Ident if self.kind() == Namespace || self.word() == "section" => {
                let section = self.kind() == Ident;
                let mut names = if section { vec![self.symbol()] } else {
                    self.bump();
                    let mut names = Vec::with_capacity(1);
                    loop {
                        if self.word() == "section" { return self.error("another name for a namespace"); }
                        names.push(self.name()?);
                        if !self.eat(Scope) { break }
                    }
                    names
                };
                // `namespace Bound<K: Ring>(x: K) { … }` is a section around it.
                let params = self.params(true)?;
                self.need(LBrace, "{")?;
                if self.namespaces + names.len() > 64 { return self.error("shallower namespace"); }
                self.namespaces += names.len();
                let mut members = self.items(true);
                self.namespaces -= names.len();
                // Keep recovered children scoped even if EOF closes the namespace.
                if let Err(e) = self.need(RBrace, "}") { self.ast.errors.push(e); }
                let first = names.remove(0);
                if names.is_empty() {
                    if section || !params.is_empty() {
                        self.ast.syntax.push(Surface::Section(DeclId(self.ast.decls.len() as u32), params));
                    }
                } else {
                    let mut params = Some(params);
                    for name in names.into_iter().rev() {
                        let id = DeclId(self.ast.decls.len() as u32);
                        if let Some(params) = params.take() && !params.is_empty() {
                            self.ast.syntax.push(Surface::Section(id, params));
                        }
                        self.ast.decls.push(self.node(name.span.start, Decl { public: false, instance: false, item: Item::Namespace(name, members) }));
                        members = vec![id];
                    }
                }
                Item::Namespace(first, members)
            }
            Mutual => {
                self.bump();
                self.need(LBrace, "{")?;
                let mut members = Vec::new();
                while self.kind() == Inductive
                    || self.kind() == Ident && matches!(self.word(), "prop" | "linear") && self.ast[TokId(self.pos.0 + 1)].kind == Inductive
                {
                    members.push(self.declaration(false)?);
                }
                if members.is_empty() { return self.error("inductive declaration"); }
                self.need(RBrace, "}")?;
                Item::Mutual(members)
            }
            Ident if self.word() == "instance" => {
                instance = true;
                self.instance_item(id)?
            }
            Ident if register => {
                self.bump();
                let table = self.name()?;
                let target = self.path()?;
                self.need(Semi, ";")?;
                Item::Register(table, target)
            }
            Ident if self.word() == "designation" => self.designation()?,
            Ident if self.word() == "extern" => {
                self.bump();
                if self.kind() == Str {
                    return self.error("ABI identifier (write `extern C fn`, not `extern \"C\" fn`)");
                }
                let abi = self.name()?;
                self.need(Fn, "`fn` after `extern <abi>`")?;
                let first = self.contextual_name()?;
                let name = self.qualify(first)?;
                let symbol = if self.keyword("as") {
                    if self.kind() != Str {
                        return self.error("a string literal symbol name after `as`, e.g. `as \"c_name\"`");
                    }
                    Some(self.symbol())
                } else {
                    None
                };
                let universes = if self.eat(Dot) {
                    self.need(LBracket, "[")?;
                    if self.kind() == RBracket { return self.error("universe name"); }
                    self.list(RBracket, Self::name)?
                } else { Vec::new() };
                self.takes_impl = true;
                let params = self.params(true)?;
                let before = |n: u32| self.pos.0.checked_sub(n).map(|i| self.ast[TokId(i)].kind);
                if (before(2), before(1)) == (Some(LParen), Some(RParen)) { self.ast.syntax.push(Surface::Brackets(name)); }
                let header = Header { name, universes, params };
                let ty = if self.eat(Arrow) {
                    if let Some(res) = self.return_resource()? {
                        self.ast.syntax.push(Surface::ReturnResource(id, res));
                    }
                    self.impls = Impls::Result;
                    let ty = self.nested(|p| p.pratt(Context::Signature))?;
                    self.impls = Impls::Nowhere;
                    self.need(Semi, ";")?;
                    ty
                } else if self.eat(Semi) {
                    self.ast.syntax.push(Surface::ImplicitUnit(id));
                    self.head(name.span, "Unit")
                } else {
                    return self.error("`->` or `;` after `extern` function parameters");
                };
                self.ast.syntax.push(Surface::ExternFn(id, abi, symbol));
                Item::Axiom(header, ty)
            }
            k if matches!(k, Fn | Theorem | Axiom | Inductive | Coinductive | Struct)
                || matches!(self.word(), "class" | "def" | "record") => {
                let class = self.word() == "class";
                let record = self.word() == "record";
                let head = self.bump().kind;
                let first = if modifier.is_some() || matches!(head, Ident | Fn) {
                    self.contextual_name()?
                } else { self.name()? };
                let name = self.qualify(first)?;
                // `fn pow as ^(x: K, n: Nat)` is what `x ^ n` means.
                if head == Fn && self.keyword("as") {
                    let op = self.operator_name()?;
                    self.ast.syntax.push(Surface::Alias(name, op));
                }
                // `struct Rat as ℚ { … }`, a second way to write the type.
                if matches!(head, Struct | Inductive) && self.keyword("as") {
                    let sign = self.name()?;
                    self.ast.syntax.push(Surface::Alias(name, sign));
                }
                let universes = if self.eat(Dot) {
                    self.need(LBracket, "[")?;
                    if self.kind() == RBracket { return self.error("universe name"); }
                    self.list(RBracket, Self::name)?
                } else { Vec::new() };
                self.takes_impl = matches!(head, Fn | Theorem | Axiom);
                let params = self.params(true)?;
                let before = |n: u32| self.pos.0.checked_sub(n).map(|i| self.ast[TokId(i)].kind);
                if (before(2), before(1)) == (Some(LParen), Some(RParen)) { self.ast.syntax.push(Surface::Brackets(name)); }
                let header = Header { name, universes, params };
                if class || record && self.word() == "extends" {
                    let mut parents = Vec::new();
                    if self.keyword("extends") {
                        loop {
                            let parent = self.nested(|p| p.pratt(Context::Fields))?;
                            let tag = if self.keyword("as") { Some(self.name()?) } else { None };
                            parents.push((parent, tag));
                            if !self.eat(Comma) { break; }
                        }
                    }
                    self.ast.syntax.push(if class { Surface::Class(id, parents) }
                        else { Surface::Extends(id, parents) });
                    self.item(Struct, header)?
                } else if record {
                    self.ast.syntax.push(Surface::Record(id));
                    self.item(Struct, header)?
                } else if head == Ident {
                    self.need(Colon, ": and type in `def`")?;
                    self.ast.syntax.push(Surface::Definition(id));
                    let ty = self.nested(|p| p.pratt(Context::Binding))?;
                    if !self.eat(Assign) { self.need(Define, "= or :=")?; }
                    let value = self.expr()?;
                    self.need(Semi, ";")?;
                    Item::Fn(header, ty, value)
                } else if head == Fn && self.kind() == LBrace && modifier.is_none() {
                    self.ast.syntax.push(Surface::ImplicitUnit(id));
                    let ty = self.head(header.name.span, "Unit");
                    Item::Fn(header, ty, self.block()?)
                } else { self.item(head, header)? }
            }
            Ident if self.keyword("generate") => {
                if self.kind() != Ident || self.ast[TokId(self.pos.0+1)].kind != LParen {
                    return self.error("generator call");
                }
                let call = self.expr()?;
                let Expr::Call(f, args) = &self.ast[call].kind else { return self.error("generator call"); };
                let Expr::Path(path) = &self.ast[*f].kind else { return self.error("generator name"); };
                let name = path[0];
                let ty = if let [arg] = args.as_slice() && arg.kind.name.is_none() {
                    let target = arg.kind.value;
                    self.ast.syntax.push(Surface::Generate(id));
                    target
                } else {
                    self.ast.syntax.push(Surface::GeneratorCall(id));
                    call
                };
                self.need(Semi, ";")?;
                Item::Axiom(Header { name, universes: vec![], params: vec![] }, ty)
            }
            _ => return self.error("declaration"),
        };
        let id = DeclId(self.ast.decls.len() as u32);
        self.ast.decls.push(self.node(start, Decl { public, instance, item }));
        Ok(id)
    }

    // What a theorem says. Statements can lead up to the claim, as in
    // `greet(&mut app, name); app.log == …`. They are the block
    // `{ greet(&mut app, name); app.log == … }`, and only that form has
    // assignments, since `=` starts a proof here.
    pub(super) fn claim(&mut self) -> Parsed<ExprId> {
        let (open, mut stmts) = (self.start(), vec![]);
        loop {
            let start = self.start();
            let stmt = if matches!(self.kind(), Let | Var) {
                let var = self.bump().kind == Var || self.eat(Mut);
                let name = if self.kind() == Hole { self.symbol() } else { self.name()? };
                let ty = if self.eat(Colon) { Some(self.nested(|p| p.pratt(Context::Binding))?) } else { None };
                if !self.eat(Define) { self.need(Assign, "`:=` or `=`")?; }
                let value = self.type_expr()?;
                self.need(Semi, ";")?;
                Stmt::Bind { binding: if var { Binding::Var } else { Binding::Let }, name, ty, value }
            } else {
                let x = self.nested(|p| p.pratt(Context::Goal))?;
                if !self.eat(Semi) {
                    return Ok(if stmts.is_empty() { x } else { self.push(open, Expr::Block(stmts, Some(x))) })
                }
                if matches!(self.kind(), Eof | Theorem | Fn | Axiom | RBrace) { return self.error("a proof in place of `;`, or a claim after it") }
                Stmt::Eval(x)
            };
            self.ast.stmts.push(self.node(start, stmt));
            stmts.push(StmtId(self.ast.stmts.len() as u32 - 1));
        }
    }

    pub(super) fn decreases(&mut self) -> Parsed<()> {
        if self.keyword("decreases") {
            let value = self.expr()?;
            self.ast.syntax.push(Surface::Decreases(DeclId(self.ast.decls.len() as u32), value));
        }
        Ok(())
    }

    pub(super) fn item(&mut self, head: Kind, header: Header) -> Parsed<Item> {
        Ok(match head {
            Fn => {
                self.need(Arrow, "->")?;
                if let Some(res) = self.return_resource()? {
                    self.ast.syntax.push(Surface::ReturnResource(DeclId(self.ast.decls.len() as u32), res));
                }
                self.impls = Impls::Result;
                let ty = self.nested(|p| p.pratt(Context::Signature))?;
                self.impls = Impls::Nowhere;
                self.decreases()?;
                Item::Fn(header, ty, self.block()?)
            }
            Axiom | Theorem => {
                self.need(Colon, ":")?;
                let ty = if head == Theorem { self.claim()? }
                    else { self.type_expr()? };
                if head == Axiom {
                    self.need(Semi, ";")?;
                    Item::Axiom(header, ty)
                } else {
                    self.decreases()?;
                    if matches!(self.kind(), Assign | Define) {
                        return self.error("`{ proof }` for a theorem body (legacy `= proof;` / `:= proof;` syntax was removed)");
                    }
                    let body = self.block()?;
                    Item::Theorem(header, ty, body)
                }
            }
            Inductive => {
                let sort = self.field_sort()?;
                self.need(LBrace, "{")?;
                let mut ctors = Vec::new();
                while !self.eat(RBrace) {
                    let start = self.start();
                    let name = self.name()?;
                    let params = if self.kind() == LParen && !self.binder_start(1)
                        && matches!(self.ast[TokId(self.pos.0+1)].kind, Ident | Sort) {
                        self.bump();
                        self.list(RParen, |p| {
                            let at = p.start();
                            let ty = p.type_expr()?;
                            let name = p.intern_name(p.ast[ty].span, "_");
                            Ok(p.node(at, Param { generic: false, braced: false, mode: Mode::Explicit, name, ty }))
                        })?
                    } else { self.params(false)? };
                    let result = self.annotation()?;
                    ctors.push(self.node(start, Ctor { name, params, result }));
                    self.separator();
                }
                Item::Inductive(header, sort, ctors)
            }
            Struct => Item::Struct(header, self.field_sort()?, self.fields(Colon)?),
            Coinductive => Item::Coinductive(header, self.field_sort()?, self.fields(Colon)?),
            _ => unreachable!(),
        })
    }

    // In a declaration sort, `T { x: ... }` introduces members.
    pub(super) fn field_sort(&mut self) -> Parsed<Option<ExprId>> {
        if self.eat(Colon) { self.nested(|p| p.pratt(Context::Fields)).map(Some) }
        else { Ok(None) }
    }

    pub(super) fn separator(&mut self) {
        if !self.eat(Comma) { self.eat(Semi); }
    }

    pub(super) fn fields(&mut self, sep: Kind) -> Parsed<Vec<Node<Field>>> {
        self.need(LBrace, "{")?;
        let mut fields = Vec::new();
        while !self.eat(RBrace) {
            let start = self.start();
            let prop = sep == Colon && self.kind() == Ident && self.word() == "prop"
                && self.ast.tokens.get(self.pos.0 as usize + 1)
                    .is_some_and(|t| matches!(t.kind, Ident | Var | Const | Implicit | By) && &self.source[t.span] != "as");
            if prop { self.bump(); }
            let name = if matches!(self.kind(), Var | Const | Implicit | By) { self.symbol() } else { self.name()? };
            if prop { self.ast.syntax.push(Surface::PropField(name)); }
            if sep == Colon && self.keyword("as") {
                let op = if self.kind() == Nat { self.symbol() } else { self.operator_name()? };
                self.ast.syntax.push(Surface::Alias(name, op));
            }
            // `inv as ⁻¹(x: A, h: x < 0 ∨ 0 < x := by positivity): A`
            if sep == Colon && self.kind() == LParen {
                let at = self.start();
                let params = self.params(true)?;
                self.need(Colon, ": and the type that this gives")?;
                let ty = self.type_expr()?;
                let body = self.push(at, Expr::Lambda(params, ty));
                let head = self.head(name.span, "Pi");
                let value = self.call(at, head, &[body]);
                self.ast.syntax.push(Surface::Signature(name));
                fields.push(self.node(start, Field { name, value }));
                self.separator();
                continue
            }
            self.need(sep, match sep { Colon => ":", Define => ":=", _ => "=>" })?;
            if sep == Colon { self.leading = Some(self.pos); }
            let value = if sep == Colon { self.type_expr()? } else { self.expr()? };
            if sep == Colon && self.eat(Define) {
                let default = self.expr()?;
                self.ast.defaults.push((value, default));
            }
            fields.push(self.node(start, Field { name, value }));
            self.separator();
        }
        Ok(fields)
    }
}

