use super::*;

impl<'s, const ANGLES: bool> Parser<'s, ANGLES> {
    pub(super) fn param_list(&mut self, close: Kind, header: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        if header { return self.param_group(close, header, params) }
        self.without_impl(|p| p.param_group(close, header, params))
    }

    pub(super) fn param_group(&mut self, close: Kind, header: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        while !self.eat(close) {
            let start = self.start();
            let braced = self.eat(LBrace);
            let mode = if braced || close == RBrace || self.eat(Implicit) { Mode::Implicit }
                else if self.kind() == Inst && matches!(self.ast[TokId(self.pos.0+1)].kind, Ident | Inst | Var | Const | Hole) {
                    self.bump();
                    Mode::Inst
                }
                else if self.eat(Mut) { Mode::Mut }
                else { Mode::Explicit };
            let binder = |p: &mut Self| {
                if matches!(p.kind(), Hole | By) || matches!(p.kind(), Fn | Theorem | Pub)
                    && matches!(p.ast[TokId(p.pos.0+1)].kind, Colon | Comma) { Ok(p.symbol()) } else { p.name() }
            };
            let mut first = binder(self)?;
            if header && mode == Mode::Explicit && self.ast[first.kind] == "self"
                && self.kind() == Ident && self.word() != "as" {
                first = self.symbol();
                self.ast.syntax.push(Surface::Receiver(first));
            }
            if header && self.keyword("as") {
                let op = self.operator_name()?;
                self.ast.syntax.push(Surface::Alias(first, op));
                if self.ast[op.kind] == DIAMOND { self.diamonds.push(first.kind); }
            }
            let mut rest = Vec::new();
            while self.eat(Comma) { rest.push(binder(self)?); }
            let grouped = !rest.is_empty();
            let names = std::iter::once(first).chain(rest);
            self.need(Colon, "shared parameter type after `:`")?;
            let param_res = if header { self.param_resource()? } else { None };
            let ty = self.type_expr()?;
            if let Some(res) = param_res {
                self.ast.syntax.push(Surface::ParamResource(ty, res));
            }
            if self.kind() == Define {
                if !header || mode != Mode::Explicit || grouped {
                    return self.error("default only on a single explicit declaration parameter");
                }
                self.bump();
                let value = self.without_impl(Self::expr)?;
                self.ast.defaults.push((ty, value));
            }
            if braced { self.need(RBrace, "}")?; }
            for name in names {
                params.push(self.node(start, Param { generic:false, braced: braced || close == RBrace, mode, name, ty }));
            }
            if self.eat(close) { break; }
            self.need(Comma, "comma or closing delimiter")?;
        }
        Ok(())
    }

    pub(super) fn starts_type_at(&self, at: TokId) -> bool {
        let Some(tok) = self.ast.tokens.get(at.0 as usize) else { return false };
        match tok.kind {
            Ident => !matches!(
                &self.source[tok.span],
                "decreases" | "decreasing" | "where" | "requires" | "in" | "as" | "with" | "else"
            ),
            Sort | LBracket | Exists => true,
            Invalid => &self.source[tok.span] == "&",
            LParen => at.0 > 0 && self.ast[TokId(at.0 - 1)].span.end < tok.span.start,
            _ => false,
        }
    }

    pub(super) fn param_resource(&mut self) -> Parsed<Option<ResourceParam>> {
        if self.kind() != Ident { return Ok(None); }
        let p = self.pos.0;
        match self.word() {
            "merge"
                if self.ast.tokens.get(p as usize + 1).is_some_and(|t| t.kind == LParen)
                    && self.ast.tokens.get(p as usize + 2).is_some_and(|t| t.kind == Ident)
                    && self.ast.tokens.get(p as usize + 3).is_some_and(|t| t.kind == RParen)
                    && self.starts_type_at(TokId(p + 4)) =>
            {
                self.bump();
                self.bump();
                let parent = self.symbol();
                self.bump();
                Ok(Some(ResourceParam::Merge(parent)))
            }
            "unpin" if self.starts_type_at(TokId(p + 1)) => {
                self.bump();
                Ok(Some(ResourceParam::Unpin))
            }
            "forward" if self.starts_type_at(TokId(p + 1)) => {
                self.bump();
                Ok(Some(ResourceParam::Forward))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn return_resource(&mut self) -> Parsed<Option<ResourceReturn>> {
        if self.kind() != Ident { return Ok(None); }
        let p = self.pos.0;
        if !(self.ast.tokens.get(p as usize + 1).is_some_and(|t| t.kind == LParen)
            && self.ast.tokens.get(p as usize + 2).is_some_and(|t| t.kind == Ident)
            && self.ast.tokens.get(p as usize + 3).is_some_and(|t| t.kind == RParen)
            && self.starts_type_at(TokId(p + 4)))
        {
            return Ok(None);
        }
        let kind = match self.word() {
            "split" => 0u8,
            "pin" => 1u8,
            "forward" => 2u8,
            _ => return Ok(None),
        };
        self.bump();
        self.bump();
        let target = self.symbol();
        self.bump();
        Ok(Some(match kind {
            0 => ResourceReturn::Split(target),
            1 => ResourceReturn::Pin(target),
            _ => ResourceReturn::Forward(target),
        }))
    }

    pub(super) fn inferred_param(&mut self, params: &mut Vec<Node<Param>>, name: Name) {
        let span = name.span;
        let ty = self.push_node(Node { span, kind: Expr::Hole(None) });
        params.push(Node { span, kind: Param {
            generic: false, braced: false, mode: Mode::Explicit, name, ty,
        } });
    }

    pub(super) fn requirement_name(&mut self) -> Parsed<Name> {
        if matches!(self.kind(), Ident | Inst | Var | Const)
            && self.ast[TokId(self.pos.0 + 1)].kind == Colon {
            let name = self.name()?;
            self.bump();
            return Ok(name);
        }
        // Fresh symbol identity, with a spelling inaccessible to source names.
        let kind = SymId(self.ast.symbols.len() as u32);
        self.ast.symbols.push("$inst");
        Ok(Node { span: Span { start: self.start(), end: self.start() }, kind })
    }

    pub(super) fn params(&mut self, header: bool) -> Parsed<Vec<Node<Param>>> {
        let mut params = Vec::new();
        let takes_impl = std::mem::take(&mut self.takes_impl);
        if header && self.eat(Lt) {
            loop {
                let start = self.start();
                let name = self.name()?;
                let ty = if self.eat(Colon) {
                    self.nested(|p| p.pratt(Context::Bound))?
                } else { self.push(start, Expr::InferredSort) };
                let mode = self.bound_mode(ty);
                params.push(self.node(start, Param {
                    generic:true, braced:false, mode, name, ty,
                }));
                if self.eat(Gt) { break; }
                self.need(Comma, "comma or `>` after generic parameter")?;
                if self.eat(Gt) { break; }
            }
        }
        if header && self.keyword("requires") {
            loop {
                let at = self.start();
                let name = self.requirement_name()?;
                let ty = self.nested(|p| p.pratt(Context::Requirement))?;
                params.push(self.node(at, Param {
                    generic: false, braced: false, mode: Mode::Inst, name, ty,
                }));
                if !self.eat(Comma) { break; }
            }
        }
        let named = params.partition_point(|p| p.kind.generic);
        if self.eat(LParen) {
            if takes_impl { self.impls = Impls::Params(vec![]); }
            self.param_list(RParen, header, &mut params)?;
            if let Impls::Params(types) = std::mem::replace(&mut self.impls, Impls::Nowhere) { params.splice(named..named, types); }
        }
        Ok(params)
    }

    pub(super) fn annotation(&mut self) -> Parsed<Option<ExprId>> {
        if self.eat(Colon) { Ok(Some(self.type_expr()?)) } else { Ok(None) }
    }

    pub(super) fn word(&self) -> &str {
        if self.kind() == Ident { &self.source[self.ast[self.pos].span] } else { "" }
    }

    // Operators without a dedicated token kind. Keep binder lookahead
    // and Pratt parsing in sync without accepting arbitrary invalid tokens.
    pub(super) fn symbol_infix(&self, min: u8) -> Option<(&'static str, u8)> {
        match &self.source[self.ast[self.pos].span] {
            "∙" if min <= 11 => Some(("∙", 12)),
            "⋄" if min <= 10 => Some((DIAMOND, 11)),
            "⊓" if min <= 11 => Some(("⊓", 12)),
            "⊔" if min <= 11 => Some(("⊔", 12)),
            "&" if min <= 8 => Some(("&", 9)),
            "⊕" if min <= 7 => Some(("⊕", 8)),
            "^" => Some(("^", 12)),
            "∪" if min <= 10 => Some(("∪", 11)),
            "∩" if min <= 11 => Some(("∩", 12)),
            "∖" if min <= 11 => Some(("∖", 12)),
            // `A × B × C` is `A × (B × C)`, as `(a, b, c)` is `(a, (b, c))`.
            "×" if min <= 11 => Some(("×", 11)),
            "∈" if min <= 5 => Some(("∈", 6)),
            "∉" if min <= 5 => Some(("∉", 6)),
            "⊆" if min <= 5 => Some(("⊆", 6)),
            "#" if min <= 5 => Some(("#", 6)),
            _ => None,
        }
    }

    /// An operator without its operands, as the function that it stands for.
    pub(super) fn sign_alone(&mut self) -> Option<ExprId> {
        let span = self.ast[self.pos].span;
        let sign = &self.source[span];
        let kind = if self.kind() == Assign { Eq } else { self.kind() };
        let op = infix(kind).map(|x| x.0).filter(|op| *op != Binary::Arrow);
        let head = match kind { Approx => Some("Same"), Concat => Some("Concat"), Pipe => Some("|"), _ => self.symbol_infix(0).map(|x| x.0) }.filter(|name| *name != "∉");
        if op.is_none() && head.is_none() { return None }
        self.bump();
        if sign == DIAMOND && let Some(&kind) = self.diamonds.last() {
            return Some(self.push_node(Node { span, kind: Expr::Path(vec![Node { span, kind }]) }))
        }
        let mut params = vec![];
        let [x, y] = ["x", "y"].map(|name| {
            let name = self.intern_name(span, name);
            self.inferred_param(&mut params, name);
            self.push_node(Node { span, kind: Expr::Path(vec![name]) })
        });
        let body = match (op, head) {
            (Some(op), _) => self.push_node(Node { span, kind: Expr::Binary(op, x, y) }),
            (_, Some(name)) => {
                let f = self.head(span, name);
                let args = [x, y].map(|value| Node { span, kind: Arg { name: None, value } }).to_vec();
                self.push_node(Node { span, kind: Expr::Call(f, args) })
            }
            _ => return None,
        };
        let id = self.push_node(Node { span, kind: Expr::Lambda(params, body) });
        self.ast.syntax.push(Surface::Sign(id));
        Some(id)
    }

    /// `|x| <= e`, where a lambda can't have `<=` after its parameters.
    pub(super) fn absolute(&self) -> bool {
        let mut depth = 0;
        for i in self.pos.0 + 1.. {
            match self.ast[TokId(i)].kind {
                LParen | LBracket | LBrace | LAngle => depth += 1,
                RParen | RBracket | RBrace | RAngle if depth == 0 => return false,
                RParen | RBracket | RBrace | RAngle => depth -= 1,
                Pipe if depth == 0 => return self.ast[TokId(i + 1)].kind == Le,
                Semi | Eof | FatArrow => return false,
                _ => {}
            }
        }
        false
    }

    pub(super) fn inverse(&self) -> bool {
        self.kind() == Invalid && &self.source[self.ast[self.pos].span] == "⁻"
            && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start
            && &self.source[self.ast[TokId(self.pos.0+1)].span] == "¹"
    }

    pub(super) fn transposed(&self) -> bool { self.kind() == Invalid && &self.source[self.ast[self.pos].span] == "ᵀ" }

    pub(super) fn operator_name(&mut self) -> Parsed<Name> {
        if self.inverse() {
            let start = self.bump().span.start;
            self.bump();
            return Ok(self.intern_name(self.node(start, ()).span, "⁻¹"));
        }
        // `|_| <=`, as in `fn Bound as |_| <=(x, e: K)`.
        if self.kind() == Pipe && self.ast[TokId(self.pos.0+1)].kind == Hole && self.ast[TokId(self.pos.0+2)].kind == Pipe {
            let start = self.bump().span.start;
            self.bump();
            self.bump();
            self.need(Le, "<= after |_|")?;
            return Ok(self.intern_name(self.node(start, ()).span, "|_| <="));
        }
        let k = self.kind();
        if !matches!(k, Plus | Minus | Star | Slash | Percent | Then | Compose | Approx | Divides | Concat | Lt | Le |
            Gt | Ge | Bang | Pipe | Eq | Ne | And | Or | Conj | Disj)
            && !matches!(&self.source[self.ast[self.pos].span], "∙" | "⋄" | "⊓" | "⊔" | "⊕" | "^" | "&" | "~" | "∑" | "∏" | "↑" | "ᵀ" | "∈" | "∪" | "∩" | "∖" | "⊆" | "#")
        { return self.error("operator"); }
        let first = self.bump().span;
        if matches!(k, Lt | Gt) && self.start() == first.end { self.eat(k); }
        let span = self.node(first.start, ()).span;
        Ok(self.intern_name(span, &self.source[span]))
    }

    pub(super) fn qualified_name(&mut self) -> Parsed<Name> {
        let first = self.contextual_name()?;
        self.qualify(first)
    }

    pub(super) fn qualify(&mut self, mut name: Name) -> Parsed<Name> {
        let mut prefix = Vec::new();
        while self.eat(Scope) {
            prefix.push(name);
            name = self.contextual_name()?;
        }
        if !prefix.is_empty() { self.ast.syntax.push(Surface::Qualifier(name, prefix)); }
        Ok(name)
    }

    pub(super) fn import(&mut self, id: DeclId) -> Parsed<Item> {
        let explicit = self.eat(Import);
        let mut path = vec![self.name()?];
        let mut selection = None;
        while self.eat(Scope) {
            if self.eat(LBrace) {
                if self.kind() == RBrace { return self.error("imported name"); }
                selection = Some(self.list(RBrace, Self::qualified_name)?);
                break;
            }
            path.push(self.contextual_name()?);
        }
        if !explicit && selection.is_none() { return self.error("export selection"); }
        self.need(Semi, ";")?;
        if let Some(names) = selection {
            self.ast.selections.push((id, names));
        }
        Ok(Item::Import(path))
    }

    pub(super) fn instance_item(&mut self, id: DeclId) -> Parsed<Item> {
        let name = self.symbol();
        let mut params = self.params(true)?;
        if self.kind() != Ident { return self.error("instance target"); }
        let target = self.nested(|p| p.pratt(Context::Fields))?;
        if self.keyword("requires") {
            loop {
                let at = self.start();
                let name = self.requirement_name()?;
                let ty = self.type_expr()?;
                params.push(self.node(at, Param {
                    generic: false, braced: false, mode: Mode::Inst, name, ty,
                }));
                if !self.eat(Comma) { break; }
            }
        }
        let at = self.start();
        let ctor = self.head(self.ast[self.pos].span, "AnonCtor");
        let args = self.fields(Define)?.into_iter().map(|f| Node {
            span: f.span, kind: Arg { name: Some(f.kind.name), value: f.kind.value },
        }).collect();
        let body = self.push(at, Expr::Call(ctor, args));
        self.ast.syntax.push(Surface::Instance(id));
        Ok(Item::Fn(Header { name, universes: Vec::new(), params }, target, body))
    }

    pub(super) fn designation(&mut self) -> Parsed<Item> {
        self.bump();
        let name = self.operator_name()?;
        self.need(Define, ":=")?;
        let path = self.path()?;
        self.need(Semi, ";")?;
        Ok(Item::LinkedDesignation(name, path))
    }

    pub(super) fn is_modifier(&self) -> bool {
        matches!(self.word(), "priv" | "spec" | "interface" | "rule" | "test")
    }

}
