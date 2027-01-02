use super::*;

impl<const ANGLES: bool> Parser<'_, ANGLES> {
    pub(super) fn pattern_field(&mut self) -> Parsed<PatId> {
        if self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Define {
            let name = self.symbol();
            self.bump();
            let pat = self.pattern()?;
            self.ast.patterns.push(self.node(name.span.start, Pattern::Field(name, pat)));
        } else if self.kind() == Dot {
            let at = self.bump().span.start;
            self.need(Dot, "..")?;
            self.ast.patterns.push(self.node(at, Pattern::Rest));
        } else { return self.pattern() }
        Ok(PatId(self.ast.patterns.len() as u32 - 1))
    }

    /// `x` or `out: x` in the pattern of a tuple.
    pub(super) fn named_part(&mut self, inner: impl FnOnce(&mut Self) -> Parsed<PatId>) -> Parsed<PatId> {
        if self.kind() == Dot { return self.pattern_field() }
        if self.kind() != Ident || self.ast[TokId(self.pos.0+1)].kind != Colon { return inner(self) }
        let name = self.symbol();
        self.bump();
        let pat = inner(self)?;
        self.ast.patterns.push(self.node(name.span.start, Pattern::Field(name, pat)));
        Ok(PatId(self.ast.patterns.len() as u32 - 1))
    }

    /// The fields in `C { a, b := x, .. }`, where `a` is short for `a := a`.
    pub(super) fn braced_fields(&mut self) -> Parsed<Vec<PatId>> {
        self.list(RBrace, |p| {
            let after = p.ast[TokId(p.pos.0+1)];
            if p.kind() == Dot || (p.kind() == Ident && after.kind == Define) { return p.pattern_field() }
            let name = p.name()?;
            if !matches!(after.kind, Comma | RBrace) { return p.error("`:=`, a comma or `}` after the name of a field") }
            p.ast.patterns.push(Node { span: name.span, kind: Pattern::Path(vec![name], None) });
            let inner = PatId(p.ast.patterns.len() as u32 - 1);
            p.ast.patterns.push(Node { span: name.span, kind: Pattern::Field(name, inner) });
            Ok(PatId(p.ast.patterns.len() as u32 - 1))
        })
    }

    /// `[x, y]` is `Cons(x, Cons(y, Nil))`, and `[x, ..rest]` is `Cons(x, rest)`.
    pub(super) fn list_pattern(&mut self) -> Parsed<PatId> {
        let start = self.start();
        let open = self.bump().span;
        let (mut items, mut rest) = (vec![], None);
        while self.kind() != RBracket {
            if self.kind() == Dot {
                if items.is_empty() { return self.error("an item before `..`, as in `[x, ..rest]`") }
                self.bump();
                self.need(Dot, "`..` before the rest of the list")?;
                rest = Some(self.pattern()?);
                break;
            }
            items.push(self.pattern()?);
            if !self.eat(Comma) { break }
        }
        self.need(RBracket, "`]`, or a comma")?;
        let close = self.ast[TokId(self.pos.0 - 1)].span;
        let put = |p: &mut Self, at: Span, name: &'static str, parts: Vec<PatId>| {
            let name = p.intern_name(at, name);
            // With its parts, even if there are none, it can't be a variable.
            p.ast.patterns.push(p.node(start, Pattern::Path(vec![name], Some(parts))));
            PatId(p.ast.patterns.len() as u32 - 1)
        };
        let mut whole = match rest { Some(rest) => rest, None => put(self, close, "Nil", vec![]) };
        for (i, item) in items.into_iter().enumerate().rev() {
            let at = if i == 0 { open } else { self.ast[item].span };
            whole = put(self, at, "Cons", vec![item, whole]);
        }
        self.ast.syntax.push(Surface::ListPattern(whole, rest));
        Ok(whole)
    }

    pub(super) fn pattern(&mut self) -> Parsed<PatId> {
        self.nested(|p| {
            let start = p.start();
            let named = matches!(p.kind(), Ident | Hole);
            let kind = match p.kind() {
                Hole => { p.bump(); Pattern::Wild }
                Nat => Pattern::Nat(p.symbol().kind),
                By => Pattern::Path(vec![p.symbol()], None),
                Ident | Inst | Var | Const => {
                    let path = p.path()?;
                    let args = if p.eat(LParen) {
                        Some(p.list(RParen, Self::pattern_field)?)
                    } else if p.eat(LBrace) {
                        let fields = p.braced_fields()?;
                        p.ast.syntax.push(Surface::BracedPattern(PatId(p.ast.patterns.len() as u32)));
                        Some(fields)
                    } else { None };
                    Pattern::Path(path, args)
                }
                LBracket => return p.list_pattern(),
                LBrace => {
                    p.bump();
                    let fields = p.braced_fields()?;
                    p.ast.syntax.push(Surface::BracedPattern(PatId(p.ast.patterns.len() as u32)));
                    Pattern::Tuple(fields)
                }
                LAngle => { p.bump(); Pattern::Tuple(p.list(RAngle, Self::pattern)?) }
                LParen => { p.bump(); Pattern::Tuple(p.list(RParen, |p| p.named_part(Self::pattern))?) }
                _ => return p.error("pattern"),
            };
            let mut id = PatId(p.ast.patterns.len() as u32);
            p.ast.patterns.push(p.node(start, kind));
            // `m + 1` is `Succ(m)`.
            if p.kind() == Plus {
                if !named || p.ast[TokId(p.pos.0+1)].kind != Nat { return p.error("=>, or a name before `+` and a number after it, as in `m + 1`") }
                let plus = p.bump().span;
                let n = p.symbol();
                let count: u32 = p.ast[n.kind].parse().ok().filter(|n| (1..=64).contains(n)).ok_or(Error { span: n.span, expected: "a number from 1 to 64", found: Nat })?;
                for _ in 0..count {
                    let next = p.intern_name(plus, "Succ");
                    p.ast.patterns.push(p.node(start, Pattern::Path(vec![next], Some(vec![id]))));
                    id = PatId(p.ast.patterns.len() as u32 - 1);
                }
            }
            Ok(id)
        })
    }

    pub(super) fn block(&mut self) -> Parsed<ExprId> {
        self.nested(Self::block_body)
    }

    // Keep x<-y as a comparison against a negative operand outside let.
    pub(super) fn bind_arrow(&self) -> bool {
        Self::bind_arrow_at(&self.ast.tokens[self.pos.0 as usize..])
    }

    pub(super) fn bind_arrow_at(tokens: &[Token]) -> bool {
        tokens[0].kind == LeftArrow || (tokens[0].kind == Lt
            && tokens[1].kind == Minus && tokens[0].span.end == tokens[1].span.start)
    }

    pub(super) fn block_body(&mut self) -> Parsed<ExprId> {
        let open = self.start();
        self.need(LBrace, "{")?;
        let outer = std::mem::replace(&mut self.block_goals, self.goals.len());
        let result = self.statements(open);
        self.block_goals = outer;
        result
    }

    pub(super) fn binding_pattern(&mut self) -> Parsed<PatId> {
        let at = self.start();
        let kind = match self.kind() {
            LParen | LAngle => {
                let close = if self.bump().kind == LParen { RParen } else { RAngle };
                let fields = self.nested(|p| if close == RAngle {
                    p.list(close, Self::pattern)
                } else { p.list(close, |p| p.named_part(Self::binding_pattern)) })?;
                if close == RParen && fields.len() < 2 {
                    return self.error(if fields.first().is_some_and(|&p| matches!(self.ast[p].kind, Pattern::Field(..))) {
                        "a second part of the tuple, or `..` for all others"
                    } else { "at least two destructured fields" })
                }
                Pattern::Tuple(fields)
            }
            LBrace => return self.pattern(),
            Hole => { self.bump(); Pattern::Wild }
            _ => Pattern::Path(vec![self.name()?], None),
        };
        let pat = PatId(self.ast.patterns.len() as u32);
        self.ast.patterns.push(self.node(at, kind));
        Ok(pat)
    }

    pub(super) fn destructure(&mut self, start: u32) -> Parsed<ExprId> {
        let at = self.start();
        // `⟨x, h⟩` is for proofs, and what those say of `x` is all there is.
        let data = self.kind() != LAngle;
        let pat = self.binding_pattern()?;
        let binding = self.bind_arrow();
        if binding && self.bump().kind == Lt { self.bump(); }
        if !binding && !self.eat(Define) { self.need(Assign, ":= or =")?; }
        let value = self.expr()?;
        self.need(Semi, ";")?;
        let body = self.nested(|p| p.statements(p.start()))?;
        let arm = self.node(at, Arm { pat, ih: None, body });
        if binding { return Ok(self.binding_match(start, value, vec![], None, vec![arm], None)); }
        let id = self.push(start, Expr::Match(value, vec![], None, vec![arm]));
        if data { self.ast.parts.push(id); }
        Ok(id)
    }

    /// `have ⟨x, h⟩ := v; …` gives `v` a name that source text can't use, and
    /// takes that apart. So `v` is there once, however often `x` and `h` are used.
    pub(super) fn have_parts(&mut self, start: u32) -> Parsed<ExprId> {
        let at = self.start();
        let pat = self.binding_pattern()?;
        if !self.eat(Define) { self.need(Assign, "`:=`")?; }
        let value = self.expr()?;
        self.need(Semi, ";")?;
        let body = self.nested(|p| p.statements(p.start()))?;
        let arm = self.node(at, Arm { pat, ih: None, body });
        let name = self.intern_name(self.ast[pat].span, "#whole");
        self.ast.stmts.push(self.node(start, Stmt::Bind { binding: Binding::Have, name, ty: None, value }));
        let bind = StmtId(self.ast.stmts.len() as u32 - 1);
        let whole = self.push_node(Node { span: name.span, kind: Expr::Path(vec![name]) });
        let parts = self.push(start, Expr::Match(whole, vec![], None, vec![arm]));
        let id = self.push(start, Expr::Block(vec![bind], Some(parts)));
        self.ast.syntax.push(Surface::HaveParts(id));
        Ok(id)
    }

    pub(super) fn binding_match(&mut self, start: u32, value: ExprId, names: Vec<Name>,
        motive: Option<ExprId>, arms: Vec<Node<Arm>>, equation: Option<Name>) -> ExprId
    {
        // This symbol cannot occur in source, so the continuation is hygienic.
        let span = self.node(start, ()).span;
        let name = self.intern_name(span, "#match");
        let mut params = vec![];
        self.inferred_param(&mut params, name);
        let x = self.push_node(Node { span, kind: Expr::Path(vec![name]) });
        let body = self.push(start, Expr::Match(x, names, motive, arms));
        if let Some(n) = equation { self.ast.equations.push((body, n)); }
        let cont = self.push(start, Expr::Lambda(params, body));
        let f = self.bind_head(span);
        let id = self.call(start, f, &[value, cont]);
        self.ast.syntax.push(Surface::BindingMatch(id));
        id
    }

    // `f((<- a), (<- b))` means `let x <- a; let y <- b; f(x, y)`. The
    // actions run before the statement, arm or lambda body around them.
    pub(super) fn action(&mut self, start: u32, value: ExprId) -> ExprId {
        let span = self.node(start, ()).span;
        // Every action gets a symbol of its own, which no source text can name.
        let name = Node { span, kind: SymId(self.ast.symbols.len() as u32) };
        self.ast.symbols.push("#action");
        let id = self.push_node(Node { span, kind: Expr::Path(vec![name]) });
        self.ast.syntax.push(Surface::Action(id, value));
        self.lifts.push(Lift { name, value, alone: false });
        id
    }

    pub(super) fn scoped(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<ExprId>) -> Parsed<ExprId> {
        let base = self.lifts.len();
        let body = parse(self)?;
        Ok(self.run_first(base, body))
    }

    // Run the actions read since `base` before `body`.
    pub(super) fn run_first(&mut self, base: usize, mut body: ExprId) -> ExprId {
        for Lift { name, value, alone } in self.lifts.split_off(base).into_iter().rev() {
            let start = self.ast[body].span.start.min(name.span.start);
            let mut params = vec![];
            self.inferred_param(&mut params, name);
            let cont = self.push(start, Expr::Lambda(params, body));
            let f = self.bind_head(name.span);
            body = self.call(start, f, &[value, cont]);
            self.ast.syntax.push(Surface::RunFirst(body, alone));
        }
        body
    }

    pub(super) fn bind_head(&mut self, span: Span) -> ExprId {
        let path = vec![self.intern_name(span, "Bind"), self.intern_name(span, "seq")];
        self.push_node(Node { span, kind: Expr::Path(path) })
    }

    pub(super) fn sequence(&mut self, start: u32, name: Name, ty: Option<ExprId>) -> Parsed<ExprId> {
        // Reprinting the continuation adds a typed lambda parameter.
        // Reserve room for its type when parsing the compact spelling.
        if self.depth + self.namespaces + 2 >= Self::NESTING_LIMIT {
            return self.error("shallower nesting");
        }
        let arrow = self.bump();
        if arrow.kind == Lt { self.bump(); }
        let span = self.node(arrow.span.start, ()).span;
        let f = self.bind_head(span);
        let value = self.type_expr()?;
        self.need(Semi, ";")?;
        let mut params = Vec::new();
        if let Some(ty) = ty {
            let span = Span { start: name.span.start, end: self.ast[ty].span.end };
            params.push(Node { span, kind: Param {
                name, ty, generic: false, braced: false, mode: Mode::Explicit,
            } });
        } else {
            self.inferred_param(&mut params, name);
        }
        let body = self.nested(|p| p.statements(p.start()))?;
        let cont = self.push(name.span.start, Expr::Lambda(params, body));
        Ok(self.call(start, f, &[value, cont]))
    }

    // A destructuring let or a monadic bind scopes over the remaining
    // statements. Parse that suffix once, under the normal nesting guard.
    pub(super) fn statements(&mut self, open: u32) -> Parsed<ExprId> {
        self.statements_after(open, Vec::new())
    }

    pub(super) fn statements_after(&mut self, open: u32, mut stmts: Vec<StmtId>) -> Parsed<ExprId> {
        let base = self.lifts.len();
        let mut tail = None;
        let mut fills: Vec<Fill> = Vec::new();
        // How many goals were written before the last statement.
        let mut before = self.goals.len();
        while !self.eat(RBrace) {
            let start = self.start();
            if let Some((fill, proof)) = self.fill(stmts.len())? {
                if !self.put_goal(fill.name, proof)? {
                    return error_at(Token { span: fill.name.span, kind: Ident }, "the name of a `?goal` above in this block")
                }
                fills.push(fill);
                continue
            }
            before = self.goals.len();
            let kind = match self.kind() {
                Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("apply") => {
                    tail = Some(self.apply(start)?);
                    break;
                }
                Ident if self.word() == "defer" && self.starts_defer_stmt() => {
                    self.bump();
                    let inner = self.defer_stmt()?;
                    Stmt::Defer(inner)
                }
                k if matches!(k, Let | Const | Var) || (k == Ident
                    && &self.source[self.ast[self.pos].span] == "have"
                    && matches!(self.ast[TokId(self.pos.0+1)].kind, Ident | LAngle)) => {
                    let binding = match self.bump().kind {
                        Let if self.eat(Mut) => Binding::Var,
                        Let => Binding::Let, Ident => Binding::Have, Const => Binding::Const, _ => Binding::Var,
                    };
                    if k == Let && matches!(self.kind(), LParen | LAngle | LBrace) {
                        tail = Some(self.destructure(start)?);
                        break;
                    }
                    if k == Ident && self.kind() == LAngle {
                        tail = Some(self.have_parts(start)?);
                        break;
                    }
                    let name = if k == Let && matches!(self.kind(), Hole | Fn | By | Inductive | Where | Theorem) { self.symbol() } else { self.name()? };
                    let ty = if self.eat(Colon) {
                        Some(self.nested(|p| p.pratt(Context::Binding))?)
                    } else { None };
                    if k == Let && self.bind_arrow() {
                        tail = Some(self.sequence(start, name, ty)?);
                        break;
                    }
                    if !self.eat(Define) { self.need(Assign, "`:=` or `=`")?; }
                    let value = self.type_expr()?;
                    self.need(Semi, ";")?;
                    Stmt::Bind { binding, name, ty, value }
                }
                Return => {
                    self.bump();
                    let value = if matches!(self.kind(), Semi | RBrace) { None } else { Some(self.expr()?) };
                    if self.kind() != RBrace { self.need(Semi, ";")?; }
                    self.ast.exits = true;
                    Stmt::Return(value)
                }
                While => {
                    self.bump();
                    let cond = self.nested(|p| p.pratt(Context::WhileGuard))?;
                    if self.lifts.len() > base { return self.error("a loop condition without actions, which would run only once"); }
                    let measure = if self.keyword("decreases") || self.keyword("decreasing") { Some(self.expr()?) } else { None };
                    let body = self.block()?;
                    if let Some(e) = measure {
                        self.ast.syntax.push(Surface::LoopMeasure(StmtId(self.ast.stmts.len() as u32), e));
                    }
                    Stmt::While(cond, body)
                }
                For => {
                    self.bump();
                    let (iter, capture) = if matches!(self.kind(), Ident | Hole) &&
                        &self.source[self.ast[TokId(self.pos.0+1)].span] == "in" {
                        let name = self.symbol();
                        self.bump();
                        (self.expr()?, name)
                    } else { (self.nested(|p| p.pratt(Context::Capture))?, self.capture()?) };
                    Stmt::For { iter, capture, body: self.block()? }
                }
                _ => {
                    let e = self.nested(|p| p.pratt(Context::Statement))?;
                    if self.eat(RBrace) {
                        tail = Some(e);
                        break;
                    }
                    // `rw(h) in p;` changes a hypothesis: `p` is the new one below.
                    if self.word() == "in" && let Expr::Call(f, args) = &self.ast[e].kind
                        && matches!(&self.ast[*f].kind, Expr::Path(p) if p.len() == 1 && self.ast[p[0].kind] == "rw")
                    {
                        let mut args: Vec<_> = args.iter().map(|a| a.kind.value).collect();
                        let word = self.ast[*f].span;
                        self.bump();
                        if self.kind() != Ident { return self.error("name of a hypothesis"); }
                        let name = self.symbol();
                        args.push(self.push(name.span.start, Expr::Path(vec![name])));
                        let f = self.head(word, ":rw_in");
                        let value = self.call(start, f, &args);
                        self.need(Semi, "; after rw")?;
                        stmts.push(StmtId(self.ast.stmts.len() as u32));
                        self.ast.stmts.push(self.node(start, Stmt::Bind { binding: Binding::Have, name, ty: None, value }));
                        continue
                    }
                    // `rw(h); rest` scopes over the remaining proof.
                    if self.kind() == Semi && let Expr::Call(f, args) = &self.ast[e].kind
                        && matches!(&self.ast[*f].kind, Expr::Path(p) if p.len() == 1 && self.ast[p[0].kind] == "rw")
                    {
                        let mut args: Vec<_> = args.iter().map(|a| a.kind.value).collect();
                        let word = self.ast[*f].span;
                        self.bump();
                        if self.kind() == RBrace { return self.error("proof after rw"); }
                        let f = self.head(word, ":rw");
                        args.push(self.nested(|p| p.statements(p.start()))?);
                        tail = Some(self.call(start, f, &args));
                        break;
                    }
                    let op = matches!(self.kind(), Plus | Minus | Star | Slash).then(|| self.symbol());
                    let stmt = if let Some(op) = op {
                        self.need(Assign, "= after compound operator")?;
                        let value = self.expr()?;
                        self.ast.syntax.push(Surface::CompoundAssign(StmtId(self.ast.stmts.len() as u32), op));
                        Stmt::Assign(e, value)
                    } else if self.eat(Assign) || self.eat(Define) { Stmt::Assign(e, self.expr()?) } else { Stmt::Eval(e) };
                    if !self.eat(Semi) && !(matches!(stmt, Stmt::Eval(_)) && matches!(self.ast[e].kind, Expr::If { .. } | Expr::Match(..)))
                        && !(matches!(stmt, Stmt::Assign(..)) && self.kind() == RBrace) {
                        return self.error("; or }");
                    }
                    stmt
                }
            };
            // `<- e;` runs an action for its effect only.
            let effect = matches!(kind, Stmt::Eval(e) if self.lifts.len() > base
                && matches!(&self.ast[e].kind, Expr::Path(p) if p[0].span == self.lifts.last().unwrap().name.span));
            let own = if effect {
                self.lifts.last_mut().unwrap().alone = true;
                vec![]
            } else {
                self.ast.stmts.push(self.node(start, kind));
                vec![StmtId(self.ast.stmts.len() as u32 - 1)]
            };
            if self.lifts.len() == base { stmts.extend(own); continue; }
            // The actions scope over this statement and the rest of the block.
            let rest = self.nested(|p| p.statements_after(start, own))?;
            tail = Some(rest);
            break;
        }
        // `f(?h); ?h := p;` at the end of a block is the value `f(?h)`, also
        // while the proof is still missing.
        if tail.is_none() && (fills.last().is_some_and(|f| f.at == stmts.len()) || self.goals.len() > before)
            && let Some(&last) = stmts.last() && let Stmt::Eval(e) = self.ast[last].kind {
            stmts.pop();
            tail = Some(e);
        }
        let tail = tail.map(|x| self.run_first(base, x));
        let id = self.push(open, Expr::Block(stmts, tail));
        if !fills.is_empty() { self.ast.syntax.push(Surface::Fills(id, fills)); }
        Ok(id)
    }

    pub(super) fn starts_defer_stmt(&self) -> bool {
        let Some(tok) = self.ast.tokens.get(self.pos.0 as usize + 1) else { return false };
        match tok.kind {
            For | While | Let | Const | Var | LBrace | If | Match | Return => true,
            Ident => !matches!(
                &self.source[tok.span],
                "in" | "as" | "with" | "else" | "generalizing" | "decreases" | "decreasing"
            ),
            _ => false,
        }
    }

    pub(super) fn defer_stmt(&mut self) -> Parsed<StmtId> {
        let start = self.start();
        let lifts_base = self.lifts.len();
        let kind = match self.kind() {
            Return => return self.error("`return` is not allowed inside `defer`"),
            k if matches!(k, Let | Const | Var) => {
                let binding = match self.bump().kind {
                    Let if self.eat(Mut) => Binding::Var,
                    Let => Binding::Let,
                    Const => Binding::Const,
                    _ => Binding::Var,
                };
                let name = if k == Let && matches!(self.kind(), Hole | Fn | By | Inductive | Where | Theorem) {
                    self.symbol()
                } else {
                    self.name()?
                };
                let ty = if self.eat(Colon) {
                    Some(self.nested(|p| p.pratt(Context::Binding))?)
                } else {
                    None
                };
                if !self.eat(Define) { self.need(Assign, "`:=` or `=`")?; }
                let value = self.type_expr()?;
                self.need(Semi, ";")?;
                Stmt::Bind { binding, name, ty, value }
            }
            While => {
                self.bump();
                let cond = self.nested(|p| p.pratt(Context::WhileGuard))?;
                let measure = if self.keyword("decreases") || self.keyword("decreasing") { Some(self.expr()?) } else { None };
                let body = self.block()?;
                if let Some(e) = measure {
                    self.ast.syntax.push(Surface::LoopMeasure(StmtId(self.ast.stmts.len() as u32), e));
                }
                Stmt::While(cond, body)
            }
            For => {
                self.bump();
                let (iter, capture) = if matches!(self.kind(), Ident | Hole)
                    && self.ast.tokens.get(self.pos.0 as usize + 1).is_some_and(|t| &self.source[t.span] == "in")
                {
                    let name = self.symbol();
                    self.bump();
                    (self.expr()?, name)
                } else {
                    (self.nested(|p| p.pratt(Context::Capture))?, self.capture()?)
                };
                Stmt::For { iter, capture, body: self.block()? }
            }
            _ => {
                let e = self.nested(|p| p.pratt(Context::Statement))?;
                let op = matches!(self.kind(), Plus | Minus | Star | Slash).then(|| self.symbol());
                let stmt = if let Some(op) = op {
                    self.need(Assign, "= after compound operator")?;
                    let value = self.expr()?;
                    self.ast.syntax.push(Surface::CompoundAssign(StmtId(self.ast.stmts.len() as u32), op));
                    Stmt::Assign(e, value)
                } else if self.eat(Assign) || self.eat(Define) {
                    Stmt::Assign(e, self.expr()?)
                } else {
                    Stmt::Eval(e)
                };
                let block_like = matches!(stmt, Stmt::Eval(_))
                    && matches!(self.ast[e].kind, Expr::Block(..) | Expr::If { .. } | Expr::Match(..));
                if !self.eat(Semi) && !block_like {
                    return self.error("`;` after `defer` statement");
                }
                stmt
            }
        };
        if self.lifts.len() > lifts_base {
            return self.error("`<-` action cannot escape a `defer` statement");
        }
        let id = StmtId(self.ast.stmts.len() as u32);
        self.ast.stmts.push(self.node(start, kind));
        Ok(id)
    }
}
