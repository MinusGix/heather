use super::*;

// Binding powers of the operator and its right operand. Arrows, `∧` and `∨`
// associate to the right. Postfix operators always bind first.
pub(super) fn infix(k: Kind) -> Option<(Binary, u8, u8)> {
    use Binary as B;
    let (op, power) = match k {
        Arrow => return Some((B::Arrow, 1, 1)),
        Iff => (B::Iff, 2),
        Disj => return Some((B::Disj, 3, 3)),
        Or => (B::Or, 3),
        Conj => return Some((B::Conj, 4, 4)),
        And => (B::And, 4),
        Eq => (B::Eq, 5), Ne => (B::Ne, 5),
        Lt => (B::Lt, 5), Le => (B::Le, 5),
        Gt => (B::Gt, 5), Ge => (B::Ge, 5), Divides => (B::Divides, 5),
        Then => (B::Then, 12), Compose => (B::Compose, 12),
        Plus => (B::Add, 10), Minus => (B::Sub, 10),
        Star => (B::Mul, 11), Slash => (B::Div, 11), Percent => (B::Rem, 11),
        _ => return None,
    };
    Some((op, power, power + 1))
}

// The pending Pratt calls live here so List(List(...)), parentheses,
// long arrows and prefixes all use constant native stack space.
pub(super) enum Operand { More, Block, Atom, Ready(ExprId) }

pub(super) enum Frame {
    Range(Name, Name, ExprId, bool),
    /// The sign, the name, and what its values are from.
    Over(Name, Name, ExprId),
    /// `∀ i < n,` or `∃ i < n,`: the sign, the name and `i < n`.
    Each(Span, bool, Name, ExprId),
    Prefix(u32, Unary),
    Pull(ExprId),
    Action(u32),
    Borrow(ExprId, bool),
    Not(ExprId),
    Binder(u32, Vec<Node<Param>>, Option<ExprId>),
    Infix(ExprId, Binary, u8),
    Operator(ExprId, ExprId, u8),
    Parens(u32, Vec<ExprId>),
    Constructor(ExprId, Vec<ExprId>),
    Call(ExprId, Vec<Node<Arg>>, Option<Name>),
    Angles(ExprId, Vec<Node<Arg>>, bool),
    Levels(ExprId, Vec<ExprId>),
    Sort(u32),
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Context { WhileGuard, Requirement, LambdaType, Capture, Statement, Value, Type, Signature, Fields, Bound, Opaque, Goal, Binding }

impl<const ANGLES: bool> Parser<'_, ANGLES> {
    pub(super) const NESTING_LIMIT: usize = 112;

    // Bound the combined namespace, expression, block and pattern stack.
    // Prefixes that recurse through the operand parser cost one extra level.
    pub(super) fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth + self.namespaces >= Self::NESTING_LIMIT { return self.error("shallower nesting"); }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    /// No `}` of this piece of `f"…"` is alone.
    pub(super) fn whole_braces(&self) -> Parsed<()> {
        let Token { span, kind } = self.ast[self.pos];
        let text = &self.source[span];
        let inside = matches!(kind, FormatMiddle | FormatEnd) as usize;
        let mut rest = &text[inside..];
        while let Some(i) = rest.find('}') {
            if !rest[i..].starts_with("}}") {
                let start = span.start + (text.len() - rest.len() + i) as u32;
                return error_at(Token { span: Span { start, end: start + 1 }, kind: Kind::RBrace }, "}}, which stands for one brace in f\"…\"")
            }
            rest = &rest[i + 2..];
        }
        Ok(())
    }

    pub(super) fn expr(&mut self) -> Parsed<ExprId> {
        self.nested(|p| p.pratt(Context::Value))
    }

    pub(super) fn type_expr(&mut self) -> Parsed<ExprId> {
        self.nested(|p| p.pratt(Context::Type))
    }

    pub(super) fn record_fields(tokens: &[Token]) -> bool {
        matches!(tokens, [Token { kind: LBrace, .. }, Token { kind: Ident, .. },
            Token { kind: Colon, .. }, ..])
    }

    // Only the first ambiguous '=' needs a scan. Never cross a statement,
    // proof body or declaration boundary.
    pub(super) fn equality(&self, context: Context) -> bool {
        match context {
            Context::Value => return false,
            Context::WhileGuard | Context::Capture | Context::LambdaType | Context::Type
                | Context::Signature | Context::Fields | Context::Bound | Context::Opaque => return true,
            _ => {}
        }
        let rest = &self.ast.tokens[self.pos.0 as usize + 1..];
        if context == Context::Statement {
            // Assignment requires a semicolon. An unterminated block tail
            // can instead be a proposition, including a chain of arrows.
            let mut depth = 0usize;
            for t in rest {
                match t.kind {
                    LBrace | LParen | LBracket => depth += 1,
                    RBrace if depth == 0 => return true,
                    RBrace | RParen | RBracket => depth = depth.saturating_sub(1),
                    Semi | Fn | Axiom | Theorem | Namespace if depth == 0 => break,
                    _ => {}
                }
            }
            return false;
        }
        let goal = context == Context::Goal;
        if !goal && rest[0].kind == LBrace { return false; }
        let mut depth = 0usize;
        // A compound RHS can itself be a legacy proof (ending in ';').
        // Skip its bodies before looking for a separate proof delimiter.
        let mut pending = usize::from(rest[0].kind == LBrace);
        let mut braces = 0usize;
        let mut through = 0;
        let mut window = 0;
        let mut scoped = 0usize;
        for (i, t) in rest.iter().enumerate() {
            if i < through { continue; }
            match t.kind {
                k if i > 0 && rest[i-1].kind == Scope && Self::is_contextual_name(k) => {}
                Eof | Namespace | Fn | Theorem | Axiom | Inductive |
                Coinductive | Struct | Mutual | Import => return false,
                LBrace if braces > 0 => braces += 1,
                RBrace if braces > 0 => braces -= 1,
                _ if braces > 0 => {}
                LParen | LBracket | LAngle => depth += 1,
                RParen | RBracket | RAngle => depth = depth.saturating_sub(1),
                Lt | LeftArrow if !goal && depth == 0 && scoped == 0
                    && Self::bind_arrow_at(&rest[i..]) => return true,
                // Explicit applications bypass Option C, including its budget.
                Lt if depth == 0 && i > 0 && rest[i-1].kind == Scope => scoped += 1,
                Gt if depth == 0 && scoped > 0 => scoped -= 1,
                Lt if ANGLES && depth == 0 && i > 0
                    && matches!(rest[i-1].kind, Ident | RBracket | Inductive | By)
                    && let Some(end) = Self::angles(rest, i, &mut window, None) => through = end + 1,
                Assign | Define if scoped > 0 => {}
                // In an else-if chain the nested if replaces one pending block.
                If if i > 0 && rest[i-1].kind == Else => pending += 1,
                If => pending += 2,
                Match | Corec => pending += 1,
                // A goal cannot end at a comma. In ∃ x: T, { ... } the
                // block belongs to the existential, even after a proof '='.
                LBrace if goal && (depth > 0 && pending == 0 || i > 0 && rest[i-1].kind == Comma) => braces = 1,
                // Require an update field: 'with' can itself be a name before a proof.
                LBrace if i >= 2 && !matches!(rest[i-2].kind, Dot | Scope) && rest[i-1].kind == Ident
                    && &self.source[rest[i-1].span] == "with"
                    && matches!(&rest[i+1..], [Token { kind: Ident | Inst, .. },
                        Token { kind: Assign, .. }, ..]) => braces = 1,
                LBrace if goal && Self::record_fields(&rest[i..]) => braces = 1,
                LBrace if pending > 0 => {
                    pending -= 1;
                    braces = 1;
                }
                By if i > 0 && matches!(rest[i-1].kind, Dot | Plus | Comma | LParen) => {}
                By if matches!(rest[i+1].kind, RParen | Comma | RAngle) => {}
                Var | Const if i > 0 && rest[i-1].kind == Dot => {}
                By => return false,
                Assign if depth == 0 && goal => return true,
                Define if depth == 0 => return true,
                LBrace => return depth == 0 && goal,
                Semi if depth == 0 => return false,
                RBrace | Let | Var | Const => return false,
                _ => {}
            }
        }
        false
    }

    pub(super) fn generic_start(&mut self, lhs: ExprId, context: Context) -> bool {
        if self.kind() == Scope { return self.ast[TokId(self.pos.0+1)].kind == Lt; }
        ANGLES && matches!(self.ast[lhs].kind, Expr::Path(_) | Expr::Universes(..) |
            Expr::Unary(Unary::Explicit, _) | Expr::Project(..))
            && Self::angles(&self.ast.tokens, self.pos.0 as usize, &mut self.no_gt_end,
                matches!(context, Context::Signature | Context::Goal | Context::Fields)
                    .then_some(self.source)).is_some()
    }

    // Adjacent '<' only. Reject a following operand (a<b>c), and stop
    // after a fixed token budget even for a chain of unmatched openers.
    #[inline]
    pub(super) fn angles(ts: &[Token], i: usize, window: &mut usize, signature: Option<&str>) -> Option<usize> {
        let no_gt_end = *window;
        if ts[i-1].span.end != ts[i].span.start || ts[i+1].kind == Lt { return None; }
        const BUDGET: usize = 1024;
        const NESTING: usize = 128;
        let end = ts.len().min(i + BUDGET);
        // Monotone token cursor: extend a known '>'-free window only by
        // its new suffix. No parse results or per-position tables.
        if i < no_gt_end && !ts[no_gt_end..end].iter().any(|t| t.kind == Gt) {
            *window = end;
            return None;
        }
        // Each delimiter has its own count of possible generic openers.
        // Leaving it discards unmatched '<' comparisons in that expression.
        let mut levels = [(Eof, 0u8); NESTING];
        let mut level = 0;
        let mut brackets = 0;
        let mut saw_close = false;
        for (j,t) in ts.iter().enumerate().take(end).skip(i) {
            match t.kind {
                Lt if ts[j-1].span.end == t.span.start => levels[level].1 = levels[level].1.checked_add(1)?,
                Lt => {}
                Gt => {
                    saw_close = true;
                    if levels[level].1 == 0 { continue; }
                    levels[level].1 -= 1;
                    if level == 0 && levels[level].1 == 0 {
                        if ts[j+1].kind == Ident && let Some(source) = signature
                            && matches!(&source[ts[j+1].span], "decreases" | "requires" | "as")
                            && !matches!(ts[j+2].kind, LBrace | RBrace | Semi | Comma | RParen | Eof) {
                            return Some(j);
                        }
                        // `zero<K> - x` subtracts, and nobody writes a sign with a space after it.
                        if ts[j+1].kind == Minus && ts[j+1].span.end != ts[j+2].span.start { return Some(j) }
                        return (!matches!(ts[j+1].kind,
                            Ident | Nat | Str | Format | FormatStart | Sort | Hole | At | Minus | Bang | Not |
                            Match | If | Corec | By | LAngle | Exists)).then_some(j);
                    }
                }
                LParen | LBracket | LAngle => {
                    level += 1;
                    if level == NESTING { return None }
                    let close = match t.kind {
                        LParen => RParen,
                        LBracket => { brackets += 1; RBracket }
                        _ => RAngle,
                    };
                    levels[level] = (close, 0);
                }
                RParen | RBracket | RAngle if t.kind == levels[level].0 => {
                    if t.kind == RBracket { brackets -= 1; }
                    level -= 1;
                }
                Define if level > 0 => {}
                // A lambda or existential can bind at the top of a type argument.
                Colon | Pipe | FatArrow => {}
                Semi if brackets > 0 => {}
                Ident | Nat | Str | Format | FormatStart | FormatMiddle | FormatEnd | Sort | Hole | Scope | Dot | Comma | Arrow | Question | Plus | Exists | Star | Minus | Slash | Percent |
                Not | Squash | Assign | Eq | Then | Compose | Approx | Divides | Concat | Ge | Le | Ne | And | Or | Conj | Disj | Iff => {}
                // Operators without a kind of their own, as in `Decide<a ∈ s>`.
                Invalid => {}
                _ => return None,
            }
        }
        if !saw_close { *window = end; }
        None
    }

    // Inspect only a flat name prefix, never the type or the arrow body.
    pub(super) fn binder_start(&self, offset: usize) -> bool {
        let mut ts = self.ast.tokens[self.pos.0 as usize + offset..].iter().take(64);
        while let Some(Token { kind: Ident | By | Hole, .. }) = ts.next() {
            match ts.next().map(|t| t.kind) {
                Some(Colon) => return true,
                Some(Comma) => {}
                _ => break,
            }
        }
        false
    }

    // After (x: T), a second group must introduce typed parameters
    // to continue a proof binder. Otherwise it is a call argument list.
    pub(super) fn typed_binder_group(&self) -> bool {
        let mut tokens = self.ast.tokens[self.pos.0 as usize + 1..].iter().peekable();
        tokens.next_if(|t| matches!(t.kind, LBrace | Implicit | Mut));
        tokens.find(|t| !matches!(t.kind, Ident | Inst | Hole | Comma))
            .is_some_and(|t| t.kind == Colon)
    }

    /// Whether `(x: a, y: b)` was a tuple and not the parameters of a
    /// function type or of a proof.
    pub(super) fn ends_named_tuple(&self, params: &[Node<Param>]) -> bool {
        params.len() > 1
            && params.iter().all(|p| p.kind.mode == Mode::Explicit)
            && params.windows(2).all(|two| two[0].kind.ty != two[1].kind.ty)
            && match self.kind() {
                Arrow | Turnstile => false,
                LParen => !self.typed_binder_group(),
                Ident | Hole => self.ast.tokens[self.pos.0 as usize..].iter().take(62)
                    .find(|t| !matches!(t.kind, Ident | Hole)).is_none_or(|t| t.kind != Turnstile),
                _ => true,
            }
    }

    pub(super) fn proof_binders(&self) -> bool {
        match self.ast[TokId(self.pos.0+1)].kind {
            Turnstile => true,
            Ident | Hole => self.ast.tokens[self.pos.0 as usize+2..].iter().take(62)
                .find(|t| !matches!(t.kind, Ident | Hole)).is_some_and(|t| t.kind == Turnstile),
            _ => false,
        }
    }

    // Keep λ usable as an ordinary identifier, including calls like λ(x).
    pub(super) fn lambda_start(&self) -> bool {
        if self.kind() != Ident { return false; }
        let next = self.ast[TokId(self.pos.0+1)].kind;
        matches!(next, Ident | By | Pub | Hole | LParen | LBrace | LAngle | LBracket | Nat | FatArrow)
            && matches!(&self.source[self.ast[self.pos].span], "λ" | "fun")
            && (next != Pub || self.lambda_ahead())
            && (!matches!(next, LParen | LBrace | LAngle | LBracket | Nat) || self.binder_start(2)
                || next == LBrace && matches!(&self.ast.tokens[self.pos.0 as usize+2..],
                    [Token { kind: Ident, .. }, Token { kind: RBrace, .. },
                     Token { kind: Ident | Hole | LBrace | FatArrow, .. }, ..])
                || self.lambda_ahead())
    }

    /// Whether names, patterns and binders lead from here to a `=>`.
    pub(super) fn lambda_ahead(&self) -> bool {
        let mut at = self.pos.0 as usize + 1;
        loop {
            match self.ast.tokens[at].kind {
                FatArrow => return true,
                Ident | By | Pub | Hole | Nat => at += 1,
                LParen | LBrace | LAngle | LBracket => match self.group_at(at) { Some((_, end)) => at = end, None => return false },
                _ => return false,
            }
        }
    }

    /// Whether the group that opens at `at` has a `:` of its own, and what is after it.
    pub(super) fn group_at(&self, at: usize) -> Option<(bool, usize)> {
        let (mut depth, mut typed) = (0usize, false);
        for (i, t) in self.ast.tokens[at..].iter().enumerate() {
            match t.kind {
                LParen | LBrace | LAngle | LBracket => depth += 1,
                RParen | RBrace | RAngle | RBracket => {
                    depth -= 1;
                    if depth == 0 { return Some((typed, at + i + 1)) }
                }
                Colon if depth == 1 => typed = true,
                Eof => return None,
                _ => {}
            }
        }
        None
    }

    /// Whether a parameter of a `λ` is a pattern, as in `λ (a, b) => a + b`.
    pub(super) fn parameter_pattern(&self) -> bool {
        let at = self.pos.0 as usize;
        let untyped = |at| self.group_at(at).is_some_and(|(typed, _)| !typed);
        match self.kind() {
            LAngle | LBracket | Nat => true,
            // `({x: A})` declares `x` too.
            LParen => untyped(at) && !(self.ast.tokens[at + 1].kind == LBrace && !untyped(at + 1)),
            LBrace => untyped(at) && !matches!(&self.ast.tokens[at + 1..], [Token { kind: Ident, .. }, Token { kind: RBrace, .. }, ..]),
            // `n (a, b)` are two parameters.
            Ident => matches!(self.ast.tokens[at..], [Token { span: name, .. }, Token { kind: LParen, span: open }, ..] if name.end == open.start) && untyped(at + 1),
            _ => false,
        }
    }

    /// `λ (a, b) => e` is `λ p => match p { (a, b) => e }`, for a name `p` that no
    /// source text can have.
    pub(super) fn lambda(&mut self, start: u32, params: Vec<Node<Param>>, mut body: ExprId) -> ExprId {
        for p in params.iter().rev() {
            let name = p.kind.name;
            if let Some(i) = self.taken_apart.iter().rposition(|x| x.0 == name.kind) {
                let pat = self.taken_apart.remove(i).1;
                let whole = self.push_node(Node { span: name.span, kind: Expr::Path(vec![name]) });
                let arm = Node { span: name.span, kind: Arm { pat, ih: None, body } };
                body = self.push(name.span.start, Expr::Match(whole, vec![], None, vec![arm]));
            }
        }
        self.push(start, Expr::Lambda(params, body))
    }

    pub(super) fn lambda_binders(&mut self, patterns: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        while matches!(self.kind(), LParen | LBrace | Ident | By | Hole)
            || self.kind() == Pub && matches!(self.ast[TokId(self.pos.0 + 1)].kind, LParen | LBrace | LAngle | LBracket | Ident | By | Pub | Hole | Nat | FatArrow)
            || patterns && self.parameter_pattern()
        {
            if patterns && self.parameter_pattern() {
                let pat = if self.kind() == LParen { self.binding_pattern()? } else { self.pattern()? };
                let name = Node { span: self.ast[pat].span, kind: SymId(self.ast.symbols.len() as u32) };
                self.ast.symbols.push(PART);
                self.taken_apart.push((name.kind, pat));
                self.inferred_param(params, name);
            } else if self.eat(LBrace) {
                if self.kind() == RBrace { return self.error("lambda parameter"); }
                if self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == RBrace {
                    let name = self.symbol();
                    self.inferred_param(params, name);
                    let param = &mut params.last_mut().unwrap().kind;
                    param.mode = Mode::Implicit;
                    param.braced = true;
                    self.bump();
                } else { self.param_list(RBrace, false, params)?; }
            } else if self.eat(LParen) {
                if self.kind() == RParen { return self.error("lambda parameter"); }
                self.param_list(RParen, false, params)?;
            } else {
                let name = self.symbol();
                self.inferred_param(params, name);
            }
        }
        Ok(())
    }

    /// `apply f(x);` in a block. The rest of the block proves the one goal that
    /// `f(x)` leaves, or each of them has a proof by its name, as in `?h := p;`.
    /// This reads to the end of the block.
    pub(super) fn apply(&mut self, start: u32) -> Parsed<ExprId> {
        let head = self.head(self.ast[TokId(self.pos.0-1)].span, ":apply");
        let value = self.expr()?;
        self.need(Semi, "; after apply")?;
        let below = (self.ast.exprs.len(), self.ast.stmts.len());
        let mut args = vec![self.node(self.ast[value].span.start, Arg { name: None, value })];
        let mut fills = Vec::new();
        while let Some((fill, proof)) = self.fill(0)? {
            // One that is not written above belongs to a parameter of `f`.
            if !self.put_goal(fill.name, proof)? {
                args.push(Node { span: fill.name.span, kind: Arg { name: Some(fill.name), value: proof } });
            }
            fills.push(fill);
        }
        if !self.eat(RBrace) {
            if args.len() > 1 { return self.error("another `?name := …;` or }. After `apply`, either every goal has a proof by its name, or the rest of the block proves the only one"); }
            let value = self.nested(|p| p.statements(p.start()))?;
            args.push(self.node(self.ast[value].span.start, Arg { name: None, value }));
        }
        let first = self.named_first(start, head, &args, below);
        let id = self.push(start, Expr::Call(head, args));
        if let Some(first) = first { self.ast.named_first.push((id, first)); }
        self.ast.syntax.push(Surface::Fills(id, fills));
        Ok(id)
    }

    /// `apply f; let m := o?; m + 1` can leave the function. So it is `let x := { let m := o?; m + 1 };
    /// apply f; x`, for a name `x` that no source text can have.
    pub(super) fn named_first(&mut self, start: u32, head: ExprId, args: &[Node<Arg>], (exprs, stmts): (usize, usize)) -> Option<ExprId> {
        let leaves = self.ast.stmts[stmts..].iter().any(|s| matches!(s.kind, Stmt::Return(_)))
            || self.ast.exprs[exprs..].iter().any(|x| match &x.kind {
                Expr::Try(_) => true,
                Expr::Path(p) => matches!(&p[..], [n] if matches!(self.ast[n.kind], "break" | "continue")),
                _ => false,
            });
        if !leaves { return None }
        let (mut binds, mut again) = (vec![], vec![args[0].clone()]);
        for arg in &args[1..] {
            let name = Node { span: arg.span, kind: SymId(self.ast.symbols.len() as u32) };
            self.ast.symbols.push(PART);
            self.ast.stmts.push(Node { span: arg.span, kind: Stmt::Bind { binding: Binding::Let, name, ty: None, value: arg.kind.value } });
            binds.push(StmtId(self.ast.stmts.len() as u32 - 1));
            let value = self.push_node(Node { span: arg.span, kind: Expr::Path(vec![name]) });
            again.push(Node { span: arg.span, kind: Arg { name: arg.kind.name, value } });
        }
        let call = self.push(start, Expr::Call(head, again));
        Some(self.push(start, Expr::Block(binds, Some(call))))
    }

    /// `?name := proof;` or `?name: T := proof;`, with the proof as it is checked.
    pub(super) fn fill(&mut self, at: usize) -> Parsed<Option<(Fill, ExprId)>> {
        if self.kind() != Question || self.ast[TokId(self.pos.0+1)].kind != Ident
            || !matches!(self.ast[TokId(self.pos.0+2)].kind, Define | Colon) { return Ok(None) }
        self.bump();
        let name = self.name()?;
        let colon = self.ast[self.pos].span;
        let ty = if self.eat(Colon) { Some(self.nested(|p| p.pratt(Context::Binding))?) } else { None };
        self.need(Define, "`:=`")?;
        let value = self.type_expr()?;
        self.need(Semi, ";")?;
        let proof = match ty { Some(ty) => self.ascription(self.ast[value].span.start, colon, value, ty), None => value };
        Ok(Some((Fill { at, name, ty, value }, proof)))
    }

    /// Put a proof where `?name` is written above it in this block. The
    /// statement and all names in scope are those of that place. `false` if
    /// there is no such place.
    pub(super) fn put_goal(&mut self, name: Name, proof: ExprId) -> Parsed<bool> {
        let same: Vec<_> = (self.block_goals..self.goals.len()).filter(|&i| self.goals[i].0.kind == name.kind).collect();
        let open: Vec<_> = same.iter().copied().filter(|&i| !self.goals[i].2).collect();
        let fail = |why| error_at(Token { span: name.span, kind: Ident }, why);
        match open[..] {
            [] if same.is_empty() => Ok(false),
            [] => fail("a goal that has no proof yet"),
            [i] => {
                let (name, at, _) = self.goals[i];
                self.goals[i].2 = true;
                self.ast.exprs[at.0 as usize].kind = Expr::Group(proof);
                self.ast.syntax.push(Surface::Goal(at, name));
                Ok(true)
            }
            _ => fail("a name that only one goal above has"),
        }
    }

    pub(super) fn record_update(&mut self, start: u32, lhs: ExprId) -> Parsed<ExprId> {
        let span = self.ast[TokId(self.pos.0-1)].span;
        let f = self.head(span, "RecordUpdate");
        self.bump();
        if self.kind() == RBrace { return self.error("updated field"); }
        let mut args = vec![Node {
            span: self.ast[lhs].span, kind: Arg { name: None, value: lhs },
        }];
        while !self.eat(RBrace) {
            let at = self.start();
            let name = self.name()?;
            let value = if self.eat(Assign) { self.type_expr()? }
                else { self.push(at, Expr::Path(vec![name])) };
            args.push(self.node(at, Arg { name: Some(name), value }));
            if self.eat(RBrace) { break; }
            self.need(Comma, ", or }")?;
        }
        Ok(self.push(start, Expr::Call(f, args)))
    }

    // Finish this call before descending into a block or control form.
    // In debug builds the prefix and reduction arms otherwise keep large
    // temporaries alive on the native stack at every nesting level.
    pub(super) fn operand(&mut self, context: Context, stack: &mut Vec<Frame>, delimiters: &mut usize) -> Parsed<Operand> {
        let start = self.start();
        let lhs = match self.kind() {
            LBrace if self.binder_start(1) && matches!(context, Context::Type | Context::Signature | Context::Fields) => {
                let span = self.bump().span;
                let mut params = Vec::new();
                self.param_list(RBrace, false, &mut params)?;
                self.need(Arrow, "-> after implicit binder")?;
                let pi = self.head(span, "Pi");
                stack.push(Frame::Binder(start, params, Some(pi)));
                return Ok(Operand::More);
            }
            LAngle => {
                let span = self.bump().span;
                let f = self.head(span, "AnonCtor");
                if !self.eat(RAngle) {
                    *delimiters += 1;
                    stack.push(Frame::Constructor(f, Vec::new()));
                    return Ok(Operand::More);
                }
                self.call(start, f, &[])
            }
            Invalid if matches!(&self.source[self.ast[self.pos].span], "∑" | "∏") => {
                let op = self.symbol();
                let name = if self.kind() == Hole { self.symbol() } else { self.name()? };
                if &self.source[self.ast[self.pos].span] == "∈" {
                    self.bump();
                    let from = self.expr()?;
                    self.need(Comma, ", after what the sum is over")?;
                    stack.push(Frame::Over(op, name, from));
                    return Ok(Operand::More);
                }
                let closed = self.eat(Le);
                if !closed { self.need(Lt, "`<`, `<=` or `∈` after the name")?; }
                let bound = self.expr()?;
                self.need(Comma, ", after bound")?;
                stack.push(Frame::Range(op, name, bound, closed));
                return Ok(Operand::More);
            }
            Invalid if &self.source[self.ast[self.pos].span] == "∀" => {
                let span = self.bump().span;
                if let Some((name, test)) = self.ranged()? {
                    stack.push(Frame::Each(span, true, name, test));
                    return Ok(Operand::More);
                }
                let params = self.quantified(": after universal binder")?;
                stack.push(Frame::Binder(start, params, Some(self.head(span, "Pi"))));
                return Ok(Operand::More);
            }
            Exists => {
                let span = self.bump().span;
                if let Some((name, test)) = self.ranged()? {
                    stack.push(Frame::Each(span, false, name, test));
                    return Ok(Operand::More);
                }
                for param in self.quantified(": after existential binder")? {
                    let ty = param.kind.ty;
                    let head = self.head(span, "Exists");
                    let arg = Node { span: self.ast[ty].span, kind: Arg { name: None, value: ty } };
                    let f = self.push(start, Expr::Generic(head, vec![arg], false));
                    stack.push(Frame::Binder(start, vec![param], Some(f)));
                }
                return Ok(Operand::More);
            }
            Lt | LeftArrow if self.bind_arrow()
                && (matches!(stack.last(), Some(Frame::Call(..) | Frame::Parens(..))) || context == Context::Statement && stack.is_empty()) => {
                if self.bump().kind == Lt { self.bump(); }
                stack.push(Frame::Action(start));
                return Ok(Operand::More);
            }
            // `(<)` is `λ x y => x < y`, and so is the `<` in `Decidable(<)`.
            _ if matches!(stack.last(), Some(Frame::Call(..) | Frame::Parens(..)))
                && self.ast.tokens.get(self.pos.0 as usize + 1).is_some_and(|t| matches!(t.kind, Comma | RParen)) && let Some(id) = self.sign_alone() => id,
            // A bare operator in an argument slot denotes the operation.
            Plus | Minus | Star | Slash | Percent | Then | Compose | Approx | Divides | Lt | Le | Ge | Concat | Invalid | Or | And
                if &self.source[self.ast[self.pos].span] != "·" && matches!(self.ast[TokId(self.pos.0+1)].kind, Comma | RParen)
                    && (matches!(stack.last(), Some(Frame::Call(..) | Frame::Parens(..))) ||
                        self.pos.0 > 0 && self.ast[TokId(self.pos.0-1)].kind == Define) => {
                let op = self.operator_name()?;
                self.push(start, Expr::Path(vec![op]))
            }
            // Reuse the explicit binder stack for block continuations.
            // A formatted Bind::seq must cost one nesting level per bind.
            Pipe if self.absolute() => {
                let bar = self.bump().span;
                let x = self.nested(|p| p.pratt(Context::LambdaType))?;
                self.need(Pipe, "| after the number")?;
                let f = self.head(bar, "|x|");
                self.call(start, f, &[x])
            }
            Pipe => return self.error("`λ x => body` (legacy `|x| body` pipe lambdas were removed)"),
            Invalid if &self.source[self.ast[self.pos].span] == "&"
                && self.ast[TokId(self.pos.0+1)].kind == Mut => {
                self.bump();
                self.bump();
                let steady = self.kind() == Ident && self.word() == "steady"
                    && self.starts_type_at(TokId(self.pos.0 + 1));
                if steady { self.bump(); }
                let f = self.head(self.node(start, ()).span, "RefMut");
                stack.push(Frame::Borrow(f, steady));
                return Ok(Operand::More);
            }
            Invalid if matches!(&self.source[self.ast[self.pos].span], "~" | "↑") => {
                let op = self.symbol();
                stack.push(Frame::Pull(self.push(start, Expr::Path(vec![op]))));
                return Ok(Operand::More);
            }
            Invalid if &self.source[self.ast[self.pos].span] == "&" => {
                let span = self.bump().span;
                stack.push(Frame::Pull(self.head(span, "&")));
                return Ok(Operand::More);
            }
            Minus | Bang => {
                let op = if self.bump().kind == Minus { Unary::Neg } else { Unary::Not };
                stack.push(Frame::Prefix(start, op));
                return Ok(Operand::More);
            }
            Not => {
                let span = self.bump().span;
                stack.push(Frame::Not(self.head(span, "Not")));
                return Ok(Operand::More);
            }
            LParen => {
                let span = self.bump().span;
                if self.binder_start(0) {
                    // A single x : T is also an ascription before a
                    // call, projection, infix operator or closing delimiter.
                    let colon = self.ast[TokId(self.pos.0+1)].span;
                    let mut params = Vec::new();
                    self.param_list(RParen, false, &mut params)?;
                    if self.ends_named_tuple(&params) {
                        let id = self.push(start, Expr::Tuple(params.iter().map(|p| p.kind.ty).collect()));
                        self.ast.labels.push((id, params.iter().map(|p| p.kind.name).collect()));
                        self.ast.syntax.push(Surface::NamedTuple(id, params));
                        id
                    } else if let [param] = params.as_slice()
                        && (infix(self.kind()).is_some() && self.kind() != Arrow
                            || self.kind() == LParen && !self.typed_binder_group()
                            || self.kind() == Invalid && (self.inverse() || self.transposed() || self.symbol_infix(0).is_some())
                            || self.kind() == LBrace && (!stack.is_empty() || matches!(context, Context::Value | Context::WhileGuard | Context::Capture))
                            || matches!(self.kind(), Pipe | Then | Compose | Concat | Approx | LBracket | Scope
                                | Assign | Dot | RParen | Comma | RBracket | RAngle | Semi | Question | RBrace | FormatMiddle | FormatEnd))
                    {
                        let name = param.kind.name;
                        let kind = if self.ast[name.kind] == "_" { Expr::Hole(None) }
                            else { Expr::Path(vec![name]) };
                        let value = self.push_node(Node { span: name.span, kind });
                        self.ascription(start, colon, value, param.kind.ty)
                    } else {
                        // Only a single group can introduce a Pi domain.
                        let pi = if matches!(self.kind(), LParen | Ident | Hole | Turnstile) {
                            self.lambda_binders(false, &mut params)?;
                            self.need(Turnstile, "⊢ after proof binders")?;
                            None
                        } else {
                            self.need(Arrow, "-> after dependent binder")?;
                            Some(self.head(span, "Pi"))
                        };
                        stack.push(Frame::Binder(start, params, pi));
                        return Ok(Operand::More);
                    }
                } else if !self.eat(RParen) {
                    *delimiters += 1;
                    stack.push(Frame::Parens(start, Vec::new()));
                    return Ok(Operand::More);
                } else { self.push(start, Expr::Tuple(Vec::new())) }
            }
            Sort => {
                self.bump();
                if self.eat(LParen) {
                    *delimiters += 1;
                    stack.push(Frame::Sort(start));
                    return Ok(Operand::More);
                }
                self.push(start, Expr::Sort(None))
            }
            Ident if self.ast[TokId(self.pos.0+1)].kind == LBrace && self.word() == "calc"
                && !Self::record_fields(&self.ast.tokens[self.pos.0 as usize+1..])
                && (context == Context::Statement || matches!(self.ast[TokId(self.pos.0-1)].kind,
                    LBrace | FatArrow | LParen | Comma | Assign | Define | Return | Turnstile))
                => self.calculation()?,
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.word() == "impl" => self.opaque()?,
            Ident | Hole if self.proof_binders() => {
                let mut params = Vec::new();
                self.lambda_binders(false, &mut params)?;
                self.need(Turnstile, "⊢ after proof binders")?;
                stack.push(Frame::Binder(start, params, None));
                return Ok(Operand::More);
            }
            Ident if self.lambda_start() => {
                let sign = self.bump().span;
                let mut params = Vec::new();
                // `λ => e` is a function of `Unit`.
                if self.kind() == FatArrow {
                    let name = self.intern_name(sign, "_");
                    let ty = self.head(sign, "Unit");
                    params.push(Node { span: sign, kind: Param { generic: false, braced: false, mode: Mode::Explicit, name, ty } });
                }
                self.lambda_binders(true, &mut params)?;
                self.need(FatArrow, "=> after lambda parameters")?;
                if matches!(stack.last(), Some(Frame::Angles(..))) || self.kind() == LBrace && matches!(stack.last(), Some(Frame::Call(..))) {
                    stack.push(Frame::Binder(start, params, None));
                    return Ok(Operand::More);
                }
                let body = self.scoped(Self::type_expr)?;
                self.lambda(start, params, body)
            }
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("induct") => {
                let word = self.ast[TokId(self.pos.0-1)];
                let target = self.expr()?;
                // One goal for each branch of `f` is another thing, which
                // doesn't exist yet. This would only look at the value.
                if !matches!(self.ast[target].kind, Expr::Path(_)) {
                    return error_at(word, "`match f(x) { … }`, since there is no induction along a function yet and only a variable can follow `induct`")
                }
                self.need(LBrace, "{ after induction target")?;
                let arms = self.list(RBrace, Self::arm)?;
                let id = self.push(start, Expr::Match(target, vec![], None, arms));
                self.ast.syntax.push(Surface::Induction(id));
                id
            }
            Fn | By | Pub | Theorem | Inductive | Where if matches!(self.ast[TokId(self.pos.0+1)].kind,
                LParen | Dot | RParen | Comma | Semi | RBrace | RAngle | RBracket | Plus | Ne | Eq | Assign | FatArrow)
                || self.kind() == Fn && self.ast[TokId(self.pos.0+1)].kind == LBrace
                || self.kind() == By && (infix(self.ast[TokId(self.pos.0+1)].kind).is_some()
                    || context == Context::Goal && self.ast[TokId(self.pos.0+1)].kind == LBrace) => {
                let name = self.symbol();
                self.push(start, Expr::Path(vec![name]))
            }
            Ident | Inst | Var | Const => {
                let path = self.path()?;
                // Named arguments take priority inside calls.
                if let (Some(Frame::Call(_, _, slot @ None)), [name]) =
                    (stack.last_mut(), path.as_slice())
                    && (self.eat(Assign) || self.eat(Define))
                {
                    *slot = Some(*name);
                    return Ok(Operand::More);
                }
                self.push(start, Expr::Path(path))
            }
            // Keep nested blocks off the control-expression stack.
            LBrace => return Ok(Operand::Block),
            _ => return Ok(Operand::Atom),
        };
        Ok(Operand::Ready(lhs))
    }

    // A comma leaves the partial frame pending and requests another operand.
    #[inline]
    pub(super) fn reduce(&mut self, frame: Frame, lhs: ExprId, stack: &mut Vec<Frame>,
              delimiters: &mut usize, angle_depths: &mut Vec<usize>) -> Parsed<Option<ExprId>> {
        let start = self.ast[lhs].span.start;
        let value = match frame {
            Frame::Borrow(f, steady) => {
                let id = self.call(self.ast[f].span.start, f, &[lhs]);
                self.ast.syntax.push(Surface::BorrowMut(id));
                if steady {
                    self.ast.syntax.push(Surface::ParamResource(id, ResourceParam::Steady));
                }
                id
            }
            Frame::Action(at) => self.action(at, lhs),
            Frame::Not(f) | Frame::Pull(f) => self.call(self.ast[f].span.start, f, &[lhs]),
            Frame::Range(op, name, bound, closed) => {
                let ty = self.head(name.span, "Nat");
                let param = Node { span: name.span, kind: Param {
                    generic: false, braced: false, mode: Mode::Explicit, name, ty,
                }};
                let body = self.push(name.span.start, Expr::Lambda(vec![param], lhs));
                let f = self.push(op.span.start, Expr::Path(vec![op]));
                let id = self.call(op.span.start, f, &[bound, body]);
                self.ast.syntax.push(Surface::Range(id, op, closed));
                id
            }
            Frame::Over(op, name, from) => {
                let mut params = vec![];
                self.inferred_param(&mut params, name);
                let body = self.push(name.span.start, Expr::Lambda(params, lhs));
                let method = self.intern_name(op.span, if self.ast[op.kind] == "∑" { "sum" } else { "prod" });
                let f = self.push_node(Node { span: self.ast[from].span, kind: Expr::Project(from, method) });
                let id = self.call(op.span.start, f, &[body]);
                self.ast.syntax.push(Surface::Over(id, op));
                id
            }
            Frame::Each(at, all, name, test) => {
                let inside = self.lifts.partition_point(|l| l.name.span.start < at.start);
                let body = self.run_first(inside, lhs);
                let ty = self.push_node(Node { span: self.ast[test].span, kind: Expr::Ranged(test) });
                let param = |name: Name, ty| Node { span: name.span, kind: Param { generic: false, braced: false, mode: Mode::Explicit, name, ty } };
                let known = self.intern_name(self.ast[test].span, "_");
                let family = self.push(at.start, Expr::Lambda(vec![param(known, test)], body));
                let (head, inner) = if all {
                    let pi = self.head(at, "Pi");
                    (pi, self.call(at.start, pi, &[family]))
                } else {
                    let head = self.head(at, "Exists");
                    let arg = Node { span: self.ast[ty].span, kind: Arg { name: None, value: ty } };
                    (self.push(at.start, Expr::Generic(head, vec![arg], false)), self.push(at.start, Expr::Within(family)))
                };
                let family = self.push(at.start, Expr::Lambda(vec![param(name, ty)], inner));
                let id = self.call(at.start, head, &[family]);
                self.ast.syntax.push(Surface::Each(id, all));
                id
            }
            Frame::Binder(at, params, pi) => {
                let inside = self.lifts.partition_point(|l| l.name.span.start < at);
                let lhs = self.run_first(inside, lhs);
                let family = self.lambda(at, params, lhs);
                if let Some(f) = pi { self.call(at, f, &[family]) } else { family }
            }
            Frame::Prefix(at, op) => self.push(at, Expr::Unary(op, lhs)),
            Frame::Operator(x, f, _) if matches!(&self.ast[f].kind, Expr::Path(p) if self.ast[p[0].kind] == "∉") => {
                let (start, sign) = (self.ast[x].span.start, self.ast[f].span);
                let member = self.head(sign, "∈");
                let inner = self.call(start, member, &[x, lhs]);
                let not = self.head(sign, "Not");
                let id = self.call(start, not, &[inner]);
                self.ast.syntax.push(Surface::NotIn(id));
                id
            }
            Frame::Operator(x, f, _) => self.call(self.ast[x].span.start, f, &[x, lhs]),
            Frame::Infix(x, op, _) =>
                self.push(self.ast[x].span.start, Expr::Binary(op, x, lhs)),
            Frame::Sort(at) => {
                *delimiters -= 1;
                self.need(RParen, ")")?;
                self.push(at, Expr::Sort(Some(lhs)))
            }
            Frame::Constructor(f, mut xs) => {
                xs.push(lhs);
                if self.eat(Comma) && self.kind() != RAngle {
                    stack.push(Frame::Constructor(f, xs));
                    return Ok(None);
                }
                *delimiters -= 1;
                self.need(RAngle, "⟩")?;
                self.call(self.ast[f].span.start, f, &xs)
            }
            Frame::Parens(at, xs) if xs.is_empty() && self.kind() == Colon => {
                let colon = self.bump().span;
                let ty = self.type_expr()?;
                self.need(RParen, ")")?;
                *delimiters -= 1;
                self.ascription(at, colon, lhs, ty)
            }
            Frame::Parens(at, mut xs) => {
                let comma = self.eat(Comma);
                xs.push(lhs);
                if comma && self.kind() != RParen {
                    stack.push(Frame::Parens(at, xs));
                    return Ok(None);
                }
                *delimiters -= 1;
                self.need(RParen, ")")?;
                let group = xs.len() == 1 && !comma;
                self.push(at, if group { Expr::Group(lhs) } else { Expr::Tuple(xs) })
            }
            Frame::Call(f, mut args, name) => {
                let at = name.map_or(start, |n| n.span.start);
                args.push(self.node(at, Arg { name, value: lhs }));
                if self.eat(Comma) && self.kind() != RParen {
                    stack.push(Frame::Call(f, args, None));
                    return Ok(None);
                }
                *delimiters -= 1;
                self.need(RParen, ")")?;
                self.applied(f, |f| Expr::Call(f, args))
            }
            Frame::Angles(f, mut args, scoped) => {
                args.push(self.node(start, Arg { name:None, value:lhs }));
                if self.eat(Comma) && self.kind() != Gt {
                    stack.push(Frame::Angles(f,args,scoped));
                    return Ok(None);
                }
                self.need(Gt, ">")?;
                angle_depths.pop();
                self.applied(f, |f| Expr::Generic(f,args,scoped))
            }
            Frame::Levels(f, mut levels) => {
                levels.push(lhs);
                if self.eat(Comma) && self.kind() != RBracket {
                    stack.push(Frame::Levels(f, levels));
                    return Ok(None);
                }
                *delimiters -= 1;
                self.need(RBracket, "]")?;
                self.push(self.ast[f].span.start, Expr::Universes(f, levels))
            }
        };
        Ok(Some(value))
    }

    /// `f` with arguments. In `by f::<Nat>(x)` they belong to `f`, and not to `by f`.
    pub(super) fn applied(&mut self, f: ExprId, with: impl FnOnce(ExprId) -> Expr) -> ExprId {
        let start = self.ast[f].span.start;
        match self.ast[f].kind {
            Expr::By(inside) if matches!(self.ast[inside].kind, Expr::Path(_) | Expr::Generic(..)) => {
                let call = self.push(self.ast[inside].span.start, with(inside));
                self.push(start, Expr::By(call))
            }
            _ => self.push(start, with(f)),
        }
    }

    pub(super) fn pratt(&mut self, mut context: Context) -> Parsed<ExprId> {
        // Consuming an equation changes only the next top-level separator.
        // Nested operands still inherit the goal or binding's type context.
        let mut equation = false;
        let mut angle_depths = std::mem::take(&mut self.angles);
        let mut delimiters = 0usize;
        let mut stack = std::mem::take(&mut self.frames);
        let mut given = self.given.take();
        'operand: loop {
            // Recursive prefix operands keep the binder and parameter parser
            // active as well. Count that frame only while reading the prefix.
            let mut lhs = if let Some(lhs) = given.take() { lhs } else if self.kind() == Ident && match self.ast[TokId(self.pos.0+1)].kind {
                Ident | Hole | By | Pub | Turnstile | LBrace | LBracket | Assign | Define => false,
                LParen | LAngle | Nat | FatArrow => !matches!(self.word(), "λ" | "fun"),
                _ => true,
            } {
                // An ordinary name with no contextual prefix or argument label.
                if self.ast[TokId(self.pos.0+1)].kind == Scope {
                    let at = self.start();
                    let path = self.path()?;
                    self.push(at, Expr::Path(path))
                } else {
                    let name = self.symbol();
                    self.push_node(Node { span: name.span, kind: Expr::Path(vec![name]) })
                }
            } else {
                self.depth += 1;
                let operand = self.operand(context, &mut stack, &mut delimiters);
                self.depth -= 1;
                match operand? {
                    Operand::More => continue,
                    Operand::Block => self.block_body()?,
                    Operand::Atom => self.atom(context == Context::Statement && stack.is_empty())?,
                    Operand::Ready(id) => id,
                }
            };

            loop {
                // Expression terminators never start a postfix or infix.
                // Reduce immediately, including inside nested argument lists.
                if matches!(self.kind(), Comma | RParen | RBrace | RBracket | Semi) {
                    let Some(frame) = stack.pop() else {
                        self.frames = stack;
                        self.angles = angle_depths;
                        return Ok(lhs);
                    };
                    let Some(id) = self.reduce(frame, lhs, &mut stack, &mut delimiters, &mut angle_depths)? else {
                        continue 'operand;
                    };
                    lhs = id;
                    continue;
                }
                let start = self.ast[lhs].span.start;
                match self.kind() {
                    LBrace if context != Context::Fields && !(context == Context::Requirement && stack.is_empty())
                        && matches!(self.ast[lhs].kind, Expr::Path(_) | Expr::Generic(..))
                        && Self::record_fields(&self.ast.tokens[self.pos.0 as usize..]) =>
                    {
                        self.bump();
                        let args = self.list(RBrace, |p| {
                            let at = p.start();
                            let field = p.name()?;
                            let name = Some(field);
                            let value = if p.eat(Colon) { p.type_expr()? }
                                else { p.push(at, Expr::Path(vec![field])) };
                            Ok(p.node(at, Arg { name, value }))
                        })?;
                        lhs = self.push(start, Expr::Call(lhs, args));
                        continue;
                    }
                    Ident if self.ast[TokId(self.pos.0+1)].kind == LBrace && self.keyword("with") => {
                        lhs = self.record_update(start, lhs)?;
                        continue;
                    }
                    LParen if context == Context::Requirement && stack.is_empty()
                        && (matches!(self.ast[TokId(self.pos.0+1)].kind, RParen | Implicit | Inst | Mut | LBrace)
                            || self.binder_start(1)) => {}
                    LBracket => {
                        let span = self.bump().span;
                        let mut index = self.nested(|p| p.pratt(Context::Value))?;
                        // `A[i, j]` is `A[(i, j)]`.
                        if self.kind() == Comma {
                            let at = self.ast[index].span.start;
                            let mut parts = vec![index];
                            while self.eat(Comma) { parts.push(self.nested(|p| p.pratt(Context::Value))?); }
                            index = self.push(at, Expr::Tuple(parts));
                        }
                        self.need(RBracket, "] after index")?;
                        let f = self.head(span, "Index");
                        lhs = self.call(start, f, &[lhs, index]);
                        self.ast.syntax.push(Surface::Index(lhs));
                        continue;
                    }
                    Scope | Lt if self.generic_start(lhs, context) => {
                        let scoped = self.eat(Scope);
                        self.bump();
                        angle_depths.push(delimiters);
                        let two = self.ast.tokens.get(self.pos.0 as usize + 1).is_some_and(|t| t.kind == Comma);
                        stack.push(Frame::Angles(lhs, Vec::with_capacity(if two { 2 } else { 1 }), scoped));
                        continue 'operand;
                    }
                    LParen => {
                        self.bump();
                        if !self.eat(RParen) {
                            delimiters += 1;
                            let single = self.ast.tokens.get(self.pos.0 as usize + 1).is_some_and(|t| t.kind == RParen);
                            stack.push(Frame::Call(lhs, Vec::with_capacity(if single { 1 } else { 2 }), None));
                            continue 'operand;
                        }
                        lhs = self.applied(lhs, |f| Expr::Call(f, Vec::new()));
                        continue;
                    }
                    Dot if self.ast[TokId(self.pos.0+1)].kind != Dot => {
                        self.bump();
                        if self.eat(LBracket) {
                            delimiters += 1;
                            stack.push(Frame::Levels(lhs, Vec::new()));
                            continue 'operand;
                        }
                        if !matches!(self.kind(), Ident | Nat | By | Inst | Var | Const | Implicit | Where) { return self.error("field"); }
                        let field = self.symbol();
                        lhs = self.push(start, Expr::Project(lhs, field));
                        continue;
                    }
                    Invalid if self.inverse() || self.transposed() => {
                        let op = self.operator_name()?;
                        let f = self.push_node(Node { span: op.span, kind: Expr::Path(vec![op]) });
                        lhs = self.call(start, f, &[lhs]);
                        continue;
                    }
                    Question => {
                        self.bump();
                        self.ast.exits = true;
                        lhs = self.push(start, Expr::Try(lhs));
                        continue;
                    }
                    _ => {}
                }

                let min = match stack.last() {
                    // `&mut A × B` lends the pair.
                    Some(Frame::Borrow(..)) if &self.source[self.ast[self.pos].span] == "×" => 11,
                    Some(Frame::Prefix(..) | Frame::Pull(_) | Frame::Borrow(..)) => 13,
                    Some(Frame::Range(..) | Frame::Over(..)) => 6,
                    Some(Frame::Not(_)) => 5,
                    Some(Frame::Infix(_, _, power) | Frame::Operator(_, _, power)) => *power,
                    _ => 0,
                };
                let k = match self.kind() {
                    // `impl Show → ℕ` is a function from it.
                    k if context == Context::Opaque && stack.is_empty() && k != Plus => Eof,
                    Arrow if context == Context::Requirement && stack.is_empty() => Eof,
                    Plus | Minus | Star | Slash if context == Context::Statement && delimiters == 0
                        && self.ast[TokId(self.pos.0+1)].kind == Assign => Eof,
                    Lt if context == Context::Binding && delimiters == 0 && self.bind_arrow() => Eof,
                    Gt if angle_depths.last() == Some(&delimiters) || (context == Context::Bound && delimiters == 0) => Eof,
                    Assign if min > 5 => Assign,
                    Assign if delimiters > 0 && (matches!(stack.last(), Some(Frame::Binder(..) | Frame::Parens(..)))
                        || matches!(self.ast[lhs].kind, Expr::Call(..))
                        || matches!(self.ast[lhs].kind, Expr::Group(_))) => Eq,
                    Assign if !angle_depths.is_empty() => Eq,
                    // The name in `f(x = v)` was read before this, and `f(x + 1 = v)` has none.
                    Assign if delimiters > 0 && (context != Context::Value || matches!(stack.last(), Some(Frame::Infix(..) | Frame::Call(..)))) => Eq,
                    // The value of a `have` comes after a `:=`, and that was seen at the first `=`.
                    Assign if equation && context == Context::Binding => Eq,
                    Assign if !equation && self.equality(context) => {
                        // A second top-level '=' introduces the legacy proof.
                        if context == Context::Statement { context = Context::Type; }
                        equation = matches!(context, Context::Goal | Context::Binding);
                        Eq
                    }
                    Assign => { context = Context::Value; Assign }
                    k => k,
                };
                // The asymmetric powers of ++ admit it on the RHS of + but not of *.
                // Keep shifts split in the lexer so a generic closer always wins.
                if let Some((name, right)) = match k {
                    Dot if min <= 4 && self.ast[TokId(self.pos.0+1)].kind == Dot
                        && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start => Some(("..", 5)),
                    Concat if min <= 11 => Some(("Concat", 10)),
                    Pipe if min <= 1 && self.ast[TokId(self.pos.0+1)].kind == Minus
                        && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start => Some(("|-", 1)),
                    Pipe if min <= 6 && self.ast[TokId(self.pos.0+1)].kind != RAngle && (delimiters > 0 || context != Context::LambdaType
                        && !(context == Context::Capture && matches!(&self.ast.tokens[self.pos.0 as usize+1..],
                            [Token { kind: Ident, .. }, Token { kind: Pipe, .. }, Token { kind: LBrace, .. }, ..])))
                        => Some(("|", 7)),
                    Lt | Gt if min <= 9 && self.ast[TokId(self.pos.0+1)].kind == k
                        && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start => {
                        Some((if k == Lt { "<<" } else { ">>" }, 10))
                    }
                    Approx if min <= 5 => Some(("Same", 6)),
                    // `-x ^ 2` is `-(x ^ 2)`.
                    Invalid if min <= 12 || matches!(stack.last(), Some(Frame::Prefix(_, Unary::Neg))) && &self.source[self.ast[self.pos].span] == "^"
                        => self.symbol_infix(min),
                    _ => None,
                } {
                    let mut span = self.bump().span;
                    if matches!(k, Lt | Gt | Dot) || name == "|-" { span.end = self.bump().span.end; }
                    // `x ⋄ y` is `op(x, y)` where a parameter is written `op as ⋄`.
                    let head = match self.diamonds.last() {
                        Some(&op) if name == DIAMOND => self.push_node(Node { span, kind: Expr::Path(vec![Node { span, kind: op }]) }),
                        _ => self.head(span, name),
                    };
                    stack.push(Frame::Operator(lhs, head, right));
                    continue 'operand;
                }
                if let Some((op, left, right)) = infix(k) && left >= min {
                    self.bump();
                    // A weaker connective starts a new proposition in the goal.
                    if context == Context::Goal && left < 5 && delimiters == 0 && angle_depths.is_empty() {
                        equation = false;
                    }
                    stack.push(Frame::Infix(lhs, op, right));
                    continue 'operand;
                }

                let Some(frame) = stack.pop() else {
                    self.frames = stack;
                    self.angles = angle_depths;
                    return Ok(lhs);
                };
                let Some(id) = self.reduce(frame, lhs, &mut stack, &mut delimiters, &mut angle_depths)? else {
                    continue 'operand;
                };
                lhs = id;
            }
        }
    }

    // (e : T) checks e at T via a scoped typed let. Bind the colon
    // token itself, which cannot collide with a source identifier.
    pub(super) fn ascription(&mut self, start: u32, colon: Span, value: ExprId, ty: ExprId) -> ExprId {
        let name = self.intern_name(colon, ":");
        let id = StmtId(self.ast.stmts.len() as u32);
        self.ast.stmts.push(self.node(start, Stmt::Bind {
            binding: Binding::Let, name, ty: Some(ty), value,
        }));
        let result = self.push_node(Node { span: colon, kind: Expr::Path(vec![name]) });
        self.push(start, Expr::Block(vec![id], Some(result)))
    }

    pub(super) fn collection(&mut self, start: u32) -> Parsed<ExprId> {
        let open = self.bump().span;
        if self.eat(RBracket) { return Ok(self.head(self.node(start, ()).span, "Nil")); }
        let first = self.type_expr()?;
        if self.eat(Semi) {
            let len = self.expr()?;
            self.need(RBracket, "] after the length of an array")?;
            let f = self.head(open, "Array");
            let args = [first, len].map(|value| Node { span: self.ast[value].span, kind: Arg { name: None, value } });
            return Ok(self.push(start, Expr::Generic(f, args.into(), false)));
        }
        let mut items = vec![first];
        let mut rest = None;
        while self.eat(Comma) && self.kind() != RBracket {
            if self.eat(Dot) {
                self.need(Dot, ".. before list tail")?;
                rest = Some(self.expr()?);
                break;
            }
            items.push(self.type_expr()?);
        }
        self.need(RBracket, "]")?;
        let close = self.ast[TokId(self.pos.0 - 1)].span;
        let mut tail = rest.unwrap_or_else(|| self.head(close, "Nil"));
        for (i, item) in items.into_iter().enumerate().rev() {
            let span = if i == 0 { open } else { self.ast[item].span };
            let f = self.head(span, "Cons");
            tail = self.call(span.start, f, &[item, tail]);
        }
        Ok(tail)
    }

    pub(super) fn atom(&mut self, statement: bool) -> Parsed<ExprId> {
        let start = self.start();
        let kind = match self.kind() {
            Squash => {
                let span = self.bump().span;
                let f = self.head(span, "Squash");
                let ty = self.type_expr()?;
                self.need(Squash, "closing ∥")?;
                return Ok(self.call(start, f, &[ty]));
            }
            LBracket => return self.collection(start),
            Nat => Expr::Nat(self.symbol().kind),
            Str => {
                let literal = self.symbol();
                if self.ast[literal.kind].starts_with('\'') {
                    self.ast.syntax.push(Surface::Character(ExprId(self.ast.exprs.len() as u32)));
                }
                Expr::Str(literal.kind)
            }
            Format => {
                self.whole_braces()?;
                Expr::Format(vec![], self.symbol().kind)
            }
            FormatStart => {
                let mut values = vec![];
                loop {
                    self.whole_braces()?;
                    let text = self.symbol().kind;
                    if self.kind() == FormatEnd { return self.error("a value between the braces. Write `{{` and `}}` for the braces themselves") }
                    values.push((text, self.scoped(Self::expr)?));
                    match self.kind() {
                        FormatMiddle => {}
                        FormatEnd => break,
                        Colon => return self.error("}. A width or a base is a call, as in `{n.hex(8)}`"),
                        _ => return self.error("} after a value in f\"…\""),
                    }
                }
                self.whole_braces()?;
                Expr::Format(values, self.symbol().kind)
            }
            Hole if self.end_above => { let span = self.bump().span; return Ok(self.head(span, ":end")) }
            Hole => { self.bump(); Expr::Hole(None) }
            Question => {
                self.bump();
                if self.kind() == RBrace {
                    self.ast.syntax.push(Surface::QuestionHole(ExprId(self.ast.exprs.len() as u32)));
                    Expr::Hole(None)
                } else {
                    let name = self.name()?;
                    self.goals.push((name, ExprId(self.ast.exprs.len() as u32), false));
                    Expr::Hole(Some(name))
                }
            }
            At => {
                self.bump();
                let at = self.start();
                let path = self.path()?;
                let f = self.push(at, Expr::Path(path));
                Expr::Unary(Unary::Explicit, f)
            }
            If => {
                self.bump();
                let mut equation = None;
                let pat = if self.eat(Let) {
                    if self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Colon {
                        equation = Some(self.symbol());
                        self.bump();
                    }
                    let pat = self.pattern()?;
                    if !self.eat(Define) { self.need(Assign, ":= or = after pattern")?; }
                    Some(pat)
                } else { None };
                let prefix = if pat.is_none() && self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Colon {
                    let name = self.symbol();
                    self.bump();
                    Some(name)
                } else { None };
                let cond = self.nested(|p| p.pratt(Context::Capture))?;
                // The two-arm match used for if let has no capture binder.
                if pat.is_some() && self.kind() == Pipe {
                    return self.error("{ after if let scrutinee (captures are unsupported)");
                }
                let capture = if prefix.is_none() && self.kind() == Pipe { Some(self.capture()?) } else { prefix };
                let yes = self.block()?;
                let no = if statement && self.kind() != Else {
                    self.push(self.ast[yes].span.start, Expr::Block(vec![], None))
                } else {
                    self.need(Else, "else")?;
                    if self.kind() == If { self.nested(|p| p.atom(statement))? } else { self.block()? }
                };
                if let Some(pat) = pat {
                    let wild = PatId(self.ast.patterns.len() as u32);
                    self.ast.patterns.push(Node { span: self.ast[no].span, kind: Pattern::Wild });
                    if let Some(name) = equation { self.ast.equations.push((ExprId(self.ast.exprs.len() as u32), name)); }
                    let arm = |pat, body: ExprId| Node { span: self.ast[body].span, kind: Arm { pat, ih: None, body } };
                    Expr::Match(cond, vec![], None, vec![arm(pat, yes), arm(wild, no)])
                } else {
                    if prefix.is_some() {
                        self.ast.syntax.push(Surface::PrefixCapture(ExprId(self.ast.exprs.len() as u32)));
                    }
                    Expr::If { cond, capture, yes, no }
                }
            }
            Match => {
                self.bump();
                let binding = self.bind_arrow();
                if binding && self.bump().kind == Lt { self.bump(); }
                // `match h: value` gives each arm the equation `h`.
                let equation = if self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Colon {
                    let name = self.symbol();
                    self.bump();
                    if self.kind() == Pipe || self.lambda_start() { return self.error(RESULT) }
                    Some(name)
                } else { None };
                let scrutinee = if self.kind() == By && self.ast[TokId(self.pos.0+1)].kind == LBrace {
                    let name = self.symbol();
                    self.push(name.span.start, Expr::Path(vec![name]))
                } else if binding { self.type_expr()? } else { self.expr()? };
                let generalizing = if self.keyword("generalizing") {
                    self.need(LParen, "(")?;
                    if self.kind() == RParen { return self.error("local name"); }
                    self.list(RParen, Self::name)?
                } else { Vec::new() };
                if self.kind() == Colon { return self.error(RESULT) }
                let motive = if self.keyword("as") { Some(self.type_expr()?) } else { None };
                self.need(LBrace, "{")?;
                let arms = self.list(RBrace, Self::arm)?;
                let id = ExprId(self.ast.exprs.len() as u32);
                if binding {
                    return Ok(self.binding_match(start, scrutinee, generalizing, motive, arms, equation));
                }
                if let Some(name) = equation { self.ast.equations.push((id, name)); }
                Expr::Match(scrutinee, generalizing, motive, arms)
            }
            Corec => {
                self.bump();
                let target = self.path()?;
                let init = self.expr()?;
                let fields = self.fields(FatArrow)?;
                Expr::Corec { target, init, fields }
            }
            By => {
                self.bump();
                if self.kind() == LBrace { Expr::By(self.block()?) }
                else if self.kind() == Ident && self.word() == "calc"
                    && self.ast[TokId(self.pos.0 + 1)].kind == LBrace
                    && !Self::record_fields(&self.ast.tokens[self.pos.0 as usize + 1..])
                {
                    Expr::By(self.calculation()?)
                } else {
                    let at = self.start();
                    let name = self.path()?;
                    let f = self.push(at, Expr::Path(name));
                    if self.eat(LParen) {
                        let args = self.list(RParen, |p| {
                            let at = p.start();
                            let name = if p.kind() == Ident &&
                                matches!(p.ast[TokId(p.pos.0+1)].kind, Define | Assign) {
                                let n = p.symbol();
                                p.bump();
                                Some(n)
                            } else { None };
                            let value = p.expr()?;
                            Ok(p.node(at, Arg { name, value }))
                        })?;
                        Expr::By(self.push(at, Expr::Call(f,args)))
                    } else { Expr::By(f) }
                }
            }
            _ => return self.error("expression"),
        };
        Ok(self.push(start, kind))
    }

    /// A calculation is a call with a statement and a proof for each step. A
    /// step that starts with its relation continues from `:end`, the end above.
    pub(super) fn calculation(&mut self) -> Parsed<ExprId> {
        let start = self.start();
        let word = self.bump().span;
        let head = self.head(word, ":calc");
        self.need(LBrace, "{")?;
        let mut args = Vec::new();
        loop {
            let at = self.start();
            let above = !args.is_empty();
            if above && (matches!(self.kind(), Assign | Eq | Ne | Le | Ge | Lt | Gt | Approx | Divides | Iff | Arrow)
                || matches!(&self.source[self.ast[self.pos].span], "⊆" | "#")) {
                self.given = Some(self.head(Span { start: at, end: at }, ":end"));
            }
            let outer = std::mem::replace(&mut self.end_above, above);
            let value = self.type_expr();
            self.end_above = outer;
            let value = value?;
            args.push(self.node(at, Arg { name: None, value }));
            self.need(Define, "`:=` and a proof after this step of `calc`")?;
            let at = self.start();
            let outer = std::mem::take(&mut self.end_above);
            let value = self.expr();
            self.end_above = outer;
            let value = value?;
            args.push(self.node(at, Arg { name: None, value }));
            if !self.eat(Comma) || self.kind() == RBrace { break; }
        }
        self.need(RBrace, "}")?;
        let id = self.push(start, Expr::Call(head, args));
        self.ast.syntax.push(Surface::Calculation(id));
        Ok(id)
    }

    pub(super) fn capture(&mut self) -> Parsed<Name> {
        self.need(Pipe, "|")?;
        let name = self.name()?;
        self.need(Pipe, "|")?;
        Ok(name)
    }

    // Contextual keywords leave existing identifiers available everywhere else.
    pub(super) fn keyword(&mut self, word: &str) -> bool {
        self.kind() == Ident && &self.source[self.ast[self.pos].span] == word && self.eat(Ident)
    }

    pub(super) fn arm(&mut self) -> Parsed<Node<Arm>> {
        let start = self.start();
        let pat = self.pattern()?;
        let ih = if self.keyword("with") {
            self.need(LParen, "(")?;
            Some(self.list(RParen, Self::pattern)?)
        } else { None };
        self.need(FatArrow, "=>")?;
        // An arm is a single expression, so '=' here cannot start an assignment.
        let body = if self.kind() == Return { self.returned()? } else { self.scoped(Self::type_expr)? };
        Ok(self.node(start, Arm { pat, ih, body }))
    }

    /// `return e` as an arm is `{ return e; }`.
    pub(super) fn returned(&mut self) -> Parsed<ExprId> {
        let start = self.start();
        self.bump();
        let value = if matches!(self.kind(), Comma | RBrace) { None } else { Some(self.scoped(Self::type_expr)?) };
        self.ast.exits = true;
        self.ast.stmts.push(self.node(start, Stmt::Return(value)));
        let stmt = StmtId(self.ast.stmts.len() as u32 - 1);
        Ok(self.push(start, Expr::Block(vec![stmt], None)))
    }

}
