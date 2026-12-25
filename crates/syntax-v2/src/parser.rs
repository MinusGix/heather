use crate::hash::HashMap;
use super::*;
use Kind::*;

type Parsed<T> = Result<T, Error>;

/// The symbol for an operation that is a parameter, as in `op as ⋄: A → A → A`.
const DIAMOND: &str = "⋄";
const NO_IMPL: &str = "a type here. `impl` stands only in the type of a parameter of a `fn` or `theorem`. Give this one a name, as in `<W: Write>`, and write `W`";
const IMPL_RESULT: &str = "a result without `impl`: whoever calls this wouldn't learn which type it is. Name the type, or let the caller choose it, as in `fn f<R: Read>(…) → R`";
const RESULT: &str = "{ after the value of `match`. Write `as` before a type for its result";

fn error_at<T>(Token { span, kind }: Token, expected: &'static str) -> Parsed<T> {
    Err(Error { span, expected, found: kind })
}

/// Parse exactly one import or declaration, with slice-relative offsets.
pub fn parse_decl(source: &str) -> Parsed<Ast<'_>> {
    let mut p = Parser::<true>::new(source);
    let root = p.declaration(true);
    if !p.ast.errors.is_empty() { return Err(p.ast.errors.remove(0)); }
    let root = root?;
    if p.kind() != Eof {
        return p.error("end of declaration");
    }
    p.ast.roots.push(root);
    Ok(p.ast)
}

/// Keep complete declarations on either side of a syntax error. Inside a
/// namespace, skip balanced bodies belonging to the failed declaration.
pub fn parse_file(source: &str) -> Ast<'_> {
    parse_with::<true>(source)
}

/// The imports at the start of a file, and any error in them or in the first
/// declaration after them. The rest is not parsed.
pub fn parse_imports(source: &str) -> Ast<'_> {
    let mut p = Parser::<true>::new(source);
    while p.kind() != Eof {
        match p.declaration(true) {
            Ok(id) if matches!(p.ast[id].kind.item, Item::Import(_)) => p.ast.roots.push(id),
            Ok(_) => break,
            Err(error) => {
                p.ast.errors.push(error);
                break;
            }
        }
    }
    p.ast
}

// The release comparison instantiates the same parser without angle lookahead.
fn parse_with<const ANGLES: bool>(source: &str) -> Ast<'_> {
    let mut p = Parser::<ANGLES>::new(source);
    p.ast.roots = p.items(false);
    p.share_names();
    p.ast.parsed = p.ast.exprs.len();
    p.ast
}

// The full name a declaration publishes, by scope and symbol, and where.
type Published = HashMap<(String, SymId), Vec<Option<u32>>>;

/// Where `impl Write` can stand, and the types that it stood for so far.
enum Impls { Nowhere, Params(Vec<Node<Param>>), Result }

struct Parser<'s, const ANGLES: bool> {
    source: &'s str,
    ast: Ast<'s>,
    intern: HashMap<&'s str, SymId>,
    // Single-byte binders and their uses need no string hashing.
    ascii: [Option<SymId>; 128],
    // Repeated type names usually recur within a few tokens.
    recent: [Option<SymId>; 128],
    pos: TokId,
    depth: usize,
    no_gt_end: usize,
    namespaces: usize,
    /// The parameters written `op as ⋄` around this place, innermost last.
    diamonds: Vec<SymId>,
    impls: Impls,
    /// The parameters that come next can have an `impl` in their types.
    takes_impl: bool,
    last_close: Option<usize>,
    // Reuse empty stacks across sibling expressions. No parse results are cached.
    frames: Vec<Frame>,
    angles: Vec<usize>,
    // Actions written inside the expression being read, in the order they run.
    lifts: Vec<Lift>,
    /// The parameters of a `λ` that were written as patterns.
    taken_apart: Vec<(SymId, PatId)>,
    /// Each `?name` so far, and whether a proof for it followed.
    goals: Vec<(Name, ExprId, bool)>,
    /// The first of them in this block.
    block_goals: usize,
    // The left operand of the next expression, where the source leaves it out.
    given: Option<ExprId>,
    // What `_` is in a step of a calculation: the end of the step above.
    end_above: bool,
    // Where the type of a field starts, or goes on after a leading `∀`.
    leading: Option<TokId>,
}

/// An action `(<- value)` inside an expression, and the name of its result.
struct Lift {
    name: Name,
    value: ExprId,
    // Whether it is a statement of its own, so nothing uses the result.
    alone: bool,
}

impl<'s, const ANGLES: bool> Parser<'s, ANGLES> {
    // Record the constructors that cannot be published by their bare name.
    fn share_names(&mut self) {
        if !self.ast.decls.iter().any(|d| matches!(d.kind.item, Item::Inductive(..))) { return }
        let qualifiers: HashMap<_, _> = self.ast.syntax.iter().filter_map(|s| match s {
            Surface::Qualifier(n, path) => Some((n.span.start, path)),
            _ => None,
        }).collect();
        let mut names = Published::default();
        let mut pending: Vec<_> = self.ast.roots.iter().map(|&id| (String::new(), id)).collect();
        while let Some((scope, id)) = pending.pop() {
            let (header, constructors) = match &self.ast[id].kind.item {
                Item::Namespace(n, items) => {
                    let scope = format!("{scope}{}::", self.ast[n.kind]);
                    pending.extend(items.iter().map(|&i| (scope.clone(), i)));
                    continue
                }
                Item::Mutual(items) => {
                    pending.extend(items.iter().map(|&i| (scope.clone(), i)));
                    continue
                }
                Item::Inductive(h, _, cs) => (h, cs.as_slice()),
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..)
                | Item::Struct(h, ..) | Item::Coinductive(h, ..) => (h, &[][..]),
                _ => continue,
            };
            let mut scope = scope;
            for n in qualifiers.get(&header.name.span.start).into_iter().flat_map(|p| p.iter()) {
                scope.push_str(self.ast[n.kind]);
                scope.push_str("::");
            }
            for c in constructors {
                names.entry((scope.clone(), c.kind.name.kind)).or_default().push(Some(c.kind.name.span.start));
            }
            names.entry((scope, header.name.kind)).or_default().push(None);
        }
        let mut shared: Vec<_> = names.into_values().filter(|v| v.len() > 1).flatten().flatten().collect();
        shared.sort_unstable();
        self.ast.shared = shared;
    }

    fn new(source: &'s str) -> Self {
        let tokens = lex(source);
        // Flat declarations with nested calls can reach three expressions
        // per five tokens. Avoid doubling the arena near the end of a file.
        // Bound the hint for huge runs of junk or deeply nested input.
        let n = tokens.len().min(1 << 21);
        let items = n / 24;
        let ast = Ast {
            exprs: Vec::with_capacity(n * 3 / 5),
            decls: Vec::with_capacity(items),
            tokens, ..Ast::default()
        };
        Self { source, ast, frames: Vec::new(), angles: Vec::new(), given: None, end_above: false, leading: None, ascii: [None; 128], recent: [None; 128], intern: HashMap::with_capacity_and_hasher(items, Default::default()),
            pos: TokId(0), depth: 0, no_gt_end: 0, namespaces: 0, diamonds: vec![], impls: Impls::Nowhere, takes_impl: false, last_close: None, lifts: Vec::new(), taken_apart: Vec::new(), goals: Vec::new(), block_goals: 0 }
    }

    fn items(&mut self, namespace: bool) -> Vec<DeclId> {
        let mut ids = Vec::new();
        let mut imports = !namespace;
        while self.kind() != Eof && !(namespace && self.kind() == RBrace) {
            let start = self.pos;
            let a = &self.ast;
            let defaults = a.defaults.len();
            let syntax = a.syntax.len();
            let sizes = (a.decls.len(), a.exprs.len(), a.stmts.len(), a.patterns.len());
            match self.declaration(imports) {
                Ok(id) => {
                    imports = matches!(self.ast[id].kind.item, Item::Import(_));
                    ids.push(id);
                }
                Err(error) => {
                    self.ast.errors.push(error);
                    self.ast.defaults.truncate(defaults);
                    self.ast.syntax.truncate(syntax);
                    self.ast.decls.truncate(sizes.0);
                    self.ast.exprs.truncate(sizes.1);
                    self.ast.stmts.truncate(sizes.2);
                    self.ast.patterns.truncate(sizes.3);
                    if self.pos == start {
                        self.bump();
                    }
                    self.synchronize(start, namespace);
                }
            }
            debug_assert!(self.pos.0 > start.0);
        }
        ids
    }

    fn synchronize(&mut self, start: TokId, namespace: bool) {
        // A failed item may already have consumed its opening brace.
        // Only a close at the item's original depth belongs to the namespace.
        let mut braces = 0usize;
        if namespace {
            for token in &self.ast.tokens[start.0 as usize..self.pos.0 as usize] {
                match token.kind {
                    LBrace => braces += 1,
                    RBrace => braces = braces.saturating_sub(1),
                    _ => {}
                }
            }
        }
        loop {
            match self.kind() {
                Eof => break,
                LBrace if namespace => braces += 1,
                RBrace if namespace && braces == 0 => break,
                RBrace if namespace => braces -= 1,
                Ident if braces == 0 && (self.is_modifier() || matches!(self.word(),
                    "class" | "instance" | "section" | "export" | "def" | "designation" |
                    "record" | "codata" | "generate" | "datarepr")) => break,
                Ident if braces == 0 && self.word() == "test" && self.pos.0 > 0
                    && matches!(self.ast[TokId(self.pos.0-1)].kind, RBrace | Semi) => break,
                Import | Pub | Inst | Fn | Theorem | Axiom | Inductive |
                Coinductive | Struct | Mutual | Namespace => {
                    if braces == 0 { break; }
                    // Truncated input may never close this item. Keep the
                    // next declaration in the namespace in that case. Cache
                    // the last close so repeated errors stay linear.
                    let last = self.last_close.get_or_insert_with(|| {
                        self.ast.tokens.iter().rposition(|t| t.kind == RBrace).unwrap_or(0)
                    });
                    if self.pos.0 as usize > *last { break; }
                }
                _ => {}
            }
            self.bump();
        }
    }

    fn kind(&self) -> Kind { self.ast[self.pos].kind }
    fn start(&self) -> u32 { self.ast[self.pos].span.start }

    fn bump(&mut self) -> Token {
        let token = self.ast[self.pos];
        debug_assert_ne!(token.kind, Eof);
        self.pos.0 += 1;
        token
    }

    fn eat(&mut self, k: Kind) -> bool {
        if self.kind() != k { return false; }
        self.bump();
        true
    }

    fn error<T>(&self, expected: &'static str) -> Parsed<T> {
        error_at(self.ast[self.pos], expected)
    }

    fn need(&mut self, k: Kind, expected: &'static str) -> Parsed<()> {
        if self.eat(k) { Ok(()) } else { self.error(expected) }
    }

    fn node<T>(&self, start: u32, kind: T) -> Node<T> {
        let end = self.ast[TokId(self.pos.0 - 1)].span.end;
        Node { span: Span { start, end }, kind }
    }

    fn push(&mut self, start: u32, kind: Expr) -> ExprId {
        self.push_node(self.node(start, kind))
    }

    #[inline]
    fn push_node(&mut self, node: Node<Expr>) -> ExprId {
        let id = ExprId(self.ast.exprs.len() as u32);
        self.ast.exprs.push(node);
        id
    }

    #[inline]
    fn symbol(&mut self) -> Name {
        let span = self.bump().span;
        self.intern_name(span, &self.source[span])
    }

    fn intern_name(&mut self, span: Span, text: &'s str) -> Name {
        let slot = (text.len() ^ text.as_bytes()[0] as usize) & 127;
        if text.len() > 1 && let Some(kind) = self.recent[slot] && self.ast[kind] == text {
            return Node { span, kind };
        }
        let insert = || {
            let id = SymId(self.ast.symbols.len() as u32);
            self.ast.symbols.push(text);
            id
        };
        let kind = match text.as_bytes() {
            [byte] => *self.ascii[*byte as usize].get_or_insert_with(insert),
            _ => {
                let id = *self.intern.entry(text).or_insert_with(insert);
                self.recent[slot] = Some(id);
                id
            }
        };
        Node { span, kind }
    }

    /// The variables of `∀ x, y: A, P`, up to the comma before `P`.
    /// `i < n,`, `i <= n,` or `x ∈ s,` after `∀` or `∃`, as its name and the test.
    fn ranged(&mut self) -> Parsed<Option<(Name, ExprId)>> {
        let next = TokId(self.pos.0 + 1);
        let member = &self.source[self.ast[next].span] == "∈";
        if self.kind() != Ident || !(member || matches!(self.ast[next].kind, Lt | Le)) { return Ok(None) }
        let name = self.name()?;
        let sign = self.bump();
        let x = self.push(name.span.start, Expr::Path(vec![name]));
        let bound = self.expr()?;
        let test = if member {
            let f = self.head(sign.span, "∈");
            self.call(name.span.start, f, &[x, bound])
        } else {
            self.push(name.span.start, Expr::Binary(if sign.kind == Le { Binary::Le } else { Binary::Lt }, x, bound))
        };
        self.need(Comma, ", after the range of the bound variable")?;
        Ok(Some((name, test)))
    }

    fn quantified(&mut self, colon: &'static str) -> Parsed<Vec<Node<Param>>> {
        self.without_impl(|p| p.bound_variables(colon))
    }

    fn bound_variables(&mut self, colon: &'static str) -> Parsed<Vec<Node<Param>>> {
        let leading = self.leading.is_some_and(|t| t.0 + 1 == self.pos.0);
        if leading && self.eat(LBrace) {
            // `∀ { x, y: A }, …` in a field: calls leave `x` and `y` out.
            let mut params = Vec::new();
            self.param_list(RBrace, false, &mut params)?;
            for p in &mut params { (p.kind.mode, p.kind.braced) = (Mode::Implicit, true); }
            self.need(Comma, ", after the bound variables")?;
            self.leading = Some(self.pos);
            return Ok(params)
        }
        let mut names = vec![self.name()?];
        while self.eat(Comma) { names.push(self.name()?); }
        if names.len() > 1 && (matches!(self.kind(), Lt | Le) || &self.source[self.ast[self.pos].span] == "∈") {
            return self.error("`:`, or one name before the range, as in `∀ i < n, ∀ j < n, …`")
        }
        self.need(Colon, colon)?;
        let ty = self.type_expr()?;
        let params = names.into_iter().map(|name| self.node(name.span.start, Param {
            generic: false, braced: false, mode: Mode::Explicit, name, ty,
        })).collect();
        self.need(Comma, ", after the type of the bound variables")?;
        if leading { self.leading = Some(self.pos); }
        Ok(params)
    }

    fn head(&mut self, span: Span, text: &'static str) -> ExprId {
        let name = self.intern_name(span, text);
        self.push_node(Node { span, kind: Expr::Path(vec![name]) })
    }

    fn call(&mut self, start: u32, f: ExprId, values: &[ExprId]) -> ExprId {
        let args = values.iter().map(|&value| Node {
            span: self.ast[value].span, kind: Arg { name: None, value },
        }).collect();
        self.push(start, Expr::Call(f, args))
    }

    fn name(&mut self) -> Parsed<Name> {
        if !matches!(self.kind(), Ident | Inst | Var | Const) { return self.error("identifier"); }
        Ok(self.symbol())
    }

    fn contextual_name(&mut self) -> Parsed<Name> {
        if !Self::is_contextual_name(self.kind()) { return self.error("identifier"); }
        Ok(self.symbol())
    }

    fn is_contextual_name(kind: Kind) -> bool {
        matches!(kind, Ident | Inst | Inductive | Const | By | Var | Where)
    }

    fn path(&mut self) -> Parsed<Path> {
        let mut names = vec![self.name()?];
        while self.kind() == Scope && self.ast[TokId(self.pos.0+1)].kind != Lt {
            self.bump();
            names.push(self.contextual_name()?);
        }
        Ok(names)
    }

    fn list<T>(&mut self, close: Kind, parse: fn(&mut Self) -> Parsed<T>) -> Parsed<Vec<T>> {
        let mut items = Vec::with_capacity(usize::from(self.kind() != close));
        while !self.eat(close) {
            items.push(parse(self)?);
            if self.eat(close) { break; }
            self.need(Comma, "comma or closing delimiter")?;
        }
        Ok(items)
    }

    fn without_impl<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        let around = std::mem::replace(&mut self.impls, Impls::Nowhere);
        let result = parse(self);
        self.impls = around;
        result
    }

    /// `impl Write` in the type of a parameter: a type of its own, which has no
    /// name. It is one more parameter in front, as in `<W: Write>`.
    fn opaque(&mut self) -> Parsed<ExprId> {
        let at = self.start();
        match self.impls {
            Impls::Nowhere => return self.error(NO_IMPL),
            Impls::Result => return self.error(IMPL_RESULT),
            Impls::Params(_) => {}
        }
        self.bump();
        let ty = self.nested(|p| p.pratt(Context::Opaque))?;
        let span = self.node(at, ()).span;
        // Each has a symbol of its own, so two of them are two types. Goals show the text.
        let text = &self.source[span];
        let kind = SymId(self.ast.symbols.len() as u32);
        self.ast.symbols.push(if text.contains('\n') { "impl" } else { text });
        let name = Node { span, kind };
        let mode = self.bound_mode(ty);
        let param = Node { span, kind: Param { generic: true, braced: false, mode, name, ty } };
        if let Impls::Params(types) = &mut self.impls { types.push(param); }
        self.ast.syntax.push(Surface::Opaque(name, ty));
        Ok(self.push_node(Node { span, kind: Expr::Path(vec![name]) }))
    }

    fn bound_mode(&self, ty: ExprId) -> Mode {
        match self.ast[ty].kind {
            Expr::Path(_) | Expr::Call(..) | Expr::Generic(..) | Expr::Group(_)
            | Expr::Binary(Binary::Add, ..) => Mode::Annotated,
            _ => Mode::Implicit,
        }
    }

    fn param_list(&mut self, close: Kind, header: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        if header { return self.param_group(close, header, params) }
        self.without_impl(|p| p.param_group(close, header, params))
    }

    fn param_group(&mut self, close: Kind, header: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        while !self.eat(close) {
            let start = self.start();
            let braced = self.eat(LBrace);
            let moved = header && self.word() == "move" && self.ast[TokId(self.pos.0+1)].kind == Ident && self.eat(Ident);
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
            if header && !moved && mode == Mode::Explicit && self.ast[first.kind] == "self"
                && self.kind() == Ident && self.word() != "as" {
                first = self.symbol();
                self.ast.syntax.push(Surface::Receiver(first));
            }
            if moved { self.ast.syntax.push(Surface::Move(first)); }
            if header && self.keyword("as") {
                let op = self.operator_name()?;
                self.ast.syntax.push(Surface::Alias(first, op));
                if self.ast[op.kind] == DIAMOND { self.diamonds.push(first.kind); }
            }
            let mut rest = Vec::new();
            while self.eat(Comma) { rest.push(binder(self)?); }
            let grouped = !rest.is_empty();
            let names = std::iter::once(first).chain(rest);
            if close == Pipe && self.kind() == Pipe && mode == Mode::Explicit {
                for name in names { self.inferred_param(params, name); }
                continue;
            }
            self.need(Colon, "shared parameter type after `:`")?;
            let ty = if close == Pipe { self.nested(|p| p.pratt(Context::LambdaType))? } else { self.type_expr()? };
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

    fn inferred_param(&mut self, params: &mut Vec<Node<Param>>, name: Name) {
        let span = name.span;
        let ty = self.push_node(Node { span, kind: Expr::Hole(None) });
        params.push(Node { span, kind: Param {
            generic: false, braced: false, mode: Mode::Explicit, name, ty,
        } });
    }

    fn requirement_name(&mut self) -> Parsed<Name> {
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

    fn params(&mut self, header: bool) -> Parsed<Vec<Node<Param>>> {
        let mut params = Vec::new();
        let takes_impl = std::mem::take(&mut self.takes_impl);
        if header && self.eat(Lt) {
            loop {
                let start = self.start();
                let output = self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Ident
                    && self.keyword("out");
                let name = self.name()?;
                if output { self.ast.syntax.push(Surface::Output(name)); }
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

    fn annotation(&mut self) -> Parsed<Option<ExprId>> {
        if self.eat(Colon) { Ok(Some(self.type_expr()?)) } else { Ok(None) }
    }

    fn word(&self) -> &str {
        if self.kind() == Ident { &self.source[self.ast[self.pos].span] } else { "" }
    }

    // Operators without a dedicated token kind. Keep binder lookahead
    // and Pratt parsing in sync without accepting arbitrary invalid tokens.
    fn symbol_infix(&self, min: u8) -> Option<(&'static str, u8)> {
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
            _ => None,
        }
    }

    /// An operator without its operands, as the function that it stands for.
    fn sign_alone(&mut self) -> Option<ExprId> {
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
    fn absolute(&self) -> bool {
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

    fn inverse(&self) -> bool {
        self.kind() == Invalid && &self.source[self.ast[self.pos].span] == "⁻"
            && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start
            && &self.source[self.ast[TokId(self.pos.0+1)].span] == "¹"
    }

    fn transposed(&self) -> bool { self.kind() == Invalid && &self.source[self.ast[self.pos].span] == "ᵀ" }

    fn operator_name(&mut self) -> Parsed<Name> {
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
            && !matches!(&self.source[self.ast[self.pos].span], "∙" | "⋄" | "⊓" | "⊔" | "⊕" | "^" | "&" | "~" | "∑" | "∏" | "↑" | "ᵀ" | "∈" | "∪" | "∩" | "∖" | "⊆")
        { return self.error("operator"); }
        let first = self.bump().span;
        if matches!(k, Lt | Gt) && self.start() == first.end { self.eat(k); }
        let span = self.node(first.start, ()).span;
        Ok(self.intern_name(span, &self.source[span]))
    }

    fn qualified_name(&mut self) -> Parsed<Name> {
        let first = self.contextual_name()?;
        self.qualify(first)
    }

    fn qualify(&mut self, mut name: Name) -> Parsed<Name> {
        let mut prefix = Vec::new();
        while self.eat(Scope) {
            prefix.push(name);
            name = self.contextual_name()?;
        }
        if !prefix.is_empty() { self.ast.syntax.push(Surface::Qualifier(name, prefix)); }
        Ok(name)
    }

    fn import(&mut self, id: DeclId) -> Parsed<Item> {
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
        if self.keyword("as") {
            let alias = self.name()?;
            self.ast.syntax.push(Surface::ImportAlias(id, alias));
        } else if self.eat(For) {
            if !self.keyword("tactics") { return self.error("tactics"); }
            self.ast.syntax.push(Surface::Tactics(id));
        }
        self.need(Semi, ";")?;
        if let Some(names) = selection {
            self.ast.selections.push((id, names));
        }
        Ok(Item::Import(path))
    }

    fn instance_item(&mut self, id: DeclId) -> Parsed<Item> {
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

    fn designation(&mut self, id: DeclId) -> Parsed<Item> {
        self.bump();
        let params = if self.kind() == Lt && self.ast[self.pos].span.start ==
            self.ast[TokId(self.pos.0-1)].span.end { self.params(true)? } else { Vec::new() };
        let fixity = matches!(self.word(), "prefix" | "postfix").then(|| self.symbol());
        let name = self.operator_name()?;
        if self.eat(Define) {
            if !params.is_empty() || fixity.is_some() { return self.error("plain operator"); }
            let path = self.path()?;
            self.need(Semi, ";")?;
            return Ok(Item::LinkedDesignation(name, path));
        }
        if !self.keyword("at") { return self.error("at"); }
        let ty = self.type_expr()?;
        self.need(Define, ":=")?;
        let at = self.start();
        let path = self.path()?;
        let value = self.push(at, Expr::Path(path));
        self.eat(Semi);
        self.ast.syntax.push(Surface::Designation(id, fixity));
        Ok(Item::Fn(Header { name, universes: Vec::new(), params }, ty, value))
    }

    fn is_modifier(&self) -> bool {
        matches!(self.word(), "priv" | "spec" | "evidence" | "register" |
            "owned" | "csimp" | "pkg" | "interface" | "runtime" | "partial" | "meta" |
            "rule" | "regex" | "native_regex" | "native_matcher")
    }

    // User-defined prefix generators are resolved by the module loader.
    // Built-in modifiers with options still constrain the following item.
    fn generator_prefix(&mut self) -> Parsed<Option<ExprId>> {
        let next = self.ast[TokId(self.pos.0+1)];
        let word = self.word();
        let expected = match word {
            "laid" => Some(Struct),
            "runtime" | "partial" if next.kind == LParen => Some(Fn),
            "class" | "record" | "codata" | "def" | "instance" | "section" |
            "datarepr" | "generate" | "designation" | "test" => return Ok(None),
            _ if self.is_modifier() => return Ok(None),
            _ if matches!(next.kind, LParen | Fn | Struct) || &self.source[next.span] == "def" => None,
            _ => return Ok(None),
        };
        let expr = self.expr()?;
        let head = match self.ast[expr].kind {
            Expr::Call(f, _) => f,
            _ => expr,
        };
        if !matches!(&self.ast[head].kind, Expr::Path(path) if path.len() == 1)
            || !matches!(self.kind(), Fn | Struct) && self.word() != "def"
            || expected.is_some_and(|k| self.kind() != k) {
            return self.error("declaration after generator");
        }
        Ok(Some(expr))
    }

    fn declaration(&mut self, imports: bool) -> Parsed<DeclId> {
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

    fn any_declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        let around = self.diamonds.len();
        (self.impls, self.takes_impl) = (Impls::Nowhere, false);
        let result = self.one_declaration(imports);
        self.diamonds.truncate(around);
        result
    }

    fn one_declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        let start = self.start();
        let export = self.keyword("export");
        let public = export || self.eat(Pub);
        let prefix = if !export && self.kind() == Ident { self.generator_prefix()? } else { None };
        let registers = |p: &Self| p.word() == "register" && &p.source[p.ast[TokId(p.pos.0+1)].span] != "def";
        let mut register = !export && registers(self);
        let modifier = (!register && !export && self.is_modifier()).then(|| self.symbol());
        register |= modifier.is_some_and(|m| self.ast[m.kind] == "priv") && registers(self);
        let mut instance = !export && self.eat(Inst);
        if instance && !matches!(self.kind(), Fn | Theorem | Axiom) {
            return self.error("instance function, theorem or axiom");
        }
        let id = DeclId(self.ast.decls.len() as u32);
        if let Some(expr) = prefix { self.ast.syntax.push(Surface::GeneratorPrefix(id, expr)); }
        if let Some(m) = modifier {
            let valid = match self.ast[m.kind] {
                "spec" => self.kind() == Fn || self.word() == "def",
                "owned" | "interface" | "runtime" | "partial" | "meta" => self.kind() == Fn,
                "evidence" | "csimp" | "rule" => self.kind() == Theorem,
                "register" | "regex" | "native_regex" | "native_matcher" => self.word() == "def",
                "priv" => register || matches!(self.kind(), Fn | Struct | Inductive | Coinductive | Theorem | Axiom)
                    || matches!(self.word(), "record" | "class" | "def" | "instance" | "designation"),
                _ => matches!(self.kind(), Fn | Struct | Inductive | Theorem) || self.word() == "record",
            };
            if !valid { return self.error("declaration after modifier"); }
            self.ast.syntax.push(Surface::Modifier(id, m));
        }
        let item = match self.kind() {
            Import | Ident if imports && (export || (!public && self.kind() == Import)) => {
                self.import(id)?
            }
            _ if export => return self.error("exported import"),
            Namespace | Ident if self.kind() == Namespace || self.word() == "section" => {
                let section = self.kind() == Ident;
                let name = if section { self.symbol() } else {
                    self.bump();
                    if self.word() == "section" { return self.error("another name for a namespace"); }
                    self.name()?
                };
                // `namespace Bound<K: Ring>(x: K) { … }` is a section around it.
                let params = self.params(true)?;
                self.need(LBrace, "{")?;
                if self.namespaces >= 64 { return self.error("shallower namespace"); }
                self.namespaces += 1;
                let members = self.items(true);
                self.namespaces -= 1;
                // Keep recovered children scoped even if EOF closes the namespace.
                if let Err(e) = self.need(RBrace, "}") { self.ast.errors.push(e); }
                if section || !params.is_empty() {
                    self.ast.syntax.push(Surface::Section(DeclId(self.ast.decls.len() as u32), params));
                }
                Item::Namespace(name, members)
            }
            Mutual => {
                self.bump();
                self.need(LBrace, "{")?;
                let mut members = Vec::new();
                while self.kind() == Inductive {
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
            Ident if self.word() == "designation" => self.designation(id)?,
            k if matches!(k, Fn | Theorem | Axiom | Inductive | Coinductive | Struct)
                || matches!(self.word(), "class" | "def" | "record" | "codata") => {
                let class = self.word() == "class";
                let record = self.word() == "record";
                let codata = self.word() == "codata";
                let head = self.bump().kind;
                let first = if modifier.is_some() || prefix.is_some() || matches!(head, Ident | Fn) {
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
                if modifier.is_some_and(|m| self.ast[m.kind] == "meta") && self.eat(For) {
                    let at = self.start();
                    let path = self.path()?;
                    let mut target = self.push(at, Expr::Path(path));
                    while self.eat(Dot) {
                        let field = self.name()?;
                        target = self.push(at, Expr::Project(target, field));
                    }
                    self.ast.syntax.push(Surface::MetaTarget(id, target));
                }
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
                } else if codata {
                    self.ast.syntax.push(Surface::Codata(id));
                    self.item(Inductive, header)?
                } else if head == Ident {
                    let ty = if self.eat(Colon) {
                        self.ast.syntax.push(Surface::Definition(id));
                        self.nested(|p| p.pratt(Context::Binding))?
                    } else {
                        self.ast.syntax.push(Surface::InferredDef(id));
                        self.push_node(Node { span: name.span, kind: Expr::Hole(None) })
                    };
                    if !self.eat(Assign) { self.need(Define, "= or :=")?; }
                    let value = self.expr()?;
                    self.need(Semi, ";")?;
                    Item::Fn(header, ty, value)
                } else if head == Fn && self.kind() == LBrace
                    && (modifier.is_none() || modifier.is_some_and(|m| self.ast[m.kind] == "owned")) {
                    self.ast.syntax.push(Surface::ImplicitUnit(id));
                    let ty = self.head(header.name.span, "Unit");
                    Item::Fn(header, ty, self.block()?)
                } else { self.item(head, header)? }
            }
            Ident if self.word() == "test" => self.test(id)?,
            Ident if self.keyword("datarepr") => {
                let name = self.name()?;
                self.need(For, "for")?;
                let target = self.nested(|p| p.pratt(Context::Fields))?;
                self.need(LBrace, "{")?;
                let mut fields = Vec::new();
                for key in ["R", "abs", "mk"] {
                    if !self.keyword(key) { return self.error(key); }
                    let at = self.start();
                    let name = if key == "mk" { Some(self.name()?) } else { None };
                    self.need(Define, ":=")?;
                    let value = self.expr()?;
                    fields.push(self.node(at, Arg { name, value }));
                    if key != "mk" { self.need(Comma, ",")?; }
                }
                self.eat(Comma);
                self.need(RBrace, "}")?;
                let body = self.push(start, Expr::Call(target, fields));
                self.ast.syntax.push(Surface::DataRepr(id));
                Item::Fn(Header { name, universes: vec![], params: vec![] }, target, body)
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

    /// `test gcd(1071, 462) = 21;`, or with parameters, or with a proof in braces.
    /// It is a theorem without a name. Without a proof, both ways to compute one
    /// are in the tree, and the claim decides.
    fn test(&mut self, id: DeclId) -> Parsed<Item> {
        let name = self.symbol();
        let next = |p: &Self, n| p.ast.tokens.get(p.pos.0 as usize + n).map(|t: &Token| t.kind);
        let params = if self.kind() == Lt || self.kind() == LParen && (self.binder_start(1)
            || matches!(next(self, 1), Some(Implicit | Mut | Inst)) || next(self, 1) == Some(LBrace) && self.binder_start(2)) {
            self.takes_impl = true;
            let params = self.params(true)?;
            self.need(Colon, ": and what the test says of these")?;
            params
        } else { Vec::new() };
        let claim = self.type_expr()?;
        let span = self.ast[claim].span;
        let block = matches!(self.ast[claim].kind, Expr::Block(..)) && self.ast[TokId(self.pos.0-1)].kind == RBrace;
        let proof = if self.kind() == LBrace { self.block()? } else {
            if !self.eat(Semi) && !block { return self.error("; or a proof in braces after what the test says") }
            let head = self.head(span, COMPUTES);
            let refl = self.head(span, "Refl");
            let refl = self.push_node(Node { span, kind: Expr::Call(refl, vec![]) });
            let decide = self.head(span, "decide");
            let decide = self.push_node(Node { span, kind: Expr::By(decide) });
            let args = [refl, decide, claim].map(|value| Node { span, kind: Arg { name: None, value } }).to_vec();
            self.push_node(Node { span, kind: Expr::Call(head, args) })
        };
        self.ast.syntax.push(Surface::Test(id));
        Ok(Item::Theorem(Header { name, universes: Vec::new(), params }, claim, proof))
    }

    // What a theorem says. Statements can lead up to the claim, as in
    // `greet(&mut app, name); app.log == …`. They are the block
    // `{ greet(&mut app, name); app.log == … }`, and only that form has
    // assignments, since `=` starts a proof here.
    fn claim(&mut self) -> Parsed<ExprId> {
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

    fn decreases(&mut self) -> Parsed<()> {
        if self.keyword("decreases") {
            let value = self.expr()?;
            self.ast.syntax.push(Surface::Decreases(DeclId(self.ast.decls.len() as u32), value));
        }
        Ok(())
    }

    fn item(&mut self, head: Kind, header: Header) -> Parsed<Item> {
        Ok(match head {
            Fn => {
                self.need(Arrow, "->")?;
                self.impls = Impls::Result;
                let ty = self.nested(|p| p.pratt(Context::Signature))?;
                self.impls = Impls::Nowhere;
                self.decreases()?;
                if self.keyword("depth") {
                    let depth = self.expr()?;
                    self.ast.syntax.push(Surface::Depth(DeclId(self.ast.decls.len() as u32), depth));
                }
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
                    if self.keyword("unfolding") {
                        let path = self.path()?;
                        self.ast.syntax.push(Surface::Unfolding(DeclId(self.ast.decls.len() as u32), path));
                    }
                    let body = if self.eat(Assign) || self.eat(Define) {
                        let proof = self.expr()?;
                        self.need(Semi, ";")?;
                        proof
                    } else { self.block()? };
                    Item::Theorem(header, ty, body)
                }
            }
            Inductive => {
                if self.keyword("varies") {
                    let name = self.name()?;
                    self.ast.syntax.push(Surface::Varies(DeclId(self.ast.decls.len() as u32), name));
                }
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
    fn field_sort(&mut self) -> Parsed<Option<ExprId>> {
        if self.eat(Colon) { self.nested(|p| p.pratt(Context::Fields)).map(Some) }
        else { Ok(None) }
    }

    fn separator(&mut self) {
        if !self.eat(Comma) { self.eat(Semi); }
    }

    fn fields(&mut self, sep: Kind) -> Parsed<Vec<Node<Field>>> {
        self.need(LBrace, "{")?;
        let mut fields = Vec::new();
        while !self.eat(RBrace) {
            let start = self.start();
            let spec = sep != FatArrow && self.word() == "spec"
                && matches!(self.ast[TokId(self.pos.0+1)].kind, Ident | Fn) && self.eat(Ident);
            if sep != FatArrow && self.eat(Fn) {
                let name = self.name()?;
                let params = self.params(true)?;
                self.need(Arrow, "-> after method parameters")?;
                let ty = self.nested(|p| p.pratt(Context::Signature))?;
                let value = if sep == Define { self.block()? } else { ty };
                if spec { self.ast.syntax.push(Surface::SpecField(name)); }
                self.ast.syntax.push(Surface::Method(name, params, ty));
                fields.push(self.node(start, Field { name, value }));
                self.separator();
                continue;
            }
            let name = if matches!(self.kind(), Var | Const | Implicit | By) { self.symbol() } else { self.name()? };
            if spec { self.ast.syntax.push(Surface::SpecField(name)); }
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

// Binding powers of the operator and its right operand. Arrows, `∧` and `∨`
// associate to the right. Postfix operators always bind first.
fn infix(k: Kind) -> Option<(Binary, u8, u8)> {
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
enum Operand { More, Block, Atom, Ready(ExprId) }

enum Frame {
    Range(Name, Name, ExprId, bool),
    /// The sign, the name, and what its values are from.
    Over(Name, Name, ExprId),
    /// `∀ i < n,` or `∃ i < n,`: the sign, the name and `i < n`.
    Each(Span, bool, Name, ExprId),
    Prefix(u32, Unary),
    Pull(ExprId),
    Action(u32),
    Slice(ExprId),
    Mode(ExprId),
    Borrow(ExprId),
    Not(ExprId),
    Binder(u32, Vec<Node<Param>>, Option<ExprId>),
    Infix(ExprId, Binary, u8),
    Operator(ExprId, ExprId, u8),
    Parens(u32, Vec<ExprId>),
    Constructor(ExprId, Vec<ExprId>),
    RightInjection(ExprId),
    Call(ExprId, Vec<Node<Arg>>, Option<Name>),
    Angles(ExprId, Vec<Node<Arg>>, bool),
    Levels(ExprId, Vec<ExprId>),
    Sort(u32),
}

#[derive(Clone, Copy, PartialEq)]
enum Context { WhileGuard, Requirement, Index, LambdaType, Capture, Statement, Value, Type, Signature, Fields, Bound, Opaque, Goal, Binding }

impl<const ANGLES: bool> Parser<'_, ANGLES> {
    const NESTING_LIMIT: usize = 112;

    // Bound the combined namespace, expression, block and pattern stack.
    // Prefixes that recurse through the operand parser cost one extra level.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth + self.namespaces >= Self::NESTING_LIMIT { return self.error("shallower nesting"); }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    /// No `}` of this piece of `f"…"` is alone.
    fn whole_braces(&self) -> Parsed<()> {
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

    fn expr(&mut self) -> Parsed<ExprId> {
        self.nested(|p| p.pratt(Context::Value))
    }

    fn type_expr(&mut self) -> Parsed<ExprId> {
        self.nested(|p| p.pratt(Context::Type))
    }

    fn record_fields(tokens: &[Token]) -> bool {
        matches!(tokens, [Token { kind: LBrace, .. }, Token { kind: Ident, .. },
            Token { kind: Colon, .. }, ..])
    }

    // Only the first ambiguous '=' needs a scan. Never cross a statement,
    // proof body or declaration boundary.
    fn equality(&self, context: Context) -> bool {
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

    fn generic_start(&mut self, lhs: ExprId, context: Context) -> bool {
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
    fn angles(ts: &[Token], i: usize, window: &mut usize, signature: Option<&str>) -> Option<usize> {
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
                FatArrow | Define if level > 0 => {}
                // A lambda or existential can bind at the top of a type argument.
                Colon | Pipe => {}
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
    fn binder_start(&self, offset: usize) -> bool {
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
    fn typed_binder_group(&self) -> bool {
        let mut tokens = self.ast.tokens[self.pos.0 as usize + 1..].iter().peekable();
        tokens.next_if(|t| matches!(t.kind, LBrace | Implicit | Mut));
        tokens.find(|t| !matches!(t.kind, Ident | Inst | Hole | Comma))
            .is_some_and(|t| t.kind == Colon)
    }

    /// Whether `(x: a, y: b)` was a tuple and not the parameters of a
    /// function type or of a proof.
    fn ends_named_tuple(&self, params: &[Node<Param>]) -> bool {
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

    fn proof_binders(&self) -> bool {
        match self.ast[TokId(self.pos.0+1)].kind {
            Turnstile => true,
            Ident | Hole => self.ast.tokens[self.pos.0 as usize+2..].iter().take(62)
                .find(|t| !matches!(t.kind, Ident | Hole)).is_some_and(|t| t.kind == Turnstile),
            _ => false,
        }
    }

    // Keep λ usable as an ordinary identifier, including calls like λ(x).
    fn lambda_start(&self) -> bool {
        let next = self.ast[TokId(self.pos.0+1)].kind;
        matches!(next, Ident | By | Pub | Hole | LParen | LBrace | LAngle | LBracket | Nat | FatArrow)
            && matches!(&self.source[self.ast[self.pos].span], "λ" | "fun")
            && (!matches!(next, LParen | LBrace | LAngle | LBracket | Nat) || self.binder_start(2)
                || next == LBrace && matches!(&self.ast.tokens[self.pos.0 as usize+2..],
                    [Token { kind: Ident, .. }, Token { kind: RBrace, .. },
                     Token { kind: Ident | Hole | LBrace | FatArrow, .. }, ..])
                || self.lambda_ahead())
    }

    /// Whether names, patterns and binders lead from here to a `=>`.
    fn lambda_ahead(&self) -> bool {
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
    fn group_at(&self, at: usize) -> Option<(bool, usize)> {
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
    fn parameter_pattern(&self) -> bool {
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
    fn lambda(&mut self, start: u32, params: Vec<Node<Param>>, mut body: ExprId) -> ExprId {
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

    fn lambda_binders(&mut self, patterns: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        while matches!(self.kind(), LParen | LBrace | Ident | By | Pub | Hole) || patterns && self.parameter_pattern() {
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

    fn within(&mut self, start: u32) -> Parsed<ExprId> {
        let head = self.head(self.ast[TokId(self.pos.0-1)].span, "within");
        let at = self.start();
        let path = self.path()?;
        let world = self.push(at, Expr::Path(path));
        let binder = if self.eat(For) {
            let name = self.name()?;
            Some((name, self.annotation()?))
        } else { None };
        let body = self.block()?;
        let id = self.call(start, head, &[world, body]);
        self.ast.syntax.push(match binder {
            Some((name, Some(ty))) => Surface::WithinFor(id, name, ty),
            Some((name, None)) => Surface::WithinUntyped(id, name),
            None => Surface::Within(id),
        });
        Ok(id)
    }

    /// `apply f(x);` in a block. The rest of the block proves the one goal that
    /// `f(x)` leaves, or each of them has a proof by its name, as in `?h := p;`.
    /// This reads to the end of the block.
    fn apply(&mut self, start: u32) -> Parsed<ExprId> {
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
    fn named_first(&mut self, start: u32, head: ExprId, args: &[Node<Arg>], (exprs, stmts): (usize, usize)) -> Option<ExprId> {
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
    fn fill(&mut self, at: usize) -> Parsed<Option<(Fill, ExprId)>> {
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
    fn put_goal(&mut self, name: Name, proof: ExprId) -> Parsed<bool> {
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

    fn view_type(&mut self, start: u32, span: Span, origin: ExprId) -> Parsed<ExprId> {
        self.need(RBrace, "} after view")?;
        let ty = self.type_expr()?;
        let f = self.head(span, "View");
        let id = self.call(start, f, &[origin, ty]);
        self.ast.syntax.push(Surface::View(id));
        Ok(id)
    }

    fn record_update(&mut self, start: u32, lhs: ExprId) -> Parsed<ExprId> {
        let span = self.ast[TokId(self.pos.0-1)].span;
        let f = self.head(span, "RecordUpdate");
        self.bump();
        if self.kind() == RBrace { return self.error("updated field"); }
        let mut args = vec![Node {
            span: self.ast[lhs].span, kind: Arg { name: None, value: lhs },
        }];
        let mut rest = false;
        while !self.eat(RBrace) {
            let at = self.start();
            let (name, value) = if self.eat(Dot) {
                self.need(Dot, "..")?;
                self.need(Define, ":= after ..")?;
                rest = true;
                (None, self.type_expr()?)
            } else {
                let name = self.name()?;
                let value = if self.eat(Assign) { self.type_expr()? }
                    else { self.push(at, Expr::Path(vec![name])) };
                (Some(name), value)
            };
            args.push(self.node(at, Arg { name, value }));
            if self.eat(RBrace) { break; }
            self.need(Comma, ", or }")?;
            if rest && self.kind() != RBrace { return self.error("} after rest"); }
        }
        let id = self.push(start, Expr::Call(f, args));
        if rest { self.ast.syntax.push(Surface::RestUpdate(id)); }
        Ok(id)
    }

    // Finish this call before descending into a block or control form.
    // In debug builds the prefix and reduction arms otherwise keep large
    // temporaries alive on the native stack at every nesting level.
    fn operand(&mut self, context: Context, stack: &mut Vec<Frame>, delimiters: &mut usize) -> Parsed<Operand> {
        let start = self.start();
        let lhs = match self.kind() {
            Dot if context == Context::Index && stack.is_empty()
                && self.ast[TokId(self.pos.0+1)].kind == Dot => {
                let span = self.bump().span;
                self.bump();
                let f = self.head(span, "..");
                stack.push(Frame::Slice(f));
                return Ok(Operand::More);
            }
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
                if self.eat(Pipe) {
                    *delimiters += 1;
                    stack.push(Frame::RightInjection(f));
                    return Ok(Operand::More);
                }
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
            Pipe => {
                self.bump();
                if self.kind() == Pipe { return self.error("lambda parameter"); }
                let mut params = Vec::new();
                self.param_list(Pipe, false, &mut params)?;
                if matches!(stack.last(), Some(Frame::Angles(..))) || self.kind() == LBrace && matches!(stack.last(), Some(Frame::Call(..))) {
                    stack.push(Frame::Binder(start, params, None));
                    return Ok(Operand::More);
                }
                let body = self.scoped(Self::type_expr)?;
                self.push(start, Expr::Lambda(params, body))
            }
            Invalid if &self.source[self.ast[self.pos].span] == "&"
                && self.ast[TokId(self.pos.0+1)].kind == Mut => {
                self.bump();
                self.bump();
                let f = self.head(self.node(start, ()).span, "RefMut");
                stack.push(Frame::Borrow(f));
                return Ok(Operand::More);
            }
            Invalid if matches!(&self.source[self.ast[self.pos].span], "~" | "↑") => {
                let op = self.symbol();
                stack.push(Frame::Pull(self.push(start, Expr::Path(vec![op]))));
                return Ok(Operand::More);
            }
            Invalid if &self.source[self.ast[self.pos].span] == "&" && self.ast[TokId(self.pos.0+1)].kind == LBrace => {
                let span = self.bump().span;
                self.bump();
                let origin = self.expr()?;
                self.view_type(start, span, origin)?
            }
            Invalid if &self.source[self.ast[self.pos].span] == "&" => {
                let span = self.bump().span;
                stack.push(Frame::Pull(self.head(span, "&")));
                return Ok(Operand::More);
            }
            Ident if matches!(self.ast[TokId(self.pos.0+1)].kind, Ident | LBracket) && matches!(self.word(), "move" | "copy") => {
                let name = self.symbol();
                stack.push(Frame::Mode(self.push(start, Expr::Path(vec![name]))));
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
                    LBrace | FatArrow | LParen | Comma | Assign | Define | Return | Pipe | Turnstile))
                => self.calculation()?,
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.word() == "impl" => self.opaque()?,
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("within") => {
                self.within(start)?
            }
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
                if matches!(stack.last(), Some(Frame::Angles(..))) {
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
            Ident if self.ast[TokId(self.pos.0+1)].kind == LBrace
                && (self.word() == "all_goals" || self.word() == "code" && context == Context::Statement)
                && !Self::record_fields(&self.ast.tokens[self.pos.0 as usize+1..]) => {
                let name = self.symbol();
                let f = self.push(start, Expr::Path(vec![name]));
                let body = self.block()?;
                let id = self.call(start, f, &[body]);
                self.ast.syntax.push(if self.ast[name.kind] == "code" { Surface::CodeBlock(id) }
                    else { Surface::AllGoals(id) });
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
    fn reduce(&mut self, frame: Frame, lhs: ExprId, stack: &mut Vec<Frame>,
              delimiters: &mut usize, angle_depths: &mut Vec<usize>) -> Parsed<Option<ExprId>> {
        let start = self.ast[lhs].span.start;
        let value = match frame {
            Frame::Mode(f) => {
                let id = self.call(self.ast[f].span.start, f, &[lhs]);
                self.ast.syntax.push(Surface::ArgumentMode(id));
                id
            }
            Frame::Slice(f) => {
                let id = self.call(self.ast[f].span.start, f, &[lhs]);
                self.ast.syntax.push(Surface::OpenRange(id, true));
                id
            }
            Frame::Borrow(f) => {
                let id = self.call(self.ast[f].span.start, f, &[lhs]);
                self.ast.syntax.push(Surface::BorrowMut(id));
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
            Frame::RightInjection(f) => {
                *delimiters -= 1;
                self.need(RAngle, "⟩")?;
                let id = self.call(self.ast[f].span.start, f, &[lhs]);
                self.ast.syntax.push(Surface::Injection(id, true));
                id
            }
            Frame::Constructor(f, xs) if xs.is_empty() && self.eat(Pipe) => {
                *delimiters -= 1;
                self.need(RAngle, "⟩")?;
                let id = self.call(self.ast[f].span.start, f, &[lhs]);
                self.ast.syntax.push(Surface::Injection(id, false));
                id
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
    fn applied(&mut self, f: ExprId, with: impl FnOnce(ExprId) -> Expr) -> ExprId {
        let start = self.ast[f].span.start;
        match self.ast[f].kind {
            Expr::By(inside) if matches!(self.ast[inside].kind, Expr::Path(_) | Expr::Generic(..)) => {
                let call = self.push(self.ast[inside].span.start, with(inside));
                self.push(start, Expr::By(call))
            }
            _ => self.push(start, with(f)),
        }
    }

    fn pratt(&mut self, mut context: Context) -> Parsed<ExprId> {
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
                    Ident if context != Context::WhileGuard && self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("decreasing") => {
                        let name = self.name()?;
                        let id = self.push(start, Expr::Group(lhs));
                        self.ast.syntax.push(Surface::Decreasing(id, name));
                        lhs = id;
                        continue;
                    }
                    LParen if context == Context::Requirement && stack.is_empty()
                        && (matches!(self.ast[TokId(self.pos.0+1)].kind, RParen | Implicit | Inst | Mut | LBrace)
                            || self.binder_start(1)) => {}
                    LBracket => {
                        let span = self.bump().span;
                        let mut index = self.nested(|p| p.pratt(Context::Index))?;
                        // `A[i, j]` is `A[(i, j)]`.
                        if self.kind() == Comma {
                            let at = self.ast[index].span.start;
                            let mut parts = vec![index];
                            while self.eat(Comma) { parts.push(self.nested(|p| p.pratt(Context::Index))?); }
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
                    Some(Frame::Borrow(_)) if &self.source[self.ast[self.pos].span] == "×" => 11,
                    Some(Frame::Prefix(..) | Frame::Pull(_) | Frame::Mode(_) | Frame::Borrow(_)) => 13,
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
                    if k == Dot && context == Context::Index && self.kind() == RBracket {
                        let f = self.head(span, name);
                        lhs = self.call(start, f, &[lhs]);
                        self.ast.syntax.push(Surface::OpenRange(lhs, false));
                        continue;
                    }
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
    fn ascription(&mut self, start: u32, colon: Span, value: ExprId, ty: ExprId) -> ExprId {
        let name = self.intern_name(colon, ":");
        let id = StmtId(self.ast.stmts.len() as u32);
        self.ast.stmts.push(self.node(start, Stmt::Bind {
            binding: Binding::Let, name, ty: Some(ty), value,
        }));
        let result = self.push_node(Node { span: colon, kind: Expr::Path(vec![name]) });
        self.push(start, Expr::Block(vec![id], Some(result)))
    }

    fn collection(&mut self, start: u32) -> Parsed<ExprId> {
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

    fn atom(&mut self, statement: bool) -> Parsed<ExprId> {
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
            Invalid if &self.source[self.ast[self.pos].span] == "$" => {
                let span = self.bump().span;
                let braced = self.eat(LBrace);
                let value = if braced {
                    let e = self.expr()?;
                    self.need(RBrace, "} after splice")?;
                    e
                } else {
                    let name = self.name()?;
                    self.push(name.span.start, Expr::Path(vec![name]))
                };
                let f = self.head(span, "Splice");
                let id = self.call(start, f, &[value]);
                self.ast.syntax.push(Surface::Splice(id, braced));
                return Ok(id);
            }
            Invalid if &self.source[self.ast[self.pos].span] == "·" => {
                self.bump();
                self.ast.syntax.push(Surface::DotHole(ExprId(self.ast.exprs.len() as u32)));
                Expr::Hole(None)
            }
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
                let code = !binding && self.word() == "code" && self.ast[TokId(self.pos.0+1)].kind == Ident
                    && &self.source[self.ast[TokId(self.pos.0+1)].span] != "as" && self.eat(Ident);
                // `match h: value` gives each arm the equation `h`.
                let equation = if self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Colon {
                    let name = self.symbol();
                    self.bump();
                    if self.kind() == Pipe { return self.error(RESULT) }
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
                if code { self.ast.syntax.push(Surface::CodeMatch(id)); }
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
    fn calculation(&mut self) -> Parsed<ExprId> {
        let start = self.start();
        let word = self.bump().span;
        let head = self.head(word, ":calc");
        self.need(LBrace, "{")?;
        let mut args = Vec::new();
        loop {
            let at = self.start();
            let above = !args.is_empty();
            if above && (matches!(self.kind(), Assign | Eq | Ne | Le | Ge | Lt | Gt | Approx | Divides | Iff | Arrow)
                || &self.source[self.ast[self.pos].span] == "⊆") {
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

    fn capture(&mut self) -> Parsed<Name> {
        self.need(Pipe, "|")?;
        let name = self.name()?;
        self.need(Pipe, "|")?;
        Ok(name)
    }

    // Contextual keywords leave existing identifiers available everywhere else.
    fn keyword(&mut self, word: &str) -> bool {
        self.kind() == Ident && &self.source[self.ast[self.pos].span] == word && self.eat(Ident)
    }

    fn arm(&mut self) -> Parsed<Node<Arm>> {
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
    fn returned(&mut self) -> Parsed<ExprId> {
        let start = self.start();
        self.bump();
        let value = if matches!(self.kind(), Comma | RBrace) { None } else { Some(self.scoped(Self::type_expr)?) };
        self.ast.exits = true;
        self.ast.stmts.push(self.node(start, Stmt::Return(value)));
        let stmt = StmtId(self.ast.stmts.len() as u32 - 1);
        Ok(self.push(start, Expr::Block(vec![stmt], None)))
    }

    fn pattern_field(&mut self) -> Parsed<PatId> {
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
    fn named_part(&mut self, inner: impl FnOnce(&mut Self) -> Parsed<PatId>) -> Parsed<PatId> {
        if self.kind() == Dot { return self.pattern_field() }
        if self.kind() != Ident || self.ast[TokId(self.pos.0+1)].kind != Colon { return inner(self) }
        let name = self.symbol();
        self.bump();
        let pat = inner(self)?;
        self.ast.patterns.push(self.node(name.span.start, Pattern::Field(name, pat)));
        Ok(PatId(self.ast.patterns.len() as u32 - 1))
    }

    /// The fields in `C { a, b := x, .. }`, where `a` is short for `a := a`.
    fn braced_fields(&mut self) -> Parsed<Vec<PatId>> {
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
    fn list_pattern(&mut self) -> Parsed<PatId> {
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

    fn pattern(&mut self) -> Parsed<PatId> {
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

    fn block(&mut self) -> Parsed<ExprId> {
        self.nested(Self::block_body)
    }

    // Keep x<-y as a comparison against a negative operand outside let.
    fn bind_arrow(&self) -> bool {
        Self::bind_arrow_at(&self.ast.tokens[self.pos.0 as usize..])
    }

    fn bind_arrow_at(tokens: &[Token]) -> bool {
        tokens[0].kind == LeftArrow || (tokens[0].kind == Lt
            && tokens[1].kind == Minus && tokens[0].span.end == tokens[1].span.start)
    }

    fn block_body(&mut self) -> Parsed<ExprId> {
        let open = self.start();
        self.need(LBrace, "{")?;
        let outer = std::mem::replace(&mut self.block_goals, self.goals.len());
        let result = self.statements(open);
        self.block_goals = outer;
        result
    }

    fn binding_pattern(&mut self) -> Parsed<PatId> {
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

    fn destructure(&mut self, start: u32) -> Parsed<ExprId> {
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
    fn have_parts(&mut self, start: u32) -> Parsed<ExprId> {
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

    fn binding_match(&mut self, start: u32, value: ExprId, names: Vec<Name>,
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
    fn action(&mut self, start: u32, value: ExprId) -> ExprId {
        let span = self.node(start, ()).span;
        // Every action gets a symbol of its own, which no source text can name.
        let name = Node { span, kind: SymId(self.ast.symbols.len() as u32) };
        self.ast.symbols.push("#action");
        let id = self.push_node(Node { span, kind: Expr::Path(vec![name]) });
        self.ast.syntax.push(Surface::Action(id, value));
        self.lifts.push(Lift { name, value, alone: false });
        id
    }

    fn scoped(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<ExprId>) -> Parsed<ExprId> {
        let base = self.lifts.len();
        let body = parse(self)?;
        Ok(self.run_first(base, body))
    }

    // Run the actions read since `base` before `body`.
    fn run_first(&mut self, base: usize, mut body: ExprId) -> ExprId {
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

    fn bind_head(&mut self, span: Span) -> ExprId {
        let path = vec![self.intern_name(span, "Bind"), self.intern_name(span, "seq")];
        self.push_node(Node { span, kind: Expr::Path(path) })
    }

    fn sequence(&mut self, start: u32, name: Name, ty: Option<ExprId>) -> Parsed<ExprId> {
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

    fn surface_statement(&mut self) -> Parsed<Option<Stmt>> {
        let stmt = match self.kind() {
            Ident if matches!(self.ast[TokId(self.pos.0+1)].kind, Ident | Nat) && self.keyword("suffices") => {
                let name = if self.kind() == Ident && self.ast[TokId(self.pos.0+1)].kind == Colon {
                    let n = self.symbol();
                    self.bump();
                    Some(n)
                } else { None };
                let ty = self.type_expr()?;
                self.need(By, "by after suffices")?;
                let proof = self.expr()?;
                self.need(Semi, "; after suffices")?;
                self.ast.syntax.push(Surface::Suffices(StmtId(self.ast.stmts.len() as u32), name, ty));
                Stmt::Eval(proof)
            }
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("cases") => {
                let value = self.expr()?;
                let mut names = Vec::new();
                if self.keyword("as") {
                    loop {
                        names.push(self.pattern()?);
                        if !self.eat(Comma) { break; }
                    }
                }
                self.need(Semi, ";")?;
                self.ast.syntax.push(Surface::Cases(StmtId(self.ast.stmts.len() as u32), names));
                Stmt::Eval(value)
            }
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("require") => {
                let name = self.name()?;
                self.need(Colon, ":")?;
                let ty = self.type_expr()?;
                self.need(Semi, ";")?;
                self.ast.syntax.push(Surface::Require(StmtId(self.ast.stmts.len() as u32), name));
                Stmt::Eval(ty)
            }
            Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("invert") => {
                let value = self.expr()?;
                let mut names = vec![];
                if self.keyword("as") {
                    loop {
                        names.push(self.name()?);
                        if !self.eat(Comma) { break; }
                    }
                }
                self.need(Semi, ";")?;
                self.ast.syntax.push(Surface::Invert(StmtId(self.ast.stmts.len() as u32), names));
                Stmt::Eval(value)
            }
            Let if matches!(&self.ast.tokens[self.pos.0 as usize+1..],
                [Token { kind: Ident, span }, Token { kind: Ident, .. }, ..] if &self.source[*span] == "code") => {
                self.bump();
                self.bump();
                let name = self.name()?;
                self.need(Define, ":=")?;
                let value = self.expr()?;
                self.need(Semi, ";")?;
                self.ast.syntax.push(Surface::CodeBind(StmtId(self.ast.stmts.len() as u32)));
                Stmt::Bind { binding: Binding::Let, name, ty: None, value }
            }
            _ => return Ok(None),
        };
        Ok(Some(stmt))
    }

    // A destructuring let or a monadic bind scopes over the remaining
    // statements. Parse that suffix once, under the normal nesting guard.
    fn statements(&mut self, open: u32) -> Parsed<ExprId> {
        self.statements_after(open, Vec::new())
    }

    fn statements_after(&mut self, open: u32, mut stmts: Vec<StmtId>) -> Parsed<ExprId> {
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
                _ if let Some(stmt) = self.surface_statement()? => stmt,
                Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("apply") => {
                    tail = Some(self.apply(start)?);
                    break;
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
                    let invariant = if self.keyword("invariant") { Some(self.expr()?) } else { None };
                    let measure = if self.keyword("decreases") || self.keyword("decreasing") { Some(self.expr()?) } else { None };
                    let body = self.block()?;
                    if let Some(e) = invariant {
                        self.ast.syntax.push(Surface::LoopInvariant(StmtId(self.ast.stmts.len() as u32), e));
                    }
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
}


#[cfg(test)]
#[path = "angle_bench.rs"]
mod angle_bench;
