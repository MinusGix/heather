use super::*;
use Kind::*;
use std::collections::HashMap;

type Parsed<T> = Result<T, Error>;

const ANGLES: &str = "parenthesized arguments like `List(Nat)` (angle brackets compete with comparisons)";

fn error_at<T>(Token { span, kind }: Token, expected: &'static str) -> Parsed<T> {
    Err(Error { span, expected, found: kind })
}

// Only consult consumed tokens on failure. In particular, a < b > c is legal.
fn angle_open([name, lt, arg, gt]: &[Token; 4]) -> Option<Token> {
    ((name.kind, lt.kind, arg.kind, gt.kind) == (Ident, Lt, Ident, Gt)).then_some(*lt)
}

/// Parse exactly one import or declaration, with slice-relative offsets.
pub fn parse_decl(source: &str) -> Parsed<Ast<'_>> {
    let mut p = Parser::new(source);
    let root = p.declaration(true)?;
    if p.kind() != Eof {
        return p.error("end of declaration");
    }
    p.ast.roots.push(root);
    Ok(p.ast)
}

/// Keep complete declarations on either side of a syntax error. Even a
/// missing closing brace cannot hide the next declaration keyword.
pub fn parse_file(source: &str) -> Ast<'_> {
    let mut p = Parser::new(source);
    let mut imports = true;
    while p.kind() != Eof {
        let start = p.pos;
        let a = &p.ast;
        let sizes = (a.decls.len(), a.exprs.len(), a.stmts.len(), a.patterns.len());
        match p.declaration(imports) {
            Ok(id) => {
                imports = matches!(p.ast[id].kind.item, Item::Import(_));
                p.ast.roots.push(id);
            }
            Err(error) => {
                p.ast.errors.push(error);
                p.ast.decls.truncate(sizes.0);
                p.ast.exprs.truncate(sizes.1);
                p.ast.stmts.truncate(sizes.2);
                p.ast.patterns.truncate(sizes.3);
                if p.pos == start {
                    p.bump();
                }
                while !matches!(p.kind(), Import | Pub | Inst | Fn | Theorem | Axiom |
                    Inductive | Coinductive | Struct | Mutual | Eof)
                {
                    p.bump();
                }
            }
        }
        debug_assert!(p.pos.0 > start.0);
    }
    p.ast
}

struct Parser<'s> {
    source: &'s str,
    ast: Ast<'s>,
    intern: HashMap<&'s str, SymId>,
    pos: TokId,
    depth: usize,
}

impl<'s> Parser<'s> {
    fn new(source: &'s str) -> Self {
        let tokens = lex(source);
        // Typical flat files have ~6 expressions and one fresh name per 15 tokens.
        // Bound the hint for huge runs of junk or deeply nested input.
        let n = tokens.len().min(1 << 18);
        let items = n / 14;
        let ast = Ast {
            exprs: Vec::with_capacity(n / 5 * 2),
            decls: Vec::with_capacity(items),
            tokens, ..Ast::default()
        };
        Self { source, ast, intern: HashMap::with_capacity(items),
            pos: TokId(0), depth: 0 }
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
        let id = ExprId(self.ast.exprs.len() as u32);
        self.ast.exprs.push(self.node(start, kind));
        id
    }

    fn symbol(&mut self) -> Name {
        let span = self.bump().span;
        let text = &self.source[span];
        let kind = *self.intern.entry(text).or_insert_with(|| {
            let id = SymId(self.ast.symbols.len() as u32);
            self.ast.symbols.push(text);
            id
        });
        Node { span, kind }
    }

    fn name(&mut self) -> Parsed<Name> {
        if self.kind() != Ident { return self.error("identifier"); }
        Ok(self.symbol())
    }

    fn path(&mut self) -> Parsed<Path> {
        let mut names = vec![self.name()?];
        while self.eat(Scope) { names.push(self.name()?); }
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

    fn param(&mut self) -> Parsed<Node<Param>> {
        let start = self.start();
        let mode = match self.kind() {
            LBrace => return self.error("an implicit parameter written `implicit x: Nat` without braces"),
            Implicit => Mode::Implicit, Inst => Mode::Inst, Mut => Mode::Mut,
            _ => Mode::Explicit,
        };
        if mode != Mode::Explicit { self.bump(); }
        let name = self.name()?;
        if self.kind() == Comma {
            return self.error("a type for each parameter, e.g. `a: Nat, b: Nat`");
        }
        self.need(Colon, ":")?;
        let ty = self.expr()?;
        Ok(self.node(start, Param { mode, name, ty }))
    }

    fn params(&mut self) -> Parsed<Vec<Node<Param>>> {
        if self.eat(LParen) { self.list(RParen, Self::param) } else { Ok(Vec::new()) }
    }

    fn annotation(&mut self) -> Parsed<Option<ExprId>> {
        if self.eat(Colon) { Ok(Some(self.expr()?)) } else { Ok(None) }
    }

    fn declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        let start = self.start();
        let public = self.eat(Pub);
        let instance = self.eat(Inst);
        if instance && !matches!(self.kind(), Fn | Theorem | Axiom) {
            return self.error("instance function, theorem or axiom");
        }
        let item = match self.kind() {
            Import if !public && imports => {
                self.bump();
                let path = self.path()?;
                self.need(Semi, ";")?;
                Item::Import(path)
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
            Fn | Theorem | Axiom | Inductive | Coinductive | Struct => {
                let head = self.bump().kind;
                let name = self.name()?;
                match self.kind() {
                    Scope => return self.error("a plain declaration name (qualify references and modules with `::`)"),
                    Lt => return self.error("parameters like `(implicit A: Sort, x: A)` and \
                        applications like `List(Nat)` (angle brackets compete with comparisons)"),
                    _ => {}
                }
                let universes = if self.eat(Dot) {
                    self.need(LBracket, "[")?;
                    if self.kind() == RBracket { return self.error("universe name"); }
                    self.list(RBracket, Self::name)?
                } else { Vec::new() };
                let params = self.params()?;
                self.item(head, Header { name, universes, params })?
            }
            Ident if &self.source[self.ast[self.pos].span] == "record" => {
                return self.error("a single-constructor `struct` declaration");
            }
            _ => return self.error("declaration"),
        };
        let id = DeclId(self.ast.decls.len() as u32);
        self.ast.decls.push(self.node(start, Decl { public, instance, item }));
        Ok(id)
    }

    fn item(&mut self, head: Kind, header: Header) -> Parsed<Item> {
        Ok(match head {
            Fn => {
                self.need(Arrow, "->")?;
                let first = self.pos.0 as usize;
                let ty = self.expr()?;
                // In `-> List<Nat> { ... }` the block is a legal operand of >.
                if self.kind() != LBrace
                    && let Some((args, [brace, ..])) = self.ast.tokens[first..self.pos.0 as usize].split_first_chunk()
                    && brace.kind == LBrace
                    && let Some(lt) = angle_open(args)
                {
                    return error_at(lt, ANGLES);
                }
                Item::Fn(header, ty, self.block()?)
            }
            Axiom | Theorem => {
                self.need(Colon, ":")?;
                let ty = self.expr()?;
                if head == Axiom {
                    self.need(Semi, ";")?;
                    Item::Axiom(header, ty)
                } else {
                    let body = if self.kind() == Assign {
                        let equals = self.bump();
                        let proof = self.expr()?;
                        if self.kind() == LBrace {
                            return error_at(equals, "`==` for identity types (`=` introduces theorem bodies)");
                        }
                        self.need(Semi, ";")?;
                        proof
                    } else { self.block()? };
                    Item::Theorem(header, ty, body)
                }
            }
            Inductive => {
                let sort = self.annotation()?;
                self.need(LBrace, "{")?;
                let mut ctors = Vec::new();
                while !self.eat(RBrace) {
                    let start = self.start();
                    let name = self.name()?;
                    let params = self.params()?;
                    let result = self.annotation()?;
                    ctors.push(self.node(start, Ctor { name, params, result }));
                    self.separator();
                }
                Item::Inductive(header, sort, ctors)
            }
            Struct => Item::Struct(header, self.annotation()?, self.fields(Colon)?),
            Coinductive => Item::Coinductive(header, self.annotation()?, self.fields(Colon)?),
            _ => unreachable!(),
        })
    }

    fn separator(&mut self) {
        if !self.eat(Comma) { self.eat(Semi); }
    }

    fn fields(&mut self, sep: Kind) -> Parsed<Vec<Node<Field>>> {
        self.need(LBrace, "{")?;
        let mut fields = Vec::new();
        while !self.eat(RBrace) {
            let start = self.start();
            let name = self.name()?;
            self.need(sep, if sep == Colon { ":" } else { "=>" })?;
            let value = self.expr()?;
            fields.push(self.node(start, Field { name, value }));
            self.separator();
        }
        Ok(fields)
    }
}

// Binding powers of the operator and its right operand. Only arrows
// associate to the right. Postfix operators always bind first.
fn infix(k: Kind) -> Option<(Binary, u8, u8)> {
    use Binary as B;
    let (op, power) = match k {
        Arrow => return Some((B::Arrow, 1, 1)),
        Iff => (B::Iff, 2),
        Or => (B::Or, 3),
        And => (B::And, 4),
        Eq => (B::Eq, 5), Ne => (B::Ne, 5),
        Lt => (B::Lt, 5), Le => (B::Le, 5),
        Gt => (B::Gt, 5), Ge => (B::Ge, 5),
        Plus => (B::Add, 6), Minus => (B::Sub, 6),
        Star => (B::Mul, 7), Slash => (B::Div, 7), Percent => (B::Rem, 7),
        _ => return None,
    };
    Some((op, power, power + 1))
}

// The pending Pratt calls live here so List(List(...)), parentheses,
// long arrows and prefixes all use constant native stack space.
enum Frame {
    Prefix(u32, Unary),
    Infix(ExprId, Binary, u8),
    Parens(u32, Vec<ExprId>),
    Call(ExprId, Vec<Node<Arg>>, Option<Name>),
    Levels(ExprId, Vec<ExprId>),
    Sort(u32),
}

impl Parser<'_> {
    // Guard residual recursion through control forms, blocks and patterns.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth >= 64 { return self.error("shallower nesting"); }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    fn expr(&mut self) -> Parsed<ExprId> {
        self.nested(Self::pratt)
    }

    fn pratt(&mut self) -> Parsed<ExprId> {
        let mut stack = Vec::new();
        'operand: loop {
            let start = self.start();
            let mut lhs = match self.kind() {
                Minus | Bang => {
                    let op = if self.bump().kind == Minus { Unary::Neg } else { Unary::Not };
                    stack.push(Frame::Prefix(start, op));
                    continue;
                }
                LParen => {
                    self.bump();
                    if !self.eat(RParen) {
                        stack.push(Frame::Parens(start, Vec::new()));
                        continue;
                    }
                    self.push(start, Expr::Tuple(Vec::new()))
                }
                Sort => {
                    self.bump();
                    if self.eat(LParen) {
                        stack.push(Frame::Sort(start));
                        continue;
                    }
                    self.push(start, Expr::Sort(None))
                }
                Ident => {
                    let path = self.path()?;
                    // Factor the shared name prefix: '=' is never infix.
                    if let (Some(Frame::Call(_, _, slot @ None)), [name]) =
                        (stack.last_mut(), path.as_slice())
                        && self.eat(Assign)
                    {
                        *slot = Some(*name);
                        continue;
                    }
                    self.push(start, Expr::Path(path))
                }
                _ => self.atom()?,
            };

            loop {
                let start = self.ast[lhs].span.start;
                match self.kind() {
                    LParen => {
                        self.bump();
                        if !self.eat(RParen) {
                            stack.push(Frame::Call(lhs, Vec::with_capacity(1), None));
                            continue 'operand;
                        }
                        lhs = self.push(start, Expr::Call(lhs, Vec::new()));
                        continue;
                    }
                    Dot => {
                        self.bump();
                        if self.eat(LBracket) {
                            stack.push(Frame::Levels(lhs, Vec::new()));
                            continue 'operand;
                        }
                        if !matches!(self.kind(), Ident | Nat) { return self.error("field"); }
                        let field = self.symbol();
                        lhs = self.push(start, Expr::Project(lhs, field));
                        continue;
                    }
                    Question => {
                        self.bump();
                        lhs = self.push(start, Expr::Try(lhs));
                        continue;
                    }
                    _ => {}
                }

                let min = match stack.last() {
                    Some(Frame::Prefix(..)) => 8,
                    Some(Frame::Infix(_, _, power)) => *power,
                    _ => 0,
                };
                if let Some((op, left, right)) = infix(self.kind()) && left >= min {
                    self.bump();
                    stack.push(Frame::Infix(lhs, op, right));
                    continue 'operand;
                }

                lhs = match stack.pop() {
                    None => return Ok(lhs),
                    Some(Frame::Prefix(at, op)) => self.push(at, Expr::Unary(op, lhs)),
                    Some(Frame::Infix(x, op, _)) =>
                        self.push(self.ast[x].span.start, Expr::Binary(op, x, lhs)),
                    Some(Frame::Sort(at)) => {
                        self.need(RParen, ")")?;
                        self.push(at, Expr::Sort(Some(lhs)))
                    }
                    Some(Frame::Parens(at, mut xs)) => {
                        if self.kind() == Colon && xs.is_empty()
                            && matches!(&self.ast[lhs].kind, Expr::Path(path) if path.len() == 1)
                        {
                            return self.error("`Pi(|x: Nat| ...)` for a dependent function type");
                        }
                        let comma = self.eat(Comma);
                        xs.push(lhs);
                        if comma && self.kind() != RParen {
                            stack.push(Frame::Parens(at, xs));
                            continue 'operand;
                        }
                        self.need(RParen, ")")?;
                        let group = xs.len() == 1 && !comma;
                        self.push(at, if group { Expr::Group(lhs) } else { Expr::Tuple(xs) })
                    }
                    Some(Frame::Call(f, mut args, name)) => {
                        let at = name.map_or(start, |n| n.span.start);
                        args.push(self.node(at, Arg { name, value: lhs }));
                        if self.eat(Comma) && self.kind() != RParen {
                            stack.push(Frame::Call(f, args, None));
                            continue 'operand;
                        }
                        self.need(RParen, ")")?;
                        self.push(self.ast[f].span.start, Expr::Call(f, args))
                    }
                    Some(Frame::Levels(f, mut levels)) => {
                        levels.push(lhs);
                        if self.eat(Comma) && self.kind() != RBracket {
                            stack.push(Frame::Levels(f, levels));
                            continue 'operand;
                        }
                        self.need(RBracket, "]")?;
                        self.push(self.ast[f].span.start, Expr::Universes(f, levels))
                    }
                };
            }
        }
    }

    fn atom(&mut self) -> Parsed<ExprId> {
        let start = self.start();
        let kind = match self.kind() {
            Nat => Expr::Nat(self.symbol().kind),
            Str => Expr::Str(self.symbol().kind),
            Hole => { self.bump(); Expr::Hole(None) }
            Question => { self.bump(); Expr::Hole(Some(self.name()?)) }
            At => {
                self.bump();
                let at = self.start();
                let path = self.path()?;
                let f = self.push(at, Expr::Path(path));
                Expr::Unary(Unary::Explicit, f)
            }
            Pipe => {
                self.bump();
                if self.kind() == Pipe { return self.error("lambda parameter"); }
                let params = self.list(Pipe, Self::param)?;
                Expr::Lambda(params, self.expr()?)
            }
            If => {
                self.bump();
                let cond = self.expr()?;
                let capture = if self.kind() == Pipe { Some(self.capture()?) } else { None };
                let yes = self.block()?;
                self.need(Else, "else")?;
                let no = self.block()?;
                Expr::If { cond, capture, yes, no }
            }
            Match => {
                self.bump();
                let scrutinee = self.expr()?;
                let generalizing = if self.keyword("generalizing") {
                    self.need(LParen, "(")?;
                    if self.kind() == RParen { return self.error("local name"); }
                    self.list(RParen, Self::name)?
                } else { Vec::new() };
                let motive = self.annotation()?;
                self.need(LBrace, "{")?;
                Expr::Match(scrutinee, generalizing, motive, self.list(RBrace, Self::arm)?)
            }
            Corec => {
                self.bump();
                let target = self.path()?;
                let init = self.expr()?;
                let fields = self.fields(FatArrow)?;
                Expr::Corec { target, init, fields }
            }
            LBrace => return self.block(),
            By => { self.bump(); Expr::By(self.block()?) }
            _ => {
                let end = self.pos.0 as usize;
                if let Some(lt) = self.ast.tokens[..end].last_chunk().and_then(angle_open) {
                    return error_at(lt, ANGLES);
                }
                return self.error("expression");
            }
        };
        Ok(self.push(start, kind))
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
        let body = self.expr()?;
        Ok(self.node(start, Arm { pat, ih, body }))
    }

    fn pattern(&mut self) -> Parsed<PatId> {
        self.nested(|p| {
            let start = p.start();
            let kind = match p.kind() {
                Hole => { p.bump(); Pattern::Wild }
                Nat => Pattern::Nat(p.symbol().kind),
                Ident => {
                    let path = p.path()?;
                    let args = if p.eat(LParen) { Some(p.list(RParen, Self::pattern)?) } else { None };
                    Pattern::Path(path, args)
                }
                LParen => { p.bump(); Pattern::Tuple(p.list(RParen, Self::pattern)?) }
                _ => return p.error("pattern"),
            };
            let id = PatId(p.ast.patterns.len() as u32);
            p.ast.patterns.push(p.node(start, kind));
            Ok(id)
        })
    }

    fn block(&mut self) -> Parsed<ExprId> {
        self.nested(Self::block_body)
    }

    fn block_body(&mut self) -> Parsed<ExprId> {
        let open = self.start();
        self.need(LBrace, "{")?;
        let mut stmts = Vec::new();
        let mut tail = None;
        while !self.eat(RBrace) {
            let start = self.start();
            let kind = match self.kind() {
                Let | Const | Var => {
                    let binding = match self.bump().kind {
                        Let => Binding::Let, Const => Binding::Const, _ => Binding::Var,
                    };
                    let name = self.name()?;
                    let ty = self.annotation()?;
                    self.need(Assign, "=")?;
                    let value = self.expr()?;
                    self.need(Semi, ";")?;
                    Stmt::Bind { binding, name, ty, value }
                }
                Return => {
                    self.bump();
                    let value = if self.kind() == Semi { None } else { Some(self.expr()?) };
                    self.need(Semi, ";")?;
                    Stmt::Return(value)
                }
                While => { self.bump(); Stmt::While(self.expr()?, self.block()?) }
                For => {
                    self.bump();
                    Stmt::For { iter: self.expr()?, capture: self.capture()?, body: self.block()? }
                }
                _ => {
                    let e = self.expr()?;
                    if self.eat(RBrace) {
                        tail = Some(e);
                        break;
                    }
                    if matches!(self.kind(), Ident | LBrace)
                        && let Expr::Path(path) = &self.ast[e].kind
                        && let [name] = path.as_slice()
                    {
                        let first = self.ast[TokId(self.pos.0 - 1)];
                        match (self.ast[name.kind], self.kind()) {
                            ("have", Ident) => return error_at(first,
                                "a typed `let` for a local proof, e.g. `let h: x == x = Refl();`"),
                            ("calc", LBrace) => return error_at(first,
                                "a delimited tactic block `by { ... }` instead of standalone `calc`"),
                            _ => {}
                        }
                    }
                    let stmt = if self.eat(Assign) { Stmt::Assign(e, self.expr()?) } else { Stmt::Eval(e) };
                    self.need(Semi, "; or }")?;
                    stmt
                }
            };
            stmts.push(StmtId(self.ast.stmts.len() as u32));
            self.ast.stmts.push(self.node(start, kind));
        }
        Ok(self.push(open, Expr::Block(stmts, tail)))
    }
}
