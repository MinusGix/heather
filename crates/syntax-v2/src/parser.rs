use super::*;
use Kind::*;
use std::collections::HashMap;

type Parsed<T> = Result<T, Error>;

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

// The release comparison instantiates the same parser without angle lookahead.
fn parse_with<const ANGLES: bool>(source: &str) -> Ast<'_> {
    let mut p = Parser::<ANGLES>::new(source);
    p.ast.roots = p.items(false);
    p.ast
}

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
    last_close: Option<usize>,
    // Reuse empty stacks across sibling expressions. No parse results are cached.
    frames: Vec<Frame>,
    angles: Vec<usize>,
}

impl<'s, const ANGLES: bool> Parser<'s, ANGLES> {
    fn new(source: &'s str) -> Self {
        let tokens = lex(source);
        // Flat files average about two expressions per five tokens.
        // Bound the hint for huge runs of junk or deeply nested input.
        let n = tokens.len().min(1 << 21);
        let items = n / 24;
        let ast = Ast {
            exprs: Vec::with_capacity(n / 5 * 2),
            decls: Vec::with_capacity(items),
            tokens, ..Ast::default()
        };
        Self { source, ast, frames: Vec::new(), angles: Vec::new(), ascii: [None; 128], recent: [None; 128], intern: HashMap::with_capacity(items),
            pos: TokId(0), depth: 0, no_gt_end: 0, namespaces: 0, last_close: None }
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

    fn push_node(&mut self, node: Node<Expr>) -> ExprId {
        let id = ExprId(self.ast.exprs.len() as u32);
        self.ast.exprs.push(node);
        id
    }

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
        matches!(kind, Ident | Inst | Inductive | Const | By | Var)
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

    fn param_list(&mut self, close: Kind, header: bool, params: &mut Vec<Node<Param>>) -> Parsed<()> {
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
                if matches!(p.kind(), Hole | By) { Ok(p.symbol()) } else { p.name() }
            };
            let first = binder(self)?;
            if header && self.keyword("as") {
                let op = self.operator_name()?;
                self.ast.syntax.push(Surface::Alias(first, op));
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
                let value = self.expr()?;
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

    fn params(&mut self, header: bool) -> Parsed<Vec<Node<Param>>> {
        let mut params = Vec::new();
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
                params.push(self.node(start, Param {
                    generic:true, braced:false, mode:Mode::Implicit, name, ty,
                }));
                if self.eat(Gt) { break; }
                self.need(Comma, "comma or `>` after generic parameter")?;
                if self.eat(Gt) { break; }
            }
        }
        if self.eat(LParen) { self.param_list(RParen, header, &mut params)?; }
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
            "⊓" if min <= 11 => Some(("⊓", 12)),
            "⊔" if min <= 11 => Some(("⊔", 12)),
            "&" if min <= 8 => Some(("&", 9)),
            "⊕" if min <= 7 => Some(("⊕", 8)),
            "^" => Some(("^", 12)),
            _ => None,
        }
    }

    fn inverse(&self) -> bool {
        self.kind() == Invalid && &self.source[self.ast[self.pos].span] == "⁻"
            && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start
            && &self.source[self.ast[TokId(self.pos.0+1)].span] == "¹"
    }

    fn operator_name(&mut self) -> Parsed<Name> {
        if self.inverse() {
            let start = self.bump().span.start;
            self.bump();
            return Ok(self.intern_name(self.node(start, ()).span, "⁻¹"));
        }
        let k = self.kind();
        if !matches!(k, Plus | Minus | Star | Slash | Percent | Approx | Concat | Lt | Le |
            Gt | Ge | Bang | Pipe | Eq | Ne | And | Or)
            && !matches!(&self.source[self.ast[self.pos].span], "∙" | "⊓" | "⊔" | "⊕" | "^" | "&" | "~")
        { return self.error("operator"); }
        let first = self.bump().span;
        if matches!(k, Lt | Gt) && self.start() == first.end { self.eat(k); }
        let span = self.node(first.start, ()).span;
        Ok(self.intern_name(span, &self.source[span]))
    }

    fn qualified_name(&mut self) -> Parsed<Name> {
        let mut name = self.contextual_name()?;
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
        if self.eat(For) {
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
                let name = self.name()?;
                self.need(Colon, ":")?;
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
            "owned" | "csimp" | "pkg" | "interface")
    }

    fn declaration(&mut self, imports: bool) -> Parsed<DeclId> {
        let start = self.start();
        let export = self.keyword("export");
        let public = export || self.eat(Pub);
        let modifier = (!export && self.is_modifier()).then(|| self.symbol());
        let mut instance = !export && self.eat(Inst);
        if instance && !matches!(self.kind(), Fn | Theorem | Axiom) {
            return self.error("instance function, theorem or axiom");
        }
        let id = DeclId(self.ast.decls.len() as u32);
        if let Some(m) = modifier {
            let valid = match self.ast[m.kind] {
                "spec" | "owned" | "interface" => self.kind() == Fn,
                "evidence" | "csimp" => self.kind() == Theorem,
                "register" => self.word() == "def",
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
                let name = if section { self.symbol() } else { self.bump(); self.name()? };
                let params = if section { self.params(true)? } else { Vec::new() };
                self.need(LBrace, "{")?;
                if self.namespaces >= 64 { return self.error("shallower namespace"); }
                self.namespaces += 1;
                let members = self.items(true);
                self.namespaces -= 1;
                // Keep recovered children scoped even if EOF closes the namespace.
                if let Err(e) = self.need(RBrace, "}") { self.ast.errors.push(e); }
                if section {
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
            Ident if self.word() == "designation" => self.designation(id)?,
            k if matches!(k, Fn | Theorem | Axiom | Inductive | Coinductive | Struct)
                || matches!(self.word(), "class" | "def" | "record" | "codata") => {
                let class = self.word() == "class";
                let record = self.word() == "record";
                let codata = self.word() == "codata";
                let head = self.bump().kind;
                let name = if modifier.is_some() || head == Ident { self.qualified_name()? }
                    else if head == Fn { self.contextual_name()? } else { self.name()? };
                if self.kind() == Scope {
                    return self.error("a plain declaration name (qualify references and modules with `::`)");
                }
                let universes = if self.eat(Dot) {
                    self.need(LBracket, "[")?;
                    if self.kind() == RBracket { return self.error("universe name"); }
                    self.list(RBracket, Self::name)?
                } else { Vec::new() };
                let params = self.params(true)?;
                let header = Header { name, universes, params };
                if class {
                    let mut parents = Vec::new();
                    if self.keyword("extends") {
                        loop {
                            let parent = self.nested(|p| p.pratt(Context::Fields))?;
                            let tag = if self.keyword("as") { Some(self.name()?) } else { None };
                            parents.push((parent, tag));
                            if !self.eat(Comma) { break; }
                        }
                    }
                    self.ast.syntax.push(Surface::Class(id, parents));
                    self.item(Struct, header)?
                } else if record {
                    self.ast.syntax.push(Surface::Record(id));
                    self.item(Struct, header)?
                } else if codata {
                    self.ast.syntax.push(Surface::Codata(id));
                    self.item(Inductive, header)?
                } else if head == Ident {
                    self.need(Colon, ":")?;
                    let ty = self.nested(|p| p.pratt(Context::Binding))?;
                    if !self.eat(Assign) { self.need(Define, "= or :=")?; }
                    let value = self.expr()?;
                    self.need(Semi, ";")?;
                    self.ast.syntax.push(Surface::Definition(id));
                    Item::Fn(header, ty, value)
                } else if head == Fn && self.kind() == LBrace
                    && modifier.is_some_and(|m| self.ast[m.kind] == "owned") {
                    self.ast.syntax.push(Surface::ImplicitUnit(id));
                    let ty = self.head(header.name.span, "Unit");
                    Item::Fn(header, ty, self.block()?)
                } else { self.item(head, header)? }
            }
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
                let name = self.name()?;
                self.need(LParen, "(")?;
                let at = self.start();
                let target = self.path()?;
                let ty = self.push(at, Expr::Path(target));
                self.need(RParen, ")")?;
                self.need(Semi, ";")?;
                self.ast.syntax.push(Surface::Generate(id));
                Item::Axiom(Header { name, universes: vec![], params: vec![] }, ty)
            }
            _ => return self.error("declaration"),
        };
        let id = DeclId(self.ast.decls.len() as u32);
        self.ast.decls.push(self.node(start, Decl { public, instance, item }));
        Ok(id)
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
                let ty = self.nested(|p| p.pratt(Context::Signature))?;
                self.decreases()?;
                Item::Fn(header, ty, self.block()?)
            }
            Axiom | Theorem => {
                self.need(Colon, ":")?;
                let ty = if head == Theorem { self.nested(|p| p.pratt(Context::Goal))? }
                    else { self.type_expr()? };
                if head == Axiom {
                    self.need(Semi, ";")?;
                    Item::Axiom(header, ty)
                } else {
                    self.decreases()?;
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
                    let params = self.params(false)?;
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
            let spec = sep == Colon && self.kind() == Ident
                && self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("spec");
            let name = if matches!(self.kind(), Var | Const | Implicit | By) { self.symbol() } else { self.name()? };
            if spec { self.ast.syntax.push(Surface::SpecField(name)); }
            self.need(sep, match sep { Colon => ":", Define => ":=", _ => "=>" })?;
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
        Plus => (B::Add, 10), Minus => (B::Sub, 10),
        Star => (B::Mul, 11), Slash => (B::Div, 11), Percent => (B::Rem, 11),
        _ => return None,
    };
    Some((op, power, power + 1))
}

// The pending Pratt calls live here so List(List(...)), parentheses,
// long arrows and prefixes all use constant native stack space.
enum Frame {
    Range(ExprId, Name, Name, ExprId),
    Prefix(u32, Unary),
    Pull(ExprId),
    Borrow(ExprId),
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
enum Context { LambdaType, Capture, Statement, Value, Type, Signature, Fields, Bound, Goal, Binding, Calculation }

impl<const ANGLES: bool> Parser<'_, ANGLES> {
    // Guard residual recursion through control forms, blocks and patterns.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth >= 64 { return self.error("shallower nesting"); }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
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
            Context::Capture | Context::LambdaType | Context::Type | Context::Signature | Context::Fields | Context::Bound => return true,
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
                If if goal && i > 0 && rest[i-1].kind == Else => pending += 1,
                If if goal => pending += 2,
                Match | Corec if goal => pending += 1,
                // A goal cannot end at a comma. In ∃ x: T, { ... } the
                // block belongs to the existential, even after a proof '='.
                LBrace if goal && i > 0 && rest[i-1].kind == Comma => braces = 1,
                // Require an update field: 'with' can itself be a name before a proof.
                LBrace if goal && i >= 2 && !matches!(rest[i-2].kind, Dot | Scope) && rest[i-1].kind == Ident
                    && &self.source[rest[i-1].span] == "with"
                    && matches!(&rest[i+1..], [Token { kind: Ident | Inst, .. },
                        Token { kind: Assign, .. }, ..]) => braces = 1,
                LBrace if goal && Self::record_fields(&rest[i..]) => braces = 1,
                LBrace if pending > 0 => {
                    pending -= 1;
                    braces = 1;
                }
                By if i > 0 && rest[i-1].kind == Dot => {}
                By | If | Match | Corec => return false,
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
        const BUDGET: usize = 128;
        let end = ts.len().min(i + BUDGET);
        // Monotone token cursor: extend a known '>'-free window only by
        // its new suffix. No parse results or per-position tables.
        if i < no_gt_end && !ts[no_gt_end..end].iter().any(|t| t.kind == Gt) {
            *window = end;
            return None;
        }
        // Each delimiter has its own count of possible generic openers.
        // Leaving it discards unmatched '<' comparisons in that expression.
        let mut levels = [(Eof, 0u8); BUDGET];
        let mut level = 0;
        let mut brackets = 0;
        let mut saw_close = false;
        for (j,t) in ts.iter().enumerate().take(end).skip(i) {
            match t.kind {
                Lt if ts[j-1].span.end == t.span.start => levels[level].1 += 1,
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
                        return (!matches!(ts[j+1].kind,
                            Ident | Nat | Str | Sort | Hole | At | Minus | Bang | Not |
                            Match | If | Corec | By | LAngle | Exists)).then_some(j);
                    }
                }
                LParen | LBracket | LAngle => {
                    level += 1;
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
                FatArrow if level > 0 => {}
                // A lambda or existential can bind at the top of a type argument.
                Colon | Pipe => {}
                Semi if brackets > 0 => {}
                Ident | Nat | Str | Sort | Hole | Scope | Dot | Comma | Arrow | Question | Plus | Exists | Star | Minus | Slash |
                Not | Squash | Assign | Eq | Approx | Concat | Ge | Le | Ne | And | Or | Iff => {}
                _ => return None,
            }
        }
        if !saw_close { *window = end; }
        None
    }

    // Inspect only a flat name prefix, never the type or the arrow body.
    fn binder_start(&self, offset: usize) -> bool {
        let mut ts = self.ast.tokens[self.pos.0 as usize + offset..].iter().take(64);
        while let Some(Token { kind: Ident | Hole, .. }) = ts.next() {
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
        matches!(next, Ident | Hole | LParen | LBrace)
            && &self.source[self.ast[self.pos].span] == "λ"
            && (!matches!(next, LParen | LBrace) || self.binder_start(2)
                || next == LBrace && matches!(&self.ast.tokens[self.pos.0 as usize+2..],
                    [Token { kind: Ident, .. }, Token { kind: RBrace, .. },
                     Token { kind: Ident | Hole | LBrace | FatArrow, .. }, ..]))
    }

    fn lambda_binders(&mut self, params: &mut Vec<Node<Param>>) -> Parsed<()> {
        while matches!(self.kind(), LParen | LBrace | Ident | Hole) {
            if self.eat(LBrace) {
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

    fn pratt(&mut self, mut context: Context) -> Parsed<ExprId> {
        // Consuming an equation changes only the next top-level separator.
        // Nested operands still inherit the goal or binding's type context.
        let mut equation = false;
        let mut angle_depths = std::mem::take(&mut self.angles);
        let mut delimiters = 0usize;
        let mut stack = std::mem::take(&mut self.frames);
        'operand: loop {
            let start = self.start();
            let mut lhs = match self.kind() {
                LBrace if self.binder_start(1) && matches!(context, Context::Type | Context::Signature | Context::Fields) => {
                    let span = self.bump().span;
                    let mut params = Vec::new();
                    self.param_list(RBrace, false, &mut params)?;
                    self.need(Arrow, "-> after implicit binder")?;
                    let pi = self.head(span, "Pi");
                    stack.push(Frame::Binder(start, params, Some(pi)));
                    continue;
                }
                LAngle => {
                    let span = self.bump().span;
                    let f = self.head(span, "AnonCtor");
                    if !self.eat(RAngle) {
                        delimiters += 1;
                        stack.push(Frame::Constructor(f, Vec::new()));
                        continue;
                    }
                    self.call(start, f, &[])
                }
                Invalid if matches!(&self.source[self.ast[self.pos].span], "∑" | "∏") => {
                    let op = self.symbol();
                    let name = self.name()?;
                    self.need(Lt, "< after range index")?;
                    let bound = self.expr()?;
                    self.need(Comma, ", after bound")?;
                    let path = vec![self.intern_name(op.span, "MonoidRel"), self.intern_name(op.span, "range")];
                    let f = self.push_node(Node { span: op.span, kind: Expr::Path(path) });
                    stack.push(Frame::Range(f, op, name, bound));
                    continue;
                }
                Exists => {
                    let span = self.bump().span;
                    let name = self.name()?;
                    self.need(Colon, ": after existential binder")?;
                    let ty = self.type_expr()?;
                    let param = self.node(name.span.start, Param {
                        generic: false, braced: false, mode: Mode::Explicit, name, ty,
                    });
                    let head = self.head(span, "Exists");
                    let arg = Node { span: self.ast[ty].span, kind: Arg { name: None, value: ty } };
                    let f = self.push(start, Expr::Generic(head, vec![arg], false));
                    self.need(Comma, ", after existential domain")?;
                    stack.push(Frame::Binder(start, vec![param], Some(f)));
                    continue;
                }
                Lt | LeftArrow if self.bind_arrow()
                    && matches!(stack.last(), Some(Frame::Call(..) | Frame::Parens(..))) => {
                    if self.bump().kind == Lt { self.bump(); }
                    let span = self.node(start, ()).span;
                    stack.push(Frame::Pull(self.head(span, "<-")));
                    continue;
                }
                // A bare operator in an argument slot denotes the operation.
                Plus | Minus | Star | Slash | Percent | Approx | Lt | Le | Ge | Concat | Invalid | Or | And
                    if &self.source[self.ast[self.pos].span] != "·" && matches!(self.ast[TokId(self.pos.0+1)].kind, Comma | RParen)
                        && (matches!(stack.last(), Some(Frame::Call(..))) ||
                            self.ast[TokId(self.pos.0-1)].kind == Define) => {
                    let op = self.operator_name()?;
                    self.push(start, Expr::Path(vec![op]))
                }
                // Reuse the explicit binder stack for block continuations.
                // A formatted Bind::seq must cost one nesting level per bind.
                Pipe => {
                    self.bump();
                    if self.kind() == Pipe { return self.error("lambda parameter"); }
                    let mut params = Vec::new();
                    self.param_list(Pipe, false, &mut params)?;
                    if matches!(stack.last(), Some(Frame::Angles(..))) || self.kind() == LBrace && matches!(stack.last(), Some(Frame::Call(..))) {
                        stack.push(Frame::Binder(start, params, None));
                        continue;
                    }
                    let body = self.type_expr()?;
                    self.push(start, Expr::Lambda(params, body))
                }
                Invalid if &self.source[self.ast[self.pos].span] == "&"
                    && self.ast[TokId(self.pos.0+1)].kind == Mut => {
                    self.bump();
                    self.bump();
                    let f = self.head(self.node(start, ()).span, "RefMut");
                    stack.push(Frame::Borrow(f));
                    continue;
                }
                Minus | Bang => {
                    let op = if self.bump().kind == Minus { Unary::Neg } else { Unary::Not };
                    stack.push(Frame::Prefix(start, op));
                    continue;
                }
                Not => {
                    let span = self.bump().span;
                    stack.push(Frame::Not(self.head(span, "Not")));
                    continue;
                }
                LParen => {
                    let span = self.bump().span;
                    if self.binder_start(0) {
                        // A single x : T is also an ascription before a
                        // call, projection, infix operator or closing delimiter.
                        let colon = self.ast[TokId(self.pos.0+1)].span;
                        let mut params = Vec::new();
                        self.param_list(RParen, false, &mut params)?;
                        if let [param] = params.as_slice()
                            && (infix(self.kind()).is_some() && self.kind() != Arrow
                                || self.kind() == LParen && !self.typed_binder_group()
                                || self.kind() == Invalid && (self.inverse() || self.symbol_infix(0).is_some())
                                || matches!(self.kind(), Pipe | Concat | Approx | LBracket | Scope
                                    | Assign | Dot | RParen | Comma | RBracket | RAngle | Semi | Question | RBrace))
                        {
                            let name = param.kind.name;
                            let kind = if self.ast[name.kind] == "_" { Expr::Hole(None) }
                                else { Expr::Path(vec![name]) };
                            let value = self.push_node(Node { span: name.span, kind });
                            self.ascription(start, colon, value, param.kind.ty)
                        } else {
                            // Only a single group can introduce a Pi domain.
                            let pi = if matches!(self.kind(), LParen | Ident | Hole | Turnstile) {
                                self.lambda_binders(&mut params)?;
                                self.need(Turnstile, "⊢ after proof binders")?;
                                None
                            } else {
                                self.need(Arrow, "-> after dependent binder")?;
                                Some(self.head(span, "Pi"))
                            };
                            stack.push(Frame::Binder(start, params, pi));
                            continue;
                        }
                    } else if !self.eat(RParen) {
                        delimiters += 1;
                        stack.push(Frame::Parens(start, Vec::new()));
                        continue;
                    } else { self.push(start, Expr::Tuple(Vec::new())) }
                }
                Sort => {
                    self.bump();
                    if self.eat(LParen) {
                        delimiters += 1;
                        stack.push(Frame::Sort(start));
                        continue;
                    }
                    self.push(start, Expr::Sort(None))
                }
                // Only adjacent words start this form. Keep apply(x) and
                // the bare name apply available as ordinary expressions.
                Ident if self.ast[TokId(self.pos.0+1)].kind == Ident
                    && matches!(self.ast[TokId(self.pos.0+2)].kind, Scope | Semi)
                    && self.keyword("apply") =>
                {
                    let at = self.start();
                    let path = self.path()?;
                    let f = self.push(at, Expr::Path(path));
                    self.need(Semi, "; after apply target")?;
                    let mut args = Vec::new();
                    while self.keyword("give") {
                        args.push(self.expr()?);
                        self.need(Semi, "; after give argument")?;
                    }
                    args.push(self.type_expr()?);
                    self.call(start, f, &args)
                }
                Ident if self.ast[TokId(self.pos.0+1)].kind == LBrace && self.word() == "calc"
                    && !Self::record_fields(&self.ast.tokens[self.pos.0 as usize+1..])
                    && (context == Context::Statement || matches!(self.ast[TokId(self.pos.0-1)].kind,
                        FatArrow | LParen | Comma | Assign | Define | Return | Pipe | Turnstile))
                    => self.calculation()?,
                Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("within") => {
                    let head = self.head(self.ast[TokId(self.pos.0-1)].span, "within");
                    let at = self.start();
                    let path = self.path()?;
                    let world = self.push(at, Expr::Path(path));
                    let binder = if self.eat(For) {
                        let name = self.name()?;
                        self.need(Colon, ":")?;
                        Some((name, self.type_expr()?))
                    } else { None };
                    let body = self.block()?;
                    let id = self.call(start, head, &[world, body]);
                    self.ast.syntax.push(if let Some((name, ty)) = binder {
                        Surface::WithinFor(id, name, ty)
                    } else { Surface::Within(id) });
                    id
                }
                Ident | Hole if self.proof_binders() => {
                    let mut params = Vec::new();
                    self.lambda_binders(&mut params)?;
                    self.need(Turnstile, "⊢ after proof binders")?;
                    stack.push(Frame::Binder(start, params, None));
                    continue;
                }
                Ident if self.lambda_start() => {
                    self.bump();
                    let mut params = Vec::new();
                    self.lambda_binders(&mut params)?;
                    self.need(FatArrow, "=> after lambda parameters")?;
                    if matches!(stack.last(), Some(Frame::Angles(..))) {
                        stack.push(Frame::Binder(start, params, None));
                        continue;
                    }
                    let body = self.type_expr()?;
                    self.push(start, Expr::Lambda(params, body))
                }
                Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("induct") => {
                    let target = self.expr()?;
                    self.need(LBrace, "{ after induction target")?;
                    let arms = self.list(RBrace, Self::arm)?;
                    let id = self.push(start, Expr::Match(target, vec![], None, arms));
                    self.ast.syntax.push(Surface::Induction(id));
                    id
                }
                Fn | By if matches!(self.ast[TokId(self.pos.0+1)].kind, LParen | Dot | RParen | Comma | Semi | RBrace)
                    || self.kind() == Fn && self.ast[TokId(self.pos.0+1)].kind == LBrace => {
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
                        continue;
                    }
                    self.push(start, Expr::Path(path))
                }
                // Keep nested blocks off the control-expression stack.
                LBrace => self.block_body()?,
                _ => self.atom(context == Context::Statement && stack.is_empty())?,
            };

            loop {
                let start = self.ast[lhs].span.start;
                match self.kind() {
                    LBrace if context != Context::Fields
                        && matches!(self.ast[lhs].kind, Expr::Path(_) | Expr::Generic(..))
                        && Self::record_fields(&self.ast.tokens[self.pos.0 as usize..]) =>
                    {
                        self.bump();
                        let args = self.list(RBrace, |p| {
                            let at = p.start();
                            let name = Some(p.name()?);
                            p.need(Colon, ": after field name")?;
                            let value = p.type_expr()?;
                            Ok(p.node(at, Arg { name, value }))
                        })?;
                        lhs = self.push(start, Expr::Call(lhs, args));
                        continue;
                    }
                    Ident if self.ast[TokId(self.pos.0+1)].kind == LBrace && self.keyword("with") => {
                        let span = self.ast[TokId(self.pos.0-1)].span;
                        let f = self.head(span, "RecordUpdate");
                        self.bump();
                        if self.kind() == RBrace { return self.error("updated field"); }
                        let mut args = vec![Node {
                            span: self.ast[lhs].span, kind: Arg { name: None, value: lhs },
                        }];
                        args.extend(self.list(RBrace, |p| {
                            let at = p.start();
                            let name = Some(p.name()?);
                            p.need(Assign, "= after updated field")?;
                            let value = p.type_expr()?;
                            Ok(p.node(at, Arg { name, value }))
                        })?);
                        lhs = self.push(start, Expr::Call(f, args));
                        continue;
                    }
                    Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("decreasing") => {
                        let name = self.name()?;
                        let id = self.push(start, Expr::Group(lhs));
                        self.ast.syntax.push(Surface::Decreasing(id, name));
                        lhs = id;
                        continue;
                    }
                    LBracket => {
                        let span = self.bump().span;
                        let index = self.expr()?;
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
                            stack.push(Frame::Call(lhs, Vec::with_capacity(1), None));
                            continue 'operand;
                        }
                        lhs = self.push(start, Expr::Call(lhs, Vec::new()));
                        continue;
                    }
                    Dot => {
                        self.bump();
                        if self.eat(LBracket) {
                            delimiters += 1;
                            stack.push(Frame::Levels(lhs, Vec::new()));
                            continue 'operand;
                        }
                        if !matches!(self.kind(), Ident | Nat | By | Inst | Var | Const | Implicit) { return self.error("field"); }
                        let field = self.symbol();
                        lhs = self.push(start, Expr::Project(lhs, field));
                        continue;
                    }
                    Invalid if self.inverse() => {
                        let op = self.operator_name()?;
                        let f = self.push_node(Node { span: op.span, kind: Expr::Path(vec![op]) });
                        lhs = self.call(start, f, &[lhs]);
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
                    Some(Frame::Prefix(..) | Frame::Pull(_) | Frame::Borrow(_)) => 13,
                    Some(Frame::Range(..)) => 6,
                    Some(Frame::Not(_)) => 5,
                    Some(Frame::Infix(_, _, power) | Frame::Operator(_, _, power)) => *power,
                    _ => 0,
                };
                let k = match self.kind() {
                    Assign | Eq | Ne | Le | Ge | Lt | Gt | Approx | Iff if context == Context::Calculation
                        && delimiters == 0 && angle_depths.is_empty() => Eof,
                    Lt if context == Context::Binding && delimiters == 0 && self.bind_arrow() => Eof,
                    Gt if angle_depths.last() == Some(&delimiters) || (context == Context::Bound && delimiters == 0) => Eof,
                    Assign if min > 5 => Assign,
                    Assign if delimiters > 0 && (matches!(stack.last(), Some(Frame::Binder(..)))
                        || matches!(self.ast[lhs].kind, Expr::Group(_))) => Eq,
                    Assign if !angle_depths.is_empty() => Eq,
                    Assign if delimiters > 0 && context == Context::Statement => {
                        if matches!(stack.last(), Some(Frame::Parens(..))) { Eq } else { Assign }
                    }
                    Assign if delimiters > 0 && context != Context::Value => Eq,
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
                    Concat if min <= 11 => Some(("Concat", 10)),
                    Pipe if min <= 6 && (delimiters > 0 || context != Context::LambdaType
                        && !(context == Context::Capture && matches!(&self.ast.tokens[self.pos.0 as usize+1..],
                            [Token { kind: Ident, .. }, Token { kind: Pipe, .. }, Token { kind: LBrace, .. }, ..])))
                        => Some(("|", 7)),
                    Lt | Gt if min <= 9 && self.ast[TokId(self.pos.0+1)].kind == k
                        && self.ast[self.pos].span.end == self.ast[TokId(self.pos.0+1)].span.start => {
                        Some((if k == Lt { "<<" } else { ">>" }, 10))
                    }
                    Approx if min <= 5 => Some(("Same", 6)),
                    Invalid if min <= 12 => self.symbol_infix(min),
                    _ => None,
                } {
                    let mut span = self.bump().span;
                    if matches!(k, Lt | Gt) { span.end = self.bump().span.end; }
                    stack.push(Frame::Operator(lhs, self.head(span, name), right));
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

                lhs = match stack.pop() {
                    None => {
                        self.frames = stack;
                        self.angles = angle_depths;
                        return Ok(lhs);
                    }
                    Some(Frame::Borrow(f)) => {
                        let id = self.call(self.ast[f].span.start, f, &[lhs]);
                        self.ast.syntax.push(Surface::BorrowMut(id));
                        id
                    }
                    Some(Frame::Not(f) | Frame::Pull(f)) => self.call(self.ast[f].span.start, f, &[lhs]),
                    Some(Frame::Range(f, op, name, bound)) => {
                        let ty = self.head(name.span, "Nat");
                        let param = Node { span: name.span, kind: Param {
                            generic: false, braced: false, mode: Mode::Explicit, name, ty,
                        }};
                        let body = self.push(name.span.start, Expr::Lambda(vec![param], lhs));
                        let symbol = self.head(op.span, if self.ast[op.kind] == "∑" { "+" } else { "*" });
                        let id = self.call(op.span.start, f, &[symbol, bound, body]);
                        self.ast.syntax.push(Surface::Range(id, op));
                        id
                    }
                    Some(Frame::Binder(at, params, pi)) => {
                        let family = self.push(at, Expr::Lambda(params, lhs));
                        if let Some(f) = pi { self.call(at, f, &[family]) } else { family }
                    }
                    Some(Frame::Prefix(at, op)) => self.push(at, Expr::Unary(op, lhs)),
                    Some(Frame::Operator(x, f, _)) => self.call(self.ast[x].span.start, f, &[x, lhs]),
                    Some(Frame::Infix(x, op, _)) =>
                        self.push(self.ast[x].span.start, Expr::Binary(op, x, lhs)),
                    Some(Frame::Sort(at)) => {
                        delimiters -= 1;
                        self.need(RParen, ")")?;
                        self.push(at, Expr::Sort(Some(lhs)))
                    }
                    Some(Frame::Constructor(f, mut xs)) => {
                        xs.push(lhs);
                        if self.eat(Comma) && self.kind() != RAngle {
                            stack.push(Frame::Constructor(f, xs));
                            continue 'operand;
                        }
                        delimiters -= 1;
                        self.need(RAngle, "⟩")?;
                        self.call(self.ast[f].span.start, f, &xs)
                    }
                    Some(Frame::Parens(at, xs)) if xs.is_empty() && self.kind() == Colon => {
                        let colon = self.bump().span;
                        let ty = self.type_expr()?;
                        self.need(RParen, ")")?;
                        delimiters -= 1;
                        self.ascription(at, colon, lhs, ty)
                    }
                    Some(Frame::Parens(at, mut xs)) => {
                        let comma = self.eat(Comma);
                        xs.push(lhs);
                        if comma && self.kind() != RParen {
                            stack.push(Frame::Parens(at, xs));
                            continue 'operand;
                        }
                        delimiters -= 1;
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
                        delimiters -= 1;
                        self.need(RParen, ")")?;
                        self.push(self.ast[f].span.start, Expr::Call(f, args))
                    }
                    Some(Frame::Angles(f, mut args, scoped)) => {
                        args.push(self.node(start, Arg { name:None, value:lhs }));
                        if self.eat(Comma) && self.kind() != Gt {
                            stack.push(Frame::Angles(f,args,scoped));
                            continue 'operand;
                        }
                        self.need(Gt, ">")?;
                        angle_depths.pop();
                        self.push(self.ast[f].span.start, Expr::Generic(f,args,scoped))
                    }
                    Some(Frame::Levels(f, mut levels)) => {
                        levels.push(lhs);
                        if self.eat(Comma) && self.kind() != RBracket {
                            stack.push(Frame::Levels(f, levels));
                            continue 'operand;
                        }
                        delimiters -= 1;
                        self.need(RBracket, "]")?;
                        self.push(self.ast[f].span.start, Expr::Universes(f, levels))
                    }
                };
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
            LBracket => {
                let open = self.bump().span;
                if self.eat(RBracket) { return Ok(self.head(self.node(start, ()).span, "Nil")); }
                let first = self.expr()?;
                if self.eat(Semi) {
                    let len = self.expr()?;
                    self.need(RBracket, "] after vector length")?;
                    let f = self.head(open, "Vec");
                    return Ok(self.call(start, f, &[first, len]));
                }
                let mut items = vec![first];
                while self.eat(Comma) && self.kind() != RBracket { items.push(self.expr()?); }
                self.need(RBracket, "]")?;
                let close = self.ast[TokId(self.pos.0 - 1)].span;
                let mut tail = self.head(close, "Nil");
                for (i, item) in items.into_iter().enumerate().rev() {
                    let span = if i == 0 { open } else { self.ast[item].span };
                    let f = self.head(span, "Cons");
                    tail = self.call(span.start, f, &[item, tail]);
                }
                return Ok(tail);
            }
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
            Hole => { self.bump(); Expr::Hole(None) }
            Question => { self.bump(); Expr::Hole(Some(self.name()?)) }
            At => {
                self.bump();
                let at = self.start();
                let path = self.path()?;
                let f = self.push(at, Expr::Path(path));
                Expr::Unary(Unary::Explicit, f)
            }
            If => {
                self.bump();
                let pat = if self.eat(Let) {
                    let pat = self.pattern()?;
                    self.need(Define, ":= after pattern")?;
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
                let no = if statement && self.kind() != Else && pat.is_none() {
                    self.push(self.ast[yes].span.start, Expr::Block(vec![], None))
                } else {
                    self.need(Else, "else")?;
                    if self.kind() == If { self.nested(|p| p.atom(statement))? } else { self.block()? }
                };
                if let Some(pat) = pat {
                    let wild = PatId(self.ast.patterns.len() as u32);
                    self.ast.patterns.push(Node { span: self.ast[no].span, kind: Pattern::Wild });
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
                let scrutinee = self.expr()?;
                let generalizing = if self.keyword("generalizing") {
                    self.need(LParen, "(")?;
                    if self.kind() == RParen { return self.error("local name"); }
                    self.list(RParen, Self::name)?
                } else { Vec::new() };
                // A colon alone retains the original motive grammar. In
                // `match h: value as motive` the first name binds the equation.
                let annotation = self.annotation()?;
                let motive = if self.keyword("as") { Some(self.type_expr()?) } else { None };
                let (scrutinee, equation) = if let (Some(value), Some(_)) = (annotation, motive) {
                    let Expr::Path(path) = &self.ast[scrutinee].kind else { return self.error("match equation name"); };
                    let [name] = path.as_slice() else { return self.error("match equation name"); };
                    (value, Some(*name))
                } else { (scrutinee, None) };
                self.need(LBrace, "{")?;
                let arms = self.list(RBrace, Self::arm)?;
                let id = ExprId(self.ast.exprs.len() as u32);
                if binding { self.ast.syntax.push(Surface::BindingMatch(id)); }
                if let Some(name) = equation { self.ast.syntax.push(Surface::EquationMatch(id, name)); }
                Expr::Match(scrutinee, generalizing, motive.or(annotation), arms)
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
                else {
                    let at = self.start();
                    let name = self.name()?;
                    let f = self.push(at, Expr::Path(vec![name]));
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

    // A calculation is a call with an initial term followed by pairs of
    // relation-labelled endpoints and proofs. Keep each endpoint only once.
    fn calculation(&mut self) -> Parsed<ExprId> {
        let token = self.ast[self.pos];
        let start = self.start();
        let name = self.symbol();
        let head = self.push(start, Expr::Path(vec![name]));
        self.need(LBrace, "{")?;
        let at = self.start();
        let first = self.nested(|p| p.pratt(Context::Calculation))?;
        let mut args = vec![self.node(at, Arg { name: None, value: first })];
        loop {
            if !matches!(self.kind(), Assign | Eq | Ne | Le | Ge | Lt | Gt | Approx | Iff) {
                return error_at(token, "a calculation step or a tactic block `by { ... }`");
            }
            let op = self.symbol();
            let value = self.expr()?;
            args.push(self.node(op.span.start, Arg { name: Some(op), value }));
            self.need(Define, ":= before calculation proof")?;
            let at = self.start();
            let value = self.expr()?;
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
        let body = self.type_expr()?;
        Ok(self.node(start, Arm { pat, ih, body }))
    }

    fn pattern(&mut self) -> Parsed<PatId> {
        self.nested(|p| {
            let start = p.start();
            let kind = match p.kind() {
                Hole => { p.bump(); Pattern::Wild }
                Nat => Pattern::Nat(p.symbol().kind),
                Ident | Inst => {
                    let path = p.path()?;
                    let args = if p.eat(LParen) { Some(p.list(RParen, Self::pattern)?) } else { None };
                    Pattern::Path(path, args)
                }
                LAngle => { p.bump(); Pattern::Tuple(p.list(RAngle, Self::pattern)?) }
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
        self.statements(open)
    }

    fn binding_pattern(&mut self) -> Parsed<PatId> {
        let at = self.start();
        let kind = match self.kind() {
            LParen | LAngle => {
                let close = if self.bump().kind == LParen { RParen } else { RAngle };
                let fields = self.nested(|p| p.list(close, Self::binding_pattern))?;
                if fields.len() < 2 { return self.error("at least two destructured fields"); }
                Pattern::Tuple(fields)
            }
            Hole => { self.bump(); Pattern::Wild }
            _ => Pattern::Path(vec![self.name()?], None),
        };
        let pat = PatId(self.ast.patterns.len() as u32);
        self.ast.patterns.push(self.node(at, kind));
        Ok(pat)
    }

    fn destructure(&mut self, start: u32) -> Parsed<ExprId> {
        let at = self.start();
        let pat = self.binding_pattern()?;
        let binding = self.bind_arrow();
        if binding && self.bump().kind == Lt { self.bump(); }
        if !binding && !self.eat(Define) { self.need(Assign, ":= or =")?; }
        let value = self.expr()?;
        self.need(Semi, ";")?;
        let body = self.nested(|p| p.statements(p.start()))?;
        let arm = self.node(at, Arm { pat, ih: None, body });
        let id = self.push(start, Expr::Match(value, Vec::new(), None, vec![arm]));
        if binding { self.ast.syntax.push(Surface::BindingMatch(id)); }
        Ok(id)
    }

    fn sequence(&mut self, start: u32, name: Name, ty: Option<ExprId>) -> Parsed<ExprId> {
        let arrow = self.bump();
        if arrow.kind == Lt { self.bump(); }
        let span = self.node(arrow.span.start, ()).span;
        let path = vec![self.intern_name(span, "Bind"), self.intern_name(span, "seq")];
        let f = self.push_node(Node { span, kind: Expr::Path(path) });
        let value = self.expr()?;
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
    fn statements(&mut self, open: u32) -> Parsed<ExprId> {
        let mut stmts = Vec::new();
        let mut tail = None;
        let mut obligations = Vec::new();
        while !self.eat(RBrace) {
            let start = self.start();
            let kind = match self.kind() {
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
                Let if self.ast[TokId(self.pos.0+1)].kind == LBrace => {
                    self.bump();
                    self.bump();
                    if self.kind() == RBrace { return self.error("record field"); }
                    let fields = self.list(RBrace, |p| {
                        let field = p.name()?;
                        p.need(Define, ":=")?;
                        Ok((field, p.name()?))
                    })?;
                    self.need(Define, ":=")?;
                    let value = self.expr()?;
                    self.need(Semi, ";")?;
                    self.ast.syntax.push(Surface::RecordBind(StmtId(self.ast.stmts.len() as u32), fields));
                    Stmt::Eval(value)
                }
                // A statement rewrite scopes over the remaining proof.
                // Parenthesized rewrite(p, ..., body) is already a call.
                Ident if self.ast[TokId(self.pos.0+1)].kind == Ident && self.keyword("rewrite") => {
                    let f = self.head(self.ast[TokId(self.pos.0-1)].span, "rewrite");
                    let mut args = vec![self.expr()?];
                    while self.eat(Comma) { args.push(self.expr()?); }
                    self.need(Semi, "; after rewrite")?;
                    if self.kind() == RBrace { return self.error("proof after rewrite"); }
                    args.push(self.nested(|p| p.statements(p.start()))?);
                    tail = Some(self.call(start, f, &args));
                    break;
                }
                k if matches!(k, Let | Const | Var) || (k == Ident
                    && &self.source[self.ast[self.pos].span] == "have"
                    && self.ast[TokId(self.pos.0+1)].kind == Ident) => {
                    let binding = match self.bump().kind {
                        Let if self.eat(Mut) => Binding::Var,
                        Let | Ident => Binding::Let, Const => Binding::Const, _ => Binding::Var,
                    };
                    if k == Let && matches!(self.kind(), LParen | LAngle) {
                        tail = Some(self.destructure(start)?);
                        break;
                    }
                    let name = if k == Let && matches!(self.kind(), Hole | Fn | By) { self.symbol() } else { self.name()? };
                    let ty = if self.eat(Colon) {
                        Some(self.nested(|p| p.pratt(Context::Binding))?)
                    } else if k == Ident { return self.error("typed `have` requires `: T`"); }
                    else { None };
                    if k == Let && self.bind_arrow() {
                        tail = Some(self.sequence(start, name, ty)?);
                        break;
                    }
                    if !self.eat(Define) { self.need(Assign, "`:=` or `=`")?; }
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
                While => {
                    self.bump();
                    let cond = self.expr()?;
                    let measure = if self.keyword("decreases") { Some(self.expr()?) } else { None };
                    let body = self.block()?;
                    if let Some(e) = measure {
                        self.ast.syntax.push(Surface::LoopMeasure(StmtId(self.ast.stmts.len() as u32), e));
                    }
                    Stmt::While(cond, body)
                }
                For => {
                    self.bump();
                    let (iter, capture) = if self.kind() == Ident &&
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
                    if self.word() == "on" {
                        tail = Some(e);
                        while self.keyword("on") {
                            let decreasing = self.keyword("decreasing");
                            if !decreasing { self.need(Question, "? or decreasing")?; }
                            let name = self.name()?;
                            self.need(Define, ":=")?;
                            obligations.push((decreasing, name, self.expr()?));
                            self.need(Semi, "; after obligation")?;
                        }
                        self.need(RBrace, "}")?;
                        break;
                    }
                    let stmt = if self.eat(Assign) || self.eat(Define) { Stmt::Assign(e, self.expr()?) } else { Stmt::Eval(e) };
                    if !self.eat(Semi) && !(matches!(stmt, Stmt::Eval(_)) && matches!(self.ast[e].kind, Expr::If { .. }))
                        && !(matches!(stmt, Stmt::Assign(..)) && self.kind() == RBrace) {
                        return self.error("; or }");
                    }
                    stmt
                }
            };
            stmts.push(StmtId(self.ast.stmts.len() as u32));
            self.ast.stmts.push(self.node(start, kind));
        }
        let id = self.push(open, Expr::Block(stmts, tail));
        if !obligations.is_empty() { self.ast.syntax.push(Surface::Obligations(id, obligations)); }
        Ok(id)
    }
}


#[cfg(test)]
#[path = "angle_bench.rs"]
mod angle_bench;
