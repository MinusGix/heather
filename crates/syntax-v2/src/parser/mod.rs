use crate::hash::HashMap;
use super::*;
use Kind::*;

type Parsed<T> = Result<T, Error>;
mod binder;
mod items;
mod expr;
mod pattern;
use expr::{Context, Frame, infix};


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
            if self.ast.is_test(id) { continue }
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
                Ident if braces == 0 && (
                    self.is_modifier() && (self.word() != "test"
                        || self.ast.tokens.get(self.pos.0 as usize + 1).is_some_and(|t| t.kind == Theorem))
                    || matches!(self.word(),
                        "class" | "instance" | "section" | "export" | "def" | "designation" |
                        "record" | "generate" | "prop" | "linear")
                ) => break,
                Import | Inst | Fn | Theorem | Axiom | Inductive |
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

}

#[cfg(test)]
#[path = "../angle_bench.rs"]
mod angle_bench;
