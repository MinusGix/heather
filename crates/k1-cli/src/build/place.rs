//! Where a function computes a value that a report speaks of.
//!
//! The optimizer works on code that has no positions, and says what a value is in words:
//! `(x + y) & 255`. That reads as an expression again, so this looks for one like it in the
//! function. A name that stands for a value in between counts as that value.
use heather_syntax_v2::{Ast, Binary, Expr, ExprId, Item, Span, Stmt, Unary, parse_file};

/// Where a value is computed, and which variable of the source each name like `v5` is there.
pub(super) struct Place { pub start: u32, pub names: Vec<(String, String)> }

/// The place in the file of the expression that is most like `shown`, or nothing if there
/// is none, or if two different ones are equally like it. `whole` is the function.
pub(super) fn find(file: &Ast<'_>, whole: Span, params: &[&str], shown: &str) -> Option<Place> {
    let text = format!("fn shown → Nat {{ {shown} }}");
    let ast = parse_file(&text);
    let [id] = ast.roots[..] else { return None };
    let Item::Fn(_, _, body) = &ast[id].kind.item else { return None };
    let Expr::Block(ss, Some(old)) = &ast[*body].kind else { return None };
    if !ast.errors.is_empty() || !ss.is_empty() { return None }
    let search = Search { shown: &ast, file, whole, params };
    let mut best: Option<(u32, ExprId, bool)> = None;
    for i in 0..file.exprs.len() {
        let at = ExprId(i as u32);
        let span = file[at].span;
        if span.start < whole.start || span.end > whole.end { continue }
        // What is inside has a turn of its own.
        if matches!(file[at].kind, Expr::Group(_) | Expr::Block(..)) || !matches!(shape(file, at), Shape::Made(..)) { continue }
        let Some(like) = search.like(*old, at, 0) else { continue };
        best = match best {
            Some((most, first, alone)) if most > like => Some((most, first, alone)),
            Some((most, first, alone)) if most == like => {
                let first = if file[first].span.start <= span.start { first } else { at };
                Some((most, first, alone && search.same(first, at)))
            }
            _ => Some((like, at, true)),
        };
    }
    let (_, at, _) = best.filter(|b| b.2)?;
    let mut names = vec![];
    search.names(*old, at, 0, &mut names);
    Some(Place { start: file[at].span.start, names })
}

/// An expression as an operation on others, however it is written.
enum Shape<'a> {
    Name(&'a str),
    Number(&'a str),
    Made(&'a str, Vec<ExprId>),
    Other,
}

fn shape<'a>(ast: &'a Ast<'_>, at: ExprId) -> Shape<'a> {
    match &ast[at].kind {
        Expr::Group(x) => shape(ast, *x),
        Expr::Path(p) => p.last().map_or(Shape::Other, |n| Shape::Name(ast[n.kind])),
        Expr::Nat(n) => Shape::Number(ast[*n]),
        &Expr::Binary(op, a, b) => Shape::Made(match op {
            Binary::Add => "+", Binary::Sub => "-", Binary::Mul => "*", Binary::Div => "/", Binary::Rem => "%",
            Binary::Eq => "==", Binary::Lt => "<", Binary::Le => "<=", Binary::And => "&&", Binary::Or => "||",
            Binary::Gt => return Shape::Made("<", vec![b, a]),
            Binary::Ge => return Shape::Made("<=", vec![b, a]),
            _ => return Shape::Other,
        }, vec![a, b]),
        &Expr::Unary(Unary::Not, x) => Shape::Made("!", vec![x]),
        &Expr::Unary(Unary::Neg, x) => Shape::Made("neg", vec![x]),
        &Expr::If { cond, yes, no, .. } => Shape::Made("if", vec![cond, yes, no]),
        &Expr::Project(x, name) => Shape::Made(operation(ast[name.kind]), vec![x]),
        Expr::Call(f, args) => {
            let args = args.iter().map(|a| a.kind.value);
            match &ast[*f].kind {
                Expr::Path(p) => p.last().map_or(Shape::Other, |n| Shape::Made(operation(ast[n.kind]), args.collect())),
                &Expr::Project(x, name) => {
                    let name = operation(ast[name.kind]);
                    // The width of `x.resize(64)` is in the name of the other way to write it.
                    Shape::Made(name, if name == RESIZE { vec![x] } else { std::iter::once(x).chain(args).collect() })
                }
                _ => Shape::Other,
            }
        }
        Expr::Block(ss, Some(x)) if ss.is_empty() => shape(ast, *x),
        _ => Shape::Other,
    }
}

const RESIZE: &str = "resize";

/// The operations that have a name and a sign.
fn operation(name: &str) -> &str {
    match name {
        "add" => "+", "sub" => "-", "mul" => "*", "udiv" | "div" => "/", "urem" | "rem" => "%",
        "band" | "and" => "&", "bor" | "or" => "|", "bxor" | "xor" => "⊕", "complement" => "~",
        "shift_left" => "<<", "shift_right" => ">>",
        "eq_bit" => "==", "unsigned_lt_bit" => "<", "unsigned_le_bit" => "<=",
        "resize" | "signed_resize" | "as_u8" | "as_u16" | "as_u32" | "as_u64" | "as_i8" | "as_i16" | "as_i32" | "as_i64" => RESIZE,
        _ => name,
    }
}

struct Search<'a, 's, 't> {
    shown: &'a Ast<'t>,
    file: &'a Ast<'s>,
    whole: Span,
    params: &'a [&'a str],
}

impl Search<'_, '_, '_> {
    /// In how many places the two are the same, if nowhere different.
    fn like(&self, old: ExprId, at: ExprId, depth: usize) -> Option<u32> {
        if depth > 40 { return None }
        let known = |name: &str| self.params.contains(&name);
        let old_shape = shape(self.shown, old);
        // `_`, and `v5` for a value that a loop or a test gives.
        let any = match &old_shape { Shape::Other => true, Shape::Name(n) => !known(n), _ => false };
        if any { return Some(0) }
        if let Shape::Name(name) = shape(self.file, at) {
            match self.stands_for(name, at) {
                Some((value, false)) => return self.like(old, value, depth + 1),
                // It changes, so this can be any of its values.
                Some((_, true)) => return Some(0),
                None => return match old_shape {
                    Shape::Name(n) if n == name => Some(2),
                    // The variable of a `for`, or of a pattern.
                    _ => (!known(name)).then_some(0),
                },
            }
        }
        match (old_shape, shape(self.file, at)) {
            (Shape::Number(a), Shape::Number(b)) => (value(a)? == value(b)?).then_some(2),
            (Shape::Made(f, xs), Shape::Made(g, ys)) if f == g && xs.len() == ys.len() => {
                let all = |ys: &mut dyn Iterator<Item = ExprId>| xs.iter().zip(ys).try_fold(1, |n, (&x, y)| Some(n + self.like(x, y, depth + 1)?));
                let turned = if matches!(f, "+" | "*" | "&" | "|" | "⊕" | "==") { all(&mut ys.iter().rev().copied()) } else { None };
                all(&mut ys.iter().copied()).max(turned)
            }
            _ => None,
        }
    }

    /// The variables of the source that stand where the text has `v5`. The two are alike.
    fn names(&self, old: ExprId, at: ExprId, depth: usize, found: &mut Vec<(String, String)>) {
        if depth > 40 { return }
        match (shape(self.shown, old), shape(self.file, at)) {
            (Shape::Name(v), Shape::Name(name)) if !self.params.contains(&v) => if v != name && !found.iter().any(|f| f.0 == v) { found.push((v.to_owned(), name.to_owned())) },
            (_, Shape::Name(name)) => if let Some((value, false)) = self.stands_for(name, at) { self.names(old, value, depth + 1, found) },
            (Shape::Made(_, xs), Shape::Made(_, mut ys)) => {
                let alike = |ys: &[ExprId]| xs.iter().zip(ys).try_fold(0, |n, (&x, &y)| Some(n + self.like(x, y, depth + 1)?));
                let turned: Vec<_> = ys.iter().rev().copied().collect();
                if alike(&turned) > alike(&ys) { ys = turned }
                for (&x, y) in xs.iter().zip(ys) { self.names(x, y, depth + 1, found) }
            }
            _ => {}
        }
    }

    /// The value of a local name at this place, and whether it can change.
    fn stands_for(&self, name: &str, at: ExprId) -> Option<(ExprId, bool)> {
        let before = self.file[at].span.start;
        let inside = |s: Span| self.whole.start <= s.start && s.end <= self.whole.end;
        let (value, end) = self.file.stmts.iter().filter(|s| inside(s.span)).filter_map(|s| match s.kind {
            Stmt::Bind { name: n, value, .. } if self.file[n.kind] == name => Some((value, self.file[value].span.end)),
            _ => None,
        }).filter(|v| v.1 <= before).max_by_key(|v| v.1)?;
        let changes = self.file.stmts.iter().any(|s| inside(s.span) && s.span.end > end && match s.kind {
            Stmt::Assign(to, _) => self.root(to) == Some(name),
            _ => false,
        });
        Some((value, changes))
    }

    /// The variable that an assignment changes.
    fn root(&self, mut to: ExprId) -> Option<&str> {
        loop {
            match &self.file[to].kind {
                Expr::Path(p) => return p.first().map(|n| self.file[n.kind]),
                Expr::Project(x, _) | Expr::Group(x) => to = *x,
                Expr::Call(_, args) => to = args.first()?.kind.value,
                _ => return None,
            }
        }
    }

    /// Whether two expressions of the file are written the same.
    fn same(&self, a: ExprId, b: ExprId) -> bool {
        match (shape(self.file, a), shape(self.file, b)) {
            (Shape::Name(a), Shape::Name(b)) | (Shape::Number(a), Shape::Number(b)) => a == b,
            (Shape::Made(f, xs), Shape::Made(g, ys)) => f == g && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(&x, &y)| self.same(x, y)),
            _ => false,
        }
    }
}

fn value(n: &str) -> Option<u128> {
    let n = n.replace('_', "");
    match n.strip_prefix("0x") { Some(hex) => u128::from_str_radix(hex, 16).ok(), None => n.parse().ok() }
}
