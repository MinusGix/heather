//! An experiment: break lines that are wider than a limit.
use super::*;
use crate::fmt::Layout;
use Kind::*;

pub(crate) struct Wrap<'a> {
    pub tokens: &'a [Token],
    pub layout: &'a mut [Layout],
    /// The indentation of a token that starts a line.
    pub at: &'a mut [usize],
    /// Where a token starts and ends if the whole file is one line.
    pub flat: Vec<(usize, usize)>,
    pub width: usize,
    /// Whether short arguments share a line.
    pub pack: bool,
    /// Commas and operators here belong to a binder or to type arguments.
    skip: Vec<bool>,
    /// The first token of a value, a proof or the body of an arm.
    value: Vec<bool>,
    /// How loosely the operator at a token binds: 1 is loosest.
    loose: Vec<u8>,
}

const STEP: usize = 4;

impl<'a> Wrap<'a> {
    pub fn new(ast: &Ast<'_>, tokens: &'a [Token], layout: &'a mut [Layout], at: &'a mut [usize],
        flat: Vec<(usize, usize)>, width: usize, pack: bool) -> Self
    {
        let index = |start| tokens.partition_point(|t| t.span.start < start);
        let mut skip = vec![false; tokens.len()];
        let mut value = vec![false; tokens.len() + 1];
        let mut loose = vec![0; tokens.len()];
        for e in &ast.exprs {
            match &e.kind {
                Expr::Binary(op, l, _) => loose[index(ast[*l].span.end)] = match op {
                    Binary::Arrow => 1,
                    Binary::Iff | Binary::Or | Binary::And | Binary::Disj | Binary::Conj => 2,
                    Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge | Binary::Divides => 3,
                    _ => 0,
                },
                Expr::Lambda(_, body) => {
                    let (a, b) = (index(e.span.start), index(ast[*body].span.start));
                    if a < b { skip[a..b].fill(true); }
                }
                Expr::Generic(f, ..) => {
                    let (a, b) = (index(ast[*f].span.end), index(e.span.end));
                    if a < b { skip[a..b].fill(true); }
                }
                Expr::Match(_, _, _, arms) => for a in arms { value[index(ast[a.kind.body].span.start)] = true; },
                _ => {}
            }
        }
        for s in &ast.stmts {
            if let Stmt::Bind { value: v, .. } = s.kind { value[index(ast[v].span.start)] = true; }
        }
        for d in &ast.decls {
            let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &d.kind.item else { continue };
            let mut generic = h.params.iter().filter(|p| p.kind.generic);
            if let Some(first) = generic.next() {
                let last = generic.next_back().unwrap_or(first);
                skip[index(first.span.start)..index(last.span.end)].fill(true);
            }
            if let Item::Theorem(_, _, proof) = d.kind.item && tokens[index(ast[proof].span.start)].kind != LBrace {
                value[index(ast[proof].span.start)] = true;
            }
        }
        Self { tokens, layout, at, flat, width, pack, skip, value, loose }
    }

    pub fn run(&mut self) {
        let mut start = 0;
        for i in 1..=self.tokens.len() {
            if i == self.tokens.len() || self.layout[i].lines > 0 {
                self.split(start, i, self.at[start]);
                start = i;
            }
        }
    }

    fn fits(&self, a: usize, b: usize, indent: usize) -> bool {
        a >= b || indent * STEP + self.flat[b-1].1 - self.flat[a].0 <= self.width
    }

    fn start(&mut self, i: usize, indent: usize) {
        self.layout[i].lines = 1;
        self.at[i] = indent;
    }

    /// The bracket pairs that no other pair in `a..b` contains.
    fn pairs(&self, a: usize, b: usize) -> (Vec<(usize, usize)>, bool) {
        let mut open = Vec::new();
        let mut found: Vec<(usize, usize)> = Vec::new();
        for (i, token) in self.tokens.iter().enumerate().take(b).skip(a) {
            match token.kind {
                LParen | LBracket | LBrace => open.push(i),
                RParen | RBracket | RBrace => if let Some(o) = open.pop() {
                    found.retain(|&(x, _)| x < o);
                    found.push((o, i));
                },
                _ => {}
            }
        }
        (found, open.is_empty())
    }

    /// The tokens of `a..b` outside every pair.
    fn outside(&self, a: usize, b: usize) -> Vec<usize> {
        let (pairs, _) = self.pairs(a, b);
        (a..b).filter(|&i| !self.skip[i] && !pairs.iter().any(|&(o, c)| o < i && i < c)).collect()
    }

    fn list(&mut self, open: usize, close: usize, indent: usize) {
        self.start(open + 1, indent + 1);
        self.start(close, indent);
        if self.fits(open + 1, close, indent + 1) { return }
        let mut start = open + 1;
        let commas: Vec<_> = self.outside(open + 1, close).into_iter()
            .filter(|&i| self.tokens[i].kind == Comma && i + 1 < close).collect();
        for (n, &i) in commas.iter().enumerate() {
            {
                let next = commas.get(n + 1).map_or(close, |&j| j + 1);
                if self.pack && self.fits(start, next, indent + 1) { continue }
                self.start(i + 1, indent + 1);
                self.split(start, i + 1, indent + 1);
                start = i + 1;
            }
        }
        self.split(start, close, indent + 1);
    }

    fn split(&mut self, a: usize, b: usize, indent: usize) {
        if self.fits(a, b, indent) { return }
        let (pairs, closed) = self.pairs(a, b);
        // A body goes on its own lines first.
        let bodies: Vec<_> = pairs.iter().copied()
            .filter(|&(o, c)| self.tokens[o].kind == LBrace && o + 1 < c && !self.skip[o]).collect();
        if !bodies.is_empty() {
            let mut start = a;
            for (o, c) in bodies {
                self.start(o + 1, indent + 1);
                self.start(c, indent);
                self.split(start, o + 1, indent);
                self.split(o + 1, c, indent + 1);
                start = c;
            }
            return self.split(start, b, indent);
        }
        let outside = self.outside(a, b);
        let head = outside.iter().copied().find(|&i| matches!(self.tokens[i].kind, Theorem | Fn));
        if closed && let Some(v) = (a+1..b).find(|&i| self.value[i] && !pairs.iter().any(|&(o, c)| o < i && i < c))
            && (head.is_some() || self.fits(v, b, indent + 1)
                || pairs.last().is_none_or(|&(o, c)| o < v || c + 2 < b)) {
            self.start(v, indent + 1);
            self.split(a, v, indent);
            return self.split(v, b, indent + 1);
        }
        if let Some(head) = head {
            // `theorem name(…):`, then the claim. Parameters break next.
            let colon = outside.iter().copied().find(|&i| self.tokens[i].kind == Colon);
            if self.tokens[head].kind == Theorem && let Some(k) = colon && self.fits(a, k + 1, indent) {
                self.start(k + 1, indent + 1);
                return self.split(k + 1, b, indent + 1);
            }
            if let Some(&(o, c)) = pairs.iter().find(|&&(o, _)| self.tokens[o].kind == LParen)
                && o + 1 < c && colon.is_none_or(|k| c < k) {
                self.list(o, c, indent);
                return self.after(c, b, indent);
            }
        }
        // The loosest operator. A line starts with it.
        if !self.skip[a] {
            for level in 1..=3 {
                let ops: Vec<_> = outside.iter().copied()
                    .filter(|&i| i > a && self.loose[i] == level).collect();
                if ops.is_empty() { continue }
                let mut start = a;
                for op in ops {
                    self.start(op, indent);
                    self.split(start, op, indent);
                    start = op;
                }
                return self.split(start, b, indent);
            }
        }
        // Last, the arguments of the last call.
        if let Some(&(mut o, mut c)) = pairs.iter().rfind(|&&(o, c)| o + 1 < c && self.tokens[o].kind != LBrace) {
            while let inner = self.outside(o + 1, c)
                && !inner.iter().any(|&i| self.tokens[i].kind == Comma || self.value[i])
                && let Some(&(o2, c2)) = self.pairs(o + 1, c).0.last()
                && c2 + 1 == c && o2 + 1 < c2 { (o, c) = (o2, c2); }
            self.list(o, c, indent);
            self.split(a, o + 1, indent);
            self.split(c, b, indent);
        }
    }

    /// What follows the parameters of a header.
    fn after(&mut self, close: usize, b: usize, indent: usize) {
        if self.fits(close, b, indent) || close + 2 >= b { return }
        self.start(close + 2, indent + 1);
        self.split(close + 2, b, indent + 1);
    }
}
