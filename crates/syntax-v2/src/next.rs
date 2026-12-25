//! Where lines break, as docs/library/layout-design.md says.
//!
//! `heather fmt` follows all of these rules. Each can be tried alone:
//! `cargo run --example next -- RULES OUT FILE…`.
use super::*;
use crate::fmt::{self, Layout};
use crate::hash::{HashMap, HashSet};
use Kind::*;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Rules {
    /// What the layout before these did wrongly: the lines of `⟨ … ⟩`, of a claim with a `let` before it, and of a
    /// list after a comment, `for i in (n: T)`, `λ n (h: P)`, and the `{` after a claim with a block.
    pub mends: bool,
    /// A comma after the last item if each has a line of its own, and none otherwise.
    pub commas: bool,
    /// `f(x).left` for `(f(x)).left`.
    pub groups: bool,
    /// `_ = b := h` in a `calc`.
    pub steps: bool,
    /// If one branch of an `if` is open, all are.
    pub branches: bool,
    /// If a head is broken, its body has lines of its own.
    pub bodies: bool,
    /// If a chain of `∧`, `∨` or `→` is broken at one place, it is at all, with the sign in front.
    pub chains: bool,
    /// If something follows a block inside of brackets, each item has a line of its own.
    pub blocks: bool,
    /// A blank line below the heading of a section.
    pub sections: bool,
    /// A head that is longer than this is broken by what its parameters are.
    pub heads: Option<usize>,
    /// It doesn't matter where an author broke a head: it is one line if it fits.
    pub joins: bool,
    /// A claim that is longer than this has a line for each part of its chain of `→`, `↔`, `∨` or `∧`.
    pub claims: Option<usize>,
    /// A step or an arm that is longer than this goes on below its `:=` or `=>`.
    pub tails: Option<usize>,
    /// A body on the line of its head gets lines of its own if both are longer than this.
    pub width: Option<usize>,
}

impl Rules {
    pub const NOW: Rules = Rules { mends: false, commas: false, groups: false, steps: false, branches: false, bodies: false,
        chains: false, blocks: false, sections: false, joins: false, heads: None, claims: None, tails: None, width: None };
    pub const ALL: Rules = Rules { mends: true, commas: true, groups: true, steps: true, branches: true, bodies: true,
        chains: true, blocks: true, sections: true, joins: true, heads: Some(120), claims: Some(120), tails: Some(120), width: Some(120) };

    /// Names of rules with commas between them, such as `chains,heads`, or `all`.
    pub fn named(names: &str) -> Option<Rules> {
        // The other rules put `⟩` and `{` where today's layout doesn't expect them.
        let mut rules = Rules { mends: true, ..Rules::NOW };
        for name in names.split(',') {
            match name {
                "all" => rules = Rules::ALL,
                "mends" => rules.mends = true,
                "commas" => rules.commas = true,
                "groups" => rules.groups = true,
                "steps" => rules.steps = true,
                "branches" => rules.branches = true,
                "bodies" => rules.bodies = true,
                "chains" => rules.chains = true,
                "blocks" => rules.blocks = true,
                "sections" => rules.sections = true,
                "heads" => rules.heads = Some(120),
                "joins" => rules.joins = true,
                "claims" => rules.claims = Some(120),
                "tails" => rules.tails = Some(120),
                "width" => rules.width = Some(120),
                _ => return None,
            }
        }
        Some(rules)
    }
}

/// The places of the tokens of a file.
pub(crate) struct Places<'a> { tokens: &'a [Token] }
impl Places<'_> {
    fn at(&self, start: u32) -> usize { self.tokens.partition_point(|t| t.span.start < start) }
    /// The first token of something, and the first one after it.
    fn of(&self, span: Span) -> (usize, usize) { (self.at(span.start), self.at(span.end)) }
}

/// Whether the function of a call stands before `(`, and not as a sign between its arguments.
fn is_called(ast: &Ast<'_>, places: &Places<'_>, f: ExprId, args: &[Node<Arg>]) -> bool {
    places.tokens[places.at(ast[f].span.end)].kind == LParen
        && args.first().is_none_or(|a| ast[a.kind.value].span.start >= ast[f].span.end)
}

/// The brackets around the arguments of a call, or around the parts of a pair or a list, and those parts.
fn items(ast: &Ast<'_>, places: &Places<'_>, expr: &Node<Expr>) -> Option<(usize, usize, Vec<Span>)> {
    let (open, items): (usize, Vec<Span>) = match &expr.kind {
        // `⟨a, b⟩` and `[a, b]` are calls of what the bracket stands for.
        Expr::Call(f, args) if matches!(places.tokens[places.at(ast[*f].span.start)].kind, LAngle | LBracket) =>
            (places.at(ast[*f].span.start), args.iter().map(|a| a.span).collect()),
        Expr::Call(f, args) if is_called(ast, places, *f, args) => (places.at(ast[*f].span.end), args.iter().map(|a| a.span).collect()),
        Expr::Tuple(xs) => (places.at(expr.span.start), xs.iter().map(|&x| ast[x].span).collect()),
        _ => return None,
    };
    let close = places.at(expr.span.end) - 1;
    // Something that is only written in another way can have parts from elsewhere.
    let inside = items.iter().all(|s| (open + 1..close).contains(&places.at(s.start))) && items.is_sorted_by_key(|s| s.start);
    let pair = matches!((places.tokens[open].kind, places.tokens[close].kind), (LParen, RParen) | (LBracket, RBracket) | (LAngle, RAngle));
    (pair && inside).then_some((open, close, items))
}

/// What is written in another way, as the text for a token in place of its own.
pub(crate) fn respelled(ast: &Ast<'_>, source: &str, rules: &Rules) -> HashMap<usize, String> {
    let places = Places { tokens: &ast.tokens };
    let mut edits = HashMap::default();
    if rules.groups {
        for expr in &ast.exprs {
            let Expr::Project(x, _) = expr.kind else { continue };
            let Expr::Group(inner) = ast[x].kind else { continue };
            let plain = match &ast[inner].kind {
                Expr::Call(f, args) => is_called(ast, &places, *f, args) && ast[*f].span.start == ast[inner].span.start,
                Expr::Project(..) => true,
                _ => false,
            };
            let (open, end) = places.of(ast[x].span);
            if plain && ast.tokens[open].kind == LParen && ast.tokens[end-1].kind == RParen {
                edits.insert(open, String::new());
                edits.insert(end - 1, String::new());
            }
        }
    }
    if rules.steps {
        for note in &ast.syntax {
            let Surface::Calculation(id) = note else { continue };
            let Expr::Call(_, steps) = &ast[*id].kind else { continue };
            for [claim, _] in &steps.as_chunks::<2>().0[1..] {
                let at = places.at(claim.span.start);
                let sign = ast.tokens[at];
                if matches!(sign.kind, Assign | Eq | Ne | Lt | Le | Gt | Ge | Approx | Iff | Divides | Arrow) || &source[sign.span] == "⊆" {
                    edits.insert(at, format!("_ {}", &source[sign.span]));
                }
            }
        }
    }
    edits
}

fn begin(layout: &mut [Layout], i: usize, steps: usize) {
    layout[i].lines = layout[i].lines.max(1);
    layout[i].steps = steps;
}

/// The steps of the line on which a token stands, between the brackets around it.
fn steps_at(tokens: &[Token], layout: &[Layout], at: usize) -> usize {
    let mut depth = 0;
    for i in (0..=at).rev() {
        if fmt::closes(tokens[i].kind) { depth += 1; continue }
        if i < at && fmt::opens(tokens[i].kind) {
            if depth == 0 { return 0 }
            depth -= 1;
        }
        if depth == 0 && layout[i].lines > 0 { return layout[i].steps }
    }
    0
}

/// Give each of these items a line of its own between two brackets.
fn open_list(layout: &mut [Layout], open: usize, close: usize, items: &[usize]) -> bool {
    let done = layout[open].indent && items.iter().all(|&i| layout[i].lines > 0);
    layout[open].indent = true;
    for &i in items { begin(layout, i, 0); }
    layout[close].lines = layout[close].lines.max(1);
    layout[close].dedent = true;
    !done
}

/// Whether a line begins at one of the tokens from `a` to before `b`, but for what is in a block.
fn broken(tokens: &[Token], layout: &[Layout], a: usize, b: usize) -> bool {
    let mut depth = 0;
    (a..b).any(|i| {
        if tokens[i].kind == RBrace { depth -= 1; return false }
        let here = depth == 0 && layout[i].lines > 0;
        if tokens[i].kind == LBrace { depth += 1; }
        here
    })
}

/// The rules that depend on what is open already. Tells whether anything changed.
pub(crate) fn open_more(ast: &Ast<'_>, source: &str, rules: &Rules, layout: &mut [Layout]) -> bool {
    let places = Places { tokens: &ast.tokens };
    let tokens = &ast.tokens;
    let mut changed = false;
    // The brace after a head ends the line of what the head gives or claims, and stands alone if
    // that has several lines. A block in it doesn't count, `match x { … } {`.
    for decl in &ast.decls {
        let (Item::Fn(header, _, body) | Item::Theorem(header, _, body)) = &decl.kind.item else { continue };
        let (start, (brace, end)) = (places.at(decl.span.start), places.of(ast[*body].span));
        if !rules.mends || !matches!(ast[*body].kind, Expr::Block(..)) || tokens[brace].kind != LBrace || brace <= start { continue }
        let close = brackets(ast, &places, header, start, brace).map_or(start, |b| b.1);
        let alone = broken(tokens, layout, close + 1, brace);
        let comment = source[tokens[brace-1].span.end as usize..tokens[brace].span.start as usize].contains("//");
        if alone && layout[brace].lines == 0 || !alone && !comment && rules.joins && layout[brace].lines > 0 {
            (layout[brace].lines, layout[brace].steps) = (usize::from(alone), 0);
            changed = true;
        }
        if rules.bodies && end > brace + 2 && layout[brace+1].lines == 0 && (layout[brace].lines > 0 || broken(tokens, layout, start + 1, brace)) {
            layout[brace+1].lines = 1;
            changed = true;
        }
    }
    if rules.branches {
        for expr in &ast.exprs {
            if !matches!(expr.kind, Expr::If { .. }) || tokens[places.at(expr.span.start)].kind != If { continue }
            let mut blocks = vec![];
            let mut rest = expr;
            while let Expr::If { yes, no, .. } = rest.kind {
                blocks.push(yes);
                rest = &ast[no];
                if !matches!(rest.kind, Expr::If { .. }) || tokens[places.at(rest.span.start)].kind != If { blocks.push(no); break }
            }
            let braces: Vec<_> = blocks.iter().map(|&b| places.of(ast[b].span))
                .filter(|&(a, b)| tokens[a].kind == LBrace && tokens[b-1].kind == RBrace && a + 2 < b).collect();
            if braces.iter().any(|&(a, _)| layout[a+1].lines > 0) {
                for &(a, _) in &braces {
                    if layout[a+1].lines == 0 { layout[a+1].lines = 1; changed = true; }
                }
            }
        }
    }
    if rules.blocks {
        for expr in &ast.exprs {
            let Some((open, close, items)) = items(ast, &places, expr) else { continue };
            // A block is open in an item, and another item comes after it.
            let Some((_, before)) = items.split_last() else { continue };
            let blocked = before.iter().any(|&s| {
                let (a, b) = places.of(s);
                (a..b).any(|i| tokens[i].kind == LBrace && i + 1 < b && layout[i+1].lines > 0)
            });
            if blocked {
                let starts: Vec<_> = items.iter().map(|s| places.at(s.start)).collect();
                changed |= open_list(layout, open, close, &starts);
            }
        }
    }
    changed
}

/// Each chain of `→`, `↔`, `∨`, `||`, `∧`, `&&` or `×`: its first token and the signs between its parts. An outer one
/// comes before those inside of it.
fn chains(ast: &Ast<'_>, source: &str) -> Vec<(usize, usize, Vec<usize>)> {
    let places = Places { tokens: &ast.tokens };
    // `B → C` in `A → B → C` is no chain of its own.
    let mut taken = HashSet::default();
    ast.exprs.iter().rev().filter_map(|expr| {
        let (first, end) = places.of(expr.span);
        let written = match &expr.kind {
            Expr::Binary(op, ..) => matches!(op, Binary::Conj | Binary::Disj | Binary::Arrow | Binary::Iff | Binary::And | Binary::Or),
            // `P × Q` and `(x: A) → P` are read as calls.
            Expr::Call(f, _) => end > first && (&source[ast[*f].span] == "×" || ast.tokens[first].kind == LParen && matches!(&ast[*f].kind, Expr::Path(p) if ast[p[0].kind] == "Pi")),
            _ => false,
        };
        if !written || end <= first { return None }
        let signs = signs(ast, source, first, end).filter(|s| !s.is_empty() && !taken.contains(&s[0]))?;
        taken.extend(signs.iter().copied());
        Some((first, end, signs))
    }).collect()
}

/// If a chain is broken at one of its signs, it is at each, and the sign begins the line, one step
/// further in than the line of the first part.
pub(crate) fn break_chains(ast: &Ast<'_>, source: &str, layout: &mut [Layout]) {
    // In `a ∧ b → c` two chains begin at `a`, and the parts of the inner one stand further in.
    let mut used: HashMap<usize, usize> = HashMap::default();
    for (first, _, signs) in chains(ast, source) {
        if !signs.iter().any(|&i| layout[i].lines > 0 || layout[i+1].lines > 0) { continue }
        let steps = used.get(&first).copied().unwrap_or_else(|| steps_at(&ast.tokens, layout, first)) + 1;
        used.insert(first, steps);
        for i in signs {
            layout[i+1].lines = 0;
            begin(layout, i, steps);
        }
    }
}

/// The head of a function or a theorem: the brackets around its parameters, and where its body begins.
struct Head { start: usize, open: usize, close: usize, brace: usize, theorem: bool }

/// The lengths of lines, from where each token starts and ends if the file is one line.
pub(crate) struct Lengths<'a> { pub flat: &'a [(usize, usize)], pub at: &'a [usize], pub limit: usize }
impl Lengths<'_> {
    /// Whether the tokens from `a` to `b` are too long for a line that is indented like `a`.
    fn long(&self, a: usize, b: usize) -> bool { self.longer(self.at[a], a, b) }
    fn longer(&self, indent: usize, a: usize, b: usize) -> bool { 4 * indent + self.flat[b].1 - self.flat[a].0 > self.limit }
}

/// The last token on the line of `from`, before `end`.
fn line_end(layout: &[Layout], from: usize, end: usize) -> usize {
    (from + 1..=end).find(|&i| layout[i].lines > 0).map_or(end, |i| i - 1)
}

/// Take back the breaks that an author made between the parameters of a head, after its colon and
/// before its body. What stands inside of a type or a claim stays, and so does a head with a comment.
pub(crate) fn join_heads(ast: &Ast<'_>, source: &str, layout: &mut [Layout]) {
    let places = Places { tokens: &ast.tokens };
    let tokens = &ast.tokens;
    for decl in &ast.decls {
        let (Item::Fn(header, claim, body) | Item::Theorem(header, claim, body)) = &decl.kind.item else { continue };
        let (start, brace) = (places.at(decl.span.start), places.at(ast[*body].span.start));
        if brace <= start || !matches!(ast[*body].kind, Expr::Block(..)) || tokens[brace].kind != LBrace
            || source[tokens[start].span.start as usize..tokens[brace].span.start as usize].contains("//") { continue }
        let mut joined = vec![brace];
        // A claim that has other breaks inside stays where it is, and one after `let …;` too.
        let first = places.at(ast[*claim].span.start);
        if let Some(signs) = signs(ast, source, first, brace)
            && (first + 1..brace).all(|i| layout[i].lines == 0 || signs.contains(&i) || signs.contains(&(i - 1))) {
            joined.push(first);
            joined.extend(signs.into_iter().flat_map(|i| [i, i + 1]));
        }
        if let Some((open, close)) = brackets(ast, &places, header, start, brace) {
            joined.extend(parameters(ast, header, open, close));
            joined.extend([close, close + 1].into_iter().filter(|&i| i != first));
            (layout[open].indent, layout[close].dedent) = (false, false);
        }
        for i in joined { (layout[i].lines, layout[i].steps) = (0, 0); }
    }
}

/// Break heads that are too long, and give bodies lines of their own.
pub(crate) fn break_heads(ast: &Ast<'_>, source: &str, rules: &Rules, layout: &mut [Layout], flat: &[(usize, usize)], at: &[usize]) {
    let places = Places { tokens: &ast.tokens };
    let tokens = &ast.tokens;
    for decl in &ast.decls {
        let (header, body, theorem) = match &decl.kind.item {
            Item::Fn(h, _, body) => (h, *body, false),
            Item::Theorem(h, _, body) => (h, *body, true),
            _ => continue,
        };
        let start = places.at(decl.span.start);
        let (brace, end) = places.of(ast[body].span);
        // An instance and a `rule` have fields there.
        if brace <= start || !matches!(ast[body].kind, Expr::Block(..)) || tokens[brace].kind != LBrace || end < brace + 2 { continue }
        if let Some(limit) = rules.heads && let Some((open, close)) = brackets(ast, &places, header, start, brace) {
            let lengths = Lengths { flat, at, limit };
            let mut starts = parameters(ast, header, open, close);
            starts.push(close);
            let kept = starts.iter().any(|&i| layout[i].lines > 0);
            // A type with several lines has to stand alone, and a block in the claim ends the line, as
            // `match x {` does.
            let several = (open..close).any(|i| layout[i].lines > 0);
            if !kept && (several || lengths.long(start, line_end(layout, close, brace))) {
                // What is long breaks first: the parameters, or a claim that can stand below them.
                let claim = theorem && !several && line_end(layout, close, brace) == brace && !lengths.long(start, close + 1)
                    && flat[brace-1].1 - flat[close+1].1 >= flat[close].1 - flat[open].0;
                if !claim { break_parameters(ast, source, header, &Head { start, open, close, brace, theorem }, &lengths, layout); }
            }
        }
        if let Item::Theorem(_, claim, _) = decl.kind.item && let Some(limit) = rules.claims.or(rules.heads) {
            break_claim(ast, places.of(ast[claim].span), start, brace, &Lengths { flat, at, limit }, source, layout, rules.claims.is_some());
        }
        let long = rules.width.is_some_and(|limit| line_end(layout, start, end - 1) == end - 1
            && Lengths { flat, at, limit }.long(start, end - 1));
        // An empty body stays as it is.
        if (rules.bodies && (layout[brace].lines > 0 || broken(tokens, layout, start + 1, brace)) || long) && end > brace + 2 { layout[brace+1].lines = layout[brace+1].lines.max(1); }
    }
}

/// Put a claim below its head if its line is too long, and give it a line for each of its `parts`
/// if that isn't enough.
#[allow(clippy::too_many_arguments)]
fn break_claim(ast: &Ast<'_>, (first, end): (usize, usize), start: usize, brace: usize, lengths: &Lengths<'_>, source: &str, layout: &mut [Layout], parts: bool) {
    let tokens = &ast.tokens;
    // The line on which the claim stands begins at the head or at its closing bracket.
    let line = (start..=first).rev().find(|&i| i == start || layout[i].lines > 0).unwrap();
    // A `let` before the claim is no part of it, and a block in it ends the line.
    if first >= end || end != brace || (first + 1..brace).any(|i| layout[i].lines > 0) || tokens[first].kind == LBrace { return }
    let Some(signs) = signs(ast, source, first, brace) else { return };
    if line != first {
        if !lengths.longer(lengths.at[start], line, brace) { return }
        begin(layout, first, 1);
        begin(layout, brace, 0);
    }
    if !parts || !lengths.longer(lengths.at[start] + 1, first, brace - 1) { return }
    for i in signs { begin(layout, i, 2); }
}

/// The signs between the parts of a claim: the `→`, `↔`, `∨` or `∧` that bind most loosely. There
/// is nothing to take apart if a `let` stands before it.
fn signs(ast: &Ast<'_>, source: &str, first: usize, brace: usize) -> Option<Vec<usize>> {
    let tokens = &ast.tokens;
    let mut depth = 0;
    let (mut under, mut compared) = (false, false);
    let mut signs = vec![];
    for i in first..brace {
        if fmt::closes(tokens[i].kind) { depth -= 1; }
        if depth == 0 {
            if tokens[i].kind == Semi { return None }
            // What stands under a `∀` or an `∃` belongs to it.
            under |= matches!(&source[tokens[i].span], "∀" | "∃" | "λ");
            if !under && sign(ast, source, i).is_some() { signs.push(i); }
            compared |= !under && compares(tokens[i].kind);
        }
        if fmt::opens(tokens[i].kind) { depth += 1; }
    }
    let loosest = signs.iter().filter_map(|&i| sign(ast, source, i)).min();
    // In `t = A × B` the `=` is looser than what stands on its right.
    if loosest == Some(PRODUCT) && compared { return Some(vec![]) }
    signs.retain(|&i| sign(ast, source, i) == loosest);
    Some(signs)
}

fn compares(kind: Kind) -> bool { matches!(kind, Assign | Eq | Ne | Lt | Le | Gt | Ge | Approx | Divides) }

/// How tight a sign between statements or tests binds, the loosest first.
fn sign(ast: &Ast<'_>, source: &str, i: usize) -> Option<usize> {
    SIGNS.iter().position(|&k| k == ast.tokens[i].kind).or((&source[ast.tokens[i].span] == "×").then_some(PRODUCT))
}
const SIGNS: [Kind; 6] = [Arrow, Iff, Disj, Or, Conj, And];
const PRODUCT: usize = SIGNS.len();

fn brackets(ast: &Ast<'_>, places: &Places<'_>, header: &Header, start: usize, brace: usize) -> Option<(usize, usize)> {
    let tokens = &ast.tokens;
    let first = header.params.iter().find(|p| !p.kind.generic && places.at(p.span.start) > start)?;
    let open = (start..=places.at(first.span.start)).rev().find(|&i| tokens[i].kind == LParen)?;
    let mut depth = 0;
    let close = (open..brace).find(|&i| {
        if fmt::opens(tokens[i].kind) { depth += 1; }
        if fmt::closes(tokens[i].kind) { depth -= 1; }
        depth == 0
    })?;
    Some((open, close))
}

/// Where each parameter begins between the brackets of a head. Names with one type are one, `x, y: ℕ`.
fn parameters(ast: &Ast<'_>, header: &Header, open: usize, close: usize) -> Vec<usize> {
    let places = Places { tokens: &ast.tokens };
    let mut items = vec![];
    let mut last = None;
    for p in header.params.iter().filter(|p| !p.kind.generic) {
        if last.replace(p.kind.ty) == Some(p.kind.ty) { continue }
        let mut i = places.at(p.span.start);
        while i > open + 1 && ast.tokens[i-1].kind != Comma { i -= 1; }
        if (open + 1..close).contains(&i) && items.last() != Some(&i) { items.push(i); }
    }
    items
}

/// Give the parameters of a head lines of their own. In a theorem, values that follow each other
/// share one, and so do plain facts. The order stays.
fn break_parameters(ast: &Ast<'_>, source: &str, header: &Header, head: &Head, lengths: &Lengths<'_>, layout: &mut [Layout]) {
    let tokens = &ast.tokens;
    let &Head { start, open, close, brace, theorem } = head;
    let items = parameters(ast, header, open, close);
    if items.is_empty() { return }
    let ends: Vec<_> = items.iter().skip(1).copied().chain([close]).collect();
    let words = |a: usize, b: usize| (a..b).filter(|&i| tokens[i].kind == Ident).map(|i| &source[tokens[i].span]);
    let role = |k: usize| {
        let (a, b) = (items[k], ends[k]);
        if tokens[a].kind == LBrace { return Role::Value }
        let colon = (a..b).find(|&i| tokens[i].kind == Colon).unwrap_or(a);
        let names: Vec<_> = words(a, colon).collect();
        if words(b, brace).any(|w| names.contains(&w)) { return Role::Value }
        let values: HashSet<_> = (0..k).flat_map(|j| words(items[j], (items[j]..ends[j]).find(|&i| tokens[i].kind == Colon).unwrap_or(ends[j]))).collect();
        let about: HashSet<_> = words(colon, b).filter(|w| values.contains(w)).collect();
        let long = (colon..b).any(|i| tokens[i].kind == Arrow || matches!(&source[tokens[i].span], "∀" | "∃"));
        if about.len() <= 1 && !long { Role::Plain } else { Role::Alone }
    };
    let roles: Vec<_> = (0..items.len()).map(role).collect();
    layout[open].indent = true;
    layout[close].dedent = true;
    let mut line = items[0];
    begin(layout, line, 0);
    for k in 1..items.len() {
        // The last one gets a comma if it has none.
        let comma = usize::from(tokens[ends[k]-1].kind != Comma);
        let together = theorem && roles[k] == roles[k-1] && roles[k] != Role::Alone
            && 4 * (lengths.at[start] + 1) + lengths.flat[ends[k]-1].1 + comma - lengths.flat[line].0 <= lengths.limit;
        if !together { line = items[k]; begin(layout, line, 0); }
    }
    begin(layout, close, 0);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// Something else speaks of it.
    Value,
    /// A fact on at most one value.
    Plain,
    /// Any other fact.
    Alone,
}

/// The steps and the arms that begin a line: where the line of their `:=` or `=>` begins, the first token of the
/// value, and the one after it.
fn tails(ast: &Ast<'_>, layout: &[Layout]) -> Vec<(usize, usize, usize)> {
    let places = Places { tokens: &ast.tokens };
    let steps = ast.stmts.iter().filter_map(|s| match s.kind { Stmt::Bind { value, .. } => Some((s.span, value)), _ => None });
    let arms = ast.exprs.iter().filter_map(|e| match &e.kind { Expr::Match(_, _, _, arms) => Some(arms), _ => None }).flatten()
        .map(|a| (a.span, a.kind.body));
    steps.chain(arms).filter_map(|(span, value)| {
        let (start, (first, end)) = (places.at(span.start), places.of(ast[value].span));
        if first <= start || end <= first || !matches!(ast.tokens[first-1].kind, Define | FatArrow) || layout[start].lines == 0 { return None }
        let line = (start..first).rev().find(|&i| layout[i].lines > 0).unwrap();
        Some((line, first, end))
    }).collect()
}

/// Take back the break after a `:=` or a `=>`. If the line is too long then, `break_tails` puts it there again.
pub(crate) fn join_tails(ast: &Ast<'_>, source: &str, layout: &mut [Layout]) {
    for (_, first, end) in tails(ast, layout) {
        // Something with several lines stays where its author put it.
        if layout[first].lines == 0 || line_end(layout, first, end - 1) != end - 1 { continue }
        if source[ast.tokens[first-1].span.end as usize..ast.tokens[first].span.start as usize].contains("//") { continue }
        (layout[first].lines, layout[first].steps) = (0, 0);
    }
}

/// A long statement has a line for each of its parts, as a claim below its head has: in the type of a field, of a
/// parameter or of a step, and in a definition. The first part stays on its line.
pub(crate) fn break_statements(ast: &Ast<'_>, source: &str, layout: &mut [Layout], lengths: &Lengths<'_>) -> bool {
    let places = Places { tokens: &ast.tokens };
    let tokens = &ast.tokens;
    // The claim of a theorem has its own rule.
    let claims: HashSet<usize> = ast.decls.iter().filter_map(|d| match d.kind.item { Item::Theorem(_, claim, _) => Some(places.of(ast[claim].span)), _ => None })
        .flat_map(|(a, b)| a..b).collect();
    let mut changed = vec![];
    // As in `break_chains`.
    let mut used: HashMap<usize, usize> = HashMap::default();
    // What is inside of something that changes comes the next time.
    for (first, end, signs) in chains(ast, source) {
        if layout[signs[0]].lines > 0 { used.insert(first, layout[signs[0]].steps); }
        if claims.contains(&first) || line_end(layout, first, end - 1) != end - 1 || changed.iter().any(|&(a, b)| a <= first && first < b) { continue }
        let line = (0..=first).rev().find(|&i| i == 0 || layout[i].lines > 0).unwrap();
        let last = line_end(layout, first, tokens.len() - 1);
        if !lengths.long(line, last) { continue }
        // Nothing is open around it on this line, and no `∀` and no `t =` stands before it.
        let mut depth = 0;
        let free = (line..first).all(|i| {
            if fmt::opens(tokens[i].kind) { depth += 1; }
            if fmt::closes(tokens[i].kind) { depth -= 1; }
            depth >= 0 && !(depth == 0 && (compares(tokens[i].kind) || matches!(&source[tokens[i].span], "∀" | "∃" | "if" | "while" | "match")))
        });
        let alone = match tokens[end].kind { Comma | Semi => last == end, Define => true, _ => last == end - 1 };
        if !free || depth != 0 || !alone { continue }
        let steps = used.get(&first).copied().unwrap_or_else(|| steps_at(tokens, layout, first)) + 1;
        for i in signs { begin(layout, i, steps); }
        changed.push((line, last + 1));
    }
    !changed.is_empty()
}

/// After a statement with several lines, the `:=` of a step begins a line, as the `{` of a declaration does after its
/// claim. So what follows isn't further in than below any other step. True if something changed.
pub(crate) fn place_defines(ast: &Ast<'_>, source: &str, layout: &mut [Layout]) -> bool {
    let places = Places { tokens: &ast.tokens };
    let mut changed = false;
    for s in &ast.stmts {
        let Stmt::Bind { ty: Some(ty), value, .. } = &s.kind else { continue };
        let (start, value) = (places.at(s.span.start), places.at(ast[*value].span.start));
        let (from, to) = places.of(ast[*ty].span);
        let define = value.wrapping_sub(1);
        if from <= start || to != define || ast.tokens[define].kind != Define || layout[start].lines == 0 { continue }
        let line = (start..define).rev().find(|&i| layout[i].lines > 0).unwrap();
        // `) := x` stands where the step begins already.
        let below = line > start && !fmt::closes(ast.tokens[line].kind);
        if if below { layout[define].lines > 0 && layout[define].steps == layout[start].steps } else { layout[define].lines == 0 } { continue }
        if !below && source[ast.tokens[define-1].span.end as usize..ast.tokens[define].span.start as usize].contains("//") { continue }
        if below { begin(layout, define, layout[start].steps); } else { (layout[define].lines, layout[define].steps) = (0, 0); }
        changed = true;
    }
    changed
}

/// Go on below the `:=` of a step or the `=>` of an arm if its line is too long.
pub(crate) fn break_tails(ast: &Ast<'_>, layout: &mut [Layout], lengths: &Lengths<'_>) -> bool {
    let mut changed = false;
    for (start, first, end) in tails(ast, layout) {
        // Only for what is one line, and has no block that could be opened. A `:=` that begins its line isn't left alone.
        if start + 1 == first || line_end(layout, start, end - 1) != end - 1 || !lengths.long(start, end) { continue }
        begin(layout, first, layout[start].steps + 1);
        changed = true;
    }
    changed
}

/// Where a comma is missing after a token, and which commas are too many.
pub(crate) fn commas(ast: &Ast<'_>, layout: &[Layout]) -> (HashSet<usize>, HashSet<usize>) {
    let places = Places { tokens: &ast.tokens };
    let tokens = &ast.tokens;
    let (mut missing, mut extra) = (HashSet::default(), HashSet::default());
    // `let ⟨a, b⟩ := x;` is a `match` too, and has no bracket at its end.
    let mut end_of = |last: Span, whole: Span| {
        let i = places.at(last.end);
        if places.at(whole.end) == i + 1 && tokens[i].kind == RBrace && layout[i].lines > 0 && !matches!(tokens[i-1].kind, Comma | Semi) { missing.insert(i - 1); }
    };
    for expr in &ast.exprs {
        if let Expr::Match(_, _, _, arms) = &expr.kind && tokens[places.at(expr.span.start)].kind == Match
            && let Some(arm) = arms.last() { end_of(arm.span, expr.span); }
    }
    for decl in &ast.decls {
        match &decl.kind.item {
            Item::Struct(_, _, fields) | Item::Coinductive(_, _, fields) => if let Some(f) = fields.last() { end_of(f.span, decl.span); },
            Item::Inductive(_, _, variants) => if let Some(v) = variants.last() { end_of(v.span, decl.span); },
            _ => {}
        }
    }
    for note in &ast.syntax {
        if let Surface::Instance(id) = note && let Item::Fn(_, _, body) = ast[*id].kind.item
            && let Expr::Call(_, fields) = &ast[body].kind && let Some(f) = fields.last() { end_of(f.span, ast[*id].span); }
    }
    // Lists in brackets: those with a comma between two items.
    for expr in &ast.exprs {
        if let Some((_, close, items)) = items(ast, &places, expr) && items.len() > 1 && !ends_with_rest(tokens, close) { list(tokens, layout, close, &mut missing, &mut extra); }
    }
    for decl in &ast.decls {
        let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &decl.kind.item else { continue };
        let Some(p) = h.params.iter().rfind(|p| !p.kind.generic) else { continue };
        let mut i = places.at(p.span.end);
        while tokens[i].kind == RBrace { i += 1; }
        if tokens[i].kind == Comma { i += 1; }
        if tokens[i].kind == RParen { list(tokens, layout, i, &mut missing, &mut extra); }
    }
    (missing, extra)
}

/// Whether the last item is `..rest`. Nothing comes after it, so it has no comma either.
fn ends_with_rest(tokens: &[Token], close: usize) -> bool {
    let mut depth = 0;
    for i in (0..close).rev() {
        match tokens[i].kind {
            RParen | RBracket | RBrace | RAngle => depth += 1,
            LParen | LBracket | LBrace | LAngle if depth == 0 => return false,
            LParen | LBracket | LBrace | LAngle => depth -= 1,
            Comma if depth == 0 => return tokens[i + 1..close].iter().take_while(|t| t.kind == Dot).count() == 2,
            _ => {}
        }
    }
    false
}

fn list(tokens: &[Token], layout: &[Layout], close: usize, missing: &mut HashSet<usize>, extra: &mut HashSet<usize>) {
    // Nothing can come after `..rest`, also no comma.
    let mut depth = 0;
    let before = (0..close).rev().find(|&i| match tokens[i].kind {
        RParen | RBracket | RBrace | RAngle => { depth += 1; false }
        LParen | LBracket | LBrace | LAngle if depth > 0 => { depth -= 1; false }
        LParen | LBracket | LBrace | LAngle => true,
        kind => kind == Comma && depth == 0,
    });
    if before.is_some_and(|i| tokens[i+1].kind == Dot && tokens[i+2].kind == Dot) { return }
    match (tokens[close-1].kind == Comma, layout[close].lines > 0) {
        (false, true) => { missing.insert(close - 1); }
        (true, false) => { extra.insert(close - 1); }
        _ => {}
    }
}
