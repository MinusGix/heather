use crate::hash::{HashMap, HashSet};
use crate::*;
use super::rules::{self as next, Rules};

// Replace tokens, never gaps. Reparse the changed stream before laying it out
// so comments and multiline blocks have the same anchors on the next pass.
fn logical_sugar(source: &str, ast: &Ast<'_>) -> Option<String> {
    use Kind::*;
    if !ast.symbols.iter().any(|s| matches!(*s, "Exists" | "Not")) { return None }
    let ts = &ast.tokens;
    let index = |start| ts.partition_point(|t| t.span.start < start);
    let range = |id: ExprId| index(ast[id].span.start)..index(ast[id].span.end);
    let mut edits = HashMap::default();
    let mut tight = HashSet::default();
    let mut left = HashSet::default();
    // Use the boundary, not just the direct child. In a == Not(b) == c
    // the second comparison follows both the first comparison and Not(b).
    for expr in &ast.exprs {
        match &expr.kind {
            Expr::Binary(op, l, _) => {
                left.insert(ast[*l].span.end);
                if !matches!(op, Binary::Arrow | Binary::Iff | Binary::And | Binary::Or | Binary::Conj | Binary::Disj) {
                    tight.insert(ast[*l].span.end);
                }
            }
            Expr::Call(f, args) if matches!(args.as_slice(), [a, _]
                if ast[a.kind.value].span.end <= ast[*f].span.start) => {
                // Operators such as ≈ and ++ are lowered to calls.
                tight.insert(ast[args[0].kind.value].span.end);
            }
            Expr::Project(x, _) | Expr::Try(x) | Expr::Call(x, _) | Expr::Generic(x, ..)
            | Expr::Universes(x, _) | Expr::Unary(_, x) => { tight.insert(ast[*x].span.end); }
            _ => {}
        }
    }
    for expr in &ast.exprs {
        let Expr::Call(f, args) = &expr.kind else { continue };
        let [arg] = args.as_slice() else { continue };
        if arg.kind.name.is_some() { continue }
        let (head, domain) = match &ast[*f].kind {
            Expr::Generic(h, types, false) if types.len() == 1 && types[0].kind.name.is_none() =>
                (*h, Some(types[0].kind.value)),
            _ => (*f, None),
        };
        let Expr::Path(path) = &ast[head].kind else { continue };
        let [name] = path.as_slice() else { continue };
        let word = ast[name.kind];
        if !matches!(word, "Not" | "Exists") || &source[name.span] != word { continue }
        let start = index(expr.span.start);
        let open = index(ast[*f].span.end);
        let close = index(expr.span.end) - 1;
        if ts[open].kind != LParen || ts[close].kind != RParen || ts[start].span != name.span { continue }
        let x = arg.kind.value;
        let wrap = tight.contains(&expr.span.end) || word == "Exists" && left.contains(&expr.span.end);
        if word == "Not" && domain.is_none() {
            // ¬ binds below arithmetic and comparisons, above conjunction.
            let group = match ast[x].kind {
                Expr::Binary(..) | Expr::Lambda(..) => true,
                Expr::Call(h, _) => ast[h].span.start != ast[x].span.start
                    || left.contains(&expr.span.end) && matches!(&source[ts[open+1].span], "Exists" | "∃"),
                _ => false,
            };
            edits.insert(start, if wrap { "(¬" } else { "¬" });
            edits.insert(open, if group { "(" } else { "" });
            edits.insert(close, match (group, wrap) {
                (true, true) => "))", (false, false) => "", _ => ")",
            });
        } else if word == "Exists" {
            let Expr::Lambda(ps, body) = &ast[x].kind else { continue };
            let [p] = ps.as_slice() else { continue };
            if p.kind.mode != Mode::Explicit { continue }
            let arrow = index(ast[*body].span.start) - 1;
            if &source[ts[open+1].span] != "λ" || ts[open+2].kind != LParen
                || ts[open+4].kind != Colon || ts[arrow].kind != FatArrow || ts[arrow-1].kind != RParen
            { continue }
            // Dropping a different explicit type would change the program.
            if let Some(t) = domain && !ts[range(t)].iter().map(|t| &source[t.span])
                .eq(ts[range(p.kind.ty)].iter().map(|t| &source[t.span])) { continue }
            edits.insert(start, if wrap { "(∃ " } else { "∃ " });
            for j in start+1..=open+2 { edits.insert(j, ""); }
            edits.insert(arrow - 1, "");
            edits.insert(arrow, ", ");
            edits.insert(close, if wrap { ")" } else { "" });
        } else { continue }
        if ts[close-1].kind == Comma { edits.insert(close-1, ""); }
    }
    if edits.is_empty() { return None }
    let mut out = String::with_capacity(source.len());
    let mut end = 0;
    for (i, t) in ts.iter().enumerate() {
        if let Some(s) = edits.get(&i) {
            out.push_str(&source[end..t.span.start as usize]);
            out.push_str(s);
            end = t.span.end as usize;
        }
    }
    out.push_str(&source[end..]);
    Some(out)
}

/// Format a complete file, retaining comments and optional delimiters.
pub fn format_source(source: &str) -> Result<String, Error> { format_by(source, &Rules::ALL) }

/// The same by some of the rules.
pub fn format_by(source: &str, rules: &Rules) -> Result<String, Error> {
    let ast = parse_file(source);
    if let Some(error) = ast.errors.first() {
        return Err(error.clone());
    }
    let rewritten = logical_sugar(source, &ast);
    let source = rewritten.as_deref().unwrap_or(source);
    let ast = if rewritten.is_some() { parse_file(source) } else { ast };
    if let Some(error) = ast.errors.first() { return Err(error.clone()) }
    let connectives = if rules.connectives { crate::connectives::rewrite(source, &ast) } else { None };
    let source = connectives.as_deref().unwrap_or(source);
    let ast = if connectives.is_some() { parse_file(source) } else { ast };
    if let Some(error) = ast.errors.first() { return Err(error.clone()) }
    let mut edits = next::respelled(&ast, source, rules);
    let respelled = (!edits.is_empty()).then(|| {
        edits.sort_by_key(|(span, _)| (span.start, span.end));
        let mut out = String::with_capacity(source.len());
        let mut end = 0;
        for (span, s) in edits {
            out.push_str(&source[end..span.start as usize]);
            out.push_str(&s);
            end = span.end as usize;
        }
        out.push_str(&source[end..]);
        out
    });
    let source = respelled.as_deref().unwrap_or(source);
    let ast = if respelled.is_some() { parse_file(source) } else { ast };
    if let Some(error) = ast.errors.first() { return Err(error.clone()) }
    let inline = inline_blocks(&ast);
    let mut layout = source_layout(source, &ast, &inline, rules);
    let tokens = &ast.tokens;
    let gap = |i: usize| &source[if i == 0 { 0 } else { tokens[i-1].span.end as usize }..tokens[i].span.start as usize];
    let text = |t: Token| if t.kind == Kind::Arrow { "→" } else { &source[t.span] };
    let space = |i: usize, style: Layout| i > 0
        && (style.space.unwrap_or_else(|| space_between(source, tokens[i-1], tokens[i]))
            // `for i in (32: u64)` is no call.
            || rules.mends && tokens[i].kind == Kind::LParen && &source[tokens[i-1].span] == "in");
    let mut at = indentation(tokens, &layout, rules);
    // Where each token starts and ends if the whole file is one line.
    let flat = |layout: &[Layout]| {
        let mut end = 0;
        tokens.iter().enumerate().map(|(i, &t)| {
            let start = end + usize::from(space(i, layout[i]));
            end = start + text(t).chars().count();
            (start, end)
        }).collect::<Vec<_>>()
    };
    if *rules != Rules::NOW {
        if rules.joins { next::join_heads(&ast, source, &mut layout); }
        // How long the line of a head is depends on what is open in it.
        spread(source, tokens, &inline, &mut layout, rules);
        if rules.joins && let Some(limit) = rules.width {
            at = indentation(tokens, &layout, rules);
            let f = flat(&layout);
            next::join_short_rw(&ast, source, &inline, &mut layout, &next::Lengths { flat: &f, at: &at, limit });
        }
        while next::open_more(&ast, source, rules, &mut layout) { spread(source, tokens, &inline, &mut layout, rules); }
        if rules.chains { next::break_chains(&ast, &mut layout); }
        if rules.bodies || rules.heads.is_some() || rules.claims.is_some() || rules.width.is_some() {
            at = indentation(tokens, &layout, rules);
            let flat = flat(&layout);
            next::break_heads(&ast, source, rules, &mut layout, &flat, &at);
        }
        // What one rule opens can make a line too long for another.
        loop {
            spread(source, tokens, &inline, &mut layout, rules);
            if next::open_more(&ast, source, rules, &mut layout) { continue }
            let Some(limit) = rules.tails else { break };
            at = indentation(tokens, &layout, rules);
            let flat = flat(&layout);
            if !next::break_tails(&ast, &mut layout, &next::Lengths { flat: &flat, at: &at, limit }) { break }
        }
        at = indentation(tokens, &layout, rules);
    }
    // A value in `f"…{x}…"` stays on its line.
    let mut values = 0;
    for (token, style) in tokens.iter().zip(&mut layout) {
        if values > 0 { style.lines = 0; }
        match token.kind { Kind::FormatStart => values += 1, Kind::FormatEnd => values -= 1, _ => {} }
    }
    let (missing, extra) = if rules.commas { next::commas(&ast, &layout) } else { Default::default() };
    let mut out = String::with_capacity(source.len());
    for (i, (&token, style)) in tokens.iter().zip(layout).enumerate() {
        // A closing bracket's comments stand inside it.
        let inside = at[i] + usize::from(style.dedent);
        let mut lines = style.lines;
        let edge = i == 0 || opens(tokens[i-1].kind);
        let mut first = true;
        let mut blank = false;
        let mut heading = false;
        // Only gaps can contain comments. In particular, never scan inside
        // strings, byte strings or character literals.
        let mut rest = gap(i).split('\n').enumerate().peekable();
        while let Some((n, line)) = rest.next() {
            let comment = line.trim();
            if comment.is_empty() {
                // The author's blank lines become one, except next to a bracket.
                blank |= n > 0 && rest.peek().is_some() && !(first && edge);
                continue;
            }
            if std::mem::take(&mut blank) || rules.sections && heading { lines = 2; }
            heading = comment.starts_with("// #");
            first = false;
            if n == 0 && i != 0 {
                out.push(' ');
            } else {
                line_break(&mut out, lines.max(1), inside);
                lines = 1;
            }
            out.push_str(comment);
            lines = lines.max(1);
        }
        if token.kind == Kind::Eof { break; }
        if extra.contains(&i) { continue }
        if (blank || rules.sections && heading) && lines > 0 && !style.dedent { lines = 2; }
        if lines > 0 { line_break(&mut out, lines, at[i]); }
        else if space(i, style) { out.push(' '); }
        out.push_str(text(token));
        if missing.contains(&i) { out.push(','); }
    }
    out.push('\n');
    Ok(out)
}

fn line_break(out: &mut String, lines: usize, indent: usize) {
    if !out.is_empty() {
        out.extend(std::iter::repeat_n('\n', lines));
        out.extend(std::iter::repeat_n(' ', 4 * indent));
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Layout {
    pub(crate) lines: usize,
    space: Option<bool>,
    pub(crate) indent: bool,
    pub(crate) dedent: bool,
    /// How much further in a line stands than the brackets around it say. A line that goes on
    /// with what the one above it began has one step.
    pub(crate) steps: usize,
}

pub(crate) fn opens(kind: Kind) -> bool { matches!(kind, Kind::LParen | Kind::LBracket | Kind::LBrace | Kind::LAngle) }
pub(crate) fn closes(kind: Kind) -> bool { matches!(kind, Kind::RParen | Kind::RBracket | Kind::RBrace | Kind::RAngle) }

/// How far each token would be indented if it started a line.
fn indentation(tokens: &[Token], layout: &[Layout], rules: &Rules) -> Vec<usize> {
    let counts = |kind| rules.mends || !matches!(kind, Kind::LAngle | Kind::RAngle);
    // For each open bracket, the indentation of what is in it, and the steps of the current line.
    let mut open = vec![(0, 0)];
    let mut at = Vec::with_capacity(tokens.len());
    for (token, style) in tokens.iter().zip(layout) {
        if closes(token.kind) && counts(token.kind) { open.pop(); }
        else if style.lines > 0 { open.last_mut().unwrap().1 = style.steps; }
        let &(base, steps) = open.last().unwrap();
        let here = base + steps;
        at.push(here);
        if opens(token.kind) && counts(token.kind) { open.push((here + usize::from(style.indent), 0)); }
    }
    at
}

/// Single-statement `{ stmt; expr }` blocks that may stay on one line,
/// mapped from their opening `{` token index to their single `;` token index.
fn inline_blocks(ast: &Ast<'_>) -> HashMap<usize, usize> {
    use Kind::*;
    let tokens = &ast.tokens;
    let index = |start| tokens.partition_point(|t| t.span.start < start);
    let fills: HashSet<ExprId> = ast.syntax.iter().filter_map(|s| match s {
        Surface::Fills(id, fs) if !fs.is_empty() => Some(*id),
        _ => None,
    }).collect();
    let mut blocks = HashMap::default();
    for (n, expr) in ast.exprs.iter().enumerate() {
        let Expr::Block(stmts, Some(_)) = &expr.kind else { continue };
        if stmts.len() > 1 || fills.contains(&ExprId(n as u32)) { continue }
        if let [s] = stmts.as_slice() && matches!(ast[*s].kind, Stmt::While(..) | Stmt::For { .. } | Stmt::Defer(_)) { continue }
        let open = index(expr.span.start);
        let end = index(expr.span.end);
        if end < open + 4 || tokens[open].kind != LBrace || tokens[end - 1].kind != RBrace { continue }
        let close = end - 1;
        let mut depth = 0usize;
        let mut semi = None;
        let mut ok = true;
        for (i, t) in tokens.iter().enumerate().take(close).skip(open + 1) {
            match t.kind {
                LParen | LBracket | LBrace | LAngle => depth += 1,
                RParen | RBracket | RBrace | RAngle => depth = depth.saturating_sub(1),
                Semi if depth == 0 => {
                    if semi.is_some() { ok = false; break }
                    semi = Some(i);
                }
                _ => {}
            }
        }
        if ok && let Some(s) = semi && s + 1 < close {
            blocks.insert(open, s);
        }
    }
    blocks
}

fn source_layout(source: &str, ast: &Ast<'_>, inline: &HashMap<usize, usize>, rules: &Rules) -> Vec<Layout> {
    use Kind::*;
    let tokens = &ast.tokens;
    let mut layout = vec![Layout::default(); tokens.len()];
    let index = |start| tokens.partition_point(|t| t.span.start < start);
    let mut mark = |span: Span, lines| {
        layout[index(span.start)].lines = lines;
    };
    for ids in std::iter::once(&ast.roots).chain(ast.decls.iter().filter_map(|d| match &d.kind.item {
        Item::Namespace(_, ids) | Item::Mutual(ids) => Some(ids),
        _ => None,
    })) {
        let mut importing = false;
        for (n, &id) in ids.iter().enumerate() {
            // Segments of `namespace A::B { … }` share one header line.
            if matches!(ast[id].kind.item, Item::Namespace(..))
                && index(ast[id].span.start).checked_sub(1).is_some_and(|i| tokens[i].kind == Scope) {
                continue;
            }
            let import = matches!(ast[id].kind.item, Item::Import(_));
            mark(ast[id].span, if n == 0 || importing && import { 1 } else { 2 });
            importing = import;
        }
    }
    for decl in &ast.decls {
        match &decl.kind.item {
            Item::Struct(_, _, fields) | Item::Coinductive(_, _, fields) => {
                for field in fields { mark(field.span, 1); }
            }
            Item::Inductive(_, _, variants) => {
                for variant in variants { mark(variant.span, 1); }
            }
            _ => {}
        }
    }
    for note in &ast.syntax {
        if let Surface::Instance(id) = note
            && let Item::Fn(_, _, body) = ast[*id].kind.item
            && let Expr::Call(_, fields) = &ast[body].kind {
            // One field can stay on the line of its instance.
            if let [field] = &fields[..] {
                let i = index(field.span.start);
                if !source[tokens[i-1].span.end as usize..tokens[i].span.start as usize].contains('\n') { continue }
            }
            for field in fields { mark(field.span, 1); }
        }
        if let Surface::Calculation(id) = note && let Expr::Call(_, steps) = &ast[*id].kind {
            for [claim, _] in steps.as_chunks::<2>().0 { mark(claim.span, 1); }
        }
    }
    let deferred: HashSet<StmtId> = ast.stmts.iter().filter_map(|s| match s.kind {
        Stmt::Defer(inner) => Some(inner),
        _ => None,
    }).collect();
    for (idx, stmt) in ast.stmts.iter().enumerate() {
        if deferred.contains(&StmtId(idx as u32)) { continue }
        // What stands below an `apply` that can be left isn't a statement in the source.
        if matches!(stmt.kind, Stmt::Bind { name, .. } if ast[name.kind] == PART) { continue }
        // `(e: T)` is a `let` with a colon for a name. It begins a line only
        // where the author made it.
        let i = index(stmt.span.start);
        if matches!(stmt.kind, Stmt::Bind { name, .. } if ast[name.kind] == ":")
            && (rules.mends || i == 0 || !source[tokens[i-1].span.end as usize..tokens[i].span.start as usize].contains('\n'))
        { continue }
        // A single-statement `{ stmt; expr }` block may stay on one line if authored so.
        if i > 0 && inline.contains_key(&(i - 1)) { continue }
        mark(stmt.span, 1);
    }
    // A loop ends without a semicolon, so nothing else begins a line after it.
    for expr in &ast.exprs {
        if let Expr::Block(stmts, Some(tail)) = &expr.kind && !stmts.is_empty() {
            let span = ast[*tail].span;
            if tokens[index(span.start) - 1].kind == RBrace { mark(span, 1); }
        }
    }
    // Those that lead up to the claim of a theorem stay on its line.
    for decl in &ast.decls {
        if let Item::Theorem(_, ty, _) = decl.kind.item && let Expr::Block(stmts, _) = &ast[ty].kind
            && tokens[index(ast[ty].span.start)].kind != LBrace {
            for &s in stmts { mark(ast[s].span, 0); }
        }
    }
    for expr in &ast.exprs {
        match &expr.kind {
            // The parser also lowers if-let and destructuring into matches.
            Expr::Match(_, _, _, arms) if tokens[index(expr.span.start)].kind == Match => {
                for arm in arms { layout[index(arm.span.start)].lines = 1; }
            }
            // `n (a, b)` are two parameters, and `n(a, b)` is one that has to be an `n`.
            // A `λ` always has a space before its parameters.
            Expr::Lambda(ps, _) => {
                let start = index(expr.span.start);
                let lambda = matches!(&source[tokens[start].span], "λ" | "fun");
                let parts = ps.iter().any(|p| ast[p.kind.name.kind] == PART);
                if !parts && !rules.mends { continue }
                for p in ps {
                    let at = index(p.span.start);
                    if at <= start || !lambda && !parts && at == index(ps[0].span.start) { continue }
                    let group = ast[p.kind.name.kind] != PART && matches!(tokens[at-1].kind, LParen | LBrace);
                    let space = if group { at - 1 } else { at };
                    if space > start { layout[space].space = Some(true); }
                }
            }
            Expr::Binary(Binary::Lt | Binary::Gt | Binary::Sub, lhs, _) => {
                let op = index(ast[*lhs].span.end);
                if matches!(tokens[op].kind, Lt | Gt | Minus) {
                    layout[op].space = Some(true);
                    layout[op+1].space = Some(true);
                }
            }
            _ => {}
        }
    }

    keep_breaks(source, ast, &mut layout, rules);
    spread(source, tokens, inline, &mut layout, rules);
    layout
}

/// A nested match or a comment also opens the enclosing block. Semicolons in array types stay
/// inline, as does a single-statement `{ stmt; expr }` block until something opens it.
fn spread(source: &str, tokens: &[Token], inline: &HashMap<usize, usize>, layout: &mut [Layout], rules: &Rules) {
    use Kind::*;
    let counts = |kind| rules.mends || !matches!(kind, LAngle | RAngle);
    let mut stack: Vec<(usize, bool, Option<usize>)> = Vec::new();
    let mut multiline = false;
    for (i, token) in tokens.iter().enumerate() {
        if i > 0 {
            let prev = tokens[i-1];
            if prev.kind == Semi && let Some(&mut (open, _, ref mut deferred)) = stack.last_mut()
                && tokens[open].kind == LBrace
            {
                if inline.get(&open) == Some(&(i - 1)) {
                    *deferred = Some(i);
                } else {
                    layout[i].lines = layout[i].lines.max(1);
                }
            }
            if source[prev.span.end as usize..token.span.start as usize].contains('/') {
                if let Some(&(open, _, _)) = stack.last() { layout[open].indent = true; }
                multiline = true;
            }
            multiline |= layout[i].lines > 0;
        }
        if opens(token.kind) && counts(token.kind) {
            stack.push((i, multiline, None));
            multiline = false;
        } else if closes(token.kind) && counts(token.kind) {
            let (open, outer, deferred) = stack.pop().unwrap();
            if layout[open].indent || multiline && token.kind == RBrace {
                layout[open].indent = true;
                layout[open+1].lines = 1;
                if let Some(after) = deferred { layout[after].lines = layout[after].lines.max(1); }
                layout[i].dedent = true;
                layout[i].lines = 1;
            }
            multiline |= outer;
        }
    }
}

/// Keep the line breaks that the author made inside a header or an expression.
fn keep_breaks(source: &str, ast: &Ast<'_>, layout: &mut [Layout], rules: &Rules) {
    use Kind::*;
    let counts = |kind| rules.mends || !matches!(kind, LAngle | RAngle);
    let (opens, closes) = (|kind| opens(kind) && counts(kind), |kind| closes(kind) && counts(kind));
    let tokens = &ast.tokens;
    let index = |start| tokens.partition_point(|t| t.span.start < start);
    let blocks: HashSet<usize> = ast.exprs.iter().filter(|e| matches!(e.kind, Expr::Block(..)))
        .map(|e| index(e.span.start)).collect();
    let mut bodies = HashMap::default();
    for decl in &ast.decls {
        if let Item::Fn(_, _, body) | Item::Theorem(_, _, body) = decl.kind.item
            && matches!(ast[body].kind, Expr::Block(..)) {
            bodies.insert(index(ast[body].span.start), index(decl.span.start));
        }
    }
    // The statements that lead up to the claim of a theorem, and the claim.
    let mut claims = HashSet::default();
    for decl in &ast.decls {
        if let Item::Theorem(_, ty, _) = decl.kind.item && let Expr::Block(stmts, tail) = &ast[ty].kind
            && rules.mends && tokens[index(ast[ty].span.start)].kind != LBrace {
            claims.extend(stmts.iter().map(|&s| ast[s].span).chain(tail.map(|e| ast[e].span)).map(|span| index(span.start)));
        }
    }
    let mut open: Vec<usize> = Vec::new();
    // The tokens that a break was kept before, and the brace around each.
    let mut broken: Vec<(usize, usize)> = Vec::new();
    for i in 0..tokens.len() {
        let kind = tokens[i].kind;
        let closing = closes(kind);
        if closing { open.pop(); }
        if let Some(&start) = bodies.get(&i) && kind == LBrace {
            // The brace after a header on several lines stands alone, unless
            // only a block within the header has them.
            // Today only the last break is looked at.
            let look = if rules.mends { broken.len() } else { 1 };
            if broken.iter().rev().take(look).take_while(|b| b.0 > start).any(|b| b.1 <= start) { layout[i].lines = 1; }
        } else if i > 0 && layout[i].lines == 0 && !closing && !matches!(kind, Else | Eof) {
            let before = tokens[i-1];
            let gap = &source[before.span.end as usize..tokens[i].span.start as usize];
            if gap.contains('/') {
                // A comment above the first item opens the list as well.
                if rules.mends && opens(before.kind) { layout[i-1].indent = true; }
            } else if gap.contains('\n') {
                broken.push((i, open.iter().copied().rfind(|&o| tokens[o].kind == LBrace).unwrap_or(0)));
                if opens(before.kind) {
                    layout[i-1].indent = true;
                } else {
                    layout[i].lines = 1;
                    // The next statement, or the next item of an open list.
                    let item = !claims.contains(&i) && match before.kind {
                        Semi => true,
                        RBrace => open.last().is_some_and(|o| blocks.contains(o)),
                        Comma => open.last().is_some_and(|o| layout[*o].indent && !blocks.contains(o)),
                        _ => false,
                    };
                    layout[i].steps = usize::from(!item);
                }
            }
        }
        if opens(kind) { open.push(i); }
    }
}

fn space_between(source: &str, a: Token, b: Token) -> bool {
    use Kind::*;
    let separated = a.span.end != b.span.start;
    match (a.kind, b.kind) {
        // Adjacency disambiguates generics, shifts, ranges and bind arrows.
        // `{{` is a brace in the text.
        (FormatStart | FormatMiddle, LBrace) => true,
        (FormatStart | FormatMiddle, _) | (_, FormatMiddle | FormatEnd) => false,
        (Then | Compose, _) | (_, Then | Compose) => true,
        (_, Lt) | (Lt, Minus) | (Gt, Gt) | (Dot, Dot) | (Pipe, Minus) => separated,
        (Question, Ident) => false,
        (_, Question) => !matches!(a.kind, Ident | RParen | RBracket | Gt | LParen | LBracket | LAngle),
        (_, Comma | Semi | Colon | RParen | RBracket | RAngle | Scope)
        | (LParen | LBracket | LAngle | Scope | At | Not, _) | (LBrace, RBrace) => false,
        (Ident, LParen) if matches!(&source[a.span], "with" | "generalizing" | "as" | "decreases" | "decreasing") => true,
        (Ident | Str | RParen | RBracket | Gt | Sort, LParen) => false,
        (Comma | Semi | Colon | Assign | Define | Arrow | FatArrow | LBrace, _) => true,
        (_, Arrow | FatArrow | RBrace) | (Gt, LBrace) => true,
        (Ident | RParen | RBracket, LBracket) => separated,
        (Dot, _) | (_, Dot) => separated,
        (Lt | Gt | Pipe | Squash | Invalid | Minus, _) | (_, Gt | Pipe | Squash | Invalid) => separated,
        _ => true,
    }
}
