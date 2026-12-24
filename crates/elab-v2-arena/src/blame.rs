//! Where in the source a term was written.
//!
//! `read` goes through what functions were elaborated to. When it has to refuse
//! something there, the message belongs at the expression that it comes from,
//! and terms don't say where that is. Nothing is kept for this while a file is
//! checked. A refusal elaborates the function once more, on a copy, and looks
//! for the expression that becomes the same term.
use super::*;
use heather_k1::hash::HashSet;
use std::hash::{Hash, Hasher};

const FOUND: &str = "the function was elaborated again to find an expression in it";

/// A message about functions that were gone through.
pub(super) struct Blamed {
    pub message: String,
    /// The innermost function first, each with the term at fault in it and then
    /// those around that. For the others this is where they use the one before.
    pub within: Vec<(u32, Vec<Form>)>,
    /// Terms that aren't part of a definition as they are, because something was
    /// put in for its variables: the one at fault, and then those around it.
    pub made: Vec<Text>,
}

/// A term as a message shows it, which leaves out proofs, with nothing said
/// about its variables.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Text(String);

/// What a term looks like, so that it can be found among those of another arena:
/// with its free variables, and with nothing said about them.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Form { exact: u64, loose: u64 }

/// The forms found so far. An open term has another one in another scope.
pub(super) type Forms = HashMap<(E, u32, usize), Form>;

/// The expressions that were elaborated, with their terms and how many binders
/// were around them, and then their forms with where they are.
#[derive(Default)]
pub(super) struct Written { terms: Vec<(E, usize, Index)>, forms: Vec<(Form, Text, Span)> }

impl Written {
    pub fn len(&self) -> usize { self.terms.len() }
    pub fn truncate(&mut self, n: usize) { self.terms.truncate(n); }

    /// Once the declaration has no holes left, see what became of each
    /// expression. Its loops are declarations of their own: their terms, slots
    /// and places.
    #[cold]
    pub fn finish(&mut self, module: &Module, ast: &s::Ast<'_>, a: &mut Arena, loops: &[(E, u32, Span)]) -> Box<Error> {
        let (mut memo, mut runs) = (Forms::default(), HashMap::default());
        for &(x, id, _) in loops {
            if let Ok(name) = a.put(Global(id, 0)) { let form = a.form(name, 0, (0, &[]), &mut memo); memo.insert((x, 0, 0), form); }
        }
        for (x, under, i) in std::mem::take(&mut self.terms) {
            let Ok(x) = a.zonk(x) else { continue };
            let outside: Vec<_> = (0..under).rev().collect();
            // A variable that a loop changed is what the loop gives.
            let from = if let X::Path(_) = ast[i].kind { a.last_loop(x, loops, &mut runs) } else { None };
            self.forms.push((a.form(x, 0, (under, &outside), &mut memo), module.plain_text(a, ast, x, under), from.unwrap_or(ast[i].span)));
        }
        FOUND.into()
    }
}

impl Arena {
    /// The last of these loops that `x` has in it.
    fn last_loop(&self, x: E, loops: &[(E, u32, Span)], memo: &mut HashMap<E, Option<Span>>) -> Option<Span> {
        if let Some(&found) = memo.get(&x) { return found }
        let mut found = loops.iter().find(|l| l.0 == x).map(|l| l.2);
        if found.is_none() {
            let _ = self.get(x).map(|y, _| { if let Some(other) = self.last_loop(y, loops, memo) && found.is_none_or(|f: Span| f.start < other.start) { found = Some(other); } Ok(y) });
        }
        memo.insert(x, found);
        found
    }

    /// The form of `x` under `local` binders of its own. `scope` has a number
    /// of its own, and says which variable of the declaration each free one is.
    pub(super) fn form(&self, x: E, local: u32, scope: (usize, &[usize]), memo: &mut Forms) -> Form {
        let key = if self.is_closed(x) { (x, 0, 0) } else { (x, local, scope.0) };
        if let Some(&form) = memo.get(&key) { return form }
        let node = self.get(x);
        let mut state = [std::hash::DefaultHasher::new(), std::hash::DefaultHasher::new()];
        for s in &mut state { std::mem::discriminant(&node).hash(s); }
        match node {
            Var(i) if i >= local => scope.1.get((i - local) as usize).hash(&mut state[0]),
            Var(i) | Global(i, _) | Rec(i, _) => for s in &mut state { i.hash(s); },
            Lit(n) => for s in &mut state { n.hash(s); },
            _ => {}
        }
        let _ = node.map(|y, binds| {
            let form = self.form(y, local + binds, scope, memo);
            form.exact.hash(&mut state[0]);
            form.loose.hash(&mut state[1]);
            Ok(y)
        });
        let form = Form { exact: state[0].finish(), loose: state[1].finish() };
        memo.insert(key, form);
        form
    }
}

impl Elab<'_, '_> {
    /// Note what an expression was elaborated to, if someone looks for that.
    #[inline]
    pub(super) fn wrote(&self, x: E, i: Index) {
        if let Some(written) = &mut *self.module.written.borrow_mut() { written.terms.push((x, self.ctx.len(), i)); }
    }
}

impl Module {
    pub(super) fn plain_text(&self, a: &mut Arena, ast: &s::Ast<'_>, x: E, under: usize) -> Text {
        let mut text = print::Printer::new(self, a, Some(ast), vec!["_".into(); under]).show(x, 1000);
        // The variables that a loop changes are parts of one.
        for part in ["_.fst", "_.snd"].iter().cycle() {
            text = text.replace(part, "_");
            if !text.contains("_.fst") && !text.contains("_.snd") { break }
        }
        Text(text)
    }

    /// The declaration of a function in this file, and the namespace around it.
    pub(super) fn written_as(&self, ast: &s::Ast<'_>, id: u32) -> Option<(s::DeclId, String)> {
        if !self.names.own(id) { return None }
        let name = self.names.name(id)?;
        // A driver can hand over one declaration at a time, so go through all.
        let mut inner = HashSet::default();
        for d in &ast.decls { if let Item::Namespace(_, children) = &d.kind.item { inner.extend(children.iter().copied()); } }
        let mut todo: Vec<_> = (0..ast.decls.len() as u32).map(s::DeclId).filter(|id| !inner.contains(id)).map(|id| (id, String::new())).collect();
        while let Some((root, mut scope)) = todo.pop() {
            match &ast[root].kind.item {
                Item::Namespace(n, children) => {
                    scope.push_str(ast[n.kind]);
                    scope.push_str("::");
                    todo.extend(children.iter().map(|&child| (child, scope.clone())));
                }
                Item::Fn(h, ..) => {
                    for n in Self::qualifier(ast, root) { scope.push_str(ast[n.kind]); scope.push_str("::"); }
                    // The loops of a function have its name before their own.
                    let own = name.strip_prefix(&*scope).and_then(|rest| rest.strip_prefix(ast[h.name.kind]));
                    if own.is_some_and(|rest| rest.is_empty() || rest.starts_with("::loop")) { return Some((root, scope)) }
                }
                _ => {}
            }
        }
        None
    }

    /// Put a message where the source is that it is about, if that is here.
    #[cold]
    pub(super) fn blame(&mut self, ast: &s::Ast<'_>, mut e: Box<Error>) -> Box<Error> {
        let Some(blamed) = self.blamed.get_mut().take().filter(|b| b.message == e.message) else { return e };
        for (id, wanted) in &blamed.within {
            let Some((root, scope)) = self.written_as(ast, *id) else { continue };
            let Item::Fn(h, result, _) = &ast[root].kind.item else { continue };
            // Before anything is read, it is about what the function gives back.
            if wanted.is_empty() { e.span = ast[*result].span; break }
            let around = self.loop_span(ast, root, *id);
            let found = self.expression(ast, root, scope, wanted, &blamed.made, around);
            e.span = found.unwrap_or(h.name.span);
            break
        }
        e
    }

    /// The loop that a declaration is of, if it is of one.
    fn loop_span(&self, ast: &s::Ast<'_>, root: s::DeclId, id: u32) -> Option<Span> {
        let Item::Fn(_, _, body) = &ast[root].kind.item else { return None };
        let (_, own) = self.names.name(id)?.rsplit_once("::")?;
        loops::names(ast, *body).into_iter().find(|(_, name)| name == own).map(|(stmt, _)| ast[stmt].span)
    }

    /// Where the expression in a function is that is elaborated to the first of these
    /// that there is one for, or a part of it that a term was made from. The
    /// definition of a loop is `around` its own, with other variables.
    fn expression(&self, ast: &s::Ast<'_>, root: s::DeclId, scope: String, wanted: &[Form], made: &[Text], around: Option<Span>) -> Option<Span> {
        let mut other = self.copy();
        other.scope = scope;
        let mut ast = Cow::Borrowed(ast);
        other.expand_bounds(&mut ast, root).ok()?;
        let (mut scratch, mut found) = (Scratch::default(), vec![]);
        // As for the declaration itself, there are several ways to elaborate it.
        for way in 0..4 {
            *other.written.get_mut() = Some(Written::default());
            let retry = Box::<Error>::from(hooks::SYNC);
            let result = match way {
                0 => other.item(&ast, root, &mut drop, &mut scratch),
                1 => other.retry_tactics(&ast, root, &mut drop, &mut scratch, retry),
                2 => other.retry_forward(&ast, root, &mut drop, &mut scratch, retry),
                _ => { other.presumed.set(true); other.retry_certain(&ast, root, &mut drop, &mut scratch, retry) }
            };
            found = other.written.get_mut().take()?.forms;
            if result.is_err_and(|e| e.message == FOUND) { break }
        }
        // The first of these, and there the smallest: a block has the term of its end.
        let first = |spans: &[Span]| {
            let first = *spans.iter().min_by_key(|x| (x.start, std::cmp::Reverse(x.end)))?;
            spans.iter().filter(|x| x.end <= first.end).min_by_key(|x| x.end - x.start).copied()
        };
        // Without what the variables are, all of them have to be around one.
        let only = |like: &dyn Fn(&(Form, Text, Span)) -> bool, within: Option<Span>| {
            let inside = |x: Span, s: Span| s.start <= x.start && x.end <= s.end;
            let spans: Vec<_> = found.iter().filter(|x| like(x)).map(|x| x.2).filter(|&x| within.is_none_or(|s| inside(x, s))).collect();
            first(&spans).filter(|&x| spans.iter().all(|&s| inside(x, s)))
        };
        let span = wanted.iter().find_map(|w| {
            let same: Vec<_> = found.iter().filter(|x| around.is_none() && x.0.exact == w.exact).map(|x| x.2).collect();
            first(&same).or_else(|| only(&|x| x.0.loose == w.loose, around))
        }).or(around);
        // A text that was cut off can stand for several terms.
        made.iter().filter(|w| !w.0.contains('…')).find_map(|w| only(&|x| x.1 == *w, span)).or(span)
    }
}
