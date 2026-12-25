//! A program that says `Vec` is compiled with `RawVec` in its place.
//!
//! A `Vec` is a list in the source, and `RawVec` is a block with room (lib/std/memory/vec/raw.hthr). So the build writes
//! a second module for each one of the program in which `main` has to do with a vector, `with_room::a` for `a`. It has the
//! same text with the other vector, and is what is compiled. The promise is about the `main` that somebody wrote, and
//! `by through` proves that both are the same (docs/native/push-to-memory.md, "`Vec` in the source").
//!
//! Only what `main` needs is there, and only if a vector is in it. All else is shared with the module of the program. What
//! is taken is found by its name. So it can be too much, and never matters for what is proved.
use super::*;
use heather_syntax_v2::{Kind, Span, Surface};
use std::collections::BTreeMap;

/// The module of the vector that a program writes, and those that the copy and the proof use.
pub(super) const VEC: &str = "std::memory::vec";
pub(super) const MORE: [&[&str]; 2] = [&["std", "memory", "vec", "raw"], &["std", "memory", "vec", "through"]];

const COPIES: &str = "with_room";

/// The module with the other vector, for one of the program.
fn copy_of(module: &str) -> String { format!("{COPIES}::{module}") }

/// The module that was copied, if this is a copy.
pub(super) fn written(name: &str) -> &str { name.strip_prefix(COPIES).and_then(|rest| rest.strip_prefix("::")).unwrap_or(name) }

/// A declaration, with the names that others use it by, the words in front of the first one, and all the words in it.
/// If it is `unnamed`, it is used without its name, as an instance is.
struct Piece { file: usize, span: Span, names: Vec<String>, of: String, words: HashSet<String>, unnamed: bool }

/// The names in a part of a file.
fn named<'a>(ast: &'a Ast<'_>, of: Span) -> impl Iterator<Item = Span> + 'a {
    ast.tokens.iter().filter(move |t| t.kind == Kind::Ident && of.start <= t.span.start && t.span.end <= of.end).map(|t| t.span)
}

/// The pieces of a file, which can be in namespaces.
fn pieces(ast: &Ast<'_>, source: &str, file: usize) -> Vec<Piece> {
    fn add(ast: &Ast<'_>, ids: &[DeclId], found: &mut Vec<DeclId>) {
        for &id in ids { if let Item::Namespace(_, inner) = &ast[id].kind.item { add(ast, inner, found) } else { found.push(id) } }
    }
    let mut ids = vec![];
    add(ast, &ast.roots, &mut ids);
    ids.into_iter().filter(|&id| !matches!(ast[id].kind.item, Item::Import(_))).map(|id| {
        let span = ast[id].span;
        let mut names = vec![];
        let mut open = vec![id];
        let mut unnamed = ast[id].kind.instance;
        while let Some(id) = open.pop() {
            match &ast[id].kind.item {
                Item::Mutual(inner) => open.extend(inner),
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, _) | Item::Struct(h, ..) | Item::Coinductive(h, ..) => names.push(h.name),
                Item::Inductive(h, _, ctors) => names.extend([h.name].into_iter().chain(ctors.iter().map(|c| c.kind.name))),
                // `register omega f;` belongs to `f`.
                _ => unnamed = true,
            }
        }
        // An operator is used by its sign.
        unnamed |= ast.syntax.iter().any(|s| matches!(s, Surface::Alias(name, _) if names.contains(name)));
        let of = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        Piece { file, span, of, names: names.iter().map(|n| ast[n.kind].to_owned()).collect(), words: named(ast, span).map(|span| source[span].to_owned()).collect(), unnamed }
    }).collect()
}

/// Add the copies to the files of a program. The answer is the module of the copy of `main`, if a vector is in it.
pub(super) fn copy(files: &mut Vec<files::Source>, module: &str, main: &str) -> Option<String> {
    let at: BTreeMap<String, usize> = files.iter().enumerate().map(|(i, f)| (f.name.clone(), i)).collect();
    // The files come after those that they import.
    let mut seen: Vec<HashSet<usize>> = vec![];
    for f in files.iter() {
        let direct: Vec<usize> = f.imports.iter().filter_map(|name| at.get(name).copied()).collect();
        seen.push(direct.iter().flat_map(|&i| seen.get(i).into_iter().flatten().copied().chain([i])).collect());
    }
    let (from, vec) = (*at.get(module)?, *at.get(VEC)?);
    let of_vec = |i: usize| files[i].name.strip_prefix(VEC).is_some_and(|rest| rest.is_empty() || rest.starts_with("::"));
    let candidates: Vec<usize> = (0..files.len()).filter(|&i| (i == from || seen[from].contains(&i)) && seen[i].contains(&vec) && !of_vec(i)).collect();
    let trees: BTreeMap<usize, Ast<'_>> = candidates.iter().map(|&i| (i, parse_file(&files[i].text))).collect();
    let all: Vec<Piece> = trees.iter().flat_map(|(&i, ast)| pieces(ast, &files[i].text, i)).collect();
    let uses = |a: &Piece, b: &Piece| (a.file == b.file || seen[a.file].contains(&b.file)) && b.names.iter().any(|name| a.words.contains(name));

    // With a vector in it, or with something in it that has one.
    let mut has: Vec<bool> = all.iter().map(|p| p.words.contains("Vec")).collect();
    while let Some(i) = (0..all.len()).find(|&i| !has[i] && all.iter().zip(&has).any(|(b, &has)| has && uses(&all[i], b))) { has[i] = true }
    let is_main = |p: &Piece| p.file == from && if p.of.is_empty() { p.names.iter().any(|name| name == main) } else { p.of == main };
    let mut open: Vec<usize> = (0..all.len()).filter(|&i| is_main(&all[i])).collect();
    if !open.iter().any(|&i| has[i]) { return None }
    let mut kept = HashSet::default();
    while let Some(i) = open.pop() {
        if !kept.insert(i) { continue }
        open.extend((0..all.len()).filter(|&j| has[j] && (uses(&all[i], &all[j]) || all[j].unnamed && !all[j].names.is_empty())));
    }
    // What says something about a piece goes with it.
    for (i, p) in all.iter().enumerate() { if p.names.is_empty() && all.iter().enumerate().any(|(j, q)| kept.contains(&j) && has[j] && uses(p, q)) { kept.insert(i); } }

    let copied: BTreeMap<usize, Vec<&Piece>> = kept.iter().map(|&i| &all[i]).fold(BTreeMap::new(), |mut by, p| { by.entry(p.file).or_insert_with(Vec::new).push(p); by });
    let mut new = vec![];
    for (&i, pieces) in &copied {
        let (file, ast) = (&files[i], &trees[&i]);
        let mut imports: Vec<String> = [file.name.clone()].into_iter().chain(MORE.iter().map(|m| m.join("::"))).collect();
        let mut head: String = imports.iter().map(|m| format!("import {m}; ")).collect();
        let mut edits: Vec<(Span, String)> = vec![];
        let lines = |span: Span| "\n".repeat(file.text.as_str()[span].matches('\n').count());
        for (&id, name) in ast.roots.iter().filter(|&&id| matches!(ast[id].kind.item, Item::Import(_))).zip(&file.imports) {
            let Item::Import(path) = &ast[id].kind.item else { unreachable!() };
            let (span, first, last) = (ast[id].span, path[0].span, path[path.len() - 1].span);
            // A path can begin with `self`, and the copy is somewhere else.
            head += &format!("{}{name}{} ", &file.text[span.start as usize..first.start as usize], &file.text[last.end as usize..span.end as usize]);
            imports.push(name.clone());
            if let Some(other) = at.get(name).filter(|&i| copied.contains_key(i)) {
                let other = copy_of(&files[*other].name);
                head += &format!("import {other}; ");
                imports.push(other);
            }
            edits.push((span, lines(span)));
        }
        for p in all.iter().filter(|p| p.file == i) {
            if !pieces.iter().any(|q| q.span == p.span) { edits.push((p.span, lines(p.span))); continue }
            edits.extend(named(ast, p.span).filter(|&span| &file.text.as_str()[span] == "Vec").map(|span| (span, "RawVec".to_owned())));
        }
        edits.sort_by_key(|e| e.0.start);
        let (mut text, mut done) = (head, 0);
        for (span, instead) in edits {
            text += &file.text[done..span.start as usize];
            text += &instead;
            done = span.end as usize;
        }
        text += &file.text[done..];
        new.push(files::Source { path: file.path.clone(), text, name: copy_of(&file.name), imports, library: file.library, refused: vec![] });
    }
    files.extend(new);
    Some(copy_of(module))
}
