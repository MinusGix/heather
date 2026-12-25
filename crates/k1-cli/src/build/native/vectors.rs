//! A program that says `Vec` is compiled with `RawVec` in its place.
//!
//! A `Vec` is a list in the source, and `RawVec` is a block with room (lib/std/memory/vec/raw.hthr). So the build writes
//! a second module for each one of the program in which `main` has to do with a vector, `with_room::a` for `a`. It has the
//! same text with the other vector, and is what is compiled. The promise is about the `main` that somebody wrote, and
//! `by through` proves that both are the same (docs/native/push-to-memory.md, "`Vec` in the source").
//!
//! Only what `main` needs is there, and only if a vector is in it. All else is shared with the module of the program. What
//! is taken is found by its name, and nothing that is proved rests on it. If the copy can't be checked, the program is
//! compiled as it is (`Questions::refused`): perhaps it only speaks of a vector in a proof.
use super::*;
use heather_syntax_v2::{Expr, Kind, Pattern, Span, Stmt, Surface};
use std::collections::{BTreeMap, BTreeSet};

/// The module of the vector that a program writes, and those that the copy and the proof use.
const VEC: &str = "std::memory::vec";
pub(super) const MORE: [&[&str]; 2] = [&["std", "memory", "vec", "raw"], &["std", "memory", "vec", "through"]];

const COPIES: &str = "with_room";

/// The module with the other vector, for one of the program.
fn copy_of(module: &str) -> String { format!("{COPIES}::{module}") }

/// The module that was copied, if this is a copy.
pub(super) fn written(name: &str) -> &str { name.strip_prefix(COPIES).and_then(|rest| rest.strip_prefix("::")).unwrap_or(name) }

/// Whether this line imports a copy.
pub(super) fn is_import(line: &str) -> bool { line.strip_prefix("import ").and_then(|rest| rest.strip_prefix(COPIES)).is_some_and(|rest| rest.starts_with("::")) }

/// A copy for a proof that has to stand alone: what it imports, and the rest in namespaces.
pub(super) fn alone(file: &files::Source) -> (Vec<&str>, String) {
    let ast = heather_syntax_v2::parse_imports(&file.text);
    let spans: Vec<Span> = ast.roots.iter().filter(|&&id| matches!(ast[id].kind.item, Item::Import(_))).map(|&id| ast[id].span).collect();
    let text = &file.text[spans.last().map_or(0, |s| s.end as usize)..];
    let names: Vec<&str> = file.name.split("::").collect();
    let lines = text.trim().lines().map(|line| if line.trim().is_empty() { "\n".to_owned() } else { format!("{line}\n") }).collect::<String>();
    let open: String = names.iter().map(|name| format!("namespace {name} {{\n")).collect();
    let about = format!("\n// What `main` needs of `{}`, with the vector that is compiled.\n", written(&file.name));
    (spans.iter().map(|s| &file.text.as_str()[*s]).collect(), format!("{about}{open}{lines}{}", "}\n".repeat(names.len())))
}

/// All names that a file declares, with their namespaces.
fn declared(ast: &Ast<'_>) -> HashSet<String> {
    fn add(ast: &Ast<'_>, ids: &[DeclId], scope: &str, found: &mut HashSet<String>) {
        for &id in ids {
            let own = |name: heather_syntax_v2::Name| format!("{scope}{}{}", heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect::<String>(), ast[name.kind]);
            match &ast[id].kind.item {
                Item::Namespace(n, inner) => add(ast, inner, &format!("{scope}{}::", ast[n.kind]), found),
                Item::Mutual(inner) => add(ast, inner, scope, found),
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, _) | Item::Struct(h, ..) | Item::Coinductive(h, ..) | Item::Inductive(h, ..) => { found.insert(own(h.name)); }
                _ => {}
            }
        }
    }
    let mut found = HashSet::default();
    add(ast, &ast.roots, "", &mut found);
    found
}

/// In a proof that stands alone, the copies stand among all imports of the compiler. A name can mean more there than in the
/// file of the program. These imports choose what it means here.
pub(super) fn choices(all: &[files::Source]) -> Vec<String> {
    let names: Vec<HashSet<String>> = heather_k1_modules::map(all, |f| declared(&parse_file(&f.text)));
    let at: BTreeMap<&str, usize> = all.iter().enumerate().map(|(i, f)| (f.name.as_str(), i)).collect();
    let mut chosen = BTreeSet::new();
    for file in all.iter().filter(|f| written(&f.name) != f.name) {
        let Some(&own) = at.get(written(&file.name)) else { continue };
        let (mut seen, mut open) = (BTreeSet::new(), vec![own]);
        while let Some(i) = open.pop() { if seen.insert(i) { open.extend(all[i].imports.iter().filter_map(|name| at.get(name.as_str()))) } }
        let said: BTreeSet<String> = pieces(&parse_file(&file.text), &file.text, 0).into_iter().flat_map(|p| p.said).collect();
        for name in said {
            let by: Vec<usize> = (0..all.len()).filter(|&i| written(&all[i].name) == all[i].name && names[i].contains(&name)).collect();
            if by.len() < 2 || names[at[file.name.as_str()]].contains(&name) { continue }
            // Its own file comes first.
            let here: Vec<usize> = by.into_iter().filter(|i| seen.contains(i)).collect();
            if let Some(i) = here.iter().copied().find(|&i| i == own).or(if let [one] = here[..] { Some(one) } else { None }) { chosen.insert(format!("import {}::{{ {name} }};", all[i].name)); }
        }
    }
    chosen.into_iter().collect()
}

/// A declaration, with its whole names, and what it names itself: `said` in full or in part, and `asked` for as a field
/// or a method. If it is `unnamed`, it is used without its name, as an instance is.
struct Piece { file: usize, span: Span, names: Vec<String>, said: HashSet<String>, asked: HashSet<String>, has_vec: bool, unnamed: bool }

/// The names in a part of a file.
fn named<'a>(ast: &'a Ast<'_>, of: Span) -> impl Iterator<Item = Span> + 'a {
    ast.tokens.iter().filter(move |t| t.kind == Kind::Ident && inside(t.span, of)).map(|t| t.span)
}

fn inside(s: Span, of: Span) -> bool { of.start <= s.start && s.end <= of.end }

fn is_type(name: &str) -> bool { name.starts_with(char::is_uppercase) }

/// Whether `name` can mean `whole`, which has all its namespaces.
fn means(name: &str, whole: &str) -> bool { whole.strip_suffix(name).is_some_and(|rest| rest.is_empty() || rest.ends_with("::")) }

/// The pieces of a file, which can be in namespaces.
fn pieces(ast: &Ast<'_>, source: &str, file: usize) -> Vec<Piece> {
    fn add(ast: &Ast<'_>, ids: &[DeclId], scope: &str, found: &mut Vec<(DeclId, String)>) {
        for &id in ids { if let Item::Namespace(n, inner) = &ast[id].kind.item { add(ast, inner, &format!("{scope}{}::", ast[n.kind]), found) } else { found.push((id, scope.to_owned())) } }
    }
    let mut ids = vec![];
    add(ast, &ast.roots, "", &mut ids);
    ids.into_iter().filter(|(id, _)| !matches!(ast[*id].kind.item, Item::Import(_))).map(|(id, scope)| {
        let span = ast[id].span;
        let (mut heads, mut open, mut names, mut variables) = (vec![], vec![id], vec![], HashSet::default());
        let mut unnamed = ast[id].kind.instance;
        while let Some(id) = open.pop() {
            let scope = format!("{scope}{}", heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect::<String>());
            let (h, ctors) = match &ast[id].kind.item {
                Item::Mutual(inner) => { open.extend(inner); continue }
                Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, _) | Item::Struct(h, ..) | Item::Coinductive(h, ..) => (h, &[][..]),
                Item::Inductive(h, _, ctors) => (h, &ctors[..]),
                // `register omega f;` belongs to `f`.
                _ => { unnamed = true; continue }
            };
            let whole = format!("{scope}{}", ast[h.name.kind]);
            names.extend(ctors.iter().map(|c| format!("{whole}::{}", ast[c.kind.name.kind])));
            names.push(whole);
            heads.push(h.name);
            variables.extend(h.params.iter().map(|p| ast[p.kind.name.kind]));
        }
        // An operator is used by its sign.
        unnamed |= ast.syntax.iter().any(|s| matches!(s, Surface::Alias(name, _) if heads.contains(name)));
        let whole = |path: &[heather_syntax_v2::Name]| path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        let (mut said, mut asked) = (HashSet::default(), HashSet::default());
        for p in ast.patterns.iter().filter(|p| inside(p.span, span)) {
            let Pattern::Path(path, fields) = &p.kind else { continue };
            match &path[..] {
                [name] if fields.is_none() && !is_type(ast[name.kind]) => { variables.insert(ast[name.kind]); }
                _ => { said.insert(whole(path)); }
            }
        }
        for s in ast.stmts.iter().filter(|s| inside(s.span, span)) {
            if let Stmt::Bind { name, .. } | Stmt::For { capture: name, .. } = &s.kind { variables.insert(ast[name.kind]); }
        }
        let exprs = || ast.exprs.iter().filter(|e| inside(e.span, span));
        for e in exprs() {
            match &e.kind {
                Expr::Lambda(params, _) => variables.extend(params.iter().map(|p| ast[p.kind.name.kind])),
                Expr::If { capture: Some(name), .. } => { variables.insert(ast[name.kind]); }
                Expr::Match(_, names, ..) => variables.extend(names.iter().map(|n| ast[n.kind])),
                Expr::Project(_, name) => { asked.insert(ast[name.kind].to_owned()); }
                _ => {}
            }
        }
        for e in exprs() {
            if let Expr::Path(path) = &e.kind && let path = whole(path) && !variables.contains(path.as_str()) { said.insert(path); }
        }
        // `Two { v: v }` and `register omega f;` have no path in the tree.
        let words: Vec<&str> = named(ast, span).map(|span| &source[span]).collect();
        said.extend(words.iter().filter(|w| is_type(w) || names.is_empty()).map(|&w| w.to_owned()));
        Piece { file, span, names, said, asked, has_vec: words.contains(&"Vec"), unnamed }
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
    // A name that a file declares hides those that it imports.
    let own: Vec<HashSet<&str>> = all.iter().map(|a| a.said.iter().map(String::as_str).filter(|name| all.iter().any(|b| a.file == b.file && b.names.iter().any(|whole| means(name, whole)))).collect()).collect();
    let uses = |i: usize, j: usize| {
        let (a, b) = (&all[i], &all[j]);
        let near = a.file == b.file;
        (near || seen[a.file].contains(&b.file)) && b.names.iter().any(|whole| {
            a.said.iter().any(|name| means(name, whole) && (near || !own[i].contains(name.as_str()))) || whole.rsplit_once("::").is_some_and(|(_, last)| a.asked.contains(last))
        })
    };

    let uses: Vec<Vec<usize>> = (0..all.len()).map(|i| (0..all.len()).filter(|&j| i != j && uses(i, j)).collect()).collect();

    // With a vector in it, or with something in it that has one.
    let mut has: Vec<bool> = all.iter().map(|p| p.has_vec).collect();
    while let Some(i) = (0..all.len()).find(|&i| !has[i] && uses[i].iter().any(|&j| has[j])) { has[i] = true }
    let of_main = |whole: &String| whole.strip_prefix(main).is_some_and(|rest| rest.is_empty() || rest.starts_with("::"));
    let mut open: Vec<usize> = (0..all.len()).filter(|&i| all[i].file == from && all[i].names.iter().any(of_main)).collect();
    if !open.iter().any(|&i| has[i]) { return None }
    let mut kept: BTreeSet<usize> = BTreeSet::new();
    while !open.is_empty() {
        while let Some(i) = open.pop() { if kept.insert(i) { open.extend(uses[i].iter().filter(|&&j| has[j])); } }
        // An instance or an operator beside them, and what says something about one of them.
        let files: BTreeSet<usize> = kept.iter().map(|&i| all[i].file).collect();
        let beside = |i: usize| if all[i].names.is_empty() { uses[i].iter().any(|j| kept.contains(j) && has[*j]) } else { all[i].unnamed && has[i] };
        open.extend((0..all.len()).filter(|&i| !kept.contains(&i) && files.contains(&all[i].file) && beside(i)));
    }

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

#[cfg(test)]
mod tests {
    use super::*;

    fn file(name: &str, imports: &[&str], text: &str) -> files::Source {
        let imports: Vec<String> = imports.iter().map(|&m| m.to_owned()).collect();
        let head: String = imports.iter().map(|m| format!("import {m};\n")).collect();
        files::Source { path: name.into(), text: head + text, name: name.into(), imports, library: false, refused: vec![] }
    }

    const SQUARES: &str = "// All of them.
fn squares(n: u64) → Vec<u64> {
    let mut v := Vec::new<u64>();
    for i in n { v.push(i * i); }
    v
}

fn twice(n: u64) → u64 { n + n }

theorem none: squares(0).items = [] { Refl() }

fn divided(v: Vec<u64>, n: u64) → Bool { v.len() = n }
";

    fn copies(main: &str) -> Option<Vec<files::Source>> {
        let mut files = vec![file(VEC, &[], "struct Vec<A> { items: List<A> }\n"), file("squares", &[VEC], SQUARES), file("a", &["squares"], main)];
        let name = copy(&mut files, "a", "main")?;
        assert_eq!(name, "with_room::a");
        Some(files.split_off(3))
    }

    #[test]
    fn what_main_needs_is_copied_line_by_line() {
        let all = copies("fn helper(n: u64) → u64 { twice(n) }\n\nfn main(n: u64) → u64 {\n    let v := squares(helper(n));\n    v.len()\n}\n").unwrap();
        let [squares, main] = &all[..] else { panic!("{} copies", all.len()) };
        assert_eq!((&*squares.name, &*main.name), ("with_room::squares", "with_room::a"));
        assert_eq!(squares.text.lines().count(), SQUARES.lines().count() + 1);
        assert!(squares.text.lines().any(|line| line == "    let mut v := RawVec::new<u64>();"), "{}", squares.text);
        for other in ["twice", "theorem", "divided"] { assert!(!squares.text.contains(other), "{other}: {}", squares.text) }
        assert!(main.imports.iter().any(|m| m == "with_room::squares") && main.text.contains("squares(helper(n))") && !main.text.contains("fn helper"), "{}", main.text);
    }

    /// A variable has the name of a function about vectors here, and a method of something else too.
    #[test]
    fn a_program_without_a_vector_stays_as_it_is() {
        assert!(copies("fn main(squares: u64) → u64 {\n    let divided := squares + 1;\n    divided.none\n}\n").is_none());
    }
}
