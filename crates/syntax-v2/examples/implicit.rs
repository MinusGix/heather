//! Which parameters do callers leave to `_`, and how does the library look if these are implicit?
//!
//!     cargo run --release -p heather-syntax-v2 --example implicit -- count CALLS ROOT FILE...
//!     cargo run --release -p heather-syntax-v2 --example implicit -- write CALLS ROOT TABLE DIR FILE...
//!
//! CALLS is what `brackets --calls` says of these files (crates/k1-modules/examples/brackets.rs), so no name has to be
//! guessed. `count` prints a line for each explicit parameter that some call leaves to `_`: the module, the function, the
//! parameter, how many calls leave it, how many give a value, and whether a later parameter has it in its type.
//!
//! `write` reads the first three columns of such lines from TABLE, and writes the files to `DIR/0.hthr`, `DIR/1.hthr`, …:
//! `f({ a: A }, h: P(a))` for `f(a: A, h: P(a))`, and `f(a := x, h)` for each call `f(x, h)`, also where `x` is `_`. So nothing
//! that was said is lost, and `respell --shorten` takes the `a := x` away where the checker finds it. It prints how many of
//! these each function got, and a function that it leaves as it is, with the reason. A second time changes nothing.
//! `scripts/respell --shorten` runs it, and it is deleted with that.
use heather_syntax_v2::{parse_file, Arg, Ast, Expr, ExprId, Header, Item, Kind, Mode, Node, Param, Surface};
use std::collections::{BTreeMap, HashMap, HashSet};

/// A call, by where its function begins and ends: which function it is, and which argument stands before the dot.
type Calls<'a> = HashMap<(u32, u32), ((&'a str, &'a str), usize)>;

struct File<'a> { name: String, source: &'a str, ast: Ast<'a>, calls: Calls<'a> }

/// The functions and theorems of a file with their full names.
fn headers<'a, 'b>(ast: &'b Ast<'a>) -> Vec<(String, &'b Header)> {
    let mut within: Vec<(&str, u32, u32)> = vec![];
    for d in &ast.decls { if let Item::Namespace(n, _) = &d.kind.item { within.push((ast[n.kind], d.span.start, d.span.end)); } }
    within.sort_by_key(|w| (w.1, std::cmp::Reverse(w.2)));
    ast.decls.iter().filter_map(|d| {
        let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &d.kind.item else { return None };
        let before = ast.syntax.iter().find_map(|s| match s { Surface::Qualifier(n, path) if n.span == h.name.span => Some(path), _ => None });
        let path: Vec<_> = within.iter().filter(|w| w.1 < d.span.start && d.span.start < w.2 && w.0 != "section").map(|w| w.0)
            .chain(before.into_iter().flatten().map(|n| ast[n.kind])).chain([ast[h.name.kind]]).collect();
        Some((path.join("::"), h))
    }).collect()
}

fn explicit(h: &Header) -> Vec<&Node<Param>> { h.params.iter().filter(|p| matches!(p.kind.mode, Mode::Explicit | Mode::Mut) && !p.kind.generic && !p.kind.braced).collect() }

fn token(ast: &Ast<'_>, start: u32) -> usize { ast.tokens.partition_point(|t| t.span.start < start) }

/// The argument for each of these parameters, by its place in the call.
fn given(ast: &Ast<'_>, params: &[String], dot: usize, args: &[Node<Arg>]) -> Vec<Option<usize>> {
    let mut found = vec![None; params.len()];
    let mut free = (0..params.len()).filter(|&i| i + 1 != dot);
    for (n, a) in args.iter().enumerate() {
        match a.kind.name {
            Some(name) => if let Some(i) = params.iter().position(|p| *p == ast[name.kind]) { found[i] = Some(n) },
            None => if let Some(i) = free.next() { found[i] = Some(n) },
        }
    }
    found
}

fn read<'a>(calls: &'a str, root: &str, texts: &'a [(String, String)]) -> Vec<File<'a>> {
    let mut by_file: HashMap<&str, Calls> = HashMap::new();
    for line in calls.lines() {
        let [file, start, end, module, name, dot] = line.split('\t').collect::<Vec<_>>()[..] else { panic!("{line}") };
        by_file.entry(file).or_default().insert((start.parse().unwrap(), end.parse().unwrap()), ((module, name), dot.parse().unwrap()));
    }
    let root = std::fs::canonicalize(root).unwrap();
    texts.iter().map(|(path, source)| {
        let full = std::fs::canonicalize(path).unwrap();
        let name = full.strip_prefix(&root).unwrap_or(&full).with_extension("").to_string_lossy().replace('/', "::");
        File { name, source, ast: parse_file(source), calls: by_file.remove(full.to_str().unwrap()).unwrap_or_default() }
    }).collect()
}

fn count(files: &[File]) {
    let mut known: HashMap<(&str, String), Vec<String>> = HashMap::new();
    let mut rows: BTreeMap<(&str, &str, usize), (usize, usize)> = BTreeMap::new();
    let mut later: HashSet<(&str, String, usize)> = HashSet::new();
    for f in files {
        for (name, h) in headers(&f.ast) {
            let params = explicit(h);
            let says = |ty: ExprId, name: &str| f.ast.tokens[token(&f.ast, f.ast[ty].span.start)..token(&f.ast, f.ast[ty].span.end)].iter().any(|t| t.kind == Kind::Ident && f.source[t.span] == *name);
            for (i, p) in params.iter().enumerate() {
                if params[i + 1..].iter().any(|q| says(q.kind.ty, f.ast[p.kind.name.kind])) { later.insert((&f.name, name.clone(), i)); }
            }
            known.insert((&f.name, name), params.iter().map(|p| f.ast[p.kind.name.kind].to_owned()).collect());
        }
    }
    for f in files {
        for e in &f.ast.exprs {
            let Expr::Call(head, args) = &e.kind else { continue };
            let span = f.ast[*head].span;
            let Some(&((module, name), dot)) = f.calls.get(&(span.start, span.end)) else { continue };
            let Some(params) = known.get(&(module, name.to_owned())) else { continue };
            for (i, a) in given(&f.ast, params, dot, args).into_iter().enumerate() {
                let Some(a) = a else { continue };
                let row = rows.entry((module, name, i)).or_default();
                if matches!(f.ast[args[a].kind.value].kind, Expr::Hole(_)) { row.0 += 1; } else { row.1 += 1; }
            }
        }
    }
    for ((module, name, i), (holes, values)) in rows {
        let after = if later.contains(&(module, name.to_owned(), i)) { "later" } else { "-" };
        if holes > 0 { println!("{module}\t{name}\t{}\t{holes}\t{values}\t{after}", known[&(module, name.to_owned())][i]); }
    }
}

/// What a function gets: the names of its explicit parameters, and which of them become implicit.
struct Change { params: Vec<String>, gone: Vec<bool> }

fn rewritten(files: &[File], table: &str) -> Vec<String> {
    let mut wanted: HashMap<(&str, &str), HashSet<&str>> = HashMap::new();
    for line in table.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let mut parts = line.split('\t');
        let [Some(module), Some(name), Some(param)] = [parts.next(), parts.next(), parts.next()] else { panic!("{line}") };
        wanted.entry((module, name)).or_default().insert(param);
    }
    let mut changes: HashMap<(&str, String), Change> = HashMap::new();
    let leave = |module: &str, name: &str, why: &str| println!("left out\t{module}\t{name}\t{why}");
    for f in files {
        for (name, h) in headers(&f.ast) {
            let Some(wanted) = wanted.get(&(f.name.as_str(), name.as_str())) else { continue };
            let all = explicit(h);
            let params: Vec<_> = all.iter().map(|p| f.ast[p.kind.name.kind].to_owned()).collect();
            let gone: Vec<_> = params.iter().map(|p| wanted.contains(p.as_str())).collect();
            if !gone.contains(&true) { continue }
            let own = f.ast[h.name.kind];
            let odd = all.iter().zip(&gone).any(|(p, &gone)| gone && (p.kind.mode == Mode::Mut || f.ast.defaults.iter().any(|d| d.0 == p.kind.ty)
                || f.ast.syntax.iter().any(|s| matches!(s, Surface::Alias(n, _) | Surface::Receiver(n) | Surface::Move(n) if n.span == p.kind.name.span))));
            let decl = f.ast.decls.iter().find(|d| matches!(&d.kind.item, Item::Fn(x, ..) | Item::Theorem(x, ..) if x.name.span == h.name.span)).unwrap();
            // A function with implicit parameters can't call itself. The checker says nothing of such a call.
            let itself = f.ast.exprs.iter().any(|e| {
                let Expr::Call(head, _) = &e.kind else { return false };
                let span = f.ast[*head].span;
                if span.start < decl.span.start || span.end > decl.span.end { return false }
                if let Some(call) = f.calls.get(&(span.start, span.end)) { return call.0 == (f.name.as_str(), name.as_str()) }
                let Expr::Path(p) = &f.ast[*head].kind else { return false };
                p.last().is_some_and(|n| f.ast[n.kind] == own) && name.ends_with(&p.iter().map(|n| f.ast[n.kind]).collect::<Vec<_>>().join("::"))
            });
            if odd { leave(&f.name, &name, "a parameter with a word or a default") }
            else if itself { leave(&f.name, &name, "it calls itself") }
            else { changes.insert((&f.name, name), Change { params, gone }); }
        }
    }
    // Where a parameter that is to go stands before a dot, nothing could say it.
    for f in files {
        for &((module, name), dot) in f.calls.values() {
            let key = (module, name.to_owned());
            if dot > 0 && changes.get(&key).is_some_and(|c| c.gone.get(dot - 1) == Some(&true)) { changes.remove(&key); leave(module, name, "a call has it before a dot"); }
        }
    }
    let mut counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let mut out = vec![];
    for f in files {
        // What comes before a token, and in its place.
        let mut before: HashMap<usize, String> = HashMap::new();
        let mut text: HashMap<usize, String> = HashMap::new();
        for (name, h) in headers(&f.ast) {
            let Some(change) = changes.get(&(f.name.as_str(), name)) else { continue };
            let all = explicit(h);
            let mut from = 0;
            for i in 1..=all.len() {
                // `a, b: A` have one type.
                if i < all.len() && all[i].kind.ty == all[from].kind.ty { continue }
                let (group, gone) = (&all[from..i], &change.gone[from..i]);
                from = i;
                if !gone.contains(&true) { continue }
                let ty = &f.source[f.ast[group[0].kind.ty].span];
                let mut runs: Vec<(bool, Vec<&str>)> = vec![];
                for (p, &gone) in group.iter().zip(gone) {
                    let name = f.ast[p.kind.name.kind];
                    match runs.last_mut() { Some(run) if run.0 == gone => run.1.push(name), _ => runs.push((gone, vec![name])) }
                }
                let new: Vec<_> = runs.into_iter().map(|(gone, names)| if gone { format!("{{ {}: {ty} }}", names.join(", ")) } else { format!("{}: {ty}", names.join(", ")) }).collect();
                let (first, last) = (token(&f.ast, group[0].kind.name.span.start), token(&f.ast, f.ast[group[0].kind.ty].span.end) - 1);
                for i in first..=last { text.insert(i, String::new()); }
                text.insert(first, new.join(", "));
            }
        }
        for e in &f.ast.exprs {
            let Expr::Call(head, last) = &e.kind else { continue };
            // In `f(x)(y)`, `y` is an argument of `f` as well.
            let (mut head, mut args, mut closes) = (*head, last.clone(), vec![]);
            while let Expr::Call(inner, more) = &f.ast[head].kind {
                closes.push(token(&f.ast, f.ast[head].span.end) - 1);
                args = [&more[..], &args].concat();
                head = *inner;
            }
            let own = args.len() - last.len();
            let span = f.ast[head].span;
            let Some(&((module, name), dot)) = f.calls.get(&(span.start, span.end)) else { continue };
            let Some(change) = changes.get(&(module, name.to_owned())) else { continue };
            for (i, at) in given(&f.ast, &change.params, dot, &args).into_iter().enumerate() {
                let Some(at) = at.filter(|&at| at >= own) else { continue };
                let a = &args[at];
                if !change.gone[i] || a.kind.name.is_some() { continue }
                // A name can only be said in the first brackets, so `f(x)(y)` becomes `f(x, y)`.
                for &close in &closes {
                    text.insert(close, if f.ast.tokens[close - 1].kind == Kind::Comma { " " } else { ", " }.into());
                    text.insert(close + 1, String::new());
                }
                before.insert(token(&f.ast, f.ast[a.kind.value].span.start), format!("{} := ", change.params[i]));
                *counts.entry((module, name)).or_default() += 1;
            }
        }
        let mut new = String::with_capacity(f.source.len() + 1000);
        let mut end = 0;
        for (i, t) in f.ast.tokens.iter().enumerate() {
            let gone = text.get(&i);
            if !gone.is_some_and(|t| t.is_empty()) { new.push_str(&f.source[end..t.span.start as usize]); }
            if let Some(b) = before.get(&i) { new.push_str(b); }
            new.push_str(gone.map_or(&f.source[t.span], |t| t));
            end = t.span.end as usize;
        }
        new.push_str(&f.source[end..]);
        out.push(new);
    }
    for ((module, name), n) in counts { println!("named\t{module}\t{name}\t{n}"); }
    out
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (paths, write) = if args[0] == "count" { (&args[3..], None) } else { (&args[5..], Some((&args[3], &args[4]))) };
    let texts: Vec<_> = paths.iter().map(|p| (p.clone(), std::fs::read_to_string(p).unwrap())).collect();
    let calls = std::fs::read_to_string(&args[1]).unwrap();
    let files = read(&calls, &args[2], &texts);
    let Some((table, dir)) = write else { return count(&files) };
    let table = std::fs::read_to_string(table).unwrap();
    for (n, text) in rewritten(&files, &table).into_iter().enumerate() { std::fs::write(format!("{dir}/{n}.hthr"), text).unwrap(); }
}
