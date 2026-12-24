//! The consistency proof in `lean/k1` has sets for `Sort(0)` to `Sort(2)` (docs/trust-base.md, section 1). It applies
//! to the library as long as nothing here needs `Sort(3)`.
use heather_k1::{Decl, Expr, FieldDecl, LevelExpr, Node};
use heather_k1_modules::{build_files, files};
use std::{collections::HashSet, fs, path::{Path, PathBuf}};

const LIB: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");

fn modules(folder: PathBuf, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() { modules(path, found) }
        else if path.extension().is_some_and(|x| x == "hthr") { found.push(path) }
    }
}

/// What a declaration writes.
#[derive(Default)]
struct Uses { params: usize, sorts: HashSet<LevelExpr>, globals: HashSet<(u32, Vec<LevelExpr>)> }

fn uses(decl: &Decl) -> (Uses, usize) {
    fn fields<'a>(fields: &'a [FieldDecl], out: &mut Vec<&'a Expr>) {
        for field in fields {
            match field {
                FieldDecl::Plain(t) => out.push(t),
                FieldDecl::Rec { tele, indices, .. } => out.extend(tele.iter().chain(indices)),
            }
        }
    }
    let (mut uses, mut terms) = (Uses::default(), vec![]);
    let (params, count) = match decl {
        Decl::Def { univ_params, ty, body, .. } => { terms.extend([ty, body]); (*univ_params, 1) }
        Decl::Axiom { .. } => panic!("the library has an axiom"),
        Decl::IndBlock(b) => {
            terms.extend(&b.params);
            for member in &b.members {
                uses.sorts.insert(member.sort.clone());
                terms.extend(&member.indices);
                for ctor in &member.ctors { fields(&ctor.fields, &mut terms); terms.extend(&ctor.result_indices) }
            }
            let ctors: usize = b.members.iter().map(|m| m.ctors.len()).sum();
            (b.univ_params, if b.eta { 2 + b.members[0].ctors[0].fields.len() } else { 2 * b.members.len() + ctors })
        }
        Decl::CoInd(b) => {
            uses.sorts.insert(b.sort.clone());
            terms.extend(b.params.iter().chain(&b.indices));
            fields(&b.fields, &mut terms);
            (b.univ_params, 2 + b.fields.len())
        }
    };
    uses.params = params as usize;
    let mut seen = HashSet::new();
    let mut stack: Vec<Expr> = terms.into_iter().cloned().collect();
    while let Some(term) = stack.pop() {
        if !seen.insert(&*term as *const Node) { continue }
        match &*term {
            Node::Const(id, levels) => { uses.globals.insert((*id, levels.clone())); }
            Node::Sort(level) => { uses.sorts.insert(level.clone()); }
            _ => {}
        }
        term.map(&mut stack, |stack, part, _| { stack.push(part.clone()); Ok(part.clone()) }, |_, l| Ok(l.clone())).unwrap();
    }
    (uses, count)
}

fn value(level: &LevelExpr, at: &[u64]) -> u64 {
    level.offsets().iter().map(|&(p, k)| at[p as usize] + k).max().unwrap_or(0).max(level.floor())
}

/// Start from every declaration at level 0, and follow each global to the levels it is used at.
fn highest(decls: &[Decl]) -> u64 {
    let (mut infos, mut owner) = (vec![], vec![]);
    for (n, decl) in decls.iter().enumerate() {
        let (uses, count) = uses(decl);
        owner.extend(std::iter::repeat_n(n, count));
        infos.push(uses);
    }
    let mut highest = 0;
    let mut done = HashSet::new();
    let mut todo: Vec<_> = infos.iter().enumerate().map(|(n, info)| (n, vec![0; info.params])).collect();
    while let Some((n, at)) = todo.pop() {
        if !done.insert((n, at.clone())) { continue }
        for sort in &infos[n].sorts { highest = highest.max(value(sort, &at)) }
        for (id, levels) in &infos[n].globals {
            let mut levels: Vec<_> = levels.iter().map(|l| value(l, &at)).collect();
            let other = owner[*id as usize];
            // The type of a recursor or of `Corec` has `Sort(v)` in it, for its last level v.
            for v in levels.drain(infos[other].params..) { highest = highest.max(v) }
            todo.push((other, levels));
        }
    }
    eprintln!("{} declarations at {} levels in all, up to Sort({highest})", decls.len(), done.len());
    highest
}

#[test]
fn the_library_needs_no_sort_3() {
    heather_k1::nesting::deep(|| {
        let lib = Path::new(LIB);
        // `c0` imports its own modules by name, as a separate project.
        let roots = [(lib.into(), vec!["std", "x86", "native", "k1"]), (lib.join("c0"), vec!["."])];
        let highest = roots.map(|(root, folders): (PathBuf, _)| {
            let mut entries = vec![];
            for folder in folders { modules(root.join(folder), &mut entries) }
            entries.sort();
            let sources = files::discover_all(&entries.iter().map(|p| p.as_path()).collect::<Vec<_>>(), &root).unwrap();
            let build = build_files(&lib.join("../target/k1-cache"), &sources).unwrap();
            highest(&build.link(build.batches.iter().flatten().map(String::as_str)).unwrap().decls)
        });
        assert_eq!(highest, [2, 1], "docs/trust-base.md says how high the library goes");
    })
}
