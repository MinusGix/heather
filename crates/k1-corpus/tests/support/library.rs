use heather_syntax_v2::{Ast, DeclId, Item, Surface};
use std::collections::BTreeSet;

// Count the promoted declarations and theorems, including K1 helpers.
pub fn count(ast: &Ast<'_>, counts: &mut (usize, usize)) {
    let mut names = BTreeSet::new();
    for (name, item) in named_items(ast) {
        if matches!(item, Item::Theorem(..)) {
            counts.1 += 1;
        }
        counts.0 += 1;
        // An instance has no name of its own.
        let unnamed = ast.syntax.iter().any(|s| matches!(s, Surface::Instance(id) if std::ptr::eq(&ast[*id].kind.item, item)));
        assert!(unnamed || names.insert(name.clone()), "two declarations are called {name}");
    }
}

/// `generate decidable_eq(T);`, which is parsed as an axiom with a mark.
pub fn generated(ast: &Ast<'_>, id: DeclId) -> bool { ast.syntax.contains(&Surface::Generate(id)) }

// A reopened namespace shares its qualified names with earlier blocks.
pub fn named_items<'a>(ast: &'a Ast<'_>) -> Vec<(String, &'a Item)> {
    fn visit<'a>(ast: &'a Ast<'_>, ids: &[DeclId], prefix: &str, out: &mut Vec<(String, &'a Item)>) {
        for &id in ids {
            let item = &ast[id].kind.item;
            let header = match item {
                Item::Namespace(ns, members) => {
                    visit(ast, members, &format!("{prefix}{}::", ast[ns.kind]), out);
                    continue;
                }
                Item::Import(..) | Item::Register(..) => continue,
                _ if generated(ast, id) => continue,
                Item::Theorem(h, ..) | Item::Fn(h, ..) | Item::Inductive(h, ..) | Item::Struct(h, ..) => h,
                Item::Axiom(..) => panic!("axiom in library"),
                _ => panic!("unexpected declaration"),
            };
            // `fn A::f` is `f` in the namespace `A`.
            let owner = ast.syntax.iter().find_map(|s| match s {
                Surface::Qualifier(n, path) if *n == header.name => Some(path.as_slice()),
                _ => None,
            }).unwrap_or_default();
            let name = owner.iter().chain([&header.name]).map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
            out.push((format!("{prefix}{name}"), item));
        }
    }
    let mut items = Vec::new();
    visit(ast, &ast.roots, "", &mut items);
    items
}
