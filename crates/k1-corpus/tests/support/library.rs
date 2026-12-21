use heather_syntax_v2::{Ast, Item};
use std::collections::BTreeSet;

// Count the promoted declarations and theorems, including K1 helpers.
pub fn count(ast: &Ast<'_>, counts: &mut (usize, usize)) {
    let mut names = BTreeSet::new();
    for d in &ast.decls {
        let header = match &d.kind.item {
            Item::Import(..) | Item::Register(..) => continue,
            Item::Theorem(h, ..) => {
                counts.1 += 1;
                h
            }
            Item::Fn(h, ..) | Item::Inductive(h, ..) | Item::Struct(h, ..) => h,
            Item::Axiom(..) => panic!("axiom in library"),
            _ => panic!("unexpected declaration"),
        };
        assert!(names.insert(ast[header.name.kind]));
    }
    counts.0 += names.len();
}
