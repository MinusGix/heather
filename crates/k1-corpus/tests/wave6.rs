// Share the production loader exactly as k1-cli does.
#[path = "../../k1-modules/src/files.rs"]
mod files;

#[path = "support/arena.rs"]
pub mod arena;
use arena::Module;
use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path, time::Instant};

#[test]
fn wave6() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("wave6");
    let entry = root.join("entry.hthr");
    let start = Instant::now();
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    // Pin loader postorder, source declarations, proofs and tactic calls.
    // Fenwick, Assoc and List Window are transitive dependencies.
    // Feature columns follow the patterns below, excluding the nat_sub definition.
    let expected = [
        ("support", 11, 3, [0, 0, 0, 0, 3, 0, 0, 0, 0, 0]),
        ("bounded_list", 6, 2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("deque", 9, 4, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("assoc", 5, 2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("list_annotate", 4, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("min_heap", 6, 3, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("list_window", 8, 4, [0, 0, 0, 0, 1, 0, 0, 1, 0, 1]),
        ("seg_tree", 7, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("skew_list", 5, 2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("slot_map", 8, 3, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0]),
        ("sorted_vec", 5, 4, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
        ("triangular_probe", 4, 3, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0]),
        ("fenwick", 9, 4, [0, 0, 0, 0, 1, 0, 0, 2, 2, 0]),
        ("union_find", 6, 3, [0, 2, 0, 0, 0, 0, 0, 1, 1, 0]),
        ("collections", 2, 2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("indexed_heap", 7, 5, [0, 1, 0, 2, 0, 0, 1, 0, 0, 0]),
        ("interval_tree", 7, 4, [0, 0, 1, 0, 0, 1, 0, 0, 0, 0]),
        ("ring_buffer", 5, 4, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0]),
        ("static_btree", 6, 5, [1, 0, 0, 4, 0, 0, 0, 0, 0, 0]),
        ("entry", 3, 3, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
    ];
    assert_eq!(fs::read_dir(&root).unwrap().count(), expected.len());
    assert_eq!(sources.len(), expected.len());
    let mut module = Module::default();
    let mut decls = Vec::new();
    for (file, (name, count, proofs, features)) in sources.iter().zip(expected) {
        assert_eq!(file.name, name);
        assert!(!file.text.contains("sorry"), "{name}");
        let mut calls = [
            "by rw(",
            "by rewrite(",
            "by rw_then(",
            "by omega",
            "nat_sub(",
            "calc(",
            "linarith_chain(",
            "for ",
            "var ",
            "mut ",
        ]
        .map(|pattern| file.text.matches(pattern).count());
        calls[4] -= file.text.matches("fn nat_sub(").count();
        assert_eq!(calls, features, "{name}");
        let mut ast = parse_file(&file.text);
        assert_eq!(heather_syntax_v2::format_ast(&ast), file.text, "{name}");
        assert!(ast.errors.is_empty(), "{name}: {:?}", ast.errors.first());
        ast.roots.drain(..file.imports.len());
        let mut items = 0;
        let mut theorems = 0;
        for decl in &ast.decls {
            match decl.kind.item {
                Item::Import(_) | Item::Namespace(..) | Item::Mutual(_) => continue,
                Item::Axiom(..) => panic!("axiom in {name}"),
                Item::Theorem(..) => theorems += 1,
                _ => {}
            }
            items += 1;
        }
        assert_eq!((items, theorems), (count, proofs), "{name}");
        let before = decls.len();
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
        let added = &decls[before..];
        let opaque = added
            .iter()
            .filter(|d| {
                matches!(
                    d,
                    Decl::Def {
                        reducible: false,
                        ..
                    }
                )
            })
            .count();
        // First omega and linarith_chain install (57, 50) and (12, 8).
        let (extra, opaque_extra) = if name == "indexed_heap" {
            (69, 58)
        } else {
            (0, 0)
        };
        assert_eq!(
            (added.len(), opaque),
            (count + extra, proofs + opaque_extra),
            "{name}"
        );
    }
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let cold = start.elapsed();
    let start = Instant::now();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    let replay = start.elapsed();
    assert_eq!(env.len(), module.env().len());
    check_subtraction(&env, module.lookup("nat_sub").unwrap());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!(
        "{} files, {} declarations, cold + encode {cold:?}, replay {replay:?}",
        sources.len(),
        decls.len()
    );
}

// Compare the open computation (under both lambdas) with the recursor
// used by k1-omega/src/lower.rs::nat_sub. This also checks the wire round trip.
fn check_subtraction(env: &heather_k1::Env, id: u32) {
    use heather_k1::Node::{Const, ElimNat, Lam, Nat, Pi, Var, Zero};

    let nat = Nat.expr();
    let lam = |body| Lam(nat.clone(), body).expr();
    let unary = Pi(nat.clone(), nat.clone()).expr();
    // In the inner successor case the outer IH is three binders away.
    let cancel = Var(3).expr().app(Var(1).expr());
    let inner = ElimNat(
        lam(nat.clone()),
        Zero.expr(),
        lam(lam(cancel)),
        Var(0).expr(),
    )
    .expr();
    let outer = ElimNat(
        lam(unary.clone()),
        lam(Var(0).expr()),
        lam(Lam(unary, lam(inner)).expr()),
        Var(0).expr(),
    )
    .expr();
    let expected = lam(lam(outer.app(Var(1).expr())));
    let actual = Const(id, vec![]).expr();
    assert!(env.def_eq(0, &actual, &expected, 10_000_000).unwrap());
}
