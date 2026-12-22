#![forbid(unsafe_code)]

#[path = "../../k1-modules/src/files.rs"]
mod files;
#[path = "support/library.rs"]
mod library;

use heather_elab_v2_arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

fn check() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib");
    let entry = root.join("std/category.hthr");
    let sources =
        files::discover(&entry, Some(&root), fs::read_to_string(&entry).unwrap()).unwrap();
    let exact = "std::category";
    let prefix = format!("{exact}::");
    let mut module = Module::with_interning(true);
    let mut batch = Vec::new();
    let mut counts = (0, 0);
    let mut local_files = 0;
    let mut required = vec![
        "op_op",
        "recover_unit",
        "recover_forth",
        "interchange",
        "pullback_cancel_right",
        "inverse_unique",
        "functor_preserves_inverse",
        "BZ2::loop_ne_refl",
        "path_assoc",
        "Yoneda::fully_faithful",
        "Yoneda::eta",
        "Yoneda::beta",
        "Yoneda::natural_obj",
        "Yoneda::natural_functor",
        "curry_adjunction",
        "product_associativity",
        "pullback_pasting",
        "list_join_assoc",
        "option_join_assoc",
        "nat_comp_example",
    ];
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        ast.roots.drain(..file.imports.len());
        if file.name == exact || file.name.starts_with(&prefix) {
            local_files += 1;
            library::count(&ast, &mut counts);
            for (qualified, item) in library::named_items(&ast) {
                if matches!(item, Item::Theorem(..)) {
                    required.retain(|name| *name != qualified);
                }
            }
        }

        module
            .extend_with(&ast, |d| batch.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    // Use the CLI's wire path to share repeated subterms across the whole
    // closure. Check the generated declarations as well as the source AST.
    let decls = module.reference_batch(0, &batch).unwrap();
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let limits = wire::Limits {
        fuel: 10_000_000_000,
        ..wire::Limits::default()
    };
    let reference = wire::replay(&bytes, limits).expect("reference kernel replay");
    assert_eq!(reference.len(), module.len());
    assert!(required.is_empty(), "missing theorems {required:?}");
    assert_eq!((local_files, counts.0, counts.1), (11, 203, 93));
}

#[test]
fn category_in_both_kernels() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(check)
        .unwrap()
        .join()
        .unwrap();
}
