//! The library, straight from its sources, for tests that use it in the
//! reference kernel but aren't about its proofs.
#![allow(dead_code)] // Each test uses a part of this.
use heather_elab_v2_arena::Module;
use heather_k1::{Decl, wire};
use heather_syntax_v2::parse_file;
use std::{fs, path::Path};

pub use heather_k1_modules::files;

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lib");

/// Elaborate a file of the library and all that it imports.
pub fn load(entry: &str) -> (Module, Vec<Decl>) {
    let root = Path::new(ROOT);
    let entry = root.join(entry);
    let mut module = Module::with_interning(true);
    let mut decls = vec![];
    for file in files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap() {
        let mut ast = parse_file(&file.text);
        ast.roots.drain(..file.imports.len());
        extend(&mut module, &ast, &mut decls).unwrap_or_else(|e| panic!("{}: {e}", file.name));
    }
    (module, decls)
}
pub fn extend(module: &mut Module, ast: &heather_syntax_v2::Ast<'_>, decls: &mut Vec<Decl>) -> Result<(), String> {
    let (start, mut batch) = (module.len(), vec![]);
    module.extend_with(ast, |d| batch.push(d)).map_err(|e| e.message)?;
    decls.extend(module.reference_batch(start, &batch).unwrap());
    Ok(())
}

pub const LIMITS: wire::Limits = wire::Limits {
    nodes: 1_000_000, elements: 2_000_000, offsets: 1_000_000, declarations: 100_000, fuel: u64::MAX,
};
/// The library with only the statements of its theorems. Both kernels check
/// the proofs elsewhere, the small one in `tests/library.rs` of k1-cli.
pub fn statements(decls: &[Decl]) -> Vec<u8> {
    wire::encode(&decls.iter().map(statement).collect::<Vec<_>>()).unwrap()
}
pub fn statement(d: &Decl) -> Decl {
    match d {
        Decl::Def { univ_params, ty, reducible: false, .. } => Decl::Axiom { univ_params: *univ_params, ty: ty.clone() },
        _ => d.clone(),
    }
}
