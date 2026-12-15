//! Elaborate the loader's dependency groups with proof retention enabled.

use heather_cli::loader;
use heather_elab::Elaborator;
use std::path::{Path, PathBuf};

pub fn elaborate(e: &mut Elaborator, roots: &[&Path], search: &[PathBuf]) -> usize {
    let loaded = loader::load_cyclic_graph(roots, search).map_err(|e| e.msg).expect("load");
    let modules = &loaded.graph.modules;
    for group in &loaded.sccs {
        if let [i] = group.as_slice() && !loaded.graph.imports[*i].contains(i) {
            let m = &modules[*i];
            e.elab_module_source(&m.name, &m.src).unwrap_or_else(|err| panic!("{}: {err}", m.name));
        } else {
            let specs: Vec<_> = group.iter().map(|&i| (modules[i].name.as_str(), modules[i].src.as_str())).collect();
            e.elab_cyclic_modules(&specs).unwrap_or_else(|(i, err)| panic!("{}: {err}", specs[i].0));
        }
    }
    modules.len()
}
