use heather_elab_v2_arena::{Access, Module};
use heather_syntax_v2::Ast;
use std::collections::{BTreeMap, BTreeSet};

/// What the files loaded into one `Module` see of each other. Two files may
/// give the same name to different things, and each one sees its own imports.
#[derive(Default)]
pub struct Scopes {
    /// The modules whose names an import of this one brings in.
    passed_on: BTreeMap<String, BTreeSet<String>>,
    /// Every module that this one needs, directly or not.
    needed: BTreeMap<String, BTreeSet<String>>,
}

impl Scopes {
    /// Start the module `name`. `imports` are the full names of its imports, in
    /// the order of its first roots, which are taken out of `ast`.
    /// Its sections are written out.
    pub fn enter(&mut self, module: &mut Module, name: &str, imports: &[String], ast: &mut Ast<'_>) {
        ast.splice_sections();
        let roots: Vec<_> = ast.roots.drain(..imports.len()).collect();
        assert!(!ast.selections.iter().any(|(root, _)| roots.contains(root)), "{name} imports only some names");
        let exported: Vec<_> = roots.iter().map(|&root| ast[root].kind.public).collect();
        // Without an `export import`, a module passes on all that it sees.
        let facade = exported.contains(&true);
        let own = || BTreeSet::from([name.to_owned()]);
        let (mut seen, mut passed_on, mut needed) = (own(), own(), own());
        for (import, export) in imports.iter().zip(exported) {
            seen.extend(self.passed_on[import].iter().cloned());
            needed.extend(self.needed[import].iter().cloned());
            if export || !facade { passed_on.extend(self.passed_on[import].iter().cloned()) }
        }
        module.enter(name);
        let origins: Vec<_> = (0..module.len() as u32).map(|id| module.origin(id).unwrap_or_default().to_owned()).collect();
        module.scope_operators(|id| needed.contains(&origins[id as usize]));
        module.import_scope(|id| if seen.contains(&origins[id as usize]) { Access::Open } else { Access::Unselected });
        self.passed_on.insert(name.into(), passed_on);
        self.needed.insert(name.into(), needed);
    }
}
