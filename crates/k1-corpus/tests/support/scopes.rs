use heather_elab_v2_arena::{Access, Module};
use heather_syntax_v2::{Ast, DeclId, Surface};
use std::collections::{BTreeMap, BTreeSet};

/// The declarations visible from a module, either to itself or to its importers.
/// `excluded` only holds slots whose origin is in `modules`, and `selected` only
/// holds slots whose origin is not in `modules`.
struct View {
    modules: BTreeSet<String>,
    selected: BTreeSet<u32>,
    excluded: BTreeSet<u32>,
}

impl View {
    fn own(name: &str) -> Self {
        Self {
            modules: BTreeSet::from([name.to_owned()]),
            selected: BTreeSet::new(),
            excluded: BTreeSet::new(),
        }
    }

    fn contains(&self, id: u32, origin: &str) -> bool {
        (self.modules.contains(origin) && !self.excluded.contains(&id)) || self.selected.contains(&id)
    }

    fn union_with(&mut self, other: &Self, origins: &[String]) {
        self.excluded.retain(|&id| !other.contains(id, &origins[id as usize]));
        for &id in &other.excluded {
            let origin = &origins[id as usize];
            if !self.modules.contains(origin) && !self.selected.contains(&id) {
                self.excluded.insert(id);
            }
        }
        self.modules.extend(other.modules.iter().cloned());
        self.selected.extend(other.selected.iter().copied());
        self.selected.retain(|&id| !self.modules.contains(&origins[id as usize]));
    }

    fn add_slot(&mut self, id: u32, origin: &str) {
        if self.modules.contains(origin) {
            self.excluded.remove(&id);
        } else {
            self.selected.insert(id);
        }
    }

    fn exclude_slot(&mut self, id: u32, origin: &str) {
        if self.modules.contains(origin) {
            self.excluded.insert(id);
        } else {
            self.selected.remove(&id);
        }
    }
}

fn selection(ast: &Ast<'_>, id: DeclId) -> Option<BTreeSet<String>> {
    ast.selections.iter().find(|(root, _)| *root == id).map(|(_, names)| {
        names.iter().map(|name| {
            let prefix = ast.syntax.iter().find_map(|item| match item {
                Surface::Qualifier(n, path) if n == name => Some(path.as_slice()),
                _ => None,
            }).unwrap_or_default();
            prefix.iter().chain([name]).map(|n| ast[n.kind]).collect::<Vec<_>>().join("::")
        }).collect()
    })
}

/// What the files loaded into one `Module` see of each other. Two files may
/// give the same name to different things, and each one sees its own imports.
#[derive(Default)]
pub struct Scopes {
    /// The declarations an import of this module brings in.
    passed_on: BTreeMap<String, View>,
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
        let exported: Vec<_> = roots.iter().map(|&root| ast[root].kind.public).collect();
        let selections: Vec<_> = roots.iter().map(|&root| selection(ast, root)).collect();
        // Without an `export import`, a module passes on all that it sees.
        let facade = exported.contains(&true);
        let origins: Vec<_> = (0..module.len() as u32)
            .map(|id| module.origin(id).unwrap_or_default().to_owned())
            .collect();
        let (mut seen, mut passed_on) = (View::own(name), View::own(name));
        let mut needed = BTreeSet::from([name.to_owned()]);
        {
            let names = if selections.iter().any(Option::is_some) {
                module.declared_names()
            } else {
                Vec::new()
            };
            let mut chosen = BTreeSet::new();
            for ((import, export), selected) in imports.iter().zip(exported).zip(selections) {
                let parent = &self.passed_on[import];
                needed.extend(self.needed[import].iter().cloned());
                let Some(wanted) = selected else {
                    seen.union_with(parent, &origins);
                    if export || !facade { passed_on.union_with(parent, &origins); }
                    continue
                };
                let mut found = BTreeSet::new();
                let mut prefixes: Vec<(&str, String)> = Vec::new();
                for (idx, origin) in origins.iter().enumerate() {
                    let id = idx as u32;
                    if !parent.contains(id, origin) || module.is_private(id) { continue }
                    let Some(decl_name) = names[idx] else { continue };
                    if !wanted.contains(decl_name) { continue }
                    found.insert(id);
                    if let Some(ctors) = module.family_ctors(id) {
                        for c in ctors {
                            if parent.contains(c, &origins[c as usize]) && !module.is_private(c) {
                                found.insert(c);
                            }
                        }
                        prefixes.push((origin.as_str(), format!("{decl_name}::")));
                    }
                }
                if !prefixes.is_empty() {
                    for (idx, origin) in origins.iter().enumerate() {
                        let id = idx as u32;
                        if !parent.contains(id, origin) || module.is_private(id) { continue }
                        let Some(decl_name) = names[idx] else { continue };
                        if prefixes.iter().any(|(o, p)| *o == origin.as_str() && decl_name.starts_with(p.as_str())) {
                            found.insert(id);
                        }
                    }
                }
                for &id in &found {
                    let origin = &origins[id as usize];
                    chosen.insert(id);
                    seen.add_slot(id, origin);
                    if export || !facade { passed_on.add_slot(id, origin); }
                }
            }
            // Selecting a name settles which module supplies it here.
            if !chosen.is_empty() {
                let chosen_names: BTreeSet<&str> = chosen.iter()
                    .filter_map(|&id| names[id as usize])
                    .collect();
                for (idx, origin) in origins.iter().enumerate() {
                    let id = idx as u32;
                    if chosen.contains(&id) { continue }
                    if names[idx].is_some_and(|n| chosen_names.contains(n)) {
                        seen.exclude_slot(id, origin);
                        passed_on.exclude_slot(id, origin);
                    }
                }
            }
        }
        module.enter(name);
        module.scope_operators(|id| needed.contains(&origins[id as usize]));
        module.import_scope(|id| {
            if seen.contains(id, &origins[id as usize]) { Access::Open } else { Access::Unselected }
        });
        self.passed_on.insert(name.into(), passed_on);
        self.needed.insert(name.into(), needed);
    }
}
