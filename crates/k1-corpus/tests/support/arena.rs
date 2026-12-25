//! Keep the reference kernel environment used by corpus and codegen oracles
//! in sync with the arena elaborator across successive source files.
use heather_elab_v2_arena::{self as arena, Error};
use heather_k1::{Decl, Env, wire};
use heather_syntax_v2::{Ast, DeclId, Item, Name, Surface};
use std::collections::{HashMap, HashSet};

pub struct Module {
    module: arena::Module,
    env: Env,
}

impl Default for Module {
    fn default() -> Self {
        // Preserve shared subterms when exporting large proof bodies to K1.
        Self { module: arena::Module::with_interning(true), env: Env::default() }
    }
}

impl Module {
    pub fn env(&self) -> &Env {
        &self.env
    }

    pub fn lookup(&self, name: &str) -> Option<u32> {
        self.module.lookup(name)
    }

    /// What is declared from now on belongs to this module of the library.
    pub fn enter(&mut self, module: &str) {
        self.module.enter(module);
    }

    pub fn extend(&mut self, ast: &Ast<'_>) -> Result<(), Error> {
        self.extend_with(ast, |_| {})
    }

    pub fn extend_with(&mut self, ast: &Ast<'_>, mut accept: impl FnMut(Decl)) -> Result<(), Error> {
        // Inductive blocks occupy multiple slots, so count globals, not roots.
        let start = self.module.len();
        let mut batch = Vec::new();
        let result = self.module.extend_with(ast, |d| batch.push(d));
        for decl in self.module.reference_batch(start, &batch).unwrap() {
            self.env.add(&decl, wire::Limits::default().fuel).unwrap();
            accept(decl);
        }
        assert_eq!(self.env.len(), self.module.len());
        if result.is_ok() { has_all(&self.module, ast, start) }
        result
    }
}

/// Each declaration of the source was made. The source says which there are, so
/// no test has to know a number that changes with the library.
pub fn has_all(module: &arena::Module, ast: &Ast<'_>, start: usize) {
    // An instance can have no name, a test has none, and `generate decidable_eq(T);` says what to make.
    let other = ast.syntax.iter().filter_map(|s| match s {
        Surface::Instance(id) | Surface::Test(id) | Surface::Generate(id) | Surface::GeneratorCall(id) => Some(*id),
        _ => None,
    }).collect();
    // `fn A::f` is `f` in the namespace `A`.
    let paths = ast.syntax.iter().filter_map(|s| match s { Surface::Qualifier(n, path) => Some((n.span.start, path.as_slice())), _ => None }).collect();
    for name in (Declared { ast, other, paths }).names(&ast.roots, "") {
        assert!(module.lookup(&name).is_some_and(|id| id as usize >= start), "`{name}` is in the source, and wasn't made");
    }
}

struct Declared<'a> { ast: &'a Ast<'a>, other: HashSet<DeclId>, paths: HashMap<u32, &'a [Name]> }

impl Declared<'_> {
    fn names(&self, ids: &[DeclId], space: &str) -> Vec<String> {
        ids.iter().filter(|id| !self.other.contains(id)).flat_map(|&id| {
            let header = match &self.ast[id].kind.item {
                Item::Theorem(h, ..) | Item::Fn(h, ..) | Item::Axiom(h, ..) | Item::Inductive(h, ..) | Item::Struct(h, ..) | Item::Coinductive(h, ..) => h,
                Item::Namespace(name, members) => {
                    let name = self.ast[name.kind];
                    return self.names(members, &if name == "section" { space.to_owned() } else { format!("{space}{name}::") })
                }
                Item::Mutual(members) => return self.names(members, space),
                Item::Import(..) | Item::Register(..) | Item::LinkedDesignation(..) => return vec![],
            };
            let path = self.paths.get(&header.name.span.start).copied().unwrap_or_default().iter().chain([&header.name]);
            vec![space.to_owned() + &path.map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::")]
        }).collect()
    }
}
