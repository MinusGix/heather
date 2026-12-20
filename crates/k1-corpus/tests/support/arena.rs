//! Keep the reference kernel environment used by corpus and codegen oracles
//! in sync with the arena elaborator across successive source files.
use heather_elab_v2_arena::{self as arena, Error};
use heather_k1::{Decl, Env, wire};
use heather_syntax_v2::Ast;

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
        result
    }
}
