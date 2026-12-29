//! Going on after a declaration that failed.
//!
//! Whatever uses it fails too, and that is no mistake of its own. So the module
//! keeps what the declaration would have added, and notices when something looks
//! for it. Such a name never means another declaration instead, such as an
//! imported one:
//!
//! ```heather
//! fn len(n: Nat) → Nat { nothing }     // the mistake
//! fn twice(n: Nat) → Nat { len(n) }    // only uses it, and isn't about `List`
//! ```
use super::*;
use instance::Head;
use std::{cell::RefCell, collections::BTreeSet};

#[derive(Clone, Default)]
pub(super) struct Missing {
    names: BTreeSet<String>,
    /// The class and the heads of its arguments, and the text for a reader.
    instances: Vec<(Vec<Head>, String)>,
    /// The first of these that something looked for.
    met: RefCell<Option<String>>,
}

fn fit(known: &[Head], key: &[Head]) -> bool { known.iter().zip(key).all(|(a, b)| a == b || [a, b].contains(&&Head::Any)) }

impl Missing {
    fn meet(&self, what: &str) { self.met.borrow_mut().get_or_insert_with(|| what.to_owned()); }

    pub fn has_name(&self, name: &str) -> bool {
        let found = self.names.contains(name);
        if found { self.meet(name) }
        found
    }

    /// Nothing gives an instance for this, or two do. One that is missing could have.
    pub fn no_instance(&self, key: &[Head]) {
        if let Some((_, text)) = self.instances.iter().find(|(known, _)| fit(known, key)) { self.meet(text) }
    }

    /// The same for a class that isn't imported, so that it is only a name.
    pub fn no_instance_named(&self, class: &str, key: &[Head]) {
        let named = |text: &str| text.split('<').next().unwrap().trim().rsplit("::").next() == Some(class);
        if let Some((_, text)) = self.instances.iter().find(|(known, text)| named(text) && fit(&known[1..], key)) { self.meet(text) }
    }

    pub fn merge_met(&mut self, other: Self) {
        if let Some(met) = other.met.into_inner() {
            self.met.get_mut().get_or_insert(met);
        }
    }
}

impl Module {
    /// A declaration failed that would have had these names. An instance also
    /// has the type of the class that it is for, with its text.
    pub fn leave_out(&mut self, names: impl IntoIterator<Item = String>, instance: Option<(&s::Ast<'_>, s::ExprId, &str)>) {
        self.missing.names.extend(names);
        if let Some((ast, ty, text)) = instance && let Some(key) = self.key_as_written(ast, ty) {
            self.missing.instances.push((key, text.to_owned()));
        }
    }

    /// The same for what a `generate` would have made.
    pub fn leave_out_generated(&mut self, ast: &s::Ast<'_>, root: s::DeclId) -> bool {
        let Ok(Some(req)) = derive_wire::request(ast, root) else { return false };
        self.missing.names.insert(req.name());
        if let (Some(text), Some((home, class))) = (req.instance(), req.class())
            && let (Some(class), Some(of)) = (self.library(home, class), self.lookup(&req.target))
        {
            self.missing.instances.push((vec![Head::Global(class), Head::Global(of)], text));
        }
        true
    }

    /// What was looked for since the last call, although it was left out.
    pub fn take_missed(&mut self) -> Option<String> { self.missing.met.take() }

    fn key_as_written(&self, ast: &s::Ast<'_>, ty: s::ExprId) -> Option<Vec<Head>> {
        let (class, args) = match &ast[ty].kind {
            s::Expr::Group(x) => return self.key_as_written(ast, *x),
            s::Expr::Generic(h, args, _) | s::Expr::Call(h, args) => (*h, &args[..]),
            _ => (ty, &[][..]),
        };
        // The class can be what is wrong. Then it is about any class at these types.
        let key: Vec<_> = [class].into_iter().chain(args.iter().map(|a| a.kind.value)).map(|x| self.head_as_written(ast, x)).collect();
        key.iter().any(|&h| h != Head::Any).then_some(key)
    }

    /// The type that an expression starts with, if that is clear from its text.
    fn head_as_written(&self, ast: &s::Ast<'_>, i: s::ExprId) -> Head {
        match &ast[i].kind {
            s::Expr::Group(x) | s::Expr::Generic(x, ..) | s::Expr::Call(x, _) => self.head_as_written(ast, *x),
            s::Expr::Path(path) => {
                let name = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
                match self.lookup(&name) {
                    Some(id) if self.families.contains_key(&id) => Head::Global(id),
                    None if matches!(&*name, "Nat" | "ℕ") => Head::Nat,
                    _ => Head::Any,
                }
            }
            _ => Head::Any,
        }
    }
}
