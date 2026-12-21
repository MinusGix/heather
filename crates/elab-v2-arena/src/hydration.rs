//! A compact import prefix is immutable during elaboration. Record conversion
//! and search requests even on failed solver branches. The driver discards
//! provisional output and retries with a larger checked prefix.
use super::*;
use std::{cell::RefCell, collections::BTreeSet};

#[derive(Default)]
pub(super) struct Demand {
    deferred: BTreeSet<u32>,
    bodies: RefCell<BTreeSet<u32>>,
    queries: RefCell<BTreeSet<Vec<String>>>,
}

impl Module {
    pub fn track_imports(&mut self) {
        self.demand = Some(Box::default());
        self.names.missing = Some(Default::default());
    }

    pub fn missing_imports(&mut self) -> BTreeSet<String> {
        self.names.missing.take().map(|s| s.take()).unwrap_or_default()
    }

    pub(super) fn request_body(&self, id: u32) {
        if let Some(d) = &self.demand && d.deferred.contains(&id) {
            d.bodies.borrow_mut().insert(id);
        }
    }

    pub(super) fn request_instances(&self, key: &[instance::Head]) {
        if let Some(d) = &self.demand {
            d.queries.borrow_mut().insert(key.iter().map(|&h| self.head_name(h)).collect());
        }
    }

    pub fn import_requests(&mut self) -> (BTreeSet<u32>, BTreeSet<Vec<String>>) {
        self.demand.take().map(|d| (d.bodies.take(), d.queries.take())).unwrap_or_default()
    }

    /// Install a relocated flat row. Nominal families, defaults and instances
    /// use the source publisher to reconstruct their extra elaborator state.
    pub fn import_flat(&mut self, name: &str, decl: &k::Decl, params: &[(Mode, String)],
        deferred: bool) -> std::result::Result<(), Error>
    {
        if self.names.get(name).is_some() { return Err("duplicate global".into()) }
        let cp = self.db.checkpoint();
        let arity = match decl {
            k::Decl::Axiom { univ_params, .. } | k::Decl::Def { univ_params, .. } => *univ_params,
            _ => return Err("expected flat import".into()),
        };
        let term = omega::term(&mut self.db, decl).map_err(|e| *Error::kernel(e, "import term"))?;
        let id = self.db.add_checked(cp, arity, term, GAS).map_err(|e| *Error::kernel(e, "invalid import"))?;
        self.record_params(id..id + 1, arity);
        self.count = id as usize + 1;
        self.derivations.pending.push(Checked::Term(CheckedTerm { decl: term, univ_params: arity }));
        if let Decl::Def(_, body) = term {
            self.definitions.resize(id as usize, None);
            self.definitions.push(Some(body));
        }
        if deferred && let Some(d) = &mut self.demand { d.deferred.insert(id); }
        let modes = params.iter().map(|(mode, name)| Parameter {
            mode: if *mode == Mode::Mut { Mode::Explicit } else { *mode },
            name: Some(Names::inline(name).map_or_else(|| Label::Long(name.as_str().into()), Label::Inline)),
        }).collect();
        self.register(name, id, modes);
        Ok(())
    }

    pub fn import_designation(&mut self, row: &registry::DesignationRow) -> std::result::Result<(), Error> {
        let id = self.lookup(&row.class_sym).ok_or("unknown designation class")?;
        let method = row.method_sym.rsplit("::").next().unwrap();
        if !self.families.get(&id).is_some_and(|f| f.projections.iter().any(|p| p == method)) {
            return Err("unknown designation method".into());
        }
        self.links.insert(row.op.clone(), (id, method.into()));
        Ok(())
    }
}
