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
    // Whether there are theorems for `omega` to ask for, and whether it did.
    facts: std::cell::Cell<(bool, bool)>,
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

    /// Say that there are theorems about the terms here that aren't loaded.
    pub fn offer_facts(&mut self) {
        if let Some(d) = &self.demand { d.facts.set((true, false)); }
    }

    /// Ask for them. Then this attempt is void.
    pub(super) fn request_facts(&self) -> bool {
        self.demand.as_ref().is_some_and(|d| {
            let (offered, _) = d.facts.get();
            d.facts.set((offered, offered));
            offered
        })
    }

    pub(super) fn offers_facts(&self) -> bool { self.demand.as_ref().is_some_and(|d| d.facts.get().0) }

    pub fn wants_facts(&self) -> bool { self.demand.as_ref().is_some_and(|d| d.facts.get().1) }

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
        lends: Option<&Lends>, deferred: bool) -> std::result::Result<(), Error>
    {
        self.fresh(name).map_err(|e| *e)?;
        let cp = self.db.get_mut().checkpoint();
        let arity = match decl {
            k::Decl::Axiom { univ_params, .. } | k::Decl::Def { univ_params, .. } => *univ_params,
            _ => return Err("expected flat import".into()),
        };
        let term = omega::term(self.db.get_mut(), decl).map_err(|e| *Error::kernel(e, "import term"))?;
        let id = self.db.get_mut().add_checked(cp, arity, term, GAS).map_err(|e| *Error::kernel(e, "invalid import"))?;
        self.record_params(id..id + 1, arity);
        self.count = id as usize + 1;
        self.derivations.pending.push(Checked::Term(CheckedTerm { decl: term, univ_params: arity }));
        if let Decl::Def(_, body) = term {
            self.definitions.resize(id as usize, None);
            self.definitions.push(Some(body));
        }
        if deferred && let Some(d) = &mut self.demand { d.deferred.insert(id); }
        let mut modes: Vec<_> = params.iter().map(|(mode, name)| Parameter {
            mode: mode.calling(),
            ..Parameter::named(Mode::Explicit, name)
        }).collect();
        // A flat row carries source parameter labels but its checked type
        // already includes the dictionaries synthesized after the generics.
        // Only restore extra class domains indexed by a prefix variable.
        if params.iter().any(|p| p.0 == Mode::Annotated) {
            let prefix = modes.iter().take_while(|p| p.mode == Mode::Implicit).count();
            let mut ty = match decl {
                k::Decl::Axiom { ty, .. } | k::Decl::Def { ty, .. } => ty,
                _ => unreachable!(),
            };
            let mut domains = Vec::new();
            while let k::Node::Pi(a, b) = &**ty {
                domains.push(a);
                ty = b;
            }
            let excess = domains.len().saturating_sub(params.len());
            for (i, domain) in domains.iter().enumerate().skip(prefix).take(excess) {
                let (head, args) = domain.spine();
                let k::Node::Const(c, _) = **head else { break };
                if !self.families.get(&c).is_some_and(|f| f.class) { break }
                let Some(k::Node::Var(j)) = args.first().map(|a| &**a) else { break };
                let Some(slot) = i.checked_sub(*j as usize + 1) else { break };
                if slot >= prefix || params[slot].0 != Mode::Annotated
                    || !matches!(**domains[slot], k::Node::Sort(_)) { break }
                modes.insert(i, Parameter::unnamed(Mode::Inst));
            }
        }
        self.register(name, id, modes);
        if let Some(lends) = lends { self.lends.insert(id, lends.clone()); }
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
