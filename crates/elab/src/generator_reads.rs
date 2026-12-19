//! Observations which disappear when a generator returns a literal.
//!
//! Keep the actual binding reads in the ordinary full-body dependency
//! slots. Positions then relocate like every other input. Names (including
//! misses), registry order and evaluator dispatch need separate guards:
//! even perfect hashes of the old bindings cannot detect a new candidate.
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use heather_kernel::subst::GlobalPositionCollector;
use heather_kernel::term::Term;

use crate::{Elaborator, NameWorld, registered::Registered};

pub(crate) struct Reads {
    pub names: Vec<String>,
    pub observations: Vec<u8>,
    pub types: Vec<(u32, Vec<u8>)>,
    pub resolution: Vec<u8>,
    pub registries: Vec<(String, Vec<String>)>,
    pub machine: Option<Vec<String>>,
}

#[derive(Default)]
struct Log {
    incomplete: bool,
    base: usize,
    types: BTreeSet<u32>,
    bindings: BTreeSet<usize>,
    queries: BTreeSet<String>,
    registries: BTreeMap<String, Vec<String>>,
    machine: Option<Vec<String>>,
}

thread_local! {
    static LOG: RefCell<Option<Log>> = const { RefCell::new(None) };
}

pub(crate) fn active() -> bool {
    LOG.with(|log| log.borrow().is_some())
}

fn record(f: impl FnOnce(&mut Log)) {
    LOG.with(|log| {
        if let Some(log) = log.borrow_mut().as_mut() {
            f(log);
        }
    });
}

pub(crate) fn unsupported() {
    record(|log| log.incomplete = true);
}

pub(crate) fn binding(at: usize) {
    record(|log| { log.bindings.insert(at); });
}

pub(crate) fn inductive(tag: u32) {
    record(|log| { log.types.insert(tag); });
}

pub(crate) fn query(name: &str) {
    record(|log| { log.queries.insert(name.to_owned()); });
}

// Include the entire elaborated call. A parameter default or a term
// passed to the generator need not be forced by the machine.
pub(crate) fn call(tree: &Term, scope: usize) {
    record(|log| {
        let mut collector = GlobalPositionCollector::new();
        if collector.collect_tm(scope, tree).is_err() {
            log.incomplete = true;
        }
        log.bindings.extend(collector.into_positions_below(scope));
    });
}

pub(crate) fn registry<'a>(elab: &Elaborator, key: &str, names: impl Iterator<Item = &'a String>) {
    record(|log| {
        // A lifted loop may publish a registration before its outer
        // generator runs. Such entries belong to the item, not its inputs.
        let names = names.filter(|name| {
            elab.names.global_unnoted(name).is_none_or(|info| (info.abs as usize) < log.base)
        }).cloned().collect::<Vec<_>>();
        if let Some(previous) = log.registries.get(key) {
            log.incomplete |= previous != &names;
        } else {
            log.registries.insert(key.to_owned(), names);
        }
    });
}

pub(crate) fn machine(config: Vec<String>) {
    record(|log| {
        log.incomplete |= log.machine.as_ref().is_some_and(|prev| *prev != config);
        log.machine = Some(config);
    });
}

/// One attempted declaration, including its nested generators. Finish
/// before processing a demand, so the demanded item gets its own log.
pub(crate) struct Recording {
    entry: NameWorld,
    entry_types: crate::Shared<crate::Types>,
}

impl Recording {
    pub(crate) fn start(elab: &Elaborator) -> Self {
        let entry = elab.name_world();
        LOG.with(|log| {
            assert!(log.borrow().is_none());
            log.replace(Some(Log { base: elab.psi().bindings.len(), ..Log::default() }));
        });
        Self { entry, entry_types: elab.types.clone() }
    }

    pub(crate) fn finish(self, elab: &Elaborator, module: &str, deps: &mut Vec<usize>) -> Option<Arc<Reads>> {
        let log = LOG.with(RefCell::take)?;
        if log.incomplete || log.machine.is_none() {
            return None;
        }
        let names = log.queries.into_iter().collect::<Vec<_>>();
        let observed = self.entry.generator_observations(&names);
        // Lifted loops can inspect a state type that the item itself
        // created. Check that its tag was free on entry in that case.
        let types = log.types.into_iter().map(|tag| {
            (tag, type_observation(&self.entry_types, tag))
        }).collect();
        deps.extend(log.bindings);
        deps.extend(observed.globals);
        Some(Arc::new(Reads {
            resolution: elab.item_static_fingerprint(module, &names.join(" ")),
            names,
            observations: observed.bytes,
            types,
            registries: log.registries.into_iter().collect(),
            machine: log.machine,
        }))
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        LOG.with(RefCell::take);
    }
}

fn type_observation(types: &crate::Types, tag: u32) -> Vec<u8> {
    // A present signature always includes at least the name length.
    types.by_tag(tag).map(|info| crate::module_image::inductive_signature(info)).unwrap_or_default()
}

impl Reads {
    pub(crate) fn matches(&self, elab: &Elaborator, module: &str) -> bool {
        self.machine.is_some()
            && self.machine == crate::host::generator_machine_config(elab)
            && self.registries.iter().all(|(key, names)| Registered(elab).registry_matches(key, names))
            && self.types.iter().all(|(tag, bytes)| *bytes == type_observation(&elab.types, *tag))
            && self.resolution == elab.item_static_fingerprint(module, &self.names.join(" "))
            && self.observations == elab.name_world().generator_observations(&self.names).bytes
    }
}
