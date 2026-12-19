//! Semantic import-contribution accounting, unused-import lint, and
//! `explain-import` report (`issues/lint-unused-imports.md`,
//! `issues/explain-why-an-import-is-needed.md`).
//!
//! Both features read the same module-finalization table:
//! - [`ImportUsage`] records every semantic contribution observed during a
//!   module pass (name resolution, instances, evidence rules, operator
//!   designations, `registered(T)` reads, and language-feature module
//!   requirements such as mutual `decreases` and `omega`/`ring`/`tactic`).
//! - Reading the table **forwards** produces [`ImportExplanation`]
//!   (`Elaborator::explain_module_imports`, `heather explain-import`).
//! - Reading the table **backwards** produces [`Lint::UnusedImport`] warnings
//!   (with mechanical [`LintFix`] edits) at module finalization.
//!
//! Zero false positives is the invariant: an import is reported unused only
//! when removing it (simultaneously with all other reported unused imports)
//! leaves every recorded semantic contribution satisfied.

use std::collections::{BTreeMap, BTreeSet};

use heather_syntax::{ImportItem, Span, leading_imports};

use crate::diagnostics::{LintFix, Warning};
use crate::layered::NameMap;
use crate::lint::Lint;
use crate::names::{
    COMMON_MODULE, PRELUDE_MODULE, canonical_module_name, display_key,
    resolve_relative_module_name, split_qual, surface_module_name,
};
use crate::Elaborator;

/// One semantic import-contribution event recorded during elaboration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UsageEvent {
    Name {
        /// Canonical module that declared the resolved symbol.
        origin: String,
        /// Direct import module through which it was exposed (e.g. facade or
        /// qualified module target), when known.
        via: Option<String>,
        /// Resolved base name inside `origin`.
        name: String,
        /// Written spelling that resolved.
        written: String,
        /// `(direct_import_module, listed_name)` when resolved through a
        /// listed selection `import m::{listed_name}`.
        listed: Option<(String, String)>,
        /// Direct import module whose `as` alias or short leaf qualifier was
        /// used to qualify `written`.
        via_alias: Option<String>,
        /// Whether this resolution occurred inside a `by` tactic scope.
        in_tactic: bool,
    },
    Instance {
        origin: String,
        global: String,
        class_key: String,
        in_tactic: bool,
    },
    Evidence {
        origin: String,
        global: String,
        relation: String,
        in_tactic: bool,
    },
    Designation {
        origin: String,
        symbol: String,
        carrier: String,
        op: String,
        in_tactic: bool,
    },
    Registered {
        origin: String,
        global: String,
        ty_key: String,
        in_tactic: bool,
    },
    Feature {
        origin: String,
        detail: String,
        in_tactic: bool,
    },
}

/// Per-module append-only semantic import-usage log.
///
/// Deduplicates identical events via a 64-bit pre-hash before allocating any
/// `String` so repeated lookups on hot paths allocate nothing. Supports O(1)
/// mark/truncate for speculative probes and search rollbacks.
#[derive(Clone, Default)]
pub(crate) struct ImportUsage {
    events: Vec<(u64, UsageEvent)>,
    /// Maps a 64-bit event hash to the first index in `events` with that hash.
    /// Used purely as an O(1) dedup prefilter — never iterated, so output
    /// ordering is 100% deterministic.
    by_hash: NameMap<u64, usize>,
}

const FNV_OFFSET: u64 = 0xcbf29ce484222325;
const FNV_PRIME: u64 = 0x100000001b3;

#[inline]
fn hash_byte(h: u64, b: u8) -> u64 {
    (h ^ (b as u64)).wrapping_mul(FNV_PRIME)
}

#[inline]
fn hash_str(mut h: u64, s: &str) -> u64 {
    for &b in s.as_bytes() {
        h = hash_byte(h, b);
    }
    hash_byte(h, 0xff)
}

#[inline]
fn hash_opt_str(h: u64, s: Option<&str>) -> u64 {
    match s {
        None => hash_byte(h, 0),
        Some(v) => hash_str(hash_byte(h, 1), v),
    }
}

impl ImportUsage {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.events.len()
    }

    pub(crate) fn reset(&mut self) {
        self.events.clear();
        self.by_hash.clear();
    }

    pub(crate) fn truncate(&mut self, mark: usize) {
        if self.events.len() <= mark {
            return;
        }
        for idx in (mark..self.events.len()).rev() {
            let (h, _) = self.events.pop().expect("len > mark");
            if self.by_hash.get(&h).copied() == Some(idx) {
                self.by_hash.remove(&h);
            }
        }
    }

    /// Move committed events to the declaration record. The deduplication
    /// index is local to an attempt and is never trusted to the wire format.
    pub(crate) fn drain(&mut self) -> impl Iterator<Item = UsageEvent> + '_ {
        self.by_hash.clear();
        self.events.drain(..).map(|(_, event)| event)
    }

    /// Replay through the same deduplication as a fresh lookup, including
    /// contributions that are absent from the elaborated kernel term.
    pub(crate) fn replay(&mut self, events: &[UsageEvent]) {
        for event in events {
            match event {
                UsageEvent::Name { origin, via, name, written, listed, via_alias, in_tactic } =>
                    self.record_name(origin, via.as_deref(), name, written,
                        listed.as_ref().map(|(m, l)| (m.as_str(), l.as_str())),
                        via_alias.as_deref(), *in_tactic),
                UsageEvent::Instance { origin, global, class_key, in_tactic } =>
                    self.record_instance(origin, global, class_key, *in_tactic),
                UsageEvent::Evidence { origin, global, relation, in_tactic } =>
                    self.record_evidence(origin, global, relation, *in_tactic),
                UsageEvent::Designation { origin, symbol, carrier, op, in_tactic } =>
                    self.record_designation(origin, symbol, carrier, op, *in_tactic),
                UsageEvent::Registered { origin, global, ty_key, in_tactic } =>
                    self.record_registered(origin, global, ty_key, *in_tactic),
                UsageEvent::Feature { origin, detail, in_tactic } =>
                    self.record_feature(origin, detail, *in_tactic),
            }
        }
    }

    pub(crate) fn merge(&mut self, other: &ImportUsage) {
        for (h, ev) in &other.events {
            if let Some(&idx) = self.by_hash.get(h)
                && self.events[idx].1 == *ev
            {
                continue;
            }
            let idx = self.events.len();
            self.events.push((*h, ev.clone()));
            self.by_hash.entry(*h).or_insert(idx);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_name(
        &mut self,
        origin: &str,
        via: Option<&str>,
        name: &str,
        written: &str,
        listed: Option<(&str, &str)>,
        via_alias: Option<&str>,
        in_tactic: bool,
    ) {
        let mut h = hash_byte(FNV_OFFSET, 1);
        h = hash_str(h, origin);
        h = hash_opt_str(h, via);
        h = hash_str(h, name);
        h = hash_str(h, written);
        h = match listed {
            None => hash_byte(h, 0),
            Some((m, l)) => hash_str(hash_str(hash_byte(h, 1), m), l),
        };
        h = hash_opt_str(h, via_alias);
        h = hash_byte(h, u8::from(in_tactic));
        if let Some(&idx) = self.by_hash.get(&h)
            && let UsageEvent::Name {
                origin: o,
                via: v,
                name: n,
                written: w,
                listed: l,
                via_alias: a,
                in_tactic: t,
            } = &self.events[idx].1
            && o == origin
            && v.as_deref() == via
            && n == name
            && w == written
            && l.as_ref().map(|(x, y)| (x.as_str(), y.as_str())) == listed
            && a.as_deref() == via_alias
            && *t == in_tactic
        {
            return;
        }
        let idx = self.events.len();
        self.events.push((
            h,
            UsageEvent::Name {
                origin: origin.to_string(),
                via: via.map(str::to_string),
                name: name.to_string(),
                written: written.to_string(),
                listed: listed.map(|(m, l)| (m.to_string(), l.to_string())),
                via_alias: via_alias.map(str::to_string),
                in_tactic,
            },
        ));
        self.by_hash.entry(h).or_insert(idx);
    }

    pub(crate) fn record_instance(
        &mut self,
        origin: &str,
        global: &str,
        class_key: &str,
        in_tactic: bool,
    ) {
        let mut h = hash_byte(FNV_OFFSET, 2);
        h = hash_str(h, origin);
        h = hash_str(h, global);
        h = hash_str(h, class_key);
        h = hash_byte(h, u8::from(in_tactic));
        if let Some(&idx) = self.by_hash.get(&h)
            && let UsageEvent::Instance {
                origin: o,
                global: g,
                class_key: c,
                in_tactic: t,
            } = &self.events[idx].1
            && o == origin
            && g == global
            && c == class_key
            && *t == in_tactic
        {
            return;
        }
        let idx = self.events.len();
        self.events.push((
            h,
            UsageEvent::Instance {
                origin: origin.to_string(),
                global: global.to_string(),
                class_key: class_key.to_string(),
                in_tactic,
            },
        ));
        self.by_hash.entry(h).or_insert(idx);
    }

    pub(crate) fn record_evidence(
        &mut self,
        origin: &str,
        global: &str,
        relation: &str,
        in_tactic: bool,
    ) {
        let mut h = hash_byte(FNV_OFFSET, 3);
        h = hash_str(h, origin);
        h = hash_str(h, global);
        h = hash_str(h, relation);
        h = hash_byte(h, u8::from(in_tactic));
        if let Some(&idx) = self.by_hash.get(&h)
            && let UsageEvent::Evidence {
                origin: o,
                global: g,
                relation: r,
                in_tactic: t,
            } = &self.events[idx].1
            && o == origin
            && g == global
            && r == relation
            && *t == in_tactic
        {
            return;
        }
        let idx = self.events.len();
        self.events.push((
            h,
            UsageEvent::Evidence {
                origin: origin.to_string(),
                global: global.to_string(),
                relation: relation.to_string(),
                in_tactic,
            },
        ));
        self.by_hash.entry(h).or_insert(idx);
    }

    pub(crate) fn record_designation(
        &mut self,
        origin: &str,
        symbol: &str,
        carrier: &str,
        op: &str,
        in_tactic: bool,
    ) {
        let mut h = hash_byte(FNV_OFFSET, 4);
        h = hash_str(h, origin);
        h = hash_str(h, symbol);
        h = hash_str(h, carrier);
        h = hash_str(h, op);
        h = hash_byte(h, u8::from(in_tactic));
        if let Some(&idx) = self.by_hash.get(&h)
            && let UsageEvent::Designation {
                origin: o,
                symbol: s,
                carrier: c,
                op: f,
                in_tactic: t,
            } = &self.events[idx].1
            && o == origin
            && s == symbol
            && c == carrier
            && f == op
            && *t == in_tactic
        {
            return;
        }
        let idx = self.events.len();
        self.events.push((
            h,
            UsageEvent::Designation {
                origin: origin.to_string(),
                symbol: symbol.to_string(),
                carrier: carrier.to_string(),
                op: op.to_string(),
                in_tactic,
            },
        ));
        self.by_hash.entry(h).or_insert(idx);
    }

    pub(crate) fn record_registered(
        &mut self,
        origin: &str,
        global: &str,
        ty_key: &str,
        in_tactic: bool,
    ) {
        let mut h = hash_byte(FNV_OFFSET, 5);
        h = hash_str(h, origin);
        h = hash_str(h, global);
        h = hash_str(h, ty_key);
        h = hash_byte(h, u8::from(in_tactic));
        if let Some(&idx) = self.by_hash.get(&h)
            && let UsageEvent::Registered {
                origin: o,
                global: g,
                ty_key: k,
                in_tactic: t,
            } = &self.events[idx].1
            && o == origin
            && g == global
            && k == ty_key
            && *t == in_tactic
        {
            return;
        }
        let idx = self.events.len();
        self.events.push((
            h,
            UsageEvent::Registered {
                origin: origin.to_string(),
                global: global.to_string(),
                ty_key: ty_key.to_string(),
                in_tactic,
            },
        ));
        self.by_hash.entry(h).or_insert(idx);
    }

    pub(crate) fn record_feature(&mut self, origin: &str, detail: &str, in_tactic: bool) {
        let mut h = hash_byte(FNV_OFFSET, 6);
        h = hash_str(h, origin);
        h = hash_str(h, detail);
        h = hash_byte(h, u8::from(in_tactic));
        if let Some(&idx) = self.by_hash.get(&h)
            && let UsageEvent::Feature {
                origin: o,
                detail: d,
                in_tactic: t,
            } = &self.events[idx].1
            && o == origin
            && d == detail
            && *t == in_tactic
        {
            return;
        }
        let idx = self.events.len();
        self.events.push((
            h,
            UsageEvent::Feature {
                origin: origin.to_string(),
                detail: detail.to_string(),
                in_tactic,
            },
        ));
        self.by_hash.entry(h).or_insert(idx);
    }
}

/// One semantic reason a direct import is needed by a module.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ImportUseReason {
    /// A name resolved directly through this import (bare, qualified,
    /// constructor, member, or `as` alias).
    Name {
        name: String,
        written: String,
        /// Canonical origin module when different from this direct import
        /// (e.g. a facade re-exporting another module's declaration).
        origin: Option<String>,
        in_tactic: bool,
    },
    /// A class instance supplied by this import.
    Instance {
        global: String,
        class_key: String,
        origin: String,
        in_tactic: bool,
    },
    /// An `evidence theorem` supplied by this import.
    Evidence {
        global: String,
        relation: String,
        origin: String,
        in_tactic: bool,
    },
    /// An operator `designation` supplied by this import.
    Designation {
        symbol: String,
        carrier: String,
        op: String,
        origin: String,
        in_tactic: bool,
    },
    /// A `register def` value read by `registered(T)` / `registered_names(T)` /
    /// `invert`.
    Registered {
        global: String,
        ty_key: String,
        origin: String,
        in_tactic: bool,
    },
    /// An implicit language-feature or built-in-tactic module dependency
    /// (e.g. mutual `decreases` requiring `pair`/`int`/`omega`, or `by`
    /// requiring `tactic`).
    Feature {
        origin: String,
        detail: String,
        in_tactic: bool,
    },
    /// Re-exported by this module (`export import m;` or `export m::{…};`).
    Reexport {
        whole: bool,
        listed: Vec<String>,
    },
    /// Transitively reaches another module whose semantic contributions were
    /// used by this module.
    Transitive {
        target: String,
        via_reasons: Vec<String>,
    },
}

/// Semantic contribution summary for one direct `import` / `export` statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportEntryExplanation {
    /// Canonical module name (e.g. `"nat"`, `"regex/dfa"`).
    pub module: String,
    /// Written module path as spelled in the source (e.g. `"nat"`, `"regex::dfa"`).
    pub written: String,
    /// Optional explicit `as` alias.
    pub alias: Option<String>,
    /// True for `import m for tactics;`.
    pub tactic_only: bool,
    /// True for `export import m;` or `export m::{…};`.
    pub reexport: bool,
    /// True when removing this import would change the module's elaboration.
    pub required: bool,
    /// Byte span of the import statement in source.
    pub span: Span,
    /// Selected names in `import m::{…}` that were used, in written order.
    pub used_listed: Vec<String>,
    /// Selected names in `import m::{…}` that were not used, in written order.
    pub unused_listed: Vec<String>,
    /// Registry kinds suppressed by an explicit `hiding …` clause on this
    /// import (e.g. `"instances"`, `"instances::Monoid"`, `"designations"`,
    /// `"evidence"`).
    pub hidden_registries: Vec<String>,
    /// Deterministic, deduplicated semantic reasons this import is needed.
    pub reasons: Vec<ImportUseReason>,
}

/// Forward reading of a module's import-contribution table (the inverse of
/// [`Lint::UnusedImport`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportExplanation {
    /// Canonical module name.
    pub module: String,
    /// Direct import/export statements, in source order.
    pub imports: Vec<ImportEntryExplanation>,
}

impl Elaborator {
    /// Whether the current resolution scope is a `for tactics` overlay of the
    /// current module.
    pub(crate) fn is_in_tactic_import_scope(&self) -> bool {
        let scopes = self.scope.resolution_scopes.borrow();
        let Some(top) = scopes.last() else {
            return false;
        };
        top.module == self.names.module()
            && top.tactics.is_empty()
            && !self.names.scope().tactics.is_empty()
    }

    pub(crate) fn record_import_instance(&self, global: &str, class_key: &str) {
        let Some((origin, _)) = split_qual(global) else {
            return;
        };
        if origin == self.names.module() || origin == PRELUDE_MODULE {
            return;
        }
        let in_tactic = self.is_in_tactic_import_scope();
        self.pass
            .import_usage
            .borrow_mut()
            .record_instance(origin, global, class_key, in_tactic);
    }

    pub(crate) fn record_import_evidence(&self, global: &str, relation: &str) {
        let Some((origin, _)) = split_qual(global) else {
            return;
        };
        if origin == self.names.module() || origin == PRELUDE_MODULE {
            return;
        }
        let in_tactic = self.is_in_tactic_import_scope();
        self.pass
            .import_usage
            .borrow_mut()
            .record_evidence(origin, global, relation, in_tactic);
    }

    pub(crate) fn record_import_designation(
        &self,
        owner: Option<&str>,
        symbol: &str,
        carrier: &str,
        op: &str,
    ) {
        let in_tactic = self.is_in_tactic_import_scope();
        let op_mod = split_qual(op).map(|(m, _)| m);
        let origin = owner.or(op_mod).or_else(|| split_qual(carrier).map(|(m, _)| m));
        let mut usage = self.pass.import_usage.borrow_mut();
        if let Some(origin) = origin
            && origin != self.names.module()
            && origin != PRELUDE_MODULE
        {
            usage.record_designation(origin, symbol, carrier, op, in_tactic);
        }
        if let Some(op_mod) = op_mod
            && Some(op_mod) != origin
            && op_mod != self.names.module()
            && op_mod != PRELUDE_MODULE
        {
            usage.record_designation(op_mod, symbol, carrier, op, in_tactic);
        }
    }

    pub(crate) fn record_import_registered(&self, global: &str, ty_key: &str) {
        let Some((origin, _)) = split_qual(global) else {
            return;
        };
        if origin == self.names.module() || origin == PRELUDE_MODULE {
            return;
        }
        let in_tactic = self.is_in_tactic_import_scope();
        self.pass
            .import_usage
            .borrow_mut()
            .record_registered(origin, global, ty_key, in_tactic);
    }

    pub(crate) fn record_import_feature(&self, origin: &str, detail: &str) {
        if origin == self.names.module() || origin == PRELUDE_MODULE {
            return;
        }
        let in_tactic = self.is_in_tactic_import_scope();
        self.pass
            .import_usage
            .borrow_mut()
            .record_feature(origin, detail, in_tactic);
    }

    /// Record a successful name resolution in the active module's scope.
    pub(crate) fn record_import_name_resolution(
        &self,
        active_scope: &crate::names::Scope,
        written: &str,
        origin: &str,
        in_tactic: bool,
    ) {
        let current = self.names.module();
        let base = self.names.resolved_base(origin, written);
        let mut via: Option<&str> = None;
        let mut via_alias: Option<&str> = None;
        let mut listed: Option<(&str, &str)> = None;

        if let Some((qual, _)) = split_qual(written) {
            // Check multi-segment module prefix first (`pkg::sub::x`), then
            // single-segment qualifier / short leaf / explicit `as` alias.
            let bytes = written.as_bytes();
            let mut matched_mod = None;
            let mut i = 0;
            while i + 2 <= bytes.len() {
                if bytes[i] == b':' && bytes[i + 1] == b':' {
                    let prefix = &written[..i];
                    if let Some(canon) = crate::names::resolve_relative_prefix(current, prefix)
                        && active_scope.imports.iter().any(|imp| imp.module == canon)
                        && self.names.declares(&canon, &written[i + 2..])
                    {
                        matched_mod = Some(canon);
                    }
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if let Some(canon) = matched_mod {
                let is_direct_alias = active_scope
                    .imports
                    .iter()
                    .find(|imp| imp.module == canon)
                    .is_some_and(|imp| imp.short_qualifier() == qual && imp.module != qual);
                let mut usage = self.pass.import_usage.borrow_mut();
                usage.record_name(
                    origin,
                    Some(canon.as_str()),
                    base,
                    written,
                    None,
                    is_direct_alias.then_some(canon.as_str()),
                    in_tactic,
                );
                return;
            }
            // Check short qualifier / explicit `as` alias (`dfa::Dfa`, `rdfa::Dfa`).
            for imp in &active_scope.imports {
                if imp.short_qualifier() == qual && self.names.declares(&imp.module, &written[qual.len() + 2..]) {
                    via = Some(imp.module.as_str());
                    via_alias = Some(imp.module.as_str());
                    break;
                }
            }
            // Type-qualified constructor or member (`Option::None`, `List::map`):
            // check whether `qual` was exposed bare or listed by a direct import.
            if via.is_none() {
                for imp in &active_scope.imports {
                    if imp.listed.iter().any(|l| l == written)
                        && self.names.origin(&imp.module, written) == Some(origin)
                    {
                        via = Some(imp.module.as_str());
                        listed = Some((imp.module.as_str(), written));
                        break;
                    }
                }
            }
            if via.is_none() {
                for imp in &active_scope.imports {
                    if imp.listed.iter().any(|l| l == qual)
                        && self.names.origin(&imp.module, qual) == Some(origin)
                    {
                        via = Some(imp.module.as_str());
                        listed = Some((imp.module.as_str(), qual));
                        break;
                    }
                }
            }
            if via.is_none() && !active_scope.imports.is_empty() {
                // Direct import exposing `written` (a member `T::m`) or `qual` (a type `T`).
                let member = self.names.exposes_from(written, origin);
                // Preserve short-circuiting for the name-lookup record.
                let ty = std::cell::LazyCell::new(|| self.names.exposes_from(qual, origin));
                let mut found: Option<&str> = None;
                let mut multiple = false;
                for imp in &active_scope.imports {
                    if member(&imp.module) || ty(&imp.module) {
                        if found.is_some() {
                            multiple = true;
                            break;
                        }
                        found = Some(imp.module.as_str());
                    }
                }
                if !multiple {
                    via = found;
                }
            }
        } else {
            // Bare name resolution.
            for imp in &active_scope.imports {
                if imp.listed.iter().any(|l| l == written)
                    && self.names.origin(&imp.module, written) == Some(origin)
                {
                    via = Some(imp.module.as_str());
                    listed = Some((imp.module.as_str(), written));
                    break;
                }
            }
            if via.is_none() {
                // Prefer direct import matching `origin` itself; otherwise any
                // direct facade exposing `written` with `origin`.
                if active_scope.imports.iter().any(|imp| imp.module == origin) {
                    via = Some(origin);
                } else if !active_scope.imports.is_empty() {
                    let exposes = self.names.exposes_from(written, origin);
                    via = active_scope.imports.iter()
                        .find(|imp| exposes(&imp.module))
                        .map(|imp| imp.module.as_str());
                }
            }
        }

        if origin == current && via.is_none() {
            return;
        }
        if origin == PRELUDE_MODULE && via.is_none() {
            return;
        }
        self.pass.import_usage.borrow_mut().record_name(
            origin,
            via,
            base,
            written,
            listed,
            via_alias,
            in_tactic,
        );
    }

    /// Record a direct key lookup (e.g. tactic `Lookup` / `Resolve`, or
    /// `rule_citation` / `is_registered`) against `module`.
    pub(crate) fn record_import_reached_name(&self, module: &str, base: &str, written: &str) {
        if module == self.names.module() || module == PRELUDE_MODULE {
            return;
        }
        let in_tactic = self.is_in_tactic_import_scope();
        self.pass.import_usage.borrow_mut().record_name(
            module,
            None,
            base,
            written,
            None,
            None,
            in_tactic,
        );
    }
}

/// Run the module-finalization unused-import lint pass on a successfully
/// checked module and push any [`Lint::UnusedImport`] warnings onto
/// `elab.pass.warnings`.
pub(crate) fn finalize_module_imports(elab: &Elaborator, module: &str, src: &str) {
    // If slices were replayed from a previous delta, those replayed items did
    // not execute elaboration hooks, so we must not emit false positives.
    if let Some(plan) = &elab.pass.slice_plan
        && plan.report.replayed > 0
    {
        return;
    }
    let (_, warnings) = analyze_module_imports(elab, module, src);
    if warnings.is_empty() {
        return;
    }
    let mut out = elab.pass.warnings.borrow_mut();
    for w in warnings {
        if !out.iter().any(|e| e.lint == w.lint && e.span == w.span) {
            out.push(w);
        }
    }
}

/// Read the module's import-contribution table forwards without emitting any
/// warnings.
pub(crate) fn explain_module_imports(elab: &Elaborator, module: &str, src: &str) -> ImportExplanation {
    analyze_module_imports(elab, module, src).0
}

/// Compute [`Lint::UnusedImport`] warnings for `module` from the currently
/// active `elab.pass.import_usage` table without mutating `elab.pass.warnings`.
pub(crate) fn unused_import_warnings(elab: &Elaborator, module: &str, src: &str) -> Vec<Warning> {
    analyze_module_imports(elab, module, src).1
}

struct WrittenImport {
    target: String,
    item: ImportItem,
}

#[derive(Default)]
struct TransitiveNeed {
    needed_ordinary: bool,
    needed_tactic: bool,
    summaries: BTreeSet<String>,
}

/// Whether `spell` is canonically module-qualified by `origin` (e.g.
/// `pair::Pair` for `"pair"`, or `regex::dfa::Dfa` for `"regex/dfa"`), so
/// `common_reaches` resolves it identically without any direct `import origin;`.
fn is_canonical_module_qualified(origin: &str, spell: &str) -> bool {
    let surf = surface_module_name(origin);
    spell
        .strip_prefix(&surf)
        .is_some_and(|rest| rest.starts_with("::"))
        || spell
            .strip_prefix(origin)
            .is_some_and(|rest| rest.starts_with("::"))
}

fn transitive_closure(elab: &Elaborator, root: &str) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![root.to_string()];
    seen.insert(root.to_string());
    while let Some(m) = stack.pop() {
        let Some(scope) = elab.names.module_scope(&m) else {
            continue;
        };
        for imp in &scope.imports {
            if seen.insert(imp.module.clone()) {
                stack.push(imp.module.clone());
            }
        }
    }
    seen
}

fn analyze_module_imports(
    elab: &Elaborator,
    module: &str,
    src: &str,
) -> (ImportExplanation, Vec<Warning>) {
    let current = canonical_module_name(module);
    let parsed_imports = leading_imports(src);
    if parsed_imports.is_empty() {
        return (
            ImportExplanation {
                module: current,
                imports: Vec::new(),
            },
            Vec::new(),
        );
    }

    let mut written: Vec<WrittenImport> = Vec::with_capacity(parsed_imports.len());
    for item in parsed_imports {
        let Ok(target) = resolve_relative_module_name(&current, &item.module) else {
            continue;
        };
        written.push(WrittenImport { target, item });
    }

    let mut direct_ordinary: BTreeSet<String> = BTreeSet::new();
    let mut direct_tactic: BTreeSet<String> = BTreeSet::new();
    let mut ordinary_import_targets: BTreeSet<String> = BTreeSet::new();
    for w in &written {
        if w.item.tactic {
            direct_tactic.insert(w.target.clone());
        } else {
            direct_ordinary.insert(w.target.clone());
            if !w.item.reexport {
                ordinary_import_targets.insert(w.target.clone());
            }
        }
    }

    // Compute transitive import closure of every direct import (ordinary and tactic).
    let mut closures: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for m in direct_ordinary.iter().chain(direct_tactic.iter()) {
        closures
            .entry(m.clone())
            .or_insert_with(|| transitive_closure(elab, m));
    }

    // Common prelude closure (when implicitly imported by this module).
    let common_closure = if current != COMMON_MODULE
        && elab.names.scope().imports_module(COMMON_MODULE)
    {
        transitive_closure(elab, COMMON_MODULE)
    } else {
        BTreeSet::new()
    };

    // Per-direct-module semantic reasons (keyed by (module, is_tactic_import)).
    let mut direct_reasons: BTreeMap<(String, bool), BTreeSet<ImportUseReason>> = BTreeMap::new();
    // Per-direct-module used listed names (`import m::{a, b}`).
    let mut used_listed_by_mod: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // Transitive modules (not directly imported) that supplied semantic services.
    let mut transitive_needs: BTreeMap<String, TransitiveNeed> = BTreeMap::new();

    // Pre-index written listed imports so we can recognize uses of a listed
    // symbol even when reached via constructor/member or qualified spelling.
    let mut written_listed: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for w in &written {
        if !w.item.reexport && !w.item.tactic && !w.item.listed.is_empty() {
            let list = written_listed.entry(w.target.clone()).or_default();
            for (name, _) in &w.item.listed {
                if !list.contains(name) {
                    list.push(name.clone());
                }
            }
        }
    }

    let add_transitive = |needs: &mut BTreeMap<String, TransitiveNeed>,
                          origin: &str,
                          in_tactic: bool,
                          summary: String| {
        if origin == current || origin == PRELUDE_MODULE {
            return;
        }
        let entry = needs.entry(origin.to_string()).or_default();
        if in_tactic {
            entry.needed_tactic = true;
        } else {
            entry.needed_ordinary = true;
        }
        entry.summaries.insert(summary);
    };

    let usage = elab.pass.import_usage.borrow();
    for (_, event) in &usage.events {
        match event {
            UsageEvent::Name {
                origin,
                via,
                name,
                written: spell,
                listed,
                via_alias,
                in_tactic,
            } => {
                // When `origin` is already in `common`'s closure, a canonically
                // module-qualified reference (`pair::Pair`, `nat::Nat::Lt`, …)
                // resolves via `common_reaches` without a direct `import origin;`,
                // unless it depended on a listed selection, an alias/short-leaf
                // qualifier, or a separate facade module.
                if common_closure.contains(origin)
                    && via_alias.is_none()
                    && listed.is_none()
                    && via.as_deref().is_none_or(|v| v == origin.as_str())
                    && is_canonical_module_qualified(origin, spell)
                {
                    continue;
                }
                if let Some((dm, listed_name)) = listed {
                    used_listed_by_mod
                        .entry(dm.clone())
                        .or_default()
                        .insert(listed_name.clone());
                }
                // Also mark any listed name on a direct import whose origin
                // matches this resolved symbol (covers bare, qualified, type
                // prefix of `T::C` / `T::m`).
                let qual_head = split_qual(spell).map(|(q, _)| q);
                for (dm, list) in &written_listed {
                    for l in list {
                        let matches_name = l == name
                            || l == spell
                            || qual_head.is_some_and(|q| q == l);
                        if matches_name
                            && elab.names.origin(dm, l).is_some_and(|o| o == origin)
                        {
                            used_listed_by_mod
                                .entry(dm.clone())
                                .or_default()
                                .insert(l.clone());
                        }
                    }
                }

                let reason = ImportUseReason::Name {
                    name: name.clone(),
                    written: spell.clone(),
                    origin: via
                        .as_deref()
                        .filter(|v| *v != origin.as_str())
                        .map(|_| origin.clone()),
                    in_tactic: *in_tactic,
                };

                // Attribute to direct import when directly reached.
                let mut attributed_direct = false;
                if let Some(dm) = via_alias.as_deref().or(via.as_deref()) {
                    if *in_tactic && direct_tactic.contains(dm) {
                        direct_reasons
                            .entry((dm.to_string(), true))
                            .or_default()
                            .insert(reason.clone());
                        attributed_direct = true;
                    } else if direct_ordinary.contains(dm) {
                        direct_reasons
                            .entry((dm.to_string(), false))
                            .or_default()
                            .insert(reason.clone());
                        attributed_direct = true;
                    }
                }
                if !attributed_direct {
                    if *in_tactic && direct_tactic.contains(origin) {
                        direct_reasons
                            .entry((origin.clone(), true))
                            .or_default()
                            .insert(reason);
                    } else if direct_ordinary.contains(origin) {
                        direct_reasons
                            .entry((origin.clone(), false))
                            .or_default()
                            .insert(reason);
                    } else {
                        add_transitive(
                            &mut transitive_needs,
                            origin,
                            *in_tactic,
                            format!("name `{}`", display_key(&format!("{origin}::{name}"))),
                        );
                    }
                }
            }
            UsageEvent::Instance {
                origin,
                global,
                class_key,
                in_tactic,
            } => {
                let reason = ImportUseReason::Instance {
                    global: global.clone(),
                    class_key: class_key.clone(),
                    origin: origin.clone(),
                    in_tactic: *in_tactic,
                };
                if *in_tactic && direct_tactic.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), true))
                        .or_default()
                        .insert(reason);
                } else if direct_ordinary.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), false))
                        .or_default()
                        .insert(reason);
                } else {
                    add_transitive(
                        &mut transitive_needs,
                        origin,
                        *in_tactic,
                        format!(
                            "instance `{}` for `{}`",
                            display_key(global),
                            display_key(class_key)
                        ),
                    );
                }
            }
            UsageEvent::Evidence {
                origin,
                global,
                relation,
                in_tactic,
            } => {
                let reason = ImportUseReason::Evidence {
                    global: global.clone(),
                    relation: relation.clone(),
                    origin: origin.clone(),
                    in_tactic: *in_tactic,
                };
                if *in_tactic && direct_tactic.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), true))
                        .or_default()
                        .insert(reason);
                } else if direct_ordinary.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), false))
                        .or_default()
                        .insert(reason);
                } else {
                    add_transitive(
                        &mut transitive_needs,
                        origin,
                        *in_tactic,
                        format!(
                            "evidence theorem `{}` for `{}`",
                            display_key(global),
                            display_key(relation)
                        ),
                    );
                }
            }
            UsageEvent::Designation {
                origin,
                symbol,
                carrier,
                op,
                in_tactic,
            } => {
                let reason = ImportUseReason::Designation {
                    symbol: symbol.clone(),
                    carrier: carrier.clone(),
                    op: op.clone(),
                    origin: origin.clone(),
                    in_tactic: *in_tactic,
                };
                if *in_tactic && direct_tactic.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), true))
                        .or_default()
                        .insert(reason);
                } else if direct_ordinary.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), false))
                        .or_default()
                        .insert(reason);
                } else {
                    add_transitive(
                        &mut transitive_needs,
                        origin,
                        *in_tactic,
                        format!(
                            "designation `{symbol}` at `{}` (`{}`)",
                            display_key(carrier),
                            display_key(op)
                        ),
                    );
                }
            }
            UsageEvent::Registered {
                origin,
                global,
                ty_key,
                in_tactic,
            } => {
                let reason = ImportUseReason::Registered {
                    global: global.clone(),
                    ty_key: ty_key.clone(),
                    origin: origin.clone(),
                    in_tactic: *in_tactic,
                };
                if *in_tactic && direct_tactic.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), true))
                        .or_default()
                        .insert(reason);
                } else if direct_ordinary.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), false))
                        .or_default()
                        .insert(reason);
                } else {
                    add_transitive(
                        &mut transitive_needs,
                        origin,
                        *in_tactic,
                        format!(
                            "registered `{}` for `{}`",
                            display_key(global),
                            display_key(ty_key)
                        ),
                    );
                }
            }
            UsageEvent::Feature {
                origin,
                detail,
                in_tactic,
            } => {
                // When `origin` is already in `common`'s closure, the feature
                // reaches its qualified symbols via `common_reaches` without a
                // direct `import origin;`.
                if common_closure.contains(origin) {
                    continue;
                }
                let reason = ImportUseReason::Feature {
                    origin: origin.clone(),
                    detail: detail.clone(),
                    in_tactic: *in_tactic,
                };
                if *in_tactic && direct_tactic.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), true))
                        .or_default()
                        .insert(reason);
                } else if direct_ordinary.contains(origin) {
                    direct_reasons
                        .entry((origin.clone(), false))
                        .or_default()
                        .insert(reason);
                } else {
                    add_transitive(
                        &mut transitive_needs,
                        origin,
                        *in_tactic,
                        detail.clone(),
                    );
                }
            }
        }
    }
    drop(usage);

    // Seed the required sets with re-exports and all directly-used imports.
    let mut required_ordinary: BTreeSet<String> = BTreeSet::new();
    let mut required_tactic: BTreeSet<String> = BTreeSet::new();
    for w in &written {
        if w.item.reexport {
            required_ordinary.insert(w.target.clone());
        } else if current == crate::COMMON_MODULE && !w.item.tactic {
            // `common` intentionally imports modules (e.g. `ordered_field`)
            // solely to place them in the implicit prelude closure
            // (`names::common_reaches`) without exporting their bare names.
            direct_reasons
                .entry((w.target.clone(), false))
                .or_default()
                .insert(ImportUseReason::Feature {
                    origin: w.target.clone(),
                    detail: "populates the implicit `common` prelude closure".into(),
                    in_tactic: false,
                });
            required_ordinary.insert(w.target.clone());
        } else if w.item.hidden_registries.any() {
            // An explicit `hiding` clause actively suppresses ambient
            // registries from this module (even in diamonds), so removing the
            // import would change elaboration.
            let labels = hidden_registry_labels(&w.item.hidden_registries);
            let detail = format!("hides ambient {}", labels.join(", "));
            direct_reasons
                .entry((w.target.clone(), false))
                .or_default()
                .insert(ImportUseReason::Feature {
                    origin: w.target.clone(),
                    detail,
                    in_tactic: false,
                });
            required_ordinary.insert(w.target.clone());
        } else if w.item.tactic {
            if direct_reasons
                .get(&(w.target.clone(), true))
                .is_some_and(|r| !r.is_empty())
            {
                required_tactic.insert(w.target.clone());
            }
        } else if direct_reasons
            .get(&(w.target.clone(), false))
            .is_some_and(|r| !r.is_empty())
        {
            required_ordinary.insert(w.target.clone());
        }
    }

    // Cover every transitive need so removing all non-required imports leaves
    // every transitively-used origin module still reachable.
    for (target_mod, need) in &transitive_needs {
        let summaries: Vec<String> = need.summaries.iter().cloned().collect();
        let reason = ImportUseReason::Transitive {
            target: target_mod.clone(),
            via_reasons: summaries,
        };
        if need.needed_ordinary {
            if common_closure.contains(target_mod) {
                // Already implicitly reachable through `common`. Still annotate
                // any already-required direct import that also reaches it.
                for d in &required_ordinary {
                    if closures.get(d).is_some_and(|c| c.contains(target_mod)) {
                        direct_reasons
                            .entry((d.clone(), false))
                            .or_default()
                            .insert(reason.clone());
                    }
                }
            } else {
                let covering_req: Vec<String> = required_ordinary
                    .iter()
                    .filter(|d| closures.get(*d).is_some_and(|c| c.contains(target_mod)))
                    .cloned()
                    .collect();
                if !covering_req.is_empty() {
                    for d in covering_req {
                        direct_reasons
                            .entry((d, false))
                            .or_default()
                            .insert(reason.clone());
                    }
                } else {
                    // No already-required import reaches `target_mod`: mark
                    // every direct ordinary import that reaches it as required
                    // (simultaneous-deletion safety on diamonds).
                    let providers: Vec<String> = direct_ordinary
                        .iter()
                        .filter(|d| closures.get(*d).is_some_and(|c| c.contains(target_mod)))
                        .cloned()
                        .collect();
                    for d in providers {
                        required_ordinary.insert(d.clone());
                        direct_reasons
                            .entry((d, false))
                            .or_default()
                            .insert(reason.clone());
                    }
                }
            }
        }
        if need.needed_tactic && !need.needed_ordinary {
            if common_closure.contains(target_mod) {
                continue;
            }
            let covered_ord: Vec<String> = required_ordinary
                .iter()
                .filter(|d| closures.get(*d).is_some_and(|c| c.contains(target_mod)))
                .cloned()
                .collect();
            let covered_tac: Vec<String> = required_tactic
                .iter()
                .filter(|t| closures.get(*t).is_some_and(|c| c.contains(target_mod)))
                .cloned()
                .collect();
            if !covered_ord.is_empty() || !covered_tac.is_empty() {
                for d in covered_ord {
                    direct_reasons
                        .entry((d, false))
                        .or_default()
                        .insert(reason.clone());
                }
                for t in covered_tac {
                    direct_reasons
                        .entry((t, true))
                        .or_default()
                        .insert(reason.clone());
                }
            } else {
                let tac_providers: Vec<String> = direct_tactic
                    .iter()
                    .filter(|t| closures.get(*t).is_some_and(|c| c.contains(target_mod)))
                    .cloned()
                    .collect();
                if !tac_providers.is_empty() {
                    for t in tac_providers {
                        required_tactic.insert(t.clone());
                        direct_reasons
                            .entry((t, true))
                            .or_default()
                            .insert(reason.clone());
                    }
                } else {
                    let ord_providers: Vec<String> = direct_ordinary
                        .iter()
                        .filter(|d| closures.get(*d).is_some_and(|c| c.contains(target_mod)))
                        .cloned()
                        .collect();
                    for d in ord_providers {
                        required_ordinary.insert(d.clone());
                        direct_reasons
                            .entry((d, false))
                            .or_default()
                            .insert(reason.clone());
                    }
                }
            }
        }
    }

    // Build deterministic entries and warnings in source order.
    let mut entries = Vec::with_capacity(written.len());
    let mut warnings = Vec::new();

    for w in &written {
        let imp = &w.item;
        if imp.reexport {
            let mut reasons = BTreeSet::new();
            reasons.insert(ImportUseReason::Reexport {
                whole: imp.whole,
                listed: imp.listed.iter().map(|(n, _)| n.clone()).collect(),
            });
            // If there is no separate non-reexport `import m;`, also show any
            // direct reasons for `m` on this `export` entry.
            if !ordinary_import_targets.contains(&w.target)
                && let Some(extra) = direct_reasons.get(&(w.target.clone(), false))
            {
                reasons.extend(extra.iter().cloned());
            }
            entries.push(ImportEntryExplanation {
                module: w.target.clone(),
                written: imp.module.clone(),
                alias: imp.alias.as_ref().map(|(a, _)| a.clone()),
                tactic_only: false,
                reexport: true,
                required: true,
                span: imp.span,
                used_listed: imp.listed.iter().map(|(n, _)| n.clone()).collect(),
                unused_listed: Vec::new(),
                hidden_registries: hidden_registry_labels(&imp.hidden_registries),
                reasons: reasons.into_iter().collect(),
            });
            continue;
        }

        let key = (w.target.clone(), imp.tactic);
        let reasons: Vec<ImportUseReason> = direct_reasons
            .get(&key)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        let required = if imp.tactic {
            required_tactic.contains(&w.target)
        } else {
            !reasons.is_empty()
        };

        let used_set = used_listed_by_mod.get(&w.target);
        let mut used_listed = Vec::new();
        let mut unused_listed = Vec::new();
        let mut unused_indices = Vec::new();
        for (idx, (name, _)) in imp.listed.iter().enumerate() {
            if used_set.is_some_and(|s| s.contains(name)) {
                used_listed.push(name.clone());
            } else {
                unused_listed.push(name.clone());
                unused_indices.push(idx);
            }
        }

        if !required {
            let msg = if imp.tactic {
                format!("unused tactic import `{}`", imp.module)
            } else {
                format!("unused import `{}`", imp.module)
            };
            warnings.push(Warning {
                lint: Lint::UnusedImport,
                msg,
                span: imp.span,
                fix: delete_import_line_fix(src, imp.span),
            });
        } else if !unused_indices.is_empty() {
            if used_listed.is_empty() {
                // Module is still used (e.g. via instance/designation/other name),
                // but none of the listed names in `::{…}` were used.
                let sel_span = selection_list_span(src, imp);
                let fix = sel_span.and_then(|s| {
                    (!has_comment(src, s.start, s.end)).then_some(LintFix {
                        span: s,
                        replacement: String::new(),
                    })
                });
                let names = unused_listed.join(", ");
                warnings.push(Warning {
                    lint: Lint::UnusedImport,
                    msg: format!(
                        "unused import selection `::{{{names}}}` on `{}` (`{}` is still used)",
                        imp.module,
                        surface_module_name(&w.target),
                    ),
                    span: sel_span.unwrap_or(imp.span),
                    fix,
                });
            } else {
                // Some listed names are used and some are unused: emit one
                // warning per unused listed name with disjoint single-pass fixes.
                let first_kept = (0..imp.listed.len())
                    .find(|i| !unused_indices.contains(i))
                    .expect("used_listed is non-empty");
                for &i in &unused_indices {
                    let (ref name, name_span) = imp.listed[i];
                    let del_span = if i < first_kept {
                        Span {
                            start: name_span.start,
                            end: imp.listed[i + 1].1.start,
                        }
                    } else {
                        Span {
                            start: imp.listed[i - 1].1.end,
                            end: name_span.end,
                        }
                    };
                    let fix = (!has_comment(src, del_span.start, del_span.end)).then_some(
                        LintFix {
                            span: del_span,
                            replacement: String::new(),
                        },
                    );
                    warnings.push(Warning {
                        lint: Lint::UnusedImport,
                        msg: format!("unused imported name `{name}` from `{}`", imp.module),
                        span: name_span,
                        fix,
                    });
                }
            }
        }

        entries.push(ImportEntryExplanation {
            module: w.target.clone(),
            written: imp.module.clone(),
            alias: imp.alias.as_ref().map(|(a, _)| a.clone()),
            tactic_only: imp.tactic,
            reexport: false,
            required,
            span: imp.span,
            used_listed,
            unused_listed,
            hidden_registries: hidden_registry_labels(&imp.hidden_registries),
            reasons,
        });
    }

    (
        ImportExplanation {
            module: current,
            imports: entries,
        },
        warnings,
    )
}

fn hidden_registry_labels(h: &heather_syntax::HiddenRegistries) -> Vec<String> {
    let mut out = Vec::new();
    if h.instances {
        out.push("instances".to_string());
    } else {
        for cls in &h.hidden_classes {
            out.push(format!("instances::{cls}"));
        }
    }
    if h.designations {
        out.push("designations".to_string());
    }
    if h.evidence {
        out.push("evidence".to_string());
    }
    out
}

fn has_comment(src: &str, start: usize, end: usize) -> bool {
    let Some(slice) = src.get(start..end) else {
        return true;
    };
    slice.contains("//") || slice.contains("/*")
}

/// Span covering the `::{…}` portion of `import m::{…};` (just before `;`).
fn selection_list_span(src: &str, imp: &ImportItem) -> Option<Span> {
    let after_head = imp
        .alias
        .as_ref()
        .map_or(imp.module_span.end, |(_, s)| s.end);
    let tail = src.get(after_head..imp.span.end)?;
    let semi = tail.rfind(';')?;
    let start = after_head;
    let end = after_head + semi;
    (start < end).then_some(Span { start, end })
}

/// Mechanical fix deleting a whole unused `import …;` statement (and its
/// line break when alone on its line with no trailing comment).
fn delete_import_line_fix(src: &str, span: Span) -> Option<LintFix> {
    if span.start > span.end || span.end > src.len() {
        return None;
    }
    if has_comment(src, span.start, span.end) {
        return None;
    }
    let line_start = src[..span.start].rfind('\n').map_or(0, |nl| nl + 1);
    let leading_blank = src[line_start..span.start]
        .bytes()
        .all(|b| b == b' ' || b == b'\t');
    let line_end_rel = src[span.end..].find('\n');
    let (after_end, has_nl) = match line_end_rel {
        Some(rel) => (span.end + rel, true),
        None => (src.len(), false),
    };
    let trailing_blank = src[span.end..after_end]
        .bytes()
        .all(|b| b == b' ' || b == b'\t');
    let del_span = if leading_blank && trailing_blank {
        Span {
            start: line_start,
            end: if has_nl { after_end + 1 } else { after_end },
        }
    } else {
        span
    };
    Some(LintFix {
        span: del_span,
        replacement: String::new(),
    })
}
