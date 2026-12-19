//! Static symbol tables, monotone visibility fixpoint, and syntactic registry
//! head index for cross-file order-independent elaboration
//! (`docs/language/package-order-independence-design.md` §3, §5, §9 Stage 1a).
//!
//! All data here is built purely from parsed `heather_syntax::File` ASTs
//! without running any elaboration:
//!
//! 1. **Static symbols per module** (`SymbolEntry`), plus lazy expansion hooks
//!    for `Item::Prefixed` / `Item::PrefixedRecord` (keyed by stem prefix) and
//!    `Item::Generate` (per-file fallback hook).
//! 2. **Monotone visibility fixpoint** (`DemandIndex::build`): resolves
//!    `export M::{…}` and `export import M;` across arbitrary cyclic import
//!    graphs by propagating canonical origin sets monotonically to a least
//!    fixpoint, preserving Heather's non-shadowing and glob-clash semantics
//!    (`docs/language/modules-design.md` §3.9, §4).
//! 3. **Syntactic registry head index** (`RegistryHeadIndex`): indexes all
//!    `DeltaEvent`-producing items (`class`, `instance`, `designation`,
//!    `evidence theorem`, `register def`, `datarepr`, `impl`, `csimp theorem`,
//!    `meta fn` slots) by syntactic head so resolution demands only matching
//!    candidates through the normal query stack.
//!
//! Determinism invariant (`crates/elab/src/lib.rs`): every collection iterated
//! here is a `BTreeMap`, `BTreeSet`, or canonically ordered `Vec`.

use std::collections::{BTreeMap, BTreeSet};

use heather_syntax::ast::{
    DeclKind, Expr, ExprKind, File, Item, OpFixity, Ty, TyKind,
};
use heather_syntax::{Span, Visibility};

use crate::diagnostics::ElabError;
use crate::names::{
    canonical_module_name, module_leaf, package_of, pkg_module_msg,
    resolve_relative_module_name, surface_module_name, vis_allows,
};
use crate::{COMMON_MODULE, PRELUDE_MODULE, R};

/// Canonical reference to one top-level AST item in a multi-file closure.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ItemId {
    pub module_idx: usize,
    pub item_idx: usize,
}

/// What syntactic item introduced a symbol.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SymbolKind {
    Fn,
    Theorem,
    Axiom,
    Inductive,
    Ctor,
    Class,
    Datarepr,
    Prefixed,
    PrefixedRecord,
}

/// Canonical origin of one declared symbol.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SymbolOrigin {
    pub origin_module: String,
    pub item: ItemId,
    pub kind: SymbolKind,
}

/// One symbol visible in a module's exported or local table.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SymbolEntry {
    pub name: String,
    pub origin: SymbolOrigin,
    pub vis: Visibility,
}

/// Syntactic head key for ambient registry indexing (§5).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum HeadKey {
    /// Concrete syntactic type/predicate/function leaf name (e.g. `"Nat"`,
    /// `"SInt"`, `"Result"`, `"FrameRule"`, `"rev"`).
    Named(String),
    /// Type parameter, computed expression, or unknown head: matched by every
    /// query for that registry bucket.
    Wildcard,
}

/// One parsed import/re-export edge resolved to canonical module names.
#[derive(Clone, Debug)]
pub struct ResolvedImport {
    pub target: usize,
    pub target_name: String,
    pub reexport: bool,
    pub whole: bool,
    pub tactic: bool,
    pub hide_instances: bool,
    pub hide_designations: bool,
    pub hide_evidence: bool,
    pub alias: Option<String>,
    pub listed: Vec<(String, Span)>,
    pub module_span: Span,
    pub span: Span,
}

/// Outcome of resolving a symbol name before elaboration.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LookupOutcome {
    /// Uniquely resolved to one canonical origin.
    Found(SymbolEntry),
    /// Resolved to two or more distinct canonical origins (ambiguity error).
    Ambiguous(Vec<SymbolEntry>),
    /// Name matches a `Prefixed` / `PrefixedRecord` stem prefix (`f::…`) whose
    /// generator has not yet expanded companions.
    NeedsPrefixed(Vec<ItemId>),
    /// Name was not found statically, and these visible modules still have
    /// unexpanded `Item::Generate` items that may define it.
    NeedsGenerators(Vec<usize>),
    /// Definitely absent from all visible modules.
    NotFound,
}

/// Per-module static tables, resolved imports, and converged export map.
#[derive(Clone, Debug)]
pub struct ModuleIndex {
    pub idx: usize,
    pub name: String,
    pub pkg_private: bool,
    /// Declarations directly written in this module (`name -> SymbolEntry`).
    pub local: BTreeMap<String, SymbolEntry>,
    /// Converged public/internal symbols exported by this module (local
    /// declarations + explicit `export M::{…}` + non-clashing `export import M;`).
    pub exported: BTreeMap<String, SymbolEntry>,
    /// All resolved `import` / `export` items written in this file.
    pub imports: Vec<ResolvedImport>,
    /// Only the injected prelude opens bare names. Other implicit edges come
    /// from qualified paths and must stay qualified.
    pub implicit_common: Option<usize>,
    /// Explicit induction requests and measured calls selected by tactics.
    pub(crate) induction_heads: BTreeSet<String>,
    /// Standing disambiguations (`import M::{x}`) in this file:
    /// `name -> (target_module_idx, span)`.
    pub listed_disambigs: BTreeMap<String, (usize, Span)>,
    /// Local short qualifier (leaf segment or `as` alias) -> target module index.
    pub short_qualifiers: BTreeMap<String, usize>,
    /// Short qualifiers (leaf segment) for `import … for tactics;` targets.
    pub tactic_short_qualifiers: BTreeMap<String, usize>,
    /// Short qualifiers / aliases bound to already-committed external modules
    /// (outside this SCC), so they are not misread as in-SCC module names.
    pub external_qualifiers: BTreeSet<String>,
    /// Names explicitly listed (`import ext::{name}`) from external modules
    /// outside this SCC, so standing disambiguation yields to `self.names`.
    pub external_listed: BTreeSet<String>,
    /// `Prefixed` / `PrefixedRecord` items keyed by their primary stem (for
    /// companion lookups `stem::…`).
    pub prefix_hooks: BTreeMap<String, Vec<ItemId>>,
    /// Unexpanded `Item::Generate` items in this module.
    pub generators: Vec<ItemId>,
    /// Base suffixes of type-owned members (`T::m` -> `"m"`) declared in this
    /// module, so `member_head`'s negative guard does not skip unelaborated
    /// forward-declared methods.
    pub member_bases: BTreeSet<String>,
    /// Modules transitively reachable via ordinary (non-tactic) imports,
    /// including `self.idx`.
    pub ordinary_closure: BTreeSet<usize>,
    /// Modules reachable via `import … for tactics;` (and their ordinary
    /// closures).
    pub tactic_closure: BTreeSet<usize>,
    /// Modules whose ambient instances are visible in this module (respecting
    /// `import M hiding instances;`).
    pub instance_closure: BTreeSet<usize>,
    /// Tactic-scope modules whose ambient instances are visible.
    pub tactic_instance_closure: BTreeSet<usize>,
    /// Modules whose ambient designations are visible in this module (respecting
    /// `import M hiding designations;`).
    pub designation_closure: BTreeSet<usize>,
    /// Tactic-scope modules whose ambient designations are visible.
    pub tactic_designation_closure: BTreeSet<usize>,
    /// Modules whose ambient `evidence theorem` rules are visible in this module
    /// (respecting `import M hiding evidence;`).
    pub evidence_closure: BTreeSet<usize>,
    /// Tactic-scope modules whose ambient `evidence theorem` rules are visible.
    pub tactic_evidence_closure: BTreeSet<usize>,
    /// Module-scoped `use instance` declarations in this module, in source order.
    pub use_instances: Vec<ItemId>,
}

/// Syntactic head index over all ambient registries in the closure (§5).
#[derive(Clone, Default, Debug)]
pub struct RegistryHeadIndex {
    /// `class C` by leaf name.
    pub classes: BTreeMap<String, Vec<ItemId>>,
    /// Direct superclass leaf names declared in `class Child extends Parent`.
    pub class_extends: BTreeMap<String, BTreeSet<String>>,
    /// Transitive subclass leaf names for each ancestor class leaf, built from
    /// `class_extends`. Used by `DemandContext::check_instances` so demanding
    /// `Parent<T>` can also demand `instance Child<T>` (which synthesizes
    /// `Parent<T>`), without polluting direct `instances` buckets or inverting
    /// in-progress parent instances.
    pub class_subclasses: BTreeMap<String, BTreeSet<String>>,
    /// Written targets for the ordered `ModuleIndex::use_instances` list.
    pub use_instance_targets: BTreeMap<ItemId, String>,
    /// Declared class leaf name of each `Item::Instance` item.
    pub instance_class: BTreeMap<ItemId, String>,
    /// `instance C<T, …>` by `(class_leaf, arg0_head_or_wildcard)`.
    pub instances: BTreeMap<(String, HeadKey), Vec<ItemId>>,
    /// Operation heads of indexed instances, in class parameter order.
    pub(crate) instance_indices: BTreeMap<ItemId, Vec<HeadKey>>,
    /// `designation [fixity] op at T := f` by `(fixity_key, symbol, carrier_head)`.
    pub designations: BTreeMap<(u8, String, HeadKey), Vec<ItemId>>,
    /// `evidence theorem` by conclusion predicate head.
    pub evidence: BTreeMap<HeadKey, Vec<ItemId>>,
    /// `register def x: T = e` by head of `T`.
    pub registered: BTreeMap<HeadKey, Vec<ItemId>>,
    /// `datarepr N for S` by head of `S`.
    pub datareprs: BTreeMap<HeadKey, Vec<ItemId>>,
    /// `impl op for repr` by `(op_leaf, repr_leaf)`.
    pub impls: BTreeMap<(String, String), Vec<ItemId>>,
    /// `csimp theorem` by LHS function/method head of the conclusion equality.
    pub cimps: BTreeMap<HeadKey, Vec<ItemId>>,
    /// `meta fn … for family.slot` by `(family, slot)`.
    pub meta_slots: BTreeMap<(String, String), Vec<ItemId>>,
    /// Declared visibility for non-public registry items (`priv`/`pkg`
    /// instances and designations). Absent entries are `Visibility::Public`.
    pub item_vis: BTreeMap<ItemId, Visibility>,
    /// Field names declared on any `record` or `class` in the closure, so
    /// `resolve_dot` does not skip record-field projection when the record
    /// type has not yet been materialized under demand-first replay.
    pub record_fields: BTreeSet<String>,
}

/// Complete Stage 1a static index over a (possibly cyclic) multi-file closure.
#[derive(Clone, Debug)]
pub struct DemandIndex {
    pub modules: Vec<ModuleIndex>,
    pub by_name: BTreeMap<String, usize>,
    pub registries: RegistryHeadIndex,
}

impl DemandIndex {
    pub(crate) fn induction_heads(file: &File) -> BTreeSet<String> {
        use crate::declarations::Declarations;
        let mut heads = BTreeSet::new();
        let mut names = BTreeSet::new();
        let mut methods = BTreeSet::new();
        for item in &file.items {
            let Item::Decl(decl) = item else { continue };
            let mut automatic = false;
            Declarations::walk_body(decl, |expr| {
                if let Some(head) = Declarations::explicit_induction(expr) {
                    heads.insert(head.to_string());
                }
                automatic |= Declarations::automatic_induction(expr);
            });
            if automatic {
                let (vars, dots, _) = Declarations::induction_statement(decl);
                names.extend(vars);
                methods.extend(dots);
            }
        }
        if names.is_empty() && methods.is_empty() {
            return heads;
        }
        // Only local measured functions need advance notice. Do not add
        // every name in a proof's statement to the module fingerprint.
        for item in &file.items {
            let f = match item {
                Item::Decl(d) => d,
                Item::Prefixed(p) => &p.decl,
                _ => continue,
            };
            if f.kind != DeclKind::Fn {
                continue;
            }
            if f.decreases.is_some() && (names.contains(&f.name) || methods.contains(crate::base_name(&f.name))) {
                heads.insert(f.name.clone());
            }
            // A lifted runner has no declaration until the loop is lowered.
            // Keep f::run and f::loop1_run (also nested), but not other
            // family members such as f::State in the same statement.
            let prefix = format!("{}::", f.name);
            let mut paths = names.range(prefix.clone()..).take_while(|n| n.starts_with(&prefix))
                .filter(|n| n.ends_with("::run") || n.ends_with("_run")).peekable();
            if paths.peek().is_some() && crate::loops::has_loop(f) {
                heads.extend(paths.cloned());
            }
        }
        heads
    }

    /// Build a single-file index for order-independent elaboration within one
    /// module whose imports have already been committed (`Stage 1b`).
    ///
    /// Unlike [`Self::build`], this does not require imported modules to be
    /// present in `files`: it indexes only `file`'s own declarations, hooks,
    /// and ambient registries so the demand driver can resolve forward
    /// references inside `file`.
    pub fn build_for_file(raw_name: &str, file: &File) -> Self {
        let mod_name = canonical_module_name(raw_name);
        let mut local: BTreeMap<String, SymbolEntry> = BTreeMap::new();
        let mut prefix_hooks: BTreeMap<String, Vec<ItemId>> = BTreeMap::new();
        let mut generators: Vec<ItemId> = Vec::new();
        let mut use_instances: Vec<ItemId> = Vec::new();
        let mut member_bases: BTreeSet<String> = BTreeSet::new();
        let mut registries = RegistryHeadIndex::default();
        let mut inductive_ctors: BTreeMap<ItemId, Vec<String>> = BTreeMap::new();

        for (item_idx, item) in file.items.iter().enumerate() {
            let id = ItemId { module_idx: 0, item_idx };
            index_item(
                &mod_name,
                id,
                item,
                &mut local,
                &mut prefix_hooks,
                &mut generators,
                &mut use_instances,
                &mut member_bases,
                &mut registries,
                &mut inductive_ctors,
            );
        }

        let exported = local.clone();
        finalize_class_subclasses(&mut registries);
        let mut ordinary_closure = BTreeSet::new();
        ordinary_closure.insert(0);
        let mut by_name = BTreeMap::new();
        by_name.insert(mod_name.clone(), 0);
        DemandIndex {
            modules: vec![ModuleIndex {
                idx: 0,
                name: mod_name,
                pkg_private: file.pkg_private,
                local,
                exported,
                imports: Vec::new(),
                implicit_common: None,
                induction_heads: Self::induction_heads(file),
                listed_disambigs: BTreeMap::new(),
                short_qualifiers: BTreeMap::new(),
                tactic_short_qualifiers: BTreeMap::new(),
                external_qualifiers: BTreeSet::new(),
                external_listed: BTreeSet::new(),
                prefix_hooks,
                generators,
                member_bases,
                ordinary_closure: ordinary_closure.clone(),
                tactic_closure: BTreeSet::new(),
                instance_closure: ordinary_closure.clone(),
                tactic_instance_closure: BTreeSet::new(),
                designation_closure: ordinary_closure.clone(),
                tactic_designation_closure: BTreeSet::new(),
                evidence_closure: ordinary_closure,
                tactic_evidence_closure: BTreeSet::new(),
                use_instances,
            }],
            by_name,
            registries,
        }
    }

    /// Build the static symbol tables, monotone visibility fixpoint, and
    /// syntactic registry head index for a parsed closure of `(canonical_name,
    /// &File)` pairs.
    ///
    /// `implicit_imports` optionally maps a module index to extra implicit
    /// imports (for example, `common` prelude injection or qualified-only
    /// written path modules). Pass `&[]` when all imports are explicit in the
    /// ASTs.
    pub fn build(
        files: &[(&str, &File)],
        implicit_imports: &[Vec<usize>],
    ) -> R<Self> {
        Self::build_with_external(files, implicit_imports, |_| false).map_err(|(_, e)| e)
    }

    /// Like [`Self::build`], except imports targeting modules outside `files`
    /// for which `has_external(canonical_name)` is `true` are accepted as
    /// already-committed external dependencies (used for cyclic multi-file SCCs
    /// whose upstream dependencies are already in `CommittedWorld`).
    /// On error, returns `(module_idx, err)` identifying the offending file.
    pub fn build_with_external(
        files: &[(&str, &File)],
        implicit_imports: &[Vec<usize>],
        has_external: impl Fn(&str) -> bool,
    ) -> Result<Self, (usize, ElabError)> {
        let n = files.len();
        let mut by_name: BTreeMap<String, usize> = BTreeMap::new();
        let mut canon_names: Vec<String> = Vec::with_capacity(n);
        for (i, (raw_name, _)) in files.iter().enumerate() {
            let name = canonical_module_name(raw_name);
            by_name.insert(name.clone(), i);
            canon_names.push(name);
        }

        let mut modules: Vec<ModuleIndex> = Vec::with_capacity(n);
        let mut registries = RegistryHeadIndex::default();
        let mut inductive_ctors: BTreeMap<ItemId, Vec<String>> = BTreeMap::new();

        // Phase 1: scan each file's static declarations, hooks, and registries.
        for (mod_idx, (_, file)) in files.iter().enumerate() {
            let mod_name = canon_names[mod_idx].clone();
            let mut local: BTreeMap<String, SymbolEntry> = BTreeMap::new();
            let mut prefix_hooks: BTreeMap<String, Vec<ItemId>> = BTreeMap::new();
            let mut generators: Vec<ItemId> = Vec::new();
            let mut use_instances: Vec<ItemId> = Vec::new();
            let mut member_bases: BTreeSet<String> = BTreeSet::new();

            for (item_idx, item) in file.items.iter().enumerate() {
                let id = ItemId { module_idx: mod_idx, item_idx };
                index_item(
                    &mod_name,
                    id,
                    item,
                    &mut local,
                    &mut prefix_hooks,
                    &mut generators,
                    &mut use_instances,
                    &mut member_bases,
                    &mut registries,
                    &mut inductive_ctors,
                );
            }

            modules.push(ModuleIndex {
                idx: mod_idx,
                name: mod_name,
                pkg_private: file.pkg_private,
                local,
                exported: BTreeMap::new(),
                imports: Vec::new(),
                implicit_common: None,
                induction_heads: Self::induction_heads(file),
                listed_disambigs: BTreeMap::new(),
                short_qualifiers: BTreeMap::new(),
                tactic_short_qualifiers: BTreeMap::new(),
                external_qualifiers: BTreeSet::new(),
                external_listed: BTreeSet::new(),
                prefix_hooks,
                generators,
                member_bases,
                ordinary_closure: BTreeSet::new(),
                tactic_closure: BTreeSet::new(),
                instance_closure: BTreeSet::new(),
                tactic_instance_closure: BTreeSet::new(),
                designation_closure: BTreeSet::new(),
                tactic_designation_closure: BTreeSet::new(),
                evidence_closure: BTreeSet::new(),
                tactic_evidence_closure: BTreeSet::new(),
                use_instances,
            });
        }
        finalize_class_subclasses(&mut registries);

        let mut has_external_reexport = vec![false; n];

        // Phase 2: validate and resolve all import/export statements.
        for (mod_idx, (_, file)) in files.iter().enumerate() {
            let cur_name = canon_names[mod_idx].clone();
            let mod_err = |msg: String, span: Span| Err((mod_idx, ElabError::Elab { msg, span }));
            let mut seen_ordinary: Vec<(usize, bool, bool)> = Vec::new();
            let mut seen_tactics: Vec<usize> = Vec::new();
            let mut resolved_imports: Vec<ResolvedImport> = Vec::new();
            let mut listed_disambigs: BTreeMap<String, (usize, Span)> = BTreeMap::new();
            let mut short_qualifiers: BTreeMap<String, usize> = BTreeMap::new();
            let mut tactic_short_qualifiers: BTreeMap<String, usize> = BTreeMap::new();
            let mut external_qualifiers: BTreeSet<String> = BTreeSet::new();
            let mut external_listed: BTreeSet<String> = BTreeSet::new();
            let mut explicit_aliases: BTreeMap<String, (usize, Span)> = BTreeMap::new();

            for item in &file.items {
                let Item::Import(imp) = item else { continue };
                let imp_mod = resolve_relative_module_name(&cur_name, &imp.module)
                    .map_err(|msg| (mod_idx, ElabError::Elab { msg, span: imp.module_span }))?;
                if imp_mod == cur_name {
                    return mod_err(
                        format!(
                            "a module cannot import itself (`{}`)",
                            surface_module_name(&cur_name)
                        ),
                        imp.span,
                    );
                }
                if imp_mod == PRELUDE_MODULE {
                    if imp.tactic {
                        return mod_err(
                            format!(
                                "`{}` is every module's already: a tactic-only import of it adds nothing",
                                imp.module
                            ),
                            imp.span,
                        );
                    }
                    continue;
                }
                let Some(&target) = by_name.get(&imp_mod) else {
                    if has_external(&imp_mod) {
                        if !imp.tactic {
                            if imp.reexport {
                                has_external_reexport[mod_idx] = true;
                            }
                            if let Some((alias_name, _)) = &imp.alias {
                                external_qualifiers.insert(alias_name.clone());
                            } else {
                                external_qualifiers.insert(module_leaf(&imp_mod).to_string());
                            }
                            if !imp.reexport {
                                for (name, _) in &imp.listed {
                                    external_listed.insert(name.clone());
                                }
                            }
                        }
                        continue;
                    }
                    return mod_err(
                        format!(
                            "unknown module `{}`: it is not in this run's import closure",
                            imp.module
                        ),
                        imp.module_span,
                    );
                };
                if modules[target].pkg_private && package_of(&imp_mod) != package_of(&cur_name) {
                    return mod_err(pkg_module_msg(&imp_mod, &cur_name), imp.module_span);
                }
                if imp.tactic {
                    if imp_mod == COMMON_MODULE {
                        return mod_err(
                            format!(
                                "`{}` is every module's already: a tactic-only import of it adds nothing",
                                imp.module
                            ),
                            imp.span,
                        );
                    }
                    if seen_ordinary.iter().any(|(t, _, _)| *t == target)
                        || file.items.iter().any(|o| {
                            matches!(o, Item::Import(oi) if !oi.tactic
                                && resolve_relative_module_name(&cur_name, &oi.module).ok().as_deref()
                                    == Some(imp_mod.as_str()))
                        })
                    {
                        return mod_err(
                            format!(
                                "`{}` is imported both for tactics and as an ordinary import: keep one",
                                imp.module
                            ),
                            imp.span,
                        );
                    }
                    if seen_tactics.contains(&target) {
                        return mod_err(format!("`{}` is imported twice", imp.module), imp.span);
                    }
                    seen_tactics.push(target);
                    let leaf = module_leaf(&imp_mod).to_string();
                    tactic_short_qualifiers.entry(leaf).or_insert(target);
                } else {
                    if seen_ordinary
                        .iter()
                        .any(|(t, r, w)| *t == target && *r == imp.reexport && *w == imp.whole)
                    {
                        return mod_err(format!("`{}` is imported twice", imp.module), imp.span);
                    }
                    seen_ordinary.push((target, imp.reexport, imp.whole));
                    if let Some((alias_name, alias_span)) = &imp.alias {
                        if let Some((other, _)) = explicit_aliases.get(alias_name)
                            && *other != target
                        {
                            return mod_err(
                                format!(
                                    "qualifier alias `{alias_name}` is bound by two imports (`{}` and `{}`)",
                                    surface_module_name(&canon_names[*other]),
                                    imp.module
                                ),
                                *alias_span,
                            );
                        }
                        explicit_aliases.insert(alias_name.clone(), (target, *alias_span));
                        short_qualifiers.insert(alias_name.clone(), target);
                    } else {
                        let leaf = module_leaf(&imp_mod).to_string();
                        short_qualifiers.entry(leaf).or_insert(target);
                    }
                    if !imp.reexport {
                        for (name, nspan) in &imp.listed {
                            if let Some((prev_mod, _)) = listed_disambigs.get(name)
                                && *prev_mod != target
                            {
                                return mod_err(
                                    format!(
                                        "`{name}` is listed in imports from both `{}` and `{}`",
                                        surface_module_name(&canon_names[*prev_mod]),
                                        imp.module
                                    ),
                                    *nspan,
                                );
                            }
                            listed_disambigs.insert(name.clone(), (target, *nspan));
                        }
                    }
                }

                resolved_imports.push(ResolvedImport {
                    target,
                    target_name: imp_mod,
                    reexport: imp.reexport,
                    whole: imp.whole,
                    tactic: imp.tactic,
                    hide_instances: imp.hidden_registries.instances,
                    hide_designations: imp.hidden_registries.designations,
                    hide_evidence: imp.hidden_registries.evidence,
                    alias: imp.alias.as_ref().map(|(a, _)| a.clone()),
                    listed: imp.listed.clone(),
                    module_span: imp.module_span,
                    span: imp.span,
                });
            }

            modules[mod_idx].imports = resolved_imports;
            modules[mod_idx].implicit_common = by_name.get(COMMON_MODULE).copied()
                .filter(|c| implicit_imports.get(mod_idx).is_some_and(|deps| deps.contains(c)));
            modules[mod_idx].listed_disambigs = listed_disambigs;
            modules[mod_idx].short_qualifiers = short_qualifiers;
            modules[mod_idx].tactic_short_qualifiers = tactic_short_qualifiers;
            modules[mod_idx].external_qualifiers = external_qualifiers;
            modules[mod_idx].external_listed = external_listed;
        }

        // Phase 3: compute transitive ordinary, tactic, and scoped-registry closures.
        for mod_idx in 0..n {
            let ord = compute_ordinary_closure(mod_idx, &modules, implicit_imports);
            let inst_cl =
                compute_registry_closure(mod_idx, &modules, implicit_imports, |i| i.hide_instances);
            let desig_cl = compute_registry_closure(mod_idx, &modules, implicit_imports, |i| {
                i.hide_designations
            });
            let ev_cl = compute_registry_closure(mod_idx, &modules, implicit_imports, |i| {
                i.hide_evidence
            });
            let hidden_inst: BTreeSet<usize> = modules[mod_idx]
                .imports
                .iter()
                .filter(|i| !i.tactic && i.hide_instances)
                .map(|i| i.target)
                .collect();
            let hidden_desig: BTreeSet<usize> = modules[mod_idx]
                .imports
                .iter()
                .filter(|i| !i.tactic && i.hide_designations)
                .map(|i| i.target)
                .collect();
            let hidden_ev: BTreeSet<usize> = modules[mod_idx]
                .imports
                .iter()
                .filter(|i| !i.tactic && i.hide_evidence)
                .map(|i| i.target)
                .collect();
            let mut tac = BTreeSet::new();
            let mut tac_inst = BTreeSet::new();
            let mut tac_desig = BTreeSet::new();
            let mut tac_ev = BTreeSet::new();
            for imp in &modules[mod_idx].imports {
                if imp.tactic {
                    let sub = compute_ordinary_closure(imp.target, &modules, implicit_imports);
                    tac.extend(sub);
                    for m in compute_registry_closure(
                        imp.target,
                        &modules,
                        implicit_imports,
                        |i| i.hide_instances,
                    ) {
                        if !hidden_inst.contains(&m) {
                            tac_inst.insert(m);
                        }
                    }
                    for m in compute_registry_closure(
                        imp.target,
                        &modules,
                        implicit_imports,
                        |i| i.hide_designations,
                    ) {
                        if !hidden_desig.contains(&m) {
                            tac_desig.insert(m);
                        }
                    }
                    for m in compute_registry_closure(
                        imp.target,
                        &modules,
                        implicit_imports,
                        |i| i.hide_evidence,
                    ) {
                        if !hidden_ev.contains(&m) {
                            tac_ev.insert(m);
                        }
                    }
                }
            }
            modules[mod_idx].ordinary_closure = ord;
            modules[mod_idx].tactic_closure = tac;
            modules[mod_idx].instance_closure = inst_cl;
            modules[mod_idx].tactic_instance_closure = tac_inst;
            modules[mod_idx].designation_closure = desig_cl;
            modules[mod_idx].tactic_designation_closure = tac_desig;
            modules[mod_idx].evidence_closure = ev_cl;
            modules[mod_idx].tactic_evidence_closure = tac_ev;
        }

        // Phase 4: monotone least fixpoint for module exports (`export M::{…}`
        // and `export import M;`).
        //
        // To keep the fixpoint strictly monotone even in the presence of
        // `export import` glob clashes (§3.9), we propagate:
        //   - `direct_exports[m][name]`: local declaration or explicit
        //     `export M::{name}` (always wins over globs).
        //   - `glob_origins[m][name]`: monotone `BTreeSet<SymbolOrigin>` of all
        //     origins contributed via `export import` chains.
        // Once converged, a name not in `direct_exports[m]` is re-exported iff
        // `glob_origins[m][name].len() == 1` (two distinct origins clash and
        // yield, matching `modules-design.md` §3.9).
        let mut direct_exports: Vec<BTreeMap<String, SymbolEntry>> = modules
            .iter()
            .map(|m| m.local.clone())
            .collect();
        let mut glob_origins: Vec<BTreeMap<String, BTreeSet<SymbolOrigin>>> =
            vec![BTreeMap::new(); n];

        let mut changed = true;
        while changed {
            changed = false;
            for mod_idx in 0..n {
                for imp in &modules[mod_idx].imports {
                    if !imp.reexport {
                        continue;
                    }
                    let src = imp.target;
                    if imp.whole {
                        // Collect public origins currently visible from `src`.
                        let mut to_add: Vec<(String, SymbolOrigin)> = Vec::new();
                        for (name, entry) in &direct_exports[src] {
                            if entry.vis == Visibility::Public {
                                to_add.push((name.clone(), entry.origin.clone()));
                            }
                        }
                        for (name, origins) in &glob_origins[src] {
                            for o in origins {
                                to_add.push((name.clone(), o.clone()));
                            }
                        }
                        for (name, origin) in to_add {
                            if glob_origins[mod_idx]
                                .entry(name)
                                .or_default()
                                .insert(origin)
                            {
                                changed = true;
                            }
                        }
                    } else {
                        for (name, _) in &imp.listed {
                            let resolved = lookup_public_export(
                                &direct_exports[src],
                                &glob_origins[src],
                                name,
                            );
                            if let Some(entry) = resolved {
                                if !direct_exports[mod_idx].contains_key(name) {
                                    direct_exports[mod_idx].insert(name.clone(), entry.clone());
                                    changed = true;
                                }
                                // Selecting an inductive type also re-exports its constructors
                                // (`module_pass.rs` §3.4: e.g. `export option::{Option}` exports `Some`, `None`).
                                if entry.origin.kind == SymbolKind::Inductive
                                    && let Some(ctors) = inductive_ctors.get(&entry.origin.item)
                                {
                                    for ctor in ctors {
                                        if direct_exports[mod_idx].contains_key(ctor) {
                                            continue;
                                        }
                                        if let Some(ce) = lookup_public_export(
                                            &direct_exports[src],
                                            &glob_origins[src],
                                            ctor,
                                        ) {
                                            direct_exports[mod_idx].insert(ctor.clone(), ce);
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Materialize converged export maps.
        for mod_idx in 0..n {
            let mut exported = direct_exports[mod_idx].clone();
            for (name, origins) in &glob_origins[mod_idx] {
                if !exported.contains_key(name) && origins.len() == 1 {
                    let origin = origins.iter().next().expect("len 1").clone();
                    exported.insert(
                        name.clone(),
                        SymbolEntry {
                            name: name.clone(),
                            origin,
                            vis: Visibility::Public,
                        },
                    );
                }
            }
            modules[mod_idx].exported = exported;
        }

        // Propagate `has_external_reexport` along in-SCC re-export edges so
        // Phase 5 defers checking names that may come from an external re-export.
        let mut ext_changed = true;
        while ext_changed {
            ext_changed = false;
            for mod_idx in 0..n {
                if has_external_reexport[mod_idx] {
                    continue;
                }
                if modules[mod_idx]
                    .imports
                    .iter()
                    .any(|imp| imp.reexport && has_external_reexport[imp.target])
                {
                    has_external_reexport[mod_idx] = true;
                    ext_changed = true;
                }
            }
        }

        // Phase 5: validate explicit listed imports/re-exports when the target
        // module has no pending generators, matching prefix hooks, or external
        // re-exports (external re-exports are validated against `Names`).
        for mod_idx in 0..n {
            let cur_name = &canon_names[mod_idx];
            let mod_err = |msg: String, span: Span| Err((mod_idx, ElabError::Elab { msg, span }));
            for imp in &modules[mod_idx].imports {
                if imp.tactic || imp.whole {
                    continue;
                }
                let src = &modules[imp.target];
                for (name, nspan) in &imp.listed {
                    match src.exported.get(name) {
                        Some(entry) => {
                            if imp.reexport && entry.vis != Visibility::Public {
                                let kw = entry.vis.keyword().unwrap_or("priv");
                                return mod_err(
                                    format!(
                                        "cannot export `{name}` from `{}`: it is `{kw}`-private in `{}` \
                                         (remove `{kw}` to make it part of the public API)",
                                        surface_module_name(&imp.target_name),
                                        surface_module_name(&entry.origin.origin_module),
                                    ),
                                    *nspan,
                                );
                            }
                            if !imp.reexport
                                && !vis_allows(entry.vis, &entry.origin.origin_module, cur_name)
                            {
                                let kw = entry.vis.keyword().unwrap_or("priv");
                                return mod_err(
                                    format!(
                                        "`{name}` is `{kw}`-private to `{}` and cannot be imported by `{}`",
                                        surface_module_name(&entry.origin.origin_module),
                                        surface_module_name(cur_name),
                                    ),
                                    *nspan,
                                );
                            }
                        }
                        None => {
                            // If `src` has unexpanded generators, a matching
                            // prefix hook (e.g. `f::program`), or external
                            // re-exports, defer checking.
                            if !src.generators.is_empty()
                                || matching_prefix_hooks(src, name).is_some()
                                || has_external_reexport[imp.target]
                            {
                                continue;
                            }
                            return mod_err(
                                format!(
                                    "`{}` declares no `{name}`",
                                    surface_module_name(&imp.target_name)
                                ),
                                *nspan,
                            );
                        }
                    }
                }
            }
        }

        Ok(DemandIndex { modules, by_name, registries })
    }

    /// Resolve a bare (unqualified) symbol `name` as seen from module `in_mod`,
    /// following Heather's exact visibility rules:
    /// 1. Standing disambiguation (`import M::{name}`) beats unlisted imports
    ///    (and local declaration if non-conflicting; local beats unlisted).
    /// 2. Local declaration in `in_mod` beats unlisted imports.
    /// 3. Across all ordinary imports (and implicit `common` if imported),
    ///    deduplicate by canonical [`SymbolOrigin`]: one origin resolves, two
    ///    distinct origins return [`LookupOutcome::Ambiguous`].
    /// 4. On static miss, report any matching `Prefixed` hooks or pending
    ///    `Generate` modules in scope.
    pub fn resolve_bare(&self, in_mod: usize, name: &str) -> LookupOutcome {
        self.resolve_bare_in_mode(in_mod, name, false)
    }

    /// Like [`Self::resolve_bare`], optionally including `import … for tactics;`
    /// targets when resolving inside a `by` tactic block.
    pub fn resolve_bare_in_mode(
        &self,
        in_mod: usize,
        name: &str,
        include_tactics: bool,
    ) -> LookupOutcome {
        self.resolve_bare_in_mode_kinds(in_mod, name, &[], include_tactics)
    }

    /// Like [`Self::resolve_bare_in_mode`], filtering candidates by `kinds`
    /// before applying local-beats-unlisted precedence (matching
    /// `names.rs::resolve_bare_kinds`, so a local constructor like `bool::False`
    /// does not shadow an imported inductive type like `logic::False` in type
    /// position).
    pub(crate) fn resolve_bare_in_mode_kinds(
        &self,
        in_mod: usize,
        name: &str,
        kinds: &[crate::names::NameKind],
        include_tactics: bool,
    ) -> LookupOutcome {
        let m = &self.modules[in_mod];

        // 1. Local declaration of a matching kind beats unlisted imports.
        if let Some(local) = m.local.get(name)
            && symbol_kind_matches(local.origin.kind, kinds)
        {
            return LookupOutcome::Found(local.clone());
        }

        // 2. Standing disambiguation (`import M::{name}`).
        if let Some(&(target, _)) = m.listed_disambigs.get(name) {
            let res = self.resolve_in_module(in_mod, target, name);
            return match res {
                LookupOutcome::Found(e) if !symbol_kind_matches(e.origin.kind, kinds) => {
                    LookupOutcome::NotFound
                }
                other => other,
            };
        }
        if m.external_listed.contains(name) {
            return LookupOutcome::NotFound;
        }

        // 3. Unlisted ordinary imports (plus tactic imports inside `by`).
        let mut found: BTreeMap<SymbolOrigin, SymbolEntry> = BTreeMap::new();
        let mut prefix_hits: Vec<ItemId> = Vec::new();
        let mut gen_mods: Vec<usize> = Vec::new();

        if let Some(hooks) = matching_prefix_hooks(m, name) {
            prefix_hits.extend(hooks);
        }
        if !m.generators.is_empty() {
            gen_mods.push(in_mod);
        }

        let mut seen_targets: BTreeSet<usize> = BTreeSet::new();
        let targets = m.imports.iter()
            .filter(|imp| !imp.tactic || include_tactics)
            .map(|imp| imp.target)
            .chain(m.implicit_common);
        for target_idx in targets {
            if !seen_targets.insert(target_idx) {
                continue;
            }
            let target = &self.modules[target_idx];
            if let Some(entry) = target.exported.get(name)
                && symbol_kind_matches(entry.origin.kind, kinds)
                && vis_allows(entry.vis, &entry.origin.origin_module, &m.name)
            {
                found.entry(entry.origin.clone()).or_insert_with(|| entry.clone());
            } else {
                if let Some(hooks) = matching_prefix_hooks(target, name) {
                    prefix_hits.extend(hooks);
                }
                if !target.generators.is_empty() {
                    gen_mods.push(target_idx);
                }
            }
        }

        match found.len() {
            1 => LookupOutcome::Found(found.into_values().next().expect("len 1")),
            n if n > 1 => LookupOutcome::Ambiguous(found.into_values().collect()),
            _ => {
                if !prefix_hits.is_empty() {
                    prefix_hits.sort();
                    prefix_hits.dedup();
                    LookupOutcome::NeedsPrefixed(prefix_hits)
                } else if !gen_mods.is_empty() {
                    gen_mods.sort();
                    gen_mods.dedup();
                    LookupOutcome::NeedsGenerators(gen_mods)
                } else {
                    LookupOutcome::NotFound
                }
            }
        }
    }

    /// Resolve a module-qualified reference `qual::name` as seen from `in_mod`,
    /// where `qual` may be a canonical/surface module path, a relative
    /// `self`/`super` path, or a direct import's leaf/alias qualifier.
    pub fn resolve_qualified(&self, in_mod: usize, qual: &str, name: &str) -> LookupOutcome {
        self.resolve_qualified_in_mode(in_mod, qual, name, false)
    }

    /// Like [`Self::resolve_qualified`], optionally matching tactic-only
    /// import qualifiers when inside a `by` block.
    pub fn resolve_qualified_in_mode(
        &self,
        in_mod: usize,
        qual: &str,
        name: &str,
        include_tactics: bool,
    ) -> LookupOutcome {
        let m = &self.modules[in_mod];
        let target_idx = if !qual.contains("::") && !qual.contains('/') && qual != "self" && qual != "super" {
            m.short_qualifiers
                .get(qual)
                .copied()
                .or_else(|| {
                    include_tactics
                        .then(|| m.tactic_short_qualifiers.get(qual).copied())
                        .flatten()
                })
                .or_else(|| {
                    (!m.external_qualifiers.contains(qual))
                        .then(|| self.by_name.get(qual).copied())
                        .flatten()
                })
        } else if qual == "self" {
            Some(in_mod)
        } else {
            resolve_relative_module_name(&m.name, qual)
                .ok()
                .and_then(|canon| self.by_name.get(&canon).copied())
        };
        let Some(target) = target_idx else {
            return LookupOutcome::NotFound;
        };
        self.resolve_in_module(in_mod, target, name)
    }

    fn resolve_in_module(&self, in_mod: usize, target_idx: usize, name: &str) -> LookupOutcome {
        let caller = &self.modules[in_mod];
        let target = &self.modules[target_idx];
        if target.pkg_private && package_of(&target.name) != package_of(&caller.name) {
            return LookupOutcome::NotFound;
        }
        if let Some(entry) = target.exported.get(name)
            && vis_allows(entry.vis, &entry.origin.origin_module, &caller.name)
        {
            return LookupOutcome::Found(entry.clone());
        }
        // Module-qualified type constructor (`m::Option::None`): resolving `Option`
        // demands the inductive declaration that introduces `None`.
        if let Some((ty_name, _)) = name.split_once("::")
            && let Some(entry) = target.exported.get(ty_name)
            && entry.origin.kind == SymbolKind::Inductive
            && vis_allows(entry.vis, &entry.origin.origin_module, &caller.name)
        {
            return LookupOutcome::Found(entry.clone());
        }
        if let Some(hooks) = matching_prefix_hooks(target, name) {
            return LookupOutcome::NeedsPrefixed(hooks);
        }
        if !target.generators.is_empty() {
            return LookupOutcome::NeedsGenerators(vec![target_idx]);
        }
        LookupOutcome::NotFound
    }

    /// Resolve a member `T::m` via closure-visible modules when `T::m` is not
    /// directly imported (facade-exported types or closure members, matching
    /// `names.rs` §3.7).
    pub fn resolve_closure_member(
        &self,
        in_mod: usize,
        full_name: &str,
        include_tactics: bool,
    ) -> LookupOutcome {
        let caller = &self.modules[in_mod];
        let mut found: BTreeMap<SymbolOrigin, SymbolEntry> = BTreeMap::new();
        for (mod_idx, m) in self.modules.iter().enumerate() {
            if !self.closure_contains(in_mod, mod_idx, include_tactics) {
                continue;
            }
            if let Some(entry) = m.local.get(full_name)
                && vis_allows(entry.vis, &entry.origin.origin_module, &caller.name)
            {
                found.entry(entry.origin.clone()).or_insert_with(|| entry.clone());
            }
        }
        match found.len() {
            1 => LookupOutcome::Found(found.into_values().next().expect("len 1")),
            n if n > 1 => LookupOutcome::Ambiguous(found.into_values().collect()),
            _ => LookupOutcome::NotFound,
        }
    }

    pub(crate) fn closure_contains(&self, in_mod: usize, target: usize, include_tactics: bool) -> bool {
        self.modules[in_mod].ordinary_closure.contains(&target)
            || (include_tactics && self.modules[in_mod].tactic_closure.contains(&target))
    }

    fn instance_visible(&self, in_mod: usize, id: ItemId, include_tactics: bool) -> bool {
        let in_closure = self.modules[in_mod].instance_closure.contains(&id.module_idx)
            || (include_tactics
                && self.modules[in_mod]
                    .tactic_instance_closure
                    .contains(&id.module_idx));
        if !in_closure {
            return false;
        }
        let vis = self
            .registries
            .item_vis
            .get(&id)
            .copied()
            .unwrap_or(Visibility::Public);
        vis_allows(vis, &self.modules[id.module_idx].name, &self.modules[in_mod].name)
    }

    fn designation_visible(&self, in_mod: usize, id: ItemId, include_tactics: bool) -> bool {
        let in_closure = self.modules[in_mod].designation_closure.contains(&id.module_idx)
            || (include_tactics
                && self.modules[in_mod]
                    .tactic_designation_closure
                    .contains(&id.module_idx));
        if !in_closure {
            return false;
        }
        let vis = self
            .registries
            .item_vis
            .get(&id)
            .copied()
            .unwrap_or(Visibility::Public);
        vis_allows(vis, &self.modules[id.module_idx].name, &self.modules[in_mod].name)
    }

    /// True if any module in `in_mod`'s visibility closure declares a member
    /// (`T::base`) with suffix `base` (or has an unexpanded `generate` item).
    pub fn has_member_base(&self, in_mod: usize, base: &str) -> bool {
        self.has_member_base_in_mode(in_mod, base, false)
    }

    pub fn has_member_base_in_mode(&self, in_mod: usize, base: &str, include_tactics: bool) -> bool {
        let check = |&m: &usize| {
            self.modules[m].member_bases.contains(base) || !self.modules[m].generators.is_empty()
        };
        self.modules[in_mod].ordinary_closure.iter().any(check)
            || (include_tactics && self.modules[in_mod].tactic_closure.iter().any(check))
    }

    /// Candidate `instance` items in `in_mod`'s ordinary visibility closure
    /// for `class_leaf` and optional concrete carrier head `carrier`.
    /// When `carrier` is `None`, returns all instances for `class_leaf` in the
    /// closure so carrier-less searches never miss an unelaborated candidate.
    pub fn instance_candidates(
        &self,
        in_mod: usize,
        class_leaf: &str,
        carrier: Option<&str>,
    ) -> Vec<ItemId> {
        self.instance_candidates_in_mode(in_mod, class_leaf, carrier, false)
    }

    pub fn instance_candidates_in_mode(
        &self,
        in_mod: usize,
        class_leaf: &str,
        carrier: Option<&str>,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        let mut out = Vec::new();
        out.extend(self.modules[in_mod].use_instances.iter().copied());
        self.collect_direct_instance_candidates(in_mod, class_leaf, carrier, include_tactics, &mut out);
        out.sort();
        out.dedup();
        out
    }

    /// Candidate `instance Child<T>` items for transitive subclasses `Child` of
    /// `class_leaf` (which synthesize `class_leaf<T>` when elaborated).
    pub fn subclass_instance_candidates_in_mode(
        &self,
        in_mod: usize,
        class_leaf: &str,
        carrier: Option<&str>,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        let Some(subs) = self.registries.class_subclasses.get(class_leaf) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for sub in subs {
            self.collect_direct_instance_candidates(in_mod, sub, carrier, include_tactics, &mut out);
        }
        out.sort();
        out.dedup();
        out
    }

    /// Seed class inheritance edges from already-committed upstream modules
    /// (outside this [`DemandIndex`]) and recompute `class_subclasses`.
    pub fn seed_external_class_extends(&mut self, edges: &[(String, String)]) {
        if edges.is_empty() {
            return;
        }
        for (child, parent) in edges {
            self.registries
                .class_extends
                .entry(child.clone())
                .or_default()
                .insert(parent.clone());
        }
        self.registries.class_subclasses.clear();
        finalize_class_subclasses(&mut self.registries);
    }

    /// True if `candidate` is `ancestor` or a transitive subclass of `ancestor`.
    pub fn is_same_or_subclass(&self, candidate: &str, ancestor: &str) -> bool {
        candidate == ancestor
            || self
                .registries
                .class_subclasses
                .get(ancestor)
                .is_some_and(|subs| subs.contains(candidate))
    }

    fn collect_direct_instance_candidates(
        &self,
        in_mod: usize,
        class_leaf: &str,
        carrier: Option<&str>,
        include_tactics: bool,
        out: &mut Vec<ItemId>,
    ) {
        if let Some(c) = carrier {
            let key = (class_leaf.to_string(), HeadKey::Named(c.to_string()));
            if let Some(ids) = self.registries.instances.get(&key) {
                out.extend(
                    ids.iter()
                        .copied()
                        .filter(|&id| self.instance_visible(in_mod, id, include_tactics)),
                );
            }
            let wild = (class_leaf.to_string(), HeadKey::Wildcard);
            if let Some(ids) = self.registries.instances.get(&wild) {
                out.extend(
                    ids.iter()
                        .copied()
                        .filter(|&id| self.instance_visible(in_mod, id, include_tactics)),
                );
            }
        } else {
            for ((cls, _), ids) in &self.registries.instances {
                if cls == class_leaf {
                    out.extend(
                        ids.iter()
                            .copied()
                            .filter(|&id| self.instance_visible(in_mod, id, include_tactics)),
                    );
                }
            }
        }
    }

    /// All `designation` items in `in_mod`'s ordinary visibility closure for
    /// `(fixity, symbol)` across all carriers and classes (e.g. both `+ at Nat`
    /// and `<= at Cmp`).
    pub fn designations_for_symbol(
        &self,
        in_mod: usize,
        fixity: OpFixity,
        symbol: &str,
    ) -> Vec<ItemId> {
        self.designations_for_symbol_in_mode(in_mod, fixity, symbol, false)
    }

    pub fn designations_for_symbol_in_mode(
        &self,
        in_mod: usize,
        fixity: OpFixity,
        symbol: &str,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        let fk = fixity_key(fixity);
        let mut out = Vec::new();
        for ((f, sym, _), ids) in &self.registries.designations {
            if *f == fk && sym == symbol {
                out.extend(
                    ids.iter()
                        .copied()
                        .filter(|&id| self.designation_visible(in_mod, id, include_tactics)),
                );
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// Candidate `designation` items in `in_mod`'s ordinary visibility closure
    /// for `(fixity, symbol)` at optional concrete carrier/class head.
    pub fn designation_candidates(
        &self,
        in_mod: usize,
        fixity: OpFixity,
        symbol: &str,
        carrier: Option<&str>,
    ) -> Vec<ItemId> {
        self.designation_candidates_in_mode(in_mod, fixity, symbol, carrier, false)
    }

    pub fn designation_candidates_in_mode(
        &self,
        in_mod: usize,
        fixity: OpFixity,
        symbol: &str,
        carrier: Option<&str>,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        let mut out = Vec::new();
        let fk = fixity_key(fixity);
        if let Some(c) = carrier {
            let key = (fk, symbol.to_string(), HeadKey::Named(c.to_string()));
            if let Some(ids) = self.registries.designations.get(&key) {
                out.extend(
                    ids.iter()
                        .copied()
                        .filter(|&id| self.designation_visible(in_mod, id, include_tactics)),
                );
            }
        }
        let wild = (fk, symbol.to_string(), HeadKey::Wildcard);
        if let Some(ids) = self.registries.designations.get(&wild) {
            out.extend(
                ids.iter()
                    .copied()
                    .filter(|&id| self.designation_visible(in_mod, id, include_tactics)),
            );
        }
        out.sort();
        out.dedup();
        out
    }

    /// True if any module in `in_mod`'s visibility closure declares a
    /// `designation` for `(fixity, symbol)` (non-demanding probe).
    pub fn has_designation_for_in_mode(
        &self,
        in_mod: usize,
        fixity: OpFixity,
        symbol: &str,
        include_tactics: bool,
    ) -> bool {
        let fk = fixity_key(fixity);
        self.registries.designations.iter().any(|((f, sym, _), ids)| {
            *f == fk
                && sym == symbol
                && ids
                    .iter()
                    .any(|&id| self.designation_visible(in_mod, id, include_tactics))
        })
    }

    /// Candidate `evidence theorem` items in `in_mod`'s ordinary visibility
    /// closure for conclusion predicate head `pred`.
    pub fn evidence_candidates(&self, in_mod: usize, pred: Option<&str>) -> Vec<ItemId> {
        self.evidence_candidates_in_mode(in_mod, pred, false)
    }

    pub fn evidence_candidates_in_mode(
        &self,
        in_mod: usize,
        pred: Option<&str>,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        let ev_visible = |m: usize| {
            self.modules[in_mod].evidence_closure.contains(&m)
                || (include_tactics && self.modules[in_mod].tactic_evidence_closure.contains(&m))
        };
        let mut out = Vec::new();
        if let Some(h) = pred {
            if let Some(ids) = self.registries.evidence.get(&HeadKey::Named(h.to_string())) {
                out.extend(ids.iter().copied().filter(|id| ev_visible(id.module_idx)));
            }
        }
        if let Some(ids) = self.registries.evidence.get(&HeadKey::Wildcard) {
            out.extend(ids.iter().copied().filter(|id| ev_visible(id.module_idx)));
        }
        out.sort();
        out.dedup();
        out
    }

    /// Candidate `register def` items in `in_mod`'s ordinary visibility
    /// closure for registered value type head `ty_name`.
    pub fn registered_candidates(&self, in_mod: usize, ty_name: Option<&str>) -> Vec<ItemId> {
        self.head_candidates(in_mod, &self.registries.registered, ty_name, false)
    }

    pub fn registered_candidates_in_mode(
        &self,
        in_mod: usize,
        ty_name: Option<&str>,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        self.head_candidates(in_mod, &self.registries.registered, ty_name, include_tactics)
    }

    /// Candidate `datarepr` items in `in_mod`'s ordinary visibility closure
    /// for spec type head `spec_head`.
    pub fn datarepr_candidates(&self, in_mod: usize, spec_head: Option<&str>) -> Vec<ItemId> {
        self.head_candidates(in_mod, &self.registries.datareprs, spec_head, false)
    }

    /// Candidate `csimp theorem` items in `in_mod`'s ordinary visibility
    /// closure for LHS function/method head `fn_head`.
    pub fn csimp_candidates(&self, in_mod: usize, fn_head: Option<&str>) -> Vec<ItemId> {
        self.head_candidates(in_mod, &self.registries.cimps, fn_head, false)
    }

    /// Candidate `impl op for repr` items in `in_mod`'s ordinary visibility
    /// closure.
    pub fn impl_candidates(&self, in_mod: usize, op_leaf: &str, repr_leaf: &str) -> Vec<ItemId> {
        let closure = &self.modules[in_mod].ordinary_closure;
        let key = (op_leaf.to_string(), repr_leaf.to_string());
        let mut out: Vec<ItemId> = self
            .registries
            .impls
            .get(&key)
            .map(|ids| ids.iter().copied().filter(|id| closure.contains(&id.module_idx)).collect())
            .unwrap_or_default();
        out.sort();
        out.dedup();
        out
    }

    /// Candidate `meta fn … for family.slot` items in `in_mod`'s ordinary
    /// visibility closure.
    pub fn meta_slot_candidates(&self, in_mod: usize, family: &str, slot: &str) -> Vec<ItemId> {
        let closure = &self.modules[in_mod].ordinary_closure;
        let key = (family.to_string(), slot.to_string());
        let mut out: Vec<ItemId> = self
            .registries
            .meta_slots
            .get(&key)
            .map(|ids| ids.iter().copied().filter(|id| closure.contains(&id.module_idx)).collect())
            .unwrap_or_default();
        out.sort();
        out.dedup();
        out
    }

    fn head_candidates(
        &self,
        in_mod: usize,
        table: &BTreeMap<HeadKey, Vec<ItemId>>,
        head: Option<&str>,
        include_tactics: bool,
    ) -> Vec<ItemId> {
        let mut out = Vec::new();
        if let Some(h) = head {
            if let Some(ids) = table.get(&HeadKey::Named(h.to_string())) {
                out.extend(
                    ids.iter()
                        .copied()
                        .filter(|id| self.closure_contains(in_mod, id.module_idx, include_tactics)),
                );
            }
        }
        if let Some(ids) = table.get(&HeadKey::Wildcard) {
            out.extend(
                ids.iter()
                    .copied()
                    .filter(|id| self.closure_contains(in_mod, id.module_idx, include_tactics)),
            );
        }
        out.sort();
        out.dedup();
        out
    }
}

fn compute_ordinary_closure(
    start: usize,
    modules: &[ModuleIndex],
    implicit_imports: &[Vec<usize>],
) -> BTreeSet<usize> {
    let mut visited = BTreeSet::new();
    let mut stack = vec![start];
    while let Some(u) = stack.pop() {
        if !visited.insert(u) {
            continue;
        }
        for imp in &modules[u].imports {
            if !imp.tactic && !visited.contains(&imp.target) {
                stack.push(imp.target);
            }
        }
        if let Some(extras) = implicit_imports.get(u) {
            for &dep in extras {
                if dep < modules.len() && !visited.contains(&dep) {
                    stack.push(dep);
                }
            }
        }
    }
    visited
}

fn compute_registry_closure(
    start: usize,
    modules: &[ModuleIndex],
    implicit_imports: &[Vec<usize>],
    is_hidden: impl Fn(&ResolvedImport) -> bool,
) -> BTreeSet<usize> {
    let is_hidden_in = |u: usize, target: usize| -> bool {
        modules[u]
            .imports
            .iter()
            .any(|imp| !imp.tactic && imp.target == target && is_hidden(imp))
    };
    let explicitly_hidden: BTreeSet<usize> = modules[start]
        .imports
        .iter()
        .filter(|imp| !imp.tactic && is_hidden(imp))
        .map(|imp| imp.target)
        .collect();
    let mut visited = BTreeSet::new();
    visited.insert(start);
    let mut stack = Vec::new();
    for imp in &modules[start].imports {
        if !imp.tactic && !is_hidden_in(start, imp.target) && !visited.contains(&imp.target) {
            stack.push(imp.target);
        }
    }
    if let Some(extras) = implicit_imports.get(start) {
        for &dep in extras {
            if dep < modules.len()
                && !explicitly_hidden.contains(&dep)
                && !visited.contains(&dep)
            {
                stack.push(dep);
            }
        }
    }
    while let Some(u) = stack.pop() {
        if !visited.insert(u) {
            continue;
        }
        for imp in &modules[u].imports {
            if !imp.tactic && !is_hidden_in(u, imp.target) && !visited.contains(&imp.target) {
                stack.push(imp.target);
            }
        }
        if let Some(extras) = implicit_imports.get(u) {
            for &dep in extras {
                if dep < modules.len() && !visited.contains(&dep) {
                    stack.push(dep);
                }
            }
        }
    }
    for h in explicitly_hidden {
        visited.remove(&h);
    }
    visited
}

fn matching_prefix_hooks(m: &ModuleIndex, name: &str) -> Option<Vec<ItemId>> {
    let (prefix, _) = name.split_once("::")?;
    let hooks = m.prefix_hooks.get(prefix)?;
    if hooks.is_empty() {
        None
    } else {
        Some(hooks.clone())
    }
}

fn fixity_key(f: OpFixity) -> u8 {
    match f {
        OpFixity::Prefix => 0,
        OpFixity::Infix => 1,
        OpFixity::Postfix => 2,
    }
}

fn leaf_segment(name: &str) -> &str {
    name.rsplit_once("::").map(|(_, tail)| tail).unwrap_or(name)
}

fn peel_fn_cod(mut ty: &Ty) -> &Ty {
    while let TyKind::Fn { cod, .. } = &ty.kind {
        ty = cod;
    }
    ty
}

/// Extract a syntactic head key from a type AST node, treating names in
/// `bound` (type/value parameters) as [`HeadKey::Wildcard`].
pub fn ty_head(ty: &Ty, bound: &[&str]) -> HeadKey {
    match &ty.kind {
        TyKind::Nat => HeadKey::Named("Nat".to_string()),
        TyKind::Vec { .. } => HeadKey::Named("Vec".to_string()),
        TyKind::Fin(_) => HeadKey::Named("Fin".to_string()),
        TyKind::Squash(_) => HeadKey::Named("Squash".to_string()),
        TyKind::Eq(..) => HeadKey::Named("=".to_string()),
        TyKind::Named { name, .. } => {
            if bound.contains(&name.as_str()) {
                HeadKey::Wildcard
            } else {
                HeadKey::Named(leaf_segment(name).to_string())
            }
        }
        TyKind::OfExpr(e) => expr_head(e, bound),
        TyKind::Univ { .. }
        | TyKind::Fn { .. }
        | TyKind::Ctx
        | TyKind::TyCode { .. }
        | TyKind::Code { .. }
        | TyKind::Splice { .. }
        | TyKind::TypeOf(_)
        | TyKind::Tuple { .. } => HeadKey::Wildcard,
    }
}

/// Extract a syntactic head key from an expression AST node (peeling
/// applications, type applications, ascriptions, and type-level lambdas such
/// as `λ (A: Type) => Result<A, E>`).
pub fn expr_head(expr: &Expr, bound: &[&str]) -> HeadKey {
    match &expr.kind {
        ExprKind::Var(name) => {
            if bound.contains(&name.as_str()) {
                HeadKey::Wildcard
            } else {
                HeadKey::Named(leaf_segment(name).to_string())
            }
        }
        ExprKind::App { head, .. } | ExprKind::TyApp { head, .. } => expr_head(head, bound),
        ExprKind::Dot { name, .. } => HeadKey::Named(leaf_segment(name).to_string()),
        ExprKind::Ascribe { expr, .. } => expr_head(expr, bound),
        ExprKind::TyLit(t) => ty_head(t, bound),
        ExprKind::Eq(..) => HeadKey::Named("=".to_string()),
        ExprKind::Lam { binders, body } => {
            let mut extended: Vec<&str> = bound.to_vec();
            for b in binders {
                extended.push(b.name.as_str());
            }
            expr_head(body, &extended)
        }
        _ => HeadKey::Wildcard,
    }
}

/// Use the same binder treatment on an instance and its instantiated ancestors.
/// A value parameter can stand for any operation, even under a different name.
pub(crate) fn instance_index_heads(inst: &heather_syntax::InstanceDecl, index: &[Expr]) -> Vec<HeadKey> {
    if index.is_empty() {
        return Vec::new();
    }
    let bound: Vec<_> = inst.tyvars.iter().map(|p| p.name.as_str())
        .chain(inst.valparams.iter().map(|p| p.name.as_str())).collect();
    index.iter().map(|expr| expr_head(expr, &bound)).collect()
}

fn csimp_lhs_head(ty: &Ty) -> HeadKey {
    let concl = peel_fn_cod(ty);
    match &concl.kind {
        TyKind::Eq(lhs, _) => expr_head(lhs, &[]),
        TyKind::OfExpr(e) => match &e.kind {
            ExprKind::Eq(lhs, _) => expr_head(lhs, &[]),
            _ => HeadKey::Wildcard,
        },
        _ => HeadKey::Wildcard,
    }
}

fn lookup_public_export(
    direct: &BTreeMap<String, SymbolEntry>,
    globs: &BTreeMap<String, BTreeSet<SymbolOrigin>>,
    name: &str,
) -> Option<SymbolEntry> {
    direct
        .get(name)
        .filter(|e| e.vis == Visibility::Public)
        .cloned()
        .or_else(|| {
            let set = globs.get(name)?;
            if set.len() == 1 {
                let origin = set.iter().next().expect("len 1").clone();
                Some(SymbolEntry {
                    name: name.to_string(),
                    origin,
                    vis: Visibility::Public,
                })
            } else {
                None
            }
        })
}

fn index_item(
    mod_name: &str,
    id: ItemId,
    item: &Item,
    local: &mut BTreeMap<String, SymbolEntry>,
    prefix_hooks: &mut BTreeMap<String, Vec<ItemId>>,
    generators: &mut Vec<ItemId>,
    use_instances: &mut Vec<ItemId>,
    member_bases: &mut BTreeSet<String>,
    registries: &mut RegistryHeadIndex,
    inductive_ctors: &mut BTreeMap<ItemId, Vec<String>>,
) {
    let mut add_sym = |name: String, kind: SymbolKind, vis: Visibility| {
        if let Some((_, tail)) = name.rsplit_once("::") {
            member_bases.insert(tail.to_string());
        }
        local.entry(name.clone()).or_insert_with(|| SymbolEntry {
            name,
            origin: SymbolOrigin { origin_module: mod_name.to_string(), item: id, kind },
            vis,
        });
    };

    match item {
        Item::Decl(d) => {
            let kind = match d.kind {
                DeclKind::Fn => SymbolKind::Fn,
                DeclKind::Theorem => SymbolKind::Theorem,
                DeclKind::Axiom => SymbolKind::Axiom,
            };
            add_sym(d.name.clone(), kind, d.visibility);

            if d.is_evidence {
                let bound: Vec<&str> = d.tyvars.iter().map(|t| t.name.as_str()).collect();
                let concl = peel_fn_cod(&d.result);
                let head = ty_head(concl, &bound);
                registries.evidence.entry(head).or_default().push(id);
            }
            if d.is_csimp {
                let head = csimp_lhs_head(&d.result);
                registries.cimps.entry(head).or_default().push(id);
            }
            if d.is_meta
                && let Some(slot) = &d.elaborates
            {
                registries
                    .meta_slots
                    .entry((slot.family.clone(), slot.name.clone()))
                    .or_default()
                    .push(id);
            }
        }
        Item::Inductive(ind) => {
            add_sym(ind.name.clone(), SymbolKind::Inductive, ind.visibility);
            let mut ctor_names = Vec::new();
            for ctor in &ind.ctors {
                if ind.is_record {
                    for f in &ctor.fields {
                        if let Some(fname) = &f.name {
                            registries.record_fields.insert(fname.clone());
                        }
                    }
                }
                if !ind.is_record || ctor.name != ind.name {
                    add_sym(ctor.name.clone(), SymbolKind::Ctor, ind.visibility);
                    ctor_names.push(ctor.name.clone());
                }
                let qualified = format!("{}::{}", ind.name, ctor.name);
                add_sym(qualified, SymbolKind::Ctor, ind.visibility);
            }
            if !ctor_names.is_empty() {
                inductive_ctors.insert(id, ctor_names);
            }
        }
        Item::Class(c) => {
            add_sym(c.name.clone(), SymbolKind::Class, c.visibility);
            for f in &c.fields {
                if let Some(fname) = &f.name {
                    registries.record_fields.insert(fname.clone());
                }
            }
            let child_leaf = leaf_segment(&c.name).to_string();
            for parent in &c.extends {
                registries
                    .class_extends
                    .entry(child_leaf.clone())
                    .or_default()
                    .insert(leaf_segment(&parent.name).to_string());
            }
            registries
                .classes
                .entry(child_leaf)
                .or_default()
                .push(id);
        }
        Item::Instance(inst) => {
            if inst.visibility != Visibility::Public {
                registries.item_vis.insert(id, inst.visibility);
            }
            let class_leaf = leaf_segment(&inst.class.name).to_string();
            registries.instance_class.insert(id, class_leaf.clone());
            if !inst.class.index.is_empty() {
                registries.instance_indices.insert(id, instance_index_heads(inst, &inst.class.index));
            }
            let bound: Vec<&str> = inst.tyvars.iter().map(|t| t.name.as_str()).collect();
            let carrier_head = inst
                .class
                .args
                .first()
                .map(|arg| ty_head(arg, &bound))
                .unwrap_or(HeadKey::Wildcard);
            registries
                .instances
                .entry((class_leaf, carrier_head))
                .or_default()
                .push(id);
        }
        Item::Designation(des) => {
            if des.visibility != Visibility::Public {
                registries.item_vis.insert(id, des.visibility);
            }
            let bound: Vec<&str> = des.tyvars.iter().map(String::as_str).collect();
            let carrier_head = ty_head(&des.carrier, &bound);
            registries
                .designations
                .entry((fixity_key(des.fixity), des.symbol.clone(), carrier_head))
                .or_default()
                .push(id);
        }
        Item::Datarepr(dr) => {
            add_sym(dr.name.clone(), SymbolKind::Datarepr, Visibility::Public);
            let spec_head = ty_head(&dr.spec, &[]);
            registries.datareprs.entry(spec_head).or_default().push(id);
        }
        Item::Impl(imp) => {
            registries
                .impls
                .entry((
                    leaf_segment(&imp.op).to_string(),
                    leaf_segment(&imp.repr).to_string(),
                ))
                .or_default()
                .push(id);
        }
        Item::Prefixed(p) => {
            add_sym(p.decl.name.clone(), SymbolKind::Prefixed, p.visibility);
            prefix_hooks.entry(p.decl.name.clone()).or_default().push(id);
            if matches!(&p.generator.kind, ExprKind::Var(g) if g == "register") {
                let bound: Vec<&str> = p.decl.tyvars.iter().map(|t| t.name.as_str()).collect();
                let ty_key = ty_head(&p.decl.result, &bound);
                registries.registered.entry(ty_key).or_default().push(id);
            }
        }
        Item::PrefixedRecord(p) => {
            add_sym(p.record.name.clone(), SymbolKind::PrefixedRecord, p.visibility);
            for ctor in &p.record.ctors {
                for f in &ctor.fields {
                    if let Some(fname) = &f.name {
                        registries.record_fields.insert(fname.clone());
                    }
                }
            }
            prefix_hooks.entry(p.record.name.clone()).or_default().push(id);
        }
        Item::Generate(_) => {
            generators.push(id);
        }
        Item::UseInstance(u) => {
            use_instances.push(id);
            registries.use_instance_targets.insert(id, u.target.clone());
        }
        Item::Import(_) => {}
    }
}

/// Whether a static [`SymbolKind`] matches a `NameKind` restriction (empty
/// slice accepts every kind).
pub(crate) fn symbol_kind_matches(sk: SymbolKind, kinds: &[crate::names::NameKind]) -> bool {
    if kinds.is_empty() {
        return true;
    }
    use crate::names::NameKind;
    match sk {
        SymbolKind::Fn => kinds.iter().any(|k| matches!(k, NameKind::Global | NameKind::Meta)),
        SymbolKind::Theorem | SymbolKind::Axiom => {
            kinds.iter().any(|k| matches!(k, NameKind::Global))
        }
        SymbolKind::Inductive | SymbolKind::Class | SymbolKind::Datarepr => {
            kinds.iter().any(|k| matches!(k, NameKind::Inductive))
        }
        SymbolKind::Ctor => kinds.iter().any(|k| matches!(k, NameKind::Ctor)),
        SymbolKind::Prefixed | SymbolKind::PrefixedRecord => true,
    }
}

/// Invert `registries.class_extends` into transitive `parent -> subclasses`
/// sets (`registries.class_subclasses`).
fn finalize_class_subclasses(registries: &mut RegistryHeadIndex) {
    if registries.class_extends.is_empty() {
        return;
    }
    let children: Vec<String> = registries.class_extends.keys().cloned().collect();
    for child in &children {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut stack: Vec<&str> = vec![child.as_str()];
        while let Some(cur) = stack.pop() {
            if let Some(parents) = registries.class_extends.get(cur) {
                for p in parents {
                    if seen.insert(p.as_str()) {
                        registries
                            .class_subclasses
                            .entry(p.clone())
                            .or_default()
                            .insert(child.clone());
                        stack.push(p.as_str());
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_syntax::parse_file;

    fn build_from_sources(sources: &[(&str, &str)]) -> R<DemandIndex> {
        let parsed: Vec<(&str, File)> = sources
            .iter()
            .map(|(name, src)| (*name, parse_file(src).expect("parse fixture")))
            .collect();
        let refs: Vec<(&str, &File)> = parsed.iter().map(|(n, f)| (*n, f)).collect();
        DemandIndex::build(&refs, &[])
    }

    #[test]
    fn automatic_induction_indexes_only_measured_calls_in_the_statement() {
        let file = parse_file(r#"
fn other(n: Nat) -> Nat decreases n { n }
fn drain(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => drain(k) }
}
owned fn scan(n: Nat) -> Nat {
    let mut i = n;
    let mut acc: Nat = 0;
    while 1 <= i decreases i { i := i - 1; acc := acc + 1; }
    acc
}
theorem bound(n: Nat): drain(n) <= n { by verify_loop() }
theorem step(): (i, acc: Nat) -> scan::run(i, acc) = scan::State(0, acc + i) { by solver_loop::verify_loop() }
theorem unrelated(n: Nat): other(n) = n { refl }
"#).unwrap();
        assert_eq!(DemandIndex::induction_heads(&file), BTreeSet::from(["drain".into(), "scan::run".into()]));
    }

    #[test]
    fn visibility_fixpoint_converges_across_cyclic_reexports_and_glob_clashes() {
        // a <-> b cyclic imports + c re-exports both via `export import`, with
        // a glob clash on `shared` resolved in `d` via explicit `export a::{shared}`.
        let idx = build_from_sources(&[
            (
                "a",
                "import b;\nfn only_a() → Nat { 1 }\nfn shared() → Nat { 2 }\n",
            ),
            (
                "b",
                "import a;\nexport import a;\nfn only_b() → Nat { 3 }\nfn shared() → Nat { 4 }\n",
            ),
            (
                "c",
                "export import a;\nexport import b;\n",
            ),
            (
                "d",
                "export import a;\nexport import b;\nexport a::{shared};\n",
            ),
        ])
        .unwrap();

        let a = idx.by_name["a"];
        let b = idx.by_name["b"];
        let c = idx.by_name["c"];
        let d = idx.by_name["d"];

        // Cyclic ordinary closures contain both `a` and `b`.
        assert!(idx.modules[a].ordinary_closure.contains(&b));
        assert!(idx.modules[b].ordinary_closure.contains(&a));

        // `a` sees `only_b` from `b`; `b` sees `only_a` from `a`.
        assert!(matches!(idx.resolve_bare(a, "only_b"), LookupOutcome::Found(e) if e.origin.origin_module == "b"));
        assert!(matches!(idx.resolve_bare(b, "only_a"), LookupOutcome::Found(e) if e.origin.origin_module == "a"));

        // `b`'s local `shared` beats `a`'s unlisted `shared` (both in `b`'s scope and `b`'s export).
        assert!(matches!(idx.resolve_bare(b, "shared"), LookupOutcome::Found(e) if e.origin.origin_module == "b"));

        // In `c`, `only_a` has one canonical origin (`a`) even though it arrives
        // via both `a` and `b`'s `export import a;`, so it re-exports cleanly.
        assert!(idx.modules[c].exported.contains_key("only_a"));
        assert!(idx.modules[c].exported.contains_key("only_b"));
        // `shared` has two distinct origins (`a` and `b`), so `c`'s glob drops it.
        assert!(!idx.modules[c].exported.contains_key("shared"));
        // In `d`, explicit `export a::{shared};` overrides the glob clash.
        assert_eq!(idx.modules[d].exported["shared"].origin.origin_module, "a");
    }

    #[test]
    fn visibility_enforces_priv_pkg_and_tactic_isolation() {
        let idx = build_from_sources(&[
            (
                "pkg/inner",
                "pkg module;\npub fn pub_fn() → Nat { 0 }\npkg fn pkg_fn() → Nat { 1 }\npriv fn priv_fn() → Nat { 2 }\n",
            ),
            (
                "pkg",
                "import self::inner;\nimport tac for tactics;\nfn root_fn() → Nat { 3 }\n",
            ),
            (
                "tac",
                "fn helper_tactic() → Nat { 4 }\n",
            ),
            (
                "client",
                "import pkg;\n",
            ),
        ])
        .unwrap();

        let pkg = idx.by_name["pkg"];
        let tac = idx.by_name["tac"];
        let client = idx.by_name["client"];

        // `pkg` can see `pkg_fn` and `pub_fn` from `pkg/inner`, but not `priv_fn`.
        assert!(matches!(idx.resolve_bare(pkg, "pub_fn"), LookupOutcome::Found(_)));
        assert!(matches!(idx.resolve_bare(pkg, "pkg_fn"), LookupOutcome::Found(_)));
        assert_eq!(idx.resolve_bare(pkg, "priv_fn"), LookupOutcome::NotFound);

        // `tac` is in `pkg`'s tactic closure, NOT in `pkg`'s or `client`'s ordinary closure.
        assert!(!idx.modules[pkg].ordinary_closure.contains(&tac));
        assert!(idx.modules[pkg].tactic_closure.contains(&tac));
        assert!(!idx.modules[client].ordinary_closure.contains(&tac));
        assert_eq!(idx.resolve_bare(pkg, "helper_tactic"), LookupOutcome::NotFound);

        // External client importing `pkg/inner` (`pkg module;`) is rejected.
        let bad = build_from_sources(&[
            ("pkg/inner", "pkg module;\nfn x() → Nat { 0 }\n"),
            ("client", "import pkg::inner;\n"),
        ]);
        assert!(bad.is_err());
    }

    #[test]
    fn registry_head_index_handles_stdlib_shapes_and_hooks() {
        let idx = build_from_sources(&[
            (
                "defs",
                r#"
class Cmp<A> { le: A → A → Type }
class Bind<M: Type → Type> { bind: Nat }
class Default<A> { default: A }
inductive SInt(w: Nat) { MkSInt(v: Nat) }
inductive Result<A, E> { Ok(v: A), Err(e: E) }
designation + at Nat := Nat::add
instance(k: Nat) Cmp<SInt(k + 1)> { le := λ x y => x = y }
instance<E> Bind<λ (A: Type) => Result<A, E>> { bind := 0 }
instance<A> Default<A> { default := 0 }
evidence theorem SInt::ev({n: Nat}, h: n = n): SInt(n) { refl }
register def my_rule: FrameRule = 0;
csimp theorem rev_fast(xs: List<Nat>): xs.rev() = xs { refl }
datarepr I8 for SInt(8) { R := Nat, abs := λ x => x }
meta fn map_code(g: Ctx) for vec.map → Nat { 0 }
runtime fn fast_step(x: Nat) → Nat { x }
generate congruences(SInt);
"#,
            ),
            ("user", "import defs;\n"),
        ])
        .unwrap();

        let defs = idx.by_name["defs"];
        let user = idx.by_name["user"];

        // Instance heads: `Cmp<SInt(k + 1)>` indexed under `("Cmp", Named("SInt"))`,
        // `Bind<λ A => Result<A, E>>` under `("Bind", Named("Result"))`,
        // `Default<A>` under `("Default", Wildcard)` (matches any carrier query).
        assert_eq!(idx.instance_candidates(user, "Cmp", Some("SInt")).len(), 1);
        assert_eq!(idx.instance_candidates(user, "Cmp", Some("Nat")).len(), 0);
        assert_eq!(idx.instance_candidates(user, "Bind", Some("Result")).len(), 1);
        assert_eq!(idx.instance_candidates(user, "Default", Some("Nat")).len(), 1);
        assert_eq!(idx.instance_candidates(user, "Default", Some("SInt")).len(), 1);

        // Designations, evidence, register def, csimp, datarepr, meta slots.
        assert_eq!(idx.designation_candidates(user, OpFixity::Infix, "+", Some("Nat")).len(), 1);
        assert_eq!(idx.evidence_candidates(user, Some("SInt")).len(), 1);
        assert_eq!(idx.registered_candidates(user, Some("FrameRule")).len(), 1);
        assert_eq!(idx.csimp_candidates(user, Some("rev")).len(), 1);
        assert_eq!(idx.datarepr_candidates(user, Some("SInt")).len(), 1);
        assert_eq!(idx.meta_slot_candidates(user, "vec", "map").len(), 1);

        // Prefixed hook (`fast_step::program`) and Generate fallback hook.
        assert!(matches!(
            idx.resolve_bare(user, "fast_step::program"),
            LookupOutcome::NeedsPrefixed(ids) if ids.len() == 1
        ));
        assert_eq!(
            idx.resolve_bare(user, "generated_congruence_lemma"),
            LookupOutcome::NeedsGenerators(vec![defs])
        );
    }
}
