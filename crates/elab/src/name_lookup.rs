//! Name lookup's part of the elaborator: resolving a written name and reading the world's globals.

use heather_kernel::typing;
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc;
use heather_kernel::term::{GlobalBinding, GlobalCtx, LocalCtx, Term, Type};

use heather_syntax::{Expr, ExprKind, Item, Span};

use crate::{Elaborator, R, err, lint, names, recursion, with_self_shadow_note};
use crate::application::ParamMeta;
use crate::context::Cx;
use crate::diagnostics::{ElabError, LintFix, Warning};
use crate::gendefs::GeneratedDefs;
use crate::lint::Lint;
use crate::names::{NameKind, NameRes, qkey, split_qual};
use crate::recursion::SelfRef;

/// Name lookup's part of the elaborator: resolving a written name and reading the world's globals.
pub(crate) struct NameLookup<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for NameLookup<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl NameLookup<'_> {
    /// [`Elaborator::resolve_name`] without the surface refusal: what the *tables*
    /// say. The alias's target is looked up through this — a designed path
    /// resolves to a declaration whose own name is not spellable, which is the
    /// whole point of the alias (design §5).
    pub(crate) fn resolve_declared(&self, name: &str) -> NameRes {
        self.resolve_declared_kinds(name, names::ANY_KIND)
    }

    fn resolve_declared_kinds(&self, name: &str, kinds: &[NameKind]) -> NameRes {
        let scopes = self.scope.resolution_scopes.borrow();
        // Omega's generated certificate may explicitly name its library
        // dependencies. This overlay applies to this qualified lookup only:
        // it neither opens bare names nor changes the caller's saved imports.
        if (self.scope.omega_depth.get() > 0 || self.scope.ring_depth.get() > 0)
            && let Some((module, base)) = split_qual(name)
            && matches!(module, "omega" | "nat" | "int" | "logic" | "list" | "ring" | "linarith")
            && self.names.declares(module, base)
        {
            let detail = if self.scope.omega_depth.get() > 0 {
                "used by `omega` certificate"
            } else {
                "used by `ring`/`linarith` certificate"
            };
            self.record_import_feature(module, detail);
            return NameRes::Found(module.to_string());
        }
        // An evidence rule the search proposes is cited by its key on the
        // caller's behalf, as a certificate names its dependencies above. Its
        // module need only be in the import closure: a rule reaches a file
        // through the module that imports it (`field_division`'s sign rules
        // are `ordered_sign`'s), as an instance does, and the caller never
        // wrote its name.
        if self.scope.rule_citation.borrow().as_deref() == Some(name)
            && let Some((module, base)) = split_qual(name)
            && self.names.declares(module, base)
            && self.names.reaches(module)
        {
            self.record_import_reached_name(module, base, name);
            return NameRes::Found(module.to_string());
        }
        // A registered value is cited by its key on the caller's behalf by
        // `registered(T)` (docs/metaprogramming/registered-values-design.md), as an evidence
        // rule is above: its module need only be in the import closure.
        if let Some((module, base)) = split_qual(name)
            && self.traits.is_registered(name)
            && self.names.declares(module, base)
            && self.names.reaches(module)
        {
            self.record_import_reached_name(module, base, name);
            return NameRes::Found(module.to_string());
        }
        if self.demand_with(|d, active, tac| d.check_static_name(active, name, kinds, tac)) {
            return NameRes::NotFound;
        }
        let res = self.names
            .resolve_kinds(scopes.last().map(Rc::as_ref), name, kinds, |m, ty, ctor| {
                self.types
                    .inductive(&qkey(m, ty))
                    .is_some_and(|i| i.ctors.iter().any(|c| c.name == ctor))
            });
        match res {
            NameRes::Ambiguous(modules) => match self.same_generated(name, &modules) {
                Some(m) => {
                    let active = scopes.last().map_or(self.names.scope(), Rc::as_ref);
                    if active.module == self.names.module() {
                        let in_tactic = scopes.last().is_some()
                            && active.tactics.is_empty()
                            && !self.names.scope().tactics.is_empty();
                        self.record_import_name_resolution(active, name, &m, in_tactic);
                    }
                    NameRes::Found(m)
                }
                None => NameRes::Ambiguous(modules),
            },
            // A cited *class*'s bare name, where nothing in scope is called
            // that: the class a tactic's generated instance cites
            // (`host::publish_instance_member`) is then spelled as a written
            // instance spells it, in its head and its members' owner. An
            // evidence rule is a lemma, never a class, so a search's
            // citation opens no bare name.
            NameRes::NotFound if !name.contains("::") => {
                let cited = self.scope.rule_citation.borrow();
                let class = cited.as_deref().filter(|key| self.traits.class(key).is_some());
                match class.and_then(split_qual) {
                    Some((module, base)) if base == name && self.names.declares(module, base) && self.names.reaches(module) => {
                        self.record_import_reached_name(module, base, name);
                        NameRes::Found(module.to_string())
                    }
                    _ => {
                        let truly_absent = kinds == names::ANY_KIND
                            || matches!(
                                self.names.resolve_kinds(
                                    scopes.last().map(Rc::as_ref),
                                    name,
                                    names::ANY_KIND,
                                    |m, ty, ctor| {
                                        self.types
                                            .inductive(&qkey(m, ty))
                                            .is_some_and(|i| i.ctors.iter().any(|c| c.name == ctor))
                                    },
                                ),
                                NameRes::NotFound
                            );
                        if truly_absent {
                            self.demand_with(|d, active, tac| d.check_prefixed_name(active, name, tac));
                        }
                        NameRes::NotFound
                    }
                }
            }
            NameRes::NotFound => {
                let truly_absent = kinds == names::ANY_KIND
                    || matches!(
                        self.names.resolve_kinds(
                            scopes.last().map(Rc::as_ref),
                            name,
                            names::ANY_KIND,
                            |m, ty, ctor| {
                                self.types
                                    .inductive(&qkey(m, ty))
                                    .is_some_and(|i| i.ctors.iter().any(|c| c.name == ctor))
                            },
                        ),
                        NameRes::NotFound
                    );
                if truly_absent {
                    self.demand_with(|d, active, tac| d.check_prefixed_name(active, name, tac));
                }
                NameRes::NotFound
            }
            NameRes::Found(module) => {
                if let Some(limit) = self.pass.psi_limit {
                    let base = if self.names.declares(&module, name) {
                        name
                    } else {
                        Self::base_name(name)
                    };
                    let origin = self.names.origin(&module, base).unwrap_or(module.as_str());
                    if self
                        .names
                        .global(&qkey(origin, base))
                        .is_some_and(|info| info.abs >= limit)
                    {
                        return NameRes::NotFound;
                    }
                }
                let active = scopes.last().map_or(self.names.scope(), Rc::as_ref);
                if active.module == self.names.module() {
                    let in_tactic = scopes.last().is_some()
                        && active.tactics.is_empty()
                        && !self.names.scope().tactics.is_empty();
                    self.record_import_name_resolution(active, name, &module, in_tactic);
                }
                NameRes::Found(module)
            }
            NameRes::NoSuchQualifier(q) => {
                self.demand_with(|d, active, tac| d.check_prefixed_name(active, name, tac));
                NameRes::NoSuchQualifier(q)
            }
            other => other,
        }
    }

    /// A generated theorem (`f#induct`, `f#Cons`) that two imported modules
    /// each built for a function neither of them declares
    /// (docs/tactics/functional-induction-design.md §6): built from the same
    /// written function by the same generator, so the copies have one
    /// statement, and either is the theorem. The first module's, when every
    /// copy's interface (parameters and statement) is the same; `None`, and
    /// the ordinary ambiguity, otherwise. Nothing here is trusted: a use is
    /// checked against the statement it names.
    fn same_generated(&self, name: &str, modules: &[String]) -> Option<String> {
        if !name.contains('#') || modules.len() < 2 {
            return None;
        }
        let interface = |m: &str| -> Option<Vec<u8>> {
            // A member (`List::foldl#induct`) declares the qualified string.
            let base = if self.names.declares(m, name) { name } else { Self::base_name(name) };
            let info = self.names.global(&qkey(m, base))?;
            let decl = self.names.surface_lazy_in(m, base)?;
            decl.is_theorem()
                .then(|| crate::module_image::encode_interface_signature(&info.params, Some(decl)))
        };
        let first = interface(&modules[0])?;
        modules[1..].iter().all(|m| interface(m).as_ref() == Some(&first)).then(|| modules[0].clone())
    }

    /// The base half of a written name — `nat::Nat::sub` and `sub` both name `sub`.
    fn base_name(name: &str) -> &str {
        split_qual(name).map(|(_, b)| b).unwrap_or(name)
    }

    /// [`recursion::elab_self_call`], with a refusal *of the call* — one at
    /// the call itself or one naming the callee, not an error inside an
    /// argument that happens to surface here — noted with the global the
    /// written name hides ([`Self::self_shadow_note`]).
    pub(crate) fn self_call_noted(&self, cx: &Cx, written: &str, args: &[Expr], explicit: bool, span: Span) -> R<(Term, Type, Level)> {
        recursion::elab_self_call(self.0, cx, args, explicit, span).map_err(|e| {
            let ElabError::Elab { msg, span: at } = &e else { return e };
            let selfref = cx.selfref.as_ref().expect("a self-call has a self-reference");
            if *at != span && !msg.contains(&format!("`{}`", selfref.name)) {
                return e;
            }
            let note = self.self_shadow_note(selfref, written);
            with_self_shadow_note(e, note.as_deref())
        })
    }

    /// Inside a member `T::name`, the bare `name` is the member's own
    /// self-reference, checked before any global, so a top-level `name` is
    /// hidden there. When `written` is that bare spelling and a declaration
    /// of the name does resolve outside the member, the note naming it and
    /// the qualified spelling that reaches it
    /// (issues/self-reference-hides-same-named-global.md). `None` for a
    /// non-member, the qualified spelling, or a name nothing else declares.
    pub(crate) fn self_shadow_note(&self, selfref: &SelfRef, written: &str) -> Option<String> {
        if selfref.name == selfref.written_name || written != selfref.name {
            return None;
        }
        let _pause = self.pass.demand.as_ref().map(|d| d.pause());
        let key = self.key_of(self.instance_alias(written))?;
        if key == selfref.written_name || key.ends_with(&format!("::{}", selfref.written_name)) {
            return None;
        }
        // The module-qualified spelling, offered only when it reaches the
        // same declaration from here.
        let reach = split_qual(&key)
            .map(|(module, _)| qkey(&crate::names::surface_module_name(module), written))
            .filter(|spelling| self.key_of(spelling).as_deref() == Some(key.as_str()));
        let member = &selfref.written_name;
        let shown = crate::names::display_key(&key);
        let hides = format!(
            "note: inside the member `{member}`, the bare name `{written}` is `{member}` itself \
             (its self-reference), which hides the declaration `{shown}`"
        );
        Some(match reach {
            Some(spelling) => format!("{hides}; write `{spelling}` to reach it"),
            None => hides,
        })
    }

    /// [`Elaborator::key_of`] with the candidate set restricted by declaration kind.
    /// See [`Elaborator::lookup_inductive`] for the one restricted caller and why
    /// the restriction is licensed there and nowhere else.
    pub(crate) fn key_of_kinds(&self, name: &str, kinds: &[NameKind]) -> Option<String> {
        // A registered instance's global, by its key: generated, unwritable
        // (`#`), and reachable wherever its instance is, which is the whole
        // run's closure (docs/infrastructure/module-dag-design.md §2) and not only the
        // modules this one names. A child instance fills an inherited field
        // from a parent registered in a module it never imported
        // (`algebra`'s `CommMonoidRel<Nat>(RelId, add)` under `semiring`'s
        // `CommSemiring<Nat>`).
        if name.contains('#')
            && split_qual(name).is_some()
            && self
                .names
                .global(name)
                .is_some_and(|info| self.pass.psi_limit.is_none_or(|limit| info.abs < limit))
        {
            if self.access_refusal(name, name).is_some() {
                return None;
            }
            if let Some((module, base)) = split_qual(name) {
                self.record_import_reached_name(module, base, name);
            }
            return Some(name.to_string());
        }
        if let Some(k) = self.key_of_declared_kinds(name, kinds) {
            return self.access_refusal(&k, name).is_none().then_some(k);
        }
        // A designed spelling is a fallback, never a second reading of
        // a name that already resolved.
        match self.access_key(name, None, kinds) {
            Ok(None) => {}
            Ok(key) => return key,
            Err(_) => return None,
        }
        // `f::unfold`, the unfolding equation's designed spelling, is the
        // declared `f_unfold` (docs/language/recursion/decreases-unfolding-design.md §2), which
        // stays a deprecated spelling of it.
        if let Some(base) = name.strip_suffix("::unfold")
            && let Some(k) = self.key_of_kinds(&format!("{base}_unfold"), kinds)
        {
            return Some(k);
        }
        // A designed path under its module's name, `m::f::rec` or
        // `pkg::sub::f::rec`: the module's own `f::rec`, as `m::f` is `m`'s `f`.
        let mut cursor = name;
        while let Some((head, tail)) = cursor.split_once("::") {
            let prefix_len = name.len() - cursor.len() + head.len();
            let mod_part = &name[..prefix_len];
            if !self.access_targets(tail).is_empty() {
                let canon = crate::names::canonical_module_name(mod_part);
                if let Some(k) = self.access_key(tail, Some(&canon), kinds).ok()? {
                    return Some(k);
                }
                if canon != mod_part
                    && let Some(k) = self.access_key(tail, Some(mod_part), kinds).ok()?
                {
                    return Some(k);
                }
            }
            cursor = tail;
        }
        None
    }

    /// Resolve a designed spelling through the ordinary scope and ambiguity
    /// rules for its minted names. An unrelated declaration of the same name
    /// cannot acquire the alias. Two different minted names reaching the
    /// same path are ambiguous too, unless a local declaration wins.
    pub(crate) fn access_key(
        &self, path: &str, prefix: Option<&str>, kinds: &[NameKind],
    ) -> Result<Option<String>, Vec<String>> {
        let mut found = None;
        let mut origins = Vec::new();
        for key in self.access_targets(path) {
            let Some((module, minted)) = split_qual(key) else { continue };
            let qualified = prefix.map(|p| qkey(p, minted));
            let written = qualified.as_deref().unwrap_or(minted);
            match self.resolve_declared_kinds(written, kinds) {
                NameRes::Found(m) if m == module && self.names.resolved_base(&m, written) == minted => {}
                // The minted spelling may also be an ordinary declaration
                // in another import. Count only origins granting this path,
                // rechecking the qualified reference for visibility.
                NameRes::Ambiguous(modules) if modules.iter().any(|m| self.names.origin(m, minted) == Some(module))
                    && matches!(self.resolve_declared_kinds(key, kinds), NameRes::Found(m) if m == module) => {}
                // A query for a local found proof under a type member can
                // be in a scope where the qualifier does not reach it.
                _ if prefix.is_none() && module == self.names.module() && minted.contains('#')
                    && self.names.global(key).is_some_and(|info| self.pass.psi_limit.is_none_or(|limit| info.abs < limit)) => {}
                _ => continue,
            }
            if prefix.is_none() && module == self.names.module() {
                return Ok(Some(key.clone()));
            }
            origins.push(module.to_string());
            found = Some(key.clone());
        }
        if origins.len() > 1 {
            origins.sort();
            origins.dedup();
            return Err(origins);
        }
        Ok(found)
    }

    fn key_of_declared_kinds(&self, name: &str, kinds: &[NameKind]) -> Option<String> {
        match self.resolve_declared_kinds(name, kinds) {
            NameRes::Found(m) => {
                // `resolved_base` handles bare names (`x`), member names
                // (`List::nth`), constructors (`Option::None`), short-qualified
                // names (`dfa::Dfa::run`), and multi-segment module paths
                // (`regex::dfa::Dfa::run`) uniformly.
                Some(qkey(&m, self.names.resolved_base(&m, name)))
            }
            _ => None,
        }
    }

    /// Inside a member of `T` (`fn T::f`), a bare name may name `T`'s other
    /// members: `cong_cons` for `List::cong_cons` inside `List::append_assoc`
    /// (docs/language/sections-design.md §6). The member joins the candidate set with
    /// the same rank as every other reading, so when the bare name also
    /// resolves on its own the two are ambiguous (`Err`, the message): a
    /// precedence either way would let a library's growth reinterpret checked
    /// text (docs/language/modules-design.md §8). Only a declared member counts, never
    /// the constructor reading of `T::C`. It is consulted only where a written
    /// expression enters elaboration ([`Self::owner_rewrite`]), so the
    /// elaborator's own lookups of library names, and receiver dispatch's
    /// ambient readings, are untouched.
    fn owner_member(&self, name: &str) -> Result<Option<String>, String> {
        let Some(owner) = self.scope.member_owner.as_deref() else { return Ok(None) };
        if name.contains("::") || self.scope.instance_scope.iter().any(|(base, _)| base == name) {
            return Ok(None);
        }
        let full = format!("{owner}::{name}");
        let NameRes::Found(m) = self.resolve_declared(&full) else { return Ok(None) };
        if !self.names.declares(&m, &full) {
            return Ok(None);
        }
        match self.resolve_declared(name) {
            NameRes::NotFound | NameRes::NoSuchQualifier(_) | NameRes::Restricted(_) => Ok(Some(full)),
            NameRes::Found(other) => {
                let m_surf = crate::names::surface_module_name(&m);
                let o_surf = crate::names::surface_module_name(&other);
                Err(format!(
                    "`{name}` is ambiguous here: inside a member of `{owner}` it can name \
                     `{owner}::{name}` (`{m_surf}`) or `{name}` (`{o_surf}`). Write `{owner}::{name}` \
                     for the member, or qualify the other (`{o_surf}::{name}`) \
                     (docs/language/sections-design.md §6)"
                ))
            }
            NameRes::Ambiguous(origins) => Err(format!(
                "`{name}` is ambiguous here: inside a member of `{owner}` it can name \
                 `{owner}::{name}` (`{}`), and it is also declared in {}. Qualify it \
                 (docs/language/sections-design.md §6)",
                crate::names::surface_module_name(&m),
                origins.iter().map(|o| format!("`{}`", crate::names::surface_module_name(o))).collect::<Vec<_>>().join(" and ")
            )),
        }
    }

    /// A bare written name, or the bare head of a written call, that names a
    /// sibling member ([`Self::owner_member`]) is rewritten to its qualified
    /// spelling before the expression is elaborated, so every route after it
    /// (implicit masks, receivers, deferral) sees the declaration's own name.
    /// Locals, aliases and the declaration's own name shadow it, as they
    /// shadow every global.
    pub(crate) fn owner_rewrite(&self, cx: &Cx, e: &Expr) -> R<Option<Expr>> {
        if self.scope.member_owner.is_none() {
            return Ok(None);
        }
        let (name, span) = match &e.kind {
            ExprKind::Var(n) => (n, e.span),
            ExprKind::App { head, .. } => match &head.kind {
                ExprKind::Var(n) => (n, head.span),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        if cx.names.iter_inner().any(|n| n == name)
            || cx.aliases.iter_inner().any(|a| a.name == *name)
            || cx.selfref.as_ref().is_some_and(|s| s.matches(name))
        {
            return Ok(None);
        }
        let full = match self.owner_member(name) {
            Ok(Some(full)) => full,
            Ok(None) => return Ok(None),
            Err(msg) => return err(msg, span),
        };
        let mut out = e.clone();
        match &mut out.kind {
            ExprKind::Var(n) => *n = full,
            ExprKind::App { head, .. } => head.kind = ExprKind::Var(full),
            _ => unreachable!(),
        }
        Ok(Some(out))
    }

    fn is_generated_member(&self, name: &str) -> bool {
        self.key_of_declared_kinds(name, names::ANY_KIND)
            .is_some_and(|k| self.access_refusal(&k, name).is_some())
    }

    /// Expected-type (introduction-shaped) member resolution in checking
    /// position (`issues/type-owned-namespaces.md`,
    /// `docs/language/modules-design.md` §8): when a bare unqualified name
    /// (as a value, unsaturated function, type application, or call head —
    /// including `refl(…)` and bare `refl` after built-in `=` reflexivity
    /// declines) has no local/alias/self-ref/instance binding and no visible
    /// bare declaration in scope, look up `Owner::name` where `Owner` is the
    /// subject of `expected` (after peeling leading `Π`/`UPi`/`TyPi`/`CtxPi`).
    ///
    /// Strictly a fallback guarded by the two invariants of
    /// `docs/language/modules-design.md` §8:
    /// 1. **Fallback, never first:** locals, aliases, self-references,
    ///    instance-scope bindings, built-ins, and any visible bare declaration
    ///    (unique or ambiguous) all make this route stand down.
    /// 2. **Zero hot-path cost:** an O(1) `member_bases` probe runs before
    ///    any bare resolution or `whnf` on `expected`.
    /// 3. **Pre-`whnf` + post-`whnf` subject extraction:** checking `Type::El`
    ///    before `whnf` preserves predicate `fn P(…) -> Type` heads (`Le(n, n)`
    ///    → `Le::refl`); checking `whnf` as well reaches underlying owners
    ///    through type aliases, reporting ambiguity if both own distinct
    ///    members of the same name.
    pub(crate) fn expected_type_member_rewrite(
        &self,
        cx: &Cx,
        e: &Expr,
        expected: &Type,
        span: Span,
    ) -> R<Option<Expr>> {
        let Some((name, head_span, is_app)) = expected_member_head(e) else {
            return Ok(None);
        };
        if name.contains("::") || is_builtin_surface_name(name, is_app) {
            return Ok(None);
        }
        if cx.names.iter_inner().any(|n| n == name)
            || cx.aliases.iter_inner().any(|a| a.name == *name)
            || cx.selfref.as_ref().is_some_and(|s| s.matches(name))
            || self.scope.instance_scope.iter().any(|(base, _)| base == name)
        {
            return Ok(None);
        }
        // O(1) fast-path guard before touching `resolve_declared` or `whnf`.
        if !self.names.has_member_base(name)
            && !self.demand_with(|d, active, tac| d.has_member_base(active, name, tac))
        {
            return Ok(None);
        }
        // Invariant 2 (shrink, never reinterpret): stand down if ANY visible
        // bare non-member declaration (unique or ambiguous) is in scope, or if
        // a forward bare declaration was just demanded.
        match self.resolve_declared(name) {
            NameRes::Found(_) | NameRes::Ambiguous(_) => return Ok(None),
            NameRes::NotFound | NameRes::NoSuchQualifier(_) | NameRes::Restricted(_) => {}
        }
        if self.pass.demand.as_ref().is_some_and(|d| d.has_pending()) {
            return Ok(None);
        }
        let owners = self.expected_type_owners(cx, expected, span);
        if owners.is_empty() {
            return Ok(None);
        }
        let mut hits: Vec<(String, String)> = Vec::new();
        let mut restricted: Option<String> = None;
        for (owner, origin) in owners {
            let member = format!("{owner}::{name}");
            match self.resolve_name(&member) {
                NameRes::Found(m) => {
                    if self.names.declares_as(&m, &member, &[NameKind::Global, NameKind::Meta]) {
                        let key = qkey(&m, &member);
                        if !hits.iter().any(|(k, _)| *k == key) {
                            hits.push((key, member));
                        }
                    }
                }
                NameRes::Ambiguous(_) => {
                    return Err(self.name_miss(&member, String::new(), head_span));
                }
                NameRes::Restricted(msg) => {
                    if !self.is_generated_member(&member) {
                        restricted.get_or_insert(msg);
                    }
                }
                NameRes::NotFound | NameRes::NoSuchQualifier(_) => {
                    if self.pass.demand.as_ref().is_some_and(|d| d.has_pending()) {
                        return Ok(None);
                    }
                    // When the owner type itself is only reached qualified
                    // (e.g. `a::Foo` via written path or closure without `import a;`),
                    // look up `a::Foo::name` using its declaring module.
                    if let Some(origin_mod) = origin {
                        let mod_qualified = format!(
                            "{}::{member}",
                            crate::names::surface_module_name(&origin_mod)
                        );
                        match self.resolve_name(&mod_qualified) {
                            NameRes::Found(m) => {
                                if self
                                    .names
                                    .declares_as(&m, &member, &[NameKind::Global, NameKind::Meta])
                                {
                                    let key = qkey(&m, &member);
                                    if !hits.iter().any(|(k, _)| *k == key) {
                                        hits.push((key, mod_qualified));
                                    }
                                }
                            }
                            NameRes::Ambiguous(_) => {
                                return Err(self.name_miss(&mod_qualified, String::new(), head_span));
                            }
                            NameRes::Restricted(msg) => {
                                if !self.is_generated_member(&mod_qualified) {
                                    restricted.get_or_insert(msg);
                                }
                            }
                            NameRes::NotFound | NameRes::NoSuchQualifier(_) => {
                                if self.pass.demand.as_ref().is_some_and(|d| d.has_pending()) {
                                    return Ok(None);
                                }
                            }
                        }
                    }
                }
            }
        }
        match hits.as_slice() {
            [] => match restricted {
                Some(msg) => err(msg, head_span),
                None => Ok(None),
            },
            [(_, spelling)] => Ok(Some(rewrite_expected_member_head(e, spelling.clone()))),
            _ => {
                hits.sort_by(|a, b| a.1.cmp(&b.1));
                let list = hits
                    .iter()
                    .map(|(_, s)| format!("`{s}`"))
                    .collect::<Vec<_>>()
                    .join(" and ");
                err(
                    format!(
                        "`{name}` is ambiguous at this expected type: it can name {list} — \
                         qualify the one you meant"
                    ),
                    head_span,
                )
            }
        }
    }

    /// Collect candidate `(owner_name, origin_module)` subjects from `expected`
    /// after peeling leading function/universe/meta quantifiers. Inspects the
    /// unreduced type first (preserving `fn P(…) -> Type` predicate heads and
    /// `Vec`/`Fin`), and consults `whnf` when the head is not already a
    /// concrete structural/nominal type.
    fn expected_type_owners(
        &self,
        cx: &Cx,
        expected: &Type,
        span: Span,
    ) -> Vec<(String, Option<String>)> {
        let (peeled_cx, cod, entered_meta) = self.peel_expected_pis(cx, expected);
        let mut owners: Vec<(String, Option<String>)> = Vec::new();
        let is_concrete = match self.direct_subject_owner(&cod) {
            Some((owner, origin, concrete)) => {
                owners.push((owner, origin));
                concrete
            }
            None => false,
        };
        if !is_concrete && !entered_meta
            && let Ok(reduced) = self.whnf(&peeled_cx, &cod, span)
        {
            let (_, reduced_cod, _) = self.peel_expected_pis(&peeled_cx, &reduced);
            if let Some((owner, origin, _)) = self.direct_subject_owner(&reduced_cod)
                && !owners.iter().any(|(existing, _)| existing == &owner)
            {
                owners.push((owner, origin));
            }
        }
        owners
    }

    /// Peel leading `Pi`, `UPi`, `TyPi`, `CtxPi` quantifiers, pushing dummy
    /// binders for each `Pi` so subsequent `whnf` calls remain well-scoped.
    fn peel_expected_pis(&self, cx: &Cx, ty: &Type) -> (Cx, Type, bool) {
        let mut inner = cx.clone();
        let mut cur = ty.clone();
        let mut entered_meta = false;
        loop {
            let next = match &cur {
                Type::Pi { dom_level, dom, cod, .. } => {
                    inner.push("#expected_pi".to_string(), (**dom).clone(), dom_level.clone());
                    (**cod).clone()
                }
                Type::UPi { body, .. } | Type::TyPi { body, .. } | Type::CtxPi { body, .. } => {
                    entered_meta = true;
                    (**body).clone()
                }
                Type::El { .. } => {
                    let unspelled = self.unspell_here(&cur);
                    let dec = crate::inductive::decoded(unspelled.as_ref().unwrap_or(&cur));
                    match &*dec {
                        Type::Pi { dom_level, dom, cod, .. } => {
                            inner.push(
                                "#expected_pi".to_string(),
                                (**dom).clone(),
                                dom_level.clone(),
                            );
                            (**cod).clone()
                        }
                        Type::UPi { body, .. }
                        | Type::TyPi { body, .. }
                        | Type::CtxPi { body, .. } => {
                            entered_meta = true;
                            (**body).clone()
                        }
                        _ => break,
                    }
                }
                _ => break,
            };
            cur = next;
        }
        (inner, cur, entered_meta)
    }

    /// Extract `(owner_name, origin_module, is_concrete)` from a quantifier-peeled
    /// type without running `whnf`.
    fn direct_subject_owner(&self, ty: &Type) -> Option<(String, Option<String>, bool)> {
        let unspelled = self.unspell_here(ty);
        let ty = unspelled.as_ref().unwrap_or(ty);
        if let Some((fam, k)) = crate::mutual_family::MutualFamily(self).member_of_family_ty(ty) {
            return Some((fam.members[k].name.clone(), Some(fam.scope.module.clone()), true));
        }
        if let Some((ind, _)) = crate::iwf_family::IwfFamily(self).iwf_of(ty) {
            return Some((ind.name.clone(), Some(ind.scope.module.clone()), true));
        }
        if let Some((ind, _)) = crate::indexed::IndexedFamilies(self).indexed_of(ty) {
            return Some((ind.name.clone(), Some(ind.scope.module.clone()), true));
        }
        if let Some(ind) = self.tag_of(ty) {
            return Some((ind.name.clone(), Some(ind.scope.module.clone()), true));
        }
        match &*crate::inductive::decoded(ty) {
            Type::Nat => return Some(("Nat".to_string(), None, true)),
            Type::Fin { .. } => return Some(("Fin".to_string(), None, true)),
            Type::Vec { .. } => return Some(("Vec".to_string(), None, true)),
            Type::Squash { .. } => return Some(("Squash".to_string(), None, true)),
            _ => {}
        }
        if let Type::El { tm, .. } = ty {
            let mut head = tm.as_ref();
            loop {
                match head {
                    Term::App { fun, .. }
                    | Term::AppAt { fun, .. }
                    | Term::UApp { fun, .. }
                    | Term::TyApp { fun, .. }
                    | Term::CtxApp { fun, .. } => head = fun.as_ref(),
                    _ => break,
                }
            }
            if let Term::GlobalTm { var, .. } = head
                && let Some(abs) = self.global_abs_of(*var)
                && let Some(qname) = self.global_qualified_name_at(abs)
            {
                let (origin, decl) = match split_qual(&qname) {
                    Some((m, d)) => (Some(m.to_string()), d),
                    None => (None, qname.as_str()),
                };
                if !decl.contains('#') {
                    return Some((decl.to_string(), origin, false));
                }
            }
        }
        None
    }

    /// Inside an `instance` block, an unqualified name that is an *earlier*
    /// member of this block names that member's global
    /// (docs/language/classes/traits-layer1-design.md §4.2). A name rewrite and nothing more:
    /// the members' own parameters are unaffected, so in a *generic* instance
    /// a cross-member call still passes the `requires` binders — layer 1 has
    /// no resolution to fill them with.
    ///
    /// Consulted only from [`Elaborator::lookup_global`], so locals, aliases,
    /// constructors and the self-reference all shadow it exactly as they
    /// shadow any global.
    pub(crate) fn instance_alias<'a>(&'a self, name: &'a str) -> &'a str {
        if self.scope.instance_scope.is_empty() {
            return name;
        }
        match self
            .scope.instance_scope
            .iter()
            .rev()
            .find(|(base, _)| base == name)
        {
            Some((_, full)) => full,
            None => name,
        }
    }

    /// Is `name` declared in the module being elaborated, as one of `kinds`?
    /// The duplicate-declaration test: a *module* never declares one name
    /// twice, while two modules may.
    pub(crate) fn own_declares(&self, name: &str, kinds: &[NameKind]) -> bool {
        if let Some(limit) = self.pass.psi_limit
            && kinds == [NameKind::Global]
            && self
                .names
                .global(&qkey(self.names.module(), name))
                .is_some_and(|info| info.abs >= limit)
        {
            return false;
        }
        self.names.declares_own(self.names.module(), name, kinds)
    }

    /// The one collision the regime turns into an error at the *declaration*:
    /// a local name that an import listed by name. (An unlisted collision is
    /// fine — locals win.) Checked before anything is registered, since a
    /// failed declaration must register nothing.
    pub(crate) fn check_declarable(&self, name: &str, span: Span) -> R<()> {
        if let Some(m) = self
            .names
            .scope()
            .imports
            .iter()
            .find(|i| i.listed.iter().any(|l| l == name))
            .map(|i| i.module.clone())
        {
            return err(
                format!(
                    "`{name}` is declared here and also listed by `import {m}::{{{name}}};` \
                     — a listed name is the file asking for that one, so the two cannot \
                     both stand: drop it from the import list and qualify (`{m}::{name}`)"
                ),
                span,
            );
        }
        Ok(())
    }

    pub(crate) fn emit_lint_with_fix(
        &self,
        lint: Lint,
        msg: impl Into<String>,
        span: Span,
        fix: Option<LintFix>,
    ) {
        // §4.1: a span into *generated* text does not index into any file a
        // reader has, and a `datarepr`'s emission is elaborated inside an
        // ordinary `check` of the declaration that owns it. Rendering such a
        // span against the user's source would point a caret at an unrelated
        // line. Generated code is the generator's problem, so it is dropped
        // here rather than filtered by whoever renders.
        if self.in_generated() {
            return;
        }
        let mut warnings = self.pass.warnings.borrow_mut();
        if warnings.iter().any(|w| w.lint == lint && w.span == span) {
            return;
        }
        warnings.push(Warning {
            lint,
            msg: msg.into(),
            span,
            fix,
        });
    }

    pub(crate) fn run_source_lints(&self, item: &Item, source: &lint::Source<'_>, warn_mark: usize) {
        let findings = lint::check_item(item, source);
        let j_plans: std::collections::HashMap<(usize, usize), lint::JRewritePlan> = {
            let mut plans = self.pass.j_rewrite_plans.borrow_mut();
            let map = plans.iter().map(|&(s, p)| ((s.start, s.end), p)).collect();
            plans.clear();
            map
        };
        {
            let mut warnings = self.pass.warnings.borrow_mut();
            // Collect inner `j(…)` spans owned by any surviving multi-step
            // `JRewrite` chain in this item so duplicate inner warnings (e.g.
            // from inference-position chains where `case` elaborated before
            // the outer `j`) are suppressed cleanly.
            let mut owned_j_inners: std::collections::HashSet<(usize, usize)> =
                std::collections::HashSet::new();
            for w in &warnings[warn_mark..] {
                if w.lint == Lint::JRewrite
                    && source.has_written_j(item, w.span)
                    && let Some(plan) = j_plans.get(&(w.span.start, w.span.end))
                    && plan.depth > 1
                {
                    for inner in source.j_chain_inner_spans(item, w.span, plan.depth) {
                        owned_j_inners.insert((inner.start, inner.end));
                    }
                }
            }
            let mut idx = 0usize;
            warnings.retain(|w| {
                let keep = if idx < warn_mark {
                    true
                } else {
                    match w.lint {
                        Lint::NumeralDefaultCarrier => source.holds_numeral_notation(w.span),
                        Lint::RedundantMatchMotive => source.has_written_match_motive(item, w.span),
                        Lint::JRewrite => {
                            source.has_written_j(item, w.span)
                                && !owned_j_inners.contains(&(w.span.start, w.span.end))
                        }
                        Lint::RedundantCongFn => source.has_written_cong_fn(item, w.span),
                        Lint::ManualListConstruction => source.has_written_cons(item, w.span),
                        Lint::RedundantMatchConvoy => {
                            source.has_written_match_convoy(item, w.span)
                                && !findings.iter().any(|f| {
                                    f.lint == Lint::MatchFunctionApplication
                                        && w.span.start <= f.span.start
                                        && f.span.end <= w.span.end
                                })
                        }
                        _ => true,
                    }
                };
                idx += 1;
                keep
            });
            for warning in warnings[warn_mark..].iter_mut() {
                match warning.lint {
                    Lint::RedundantMatchMotive => {
                        if let Some(fix) = &mut warning.fix {
                            if let Some(span) =
                                source.complete_motive_fix(item, fix.span, warning.span.start)
                            {
                                fix.span = span;
                                fix.replacement = " ".into();
                            } else {
                                warning.fix = None;
                            }
                        }
                    }
                    Lint::ManualListConstruction => {
                        if let Some(fix) = &mut warning.fix && fix.replacement.is_empty() {
                            if let Some(replacement) = source.complete_list_fix(item, fix.span) {
                                fix.replacement = replacement;
                            } else {
                                warning.fix = None;
                            }
                        }
                    }
                    Lint::JRewrite => {
                        if let Some(fix) = &mut warning.fix && fix.replacement.is_empty() {
                            let plan = j_plans
                                .get(&(fix.span.start, fix.span.end))
                                .copied()
                                .unwrap_or(lint::JRewritePlan { depth: 1, use_in: false });
                            if let Some(replacement) = source.complete_j_rewrite_fix(item, fix.span, plan) {
                                fix.replacement = replacement;
                            } else {
                                warning.fix = None;
                            }
                        }
                    }
                    Lint::RedundantCongFn => {
                        if let Some(fix) = &mut warning.fix && fix.replacement.is_empty() {
                            if let Some(replacement) = source.complete_cong_fn_fix(item, fix.span) {
                                fix.replacement = replacement;
                            } else {
                                warning.fix = None;
                            }
                        }
                    }
                    Lint::RedundantMatchConvoy => {
                        if let Some(fix) = &mut warning.fix && fix.replacement.is_empty() {
                            if let Some((span, replacement)) =
                                source.complete_convoy_fix(item, fix.span)
                            {
                                fix.span = span;
                                fix.replacement = replacement;
                            } else {
                                warning.fix = None;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for finding in findings {
            // A dead arm's body is deliberately never checked. Its dedicated
            // semantic warning already says so; piling lexical unused-binder
            // findings onto names in that body would pretend we had analyzed
            // code that cannot run.
            if finding.lint == Lint::UnusedPatternBinder
                && self.pass.warnings.borrow().iter().any(|w| {
                    w.lint == Lint::UnreachableMatchArm
                        && w.span.start <= finding.span.start
                        && finding.span.end <= w.span.end
                })
            {
                continue;
            }
            if !self.in_generated() {
                self.pass.warnings.borrow_mut().push(Warning {
                    lint: finding.lint,
                    msg: finding.msg,
                    span: finding.span,
                    fix: finding.fix,
                });
            }
        }
    }

    /// A declared global's elaborated statement and body, by written name —
    /// what an analyzer's input is read out of (the fn to transcribe is an
    /// ordinary declaration, already checked and in Ψ).
    /// The binding at `abs`'s own world: the Ψ prefix its prefix-scoped
    /// statement and body resolve against.
    fn prefix_world(&self, abs: usize) -> GlobalCtx {
        self.psi.prefix(abs)
    }

    /// `ty`, a statement scoped at binding `abs`, with its checked spellings
    /// in component form, for a `box` (`typing::spell_checked_in_code_ty`).
    fn code_form_ty(&self, abs: usize, ctx: &LocalCtx, ty: Rc<Type>, level: &Level) -> Option<Rc<Type>> {
        if heather_kernel::subst::holds_checked_spelling_ty(&ty) {
            let world = self.prefix_world(abs);
            typing::spell_checked_in_code_ty(&world, 0, Layer::Code, ctx, ty, level, self.policy.fuel).ok()
        } else {
            Some(ty)
        }
    }

    pub(crate) fn global_body(&self, name: &str) -> Option<(Rc<Type>, Rc<Term>)> {
        self.global_body_at(self.lookup_global(name)?.abs as usize)
    }

    /// [`Self::global_body`] by Ψ coordinate.
    pub(crate) fn global_body_at(&self, abs: usize) -> Option<(Rc<Type>, Rc<Term>)> {
        match self.psi.bindings.get(abs)? {
            GlobalBinding::Tm {
                ty,
                body: Some(body),
                ..
            } => Some((Rc::clone(ty), Rc::clone(body))),
            _ => None,
        }
    }

    /// The **pull reflection API**, first cut
    /// (issues/fn-reflection-for-analyzers.md,
    /// docs/metaprogramming/fn-signature-reflection-design.md §1): a declared fn's *type as
    /// code* — a `Term::BoxTy` of type `CodeTy(·, 0)`, ready for the
    /// type-code recursor. Nothing is stored per declaration; the type is
    /// read out of Ψ on request, which is what makes this pull and not push.
    ///
    /// THIS IMPLEMENTATION IS FINAL, and that is a correction to what the
    /// signature-reflection round expected here
    /// (docs/metaprogramming/opaque-globals-analysis-design.md §2): the opaque-globals round
    /// settled unfolding-for-analysis *at the reflection boundary*, so the
    /// Ψ-read below (a committed statement is read as stored, as
    /// `Defs::body` reads a constant's body) already *is* `u^δ`
    /// unfolding-on-request.
    /// No kernel machinery replaces it and no ch. 07 obligation attaches,
    /// because the kernel never learns reflection happened.
    ///
    /// By name, this entry is the tests' (`wf.rs`); certgen resolves the name
    /// once and calls [`Self::fn_type_code_at`].
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn fn_type_code(&self, name: &str) -> Option<Term> {
        self.fn_type_code_at(self.lookup_global(name)?.abs as usize)
    }

    /// [`Self::fn_type_code`] by Ψ coordinate, which is how certgen reaches it
    /// once it has resolved the declaration's name.
    pub(crate) fn fn_type_code_at(&self, abs: usize) -> Option<Term> {
        let GlobalBinding::Tm { ctx, ty, level, .. } = self.psi.bindings.get(abs)? else {
            return None;
        };
        // A box payload holds no checked spelling (`docs/elaborator/intro-by-type-design.md`
        // §2.3), and a statement elaborated outside a quote may: translate it
        // in the binding's own world before rescoping.
        let ty = self.code_form_ty(abs, ctx, Rc::clone(ty), level)?;
        // A committed statement names committed definitions only: it is
        // read as stored.
        let ty = (*ty).clone();
        // Unfolding-for-analysis, per the doctrine above, now with a second
        // case: a statement spells registered lowerings as `El (D#tycode^δ)`
        // (`docs/elaborator/annotation-component-respell-design.md` §2.1), and at layer
        // m a boxed global reference is *syntax* — the analyzer cannot δ
        // through it, so the signature checker would decline every fn whose
        // result is a coded declaration. The reflection boundary is where
        // that unfolds: hand the analyzer the inline lowering the reference
        // decodes to, i.e. exactly the type it analyzed before the respell
        // existed.
        let ty = match GeneratedDefs(self).unspell_ty_deep(&ty) {
            Some(t) => t,
            None => ty,
        };
        Some(Term::BoxTy(Rc::new(ty)))
    }

    /// Does `name`, read where the current context is, resolve back to the
    /// binding at absolute Ψ index `abs`? What a renderer whose output is
    /// re-parsed has to ask before it uses a base name
    /// (issues/omega-renders-member-by-base-name.md).
    pub(crate) fn base_name_resolves_to(&self, name: &str, abs: usize) -> bool {
        self.lookup_global(name).is_some_and(|i| i.abs as usize == abs)
    }

    /// The canonical qualified key of a global (using `/` inside hierarchical
    /// module names, e.g. `"regex/dfa::Dfa::run"`). Internal registries key on
    /// this; for user-facing or re-parsed Heather syntax, use
    /// [`Self::global_surface_name_at`].
    pub(crate) fn global_qualified_name_at(&self, abs: usize) -> Option<String> {
        Some(self.names.global_name_at(abs as u32)?.to_string())
    }

    /// Surface-parseable qualified spelling of a global (`"regex::dfa::Dfa::run"`).
    pub(crate) fn global_surface_name_at(&self, abs: usize) -> Option<String> {
        Some(crate::names::display_key(self.names.global_name_at(abs as u32)?))
    }

    /// The **declared** name of the global at `abs`: its qualified key minus
    /// the module, so `nat::Nat::add` gives `Nat::add` and `ir_v1::dbl` gives
    /// `dbl`. The split is [`names::split_qual`]'s, at the first `::`, since
    /// module names are single-segment. What certgen derives its generated
    /// items' stems from (docs/archive/certgen-global-identity-design.md §2).
    pub(crate) fn global_declared_name_at(&self, abs: usize) -> Option<String> {
        let key = self.names.global_name_at(abs as u32)?;
        Some(names::split_qual(key).map_or(key, |(_, d)| d).to_string())
    }

    /// The parameter table of the binding at absolute Ψ index `abs`, empty for
    /// a binding that has none. The by-index companion of [`Callables::params_of`](crate::application::Callables::params_of).
    pub(crate) fn params_at(&self, abs: usize) -> Rc<Vec<ParamMeta>> {
        self.names
            .params_at(abs as u32)
            .unwrap_or_else(|| Rc::new(Vec::new()))
    }
}

/// Extract `(name, head_span, is_app)` for an expression eligible for
/// expected-type member resolution: `Var(name)`, `TyApp { head, .. }`, or
/// `App { head, .. }` (peeling nested `App`/`TyApp` to the innermost head,
/// treating `ExprKind::Refl` inside `App`/`TyApp` as `"refl"`).
fn expected_member_head(e: &Expr) -> Option<(&str, Span, bool)> {
    match &e.kind {
        ExprKind::Var(n) => Some((n.as_str(), e.span, false)),
        ExprKind::TyApp { head, .. } => match &head.kind {
            ExprKind::Var(n) => Some((n.as_str(), head.span, false)),
            ExprKind::Refl => Some(("refl", head.span, false)),
            _ => None,
        },
        ExprKind::App { head, .. } => {
            let mut cur = head.as_ref();
            loop {
                match &cur.kind {
                    ExprKind::App { head: inner, .. } | ExprKind::TyApp { head: inner, .. } => {
                        cur = inner.as_ref();
                    }
                    ExprKind::Var(n) => return Some((n.as_str(), cur.span, true)),
                    ExprKind::Refl => return Some(("refl", cur.span, true)),
                    _ => return None,
                }
            }
        }
        _ => None,
    }
}

/// Replace the innermost head extracted by [`expected_member_head`] with
/// `qualified`.
fn rewrite_expected_member_head(e: &Expr, qualified: String) -> Expr {
    let mut out = e.clone();
    let mut cur = &mut out;
    loop {
        if matches!(cur.kind, ExprKind::Refl) {
            cur.kind = ExprKind::Var(qualified);
            return out;
        }
        match &mut cur.kind {
            ExprKind::App { head, .. } | ExprKind::TyApp { head, .. } => {
                cur = head.as_mut();
            }
            ExprKind::Var(n) => {
                *n = qualified;
                return out;
            }
            _ => unreachable!("rewrite_expected_member_head matched expected_member_head"),
        }
    }
}

/// Surface built-in names that `inference.rs` / `resolve_at` handle without a
/// declaration in `Names`: expected-type member resolution always stands down
/// on them so it can never hijack a built-in form.
fn is_builtin_surface_name(name: &str, is_app: bool) -> bool {
    if name.starts_with('\0') || name.starts_with("__") {
        return true;
    }
    if matches!(name, "Zero" | "Succ" | "FZ" | "trivial" | "Fin") {
        return true;
    }
    is_app
        && matches!(
            name,
            "FS" | "map"
                | "fold"
                | "head"
                | "tail"
                | "cons"
                | "cong"
                | "inj"
                | "absurd"
                | "squash"
                | "squash_ind"
                | "unsquash_empty"
                | "emit_code"
                | "rewrite"
                | "rel_cong"
                | "rel_derive"
                | "subst"
                | "simp_only"
                | "simp_show"
        )
}
