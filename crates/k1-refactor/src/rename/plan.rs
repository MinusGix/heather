use super::*;

pub(super) fn plan_local_rename(
    snapshot: &WorkspaceSnapshot,
    target: &ResolvedTarget,
    new_name: &str,
    opts: &RenameOptions,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<RefactorPlan, RefactorError> {
    validate_ident(new_name)?;
    let ResolvedTarget::Local { path, decl_span, def_span, name: old_name } = target else {
        unreachable!()
    };
    let report = find_usages_resolved(snapshot, target, true, opts.allow_errors, precomputed)?;
    let mut warnings = report.warnings;
    let entry = snapshot
        .file(path)
        .ok_or_else(|| RefactorError::NotFound(format!("{}: file not found", path.display())))?;
    let ast = parse_file(&entry.text);
    let local_scopes = LocalScopes::collect(&ast);

    let mut edits = Vec::new();
    let mut warned_shadow = false;
    for u in &report.usages {
        if u.span != *def_span
            && new_name != old_name
            && !warned_shadow
            && local_scopes.is_local_in_scope(new_name, u.span)
        {
            warned_shadow = true;
            warnings.push(format!(
                "{}: renaming local `{old_name}` to `{new_name}` may collide with an existing local `{new_name}` in scope",
                files::label(path)
            ));
        }
        if is_punned_pattern(&ast, u.span) {
            edits.push(TextEdit {
                span: u.span,
                new_text: format!("{old_name} := {new_name}"),
            });
        } else if is_punned_literal(&ast, u.span) {
            edits.push(TextEdit {
                span: u.span,
                new_text: format!("{old_name}: {new_name}"),
            });
        } else {
            edits.push(TextEdit {
                span: u.span,
                new_text: new_name.to_owned(),
            });
        }
    }

    let mut comments_updated = 0;
    if opts.comments && old_name != new_name {
        let map = BTreeMap::from([(old_name.clone(), new_name.to_owned())]);
        let comment_edits = comment_edits_in_range(&entry.text, &ast, *decl_span, &map);
        comments_updated = comment_edits.len();
        edits.extend(comment_edits);
    }

    let mut by_file = BTreeMap::new();
    if !edits.is_empty() {
        by_file.insert(path.clone(), edits);
    }
    let summary = RenameSummary {
        targets_renamed: 1,
        comments_updated,
        ..Default::default()
    };
    finalize_plan(snapshot, by_file, warnings, summary)
}

pub(super) fn plan_global_batch(
    snapshot: &WorkspaceSnapshot,
    items: Vec<(ResolvedTarget, String)>,
    opts: &RenameOptions,
    file_info_cache: &mut HashMap<PathBuf, FileInfo>,
) -> Result<RefactorPlan, RefactorError> {
    let mut warnings = Vec::new();
    let mut planned: Vec<PlannedGlobal> = Vec::with_capacity(items.len());
    let mut raw_targets: Vec<ResolvedTarget> = Vec::with_capacity(items.len());

    // 1. Validate new names and compute each target's planned qualified name & header edit.
    for (target, new_name) in items {
        let p = build_planned_global(&target, &new_name, &mut warnings)?;
        raw_targets.push(target);
        planned.push(p);
    }

    // 2. Build the full rename map for `ScopeView` (including type rename cascades!).
    let mut rename_map: BTreeMap<(String, String), String> = BTreeMap::new();
    for p in &planned {
        rename_map.insert(
            (p.module.clone(), p.old_qualified.clone()),
            p.new_qualified.clone(),
        );
        if let ResolvedTarget::Global { has_equation: true, .. } = &p.target {
            rename_map.insert(
                (p.module.clone(), format!("{}_eq", p.old_qualified)),
                format!("{}_eq", p.new_qualified),
            );
        }
        if p.kind == DeclKind::Constructor && p.bare_ctor {
            let old_bare = format!("{}{}", p.ns_prefix, p.old_short);
            let new_bare = format!("{}{}", p.ns_prefix, p.new_short);
            rename_map.insert((p.module.clone(), old_bare), new_bare);
        }
        if p.kind.is_type() {
            for suffix in ["mk", "rec", "corec"] {
                rename_map.insert(
                    (p.module.clone(), format!("{}::{suffix}", p.old_qualified)),
                    format!("{}::{suffix}", p.new_qualified),
                );
            }
            if let Some(entry) = snapshot.module_file(&p.module) {
                let prefix = format!("{}::", p.old_qualified);
                for d in &entry.decls {
                    if let Some(rest) = d.qualified.strip_prefix(&prefix) {
                        // Do not overwrite if this child is ALSO explicitly renamed in the batch.
                        let key = (p.module.clone(), d.qualified.clone());
                        rename_map
                            .entry(key)
                            .or_insert_with(|| format!("{}::{rest}", p.new_qualified));
                    }
                }
            }
        }
    }

    let before = ScopeView::build(snapshot, &rename_map, false);
    let after = ScopeView::build(snapshot, &rename_map, true);

    for (module, a, b, dup) in &after.duplicate_decls {
        warnings.push(format!(
            "module `{module}`: both `{a}` and `{b}` would become `{dup}`"
        ));
    }

    // 2b. Identify importing modules where a renamed symbol could shadow a
    //     call inside a pre-existing declaration of the destination namespace
    //     or introduce cross-module ambiguity with another module's symbol.
    let collision_candidates =
        collision_candidate_modules(snapshot, &planned, &rename_map, &before, &after);

    // 3. Elaborate candidate workspace files ONCE (with reverse-importer & Segment pruning).
    let (elab_files, elab_warnings) = elaborate_candidates_with_extra(
        snapshot,
        &raw_targets,
        &collision_candidates,
        opts.allow_errors,
        opts.comments,
        opts.to_method,
        file_info_cache,
    )?;
    warnings.extend(elab_warnings);

    // Build unambiguous comment replacement map if `--comments` is enabled.
    let comment_map: BTreeMap<String, String> = if opts.comments {
        let mut word_targets: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for p in &planned {
            if p.old_qualified != p.new_qualified {
                word_targets
                    .entry(p.old_qualified.clone())
                    .or_default()
                    .insert(p.new_qualified.clone());
            }
            if !p.old_qualified.contains("::") && p.old_short != p.new_qualified {
                word_targets
                    .entry(p.old_short.clone())
                    .or_default()
                    .insert(p.new_qualified.clone());
            }
        }
        word_targets
            .into_iter()
            .filter_map(|(k, v)| (v.len() == 1).then(|| (k, v.into_iter().next().unwrap())))
            .collect()
    } else {
        BTreeMap::new()
    };

    // Warn once if `--to-method` target has a field collision on the receiver type.
    let mut to_method_ok: Vec<bool> = vec![false; planned.len()];
    if opts.to_method {
        for (idx, p) in planned.iter().enumerate() {
            if let Some(owner) = &p.new_owner
                && matches!(p.kind, DeclKind::Fn | DeclKind::Method | DeclKind::Theorem)
            {
                let owner_leaf = owner.rsplit("::").next().unwrap_or(owner);
                let collides_field = snapshot.all_files().any(|f| {
                    f.decls.iter().any(|d| {
                        d.kind == DeclKind::Field
                            && d.owner.as_deref() == Some(owner_leaf)
                            && d.name == p.new_short
                    })
                });
                if collides_field {
                    warnings.push(format!(
                        "`--to-method` skipped for `{}` -> `{}`: type `{owner_leaf}` already has a field `{}`",
                        p.old_qualified, p.new_qualified, p.new_short
                    ));
                } else {
                    to_method_ok[idx] = true;
                }
            }
        }
    }

    let mut edits_by_file: BTreeMap<PathBuf, Vec<TextEdit>> = BTreeMap::new();
    let mut dot_calls_rewritten = 0usize;
    let mut comments_updated = 0usize;

    // 4. Generate edits for every surviving elaborated file.
    for ef in &elab_files {
        let Some(entry) = snapshot.file(&ef.path) else { continue };
        let ast = parse_file(&entry.text);
        let (lit_field_spans, pat_field_spans) = collect_field_site_spans(&ast);
        let local_scopes = LocalScopes::collect(&ast);
        let file_edits = edits_by_file.entry(entry.path.clone()).or_default();

        // Pre-index inferred types and call sites ONCE per file so `--to-method`
        // stays O(usages) instead of O(ast.exprs * planned.len() * inferred.len()).
        struct CallSite<'a> {
            callee_span: Span,
            generic_suffix_span: Option<Span>,
            args: &'a [heather_syntax_v2::Node<heather_syntax_v2::Arg>],
        }
        let mut inferred_by_span: HashMap<(u32, u32), &str> = HashMap::new();
        let mut calls_by_callee_span: HashMap<(u32, u32), Vec<CallSite<'_>>> = HashMap::new();
        if opts.to_method {
            for item in &ef.info.items {
                if item.kind == InfoKind::Inferred
                    && let Some(ty) = item.ty.as_deref()
                {
                    inferred_by_span
                        .entry((item.span.start, item.span.end))
                        .or_insert(ty);
                }
            }
            for expr_node in &ast.exprs {
                let Expr::Call(callee_id, args) = &expr_node.kind else {
                    continue;
                };
                if args.is_empty() || args[0].kind.name.is_some() {
                    continue;
                }
                let (callee_path_span, generic_suffix_span) = match &ast[*callee_id].kind {
                    Expr::Path(_) => (ast[*callee_id].span, None),
                    Expr::Generic(inner, _, _) => (
                        ast[*inner].span,
                        Some(Span {
                            start: ast[*inner].span.end,
                            end: ast[*callee_id].span.end,
                        }),
                    ),
                    _ => continue,
                };
                calls_by_callee_span
                    .entry((callee_path_span.start, callee_path_span.end))
                    .or_default()
                    .push(CallSite {
                        callee_span: ast[*callee_id].span,
                        generic_suffix_span,
                        args: args.as_slice(),
                    });
            }
        }

        // Track which call-head start offsets were rewritten by `--to-method` so
        // we don't also emit a regular path edit on them.
        let mut dot_rewritten_calls: BTreeSet<u32> = BTreeSet::new();

        for (idx, p) in planned.iter().enumerate() {
            let mut usages = Vec::new();
            collect_global_usages_in_file_with_ast(
                snapshot,
                entry,
                &ast,
                &lit_field_spans,
                &pat_field_spans,
                &ef.info,
                ef.had_errors,
                &p.target,
                true,
                &mut usages,
            );
            sort_and_dedup_usages(&mut usages);

            // 4a. `--to-method` dot-call rewriting for eligible call sites.
            if to_method_ok[idx]
                && let Some(owner) = &p.new_owner
            {
                let owner_leaf = owner.rsplit("::").next().unwrap_or(owner);
                for u in &usages {
                    if u.kind != UsageKind::Reference
                        || dot_rewritten_calls.contains(&u.full_span.start)
                    {
                        continue;
                    }
                    let Some(sites) =
                        calls_by_callee_span.get(&(u.full_span.start, u.full_span.end))
                    else {
                        continue;
                    };
                    for site in sites {
                        let arg0_id = site.args[0].kind.value;
                        let (recv_id, is_ref_mut) = unwrap_ref_mut(&ast, arg0_id);
                        if is_ref_mut && !matches!(ast[recv_id].kind, Expr::Path(_) | Expr::Project(..)) {
                            continue;
                        }
                        let recv_sp = ast[recv_id].span;
                        let inferred_ty = inferred_by_span
                            .get(&(recv_sp.start, recv_sp.end))
                            .copied()
                            .and_then(type_head_name);
                        let matches_receiver = match inferred_ty.as_deref() {
                            Some(head) => head == owner_leaf,
                            None => p.first_explicit_param_type.as_deref() == Some(owner_leaf),
                        };
                        if !matches_receiver {
                            continue;
                        }
                        let generic_suffix = site
                            .generic_suffix_span
                            .and_then(|sp| entry.text.get(sp.start as usize..sp.end as usize))
                            .unwrap_or("");
                        if let Some((e1, e2)) = build_dot_call_edits(
                            &entry.text,
                            &ast,
                            site.callee_span,
                            recv_id,
                            site.args,
                            &p.new_short,
                            generic_suffix,
                            p.kind == DeclKind::Theorem,
                        ) {
                            dot_rewritten_calls.insert(u.full_span.start);
                            file_edits.push(e1);
                            file_edits.push(e2);
                            dot_calls_rewritten += 1;
                            break;
                        }
                    }
                }
            }

            // 4b. Standard edits for each usage of `p`.
            for u in &usages {
                match u.kind {
                    UsageKind::Declaration => {
                        file_edits.push(TextEdit {
                            span: p.header_span,
                            new_text: p.header_text.clone(),
                        });
                    }
                    UsageKind::NamespaceHeader => {
                        if let Some(ns_edits) =
                            namespace_header_edits(&ast, u.span, &p.new_qualified, &p.ns_prefix)
                        {
                            file_edits.extend(ns_edits);
                        }
                    }
                    UsageKind::QualifierPrefix => {
                        let repl = if p.kind.is_type() {
                            if !p.ns_prefix.is_empty()
                                && let Some(stripped) = p.new_qualified.strip_prefix(&p.ns_prefix)
                            {
                                stripped.to_owned()
                            } else {
                                p.new_qualified.clone()
                            }
                        } else {
                            p.new_short.clone()
                        };
                        file_edits.push(TextEdit {
                            span: u.full_span,
                            new_text: repl,
                        });
                    }
                    UsageKind::ImportSelection => {
                        let sel_text = entry
                            .text
                            .get(u.full_span.start as usize..u.full_span.end as usize)
                            .unwrap_or("");
                        let new_sel = if p.kind == DeclKind::Constructor
                            && p.bare_ctor
                            && sel_text == format!("{}{}", p.ns_prefix, p.old_short)
                        {
                            format!("{}{}", p.ns_prefix, p.new_short)
                        } else {
                            p.new_qualified.clone()
                        };
                        file_edits.push(TextEdit {
                            span: u.full_span,
                            new_text: new_sel,
                        });
                    }
                    UsageKind::FieldPattern => {
                        if is_punned_pattern(&ast, u.span) {
                            file_edits.push(TextEdit {
                                span: u.span,
                                new_text: format!("{} := {}", p.new_short, p.old_short),
                            });
                        } else {
                            file_edits.push(TextEdit {
                                span: u.span,
                                new_text: p.new_short.clone(),
                            });
                        }
                    }
                    UsageKind::FieldInit => {
                        if is_punned_literal(&ast, u.span) {
                            file_edits.push(TextEdit {
                                span: u.span,
                                new_text: format!("{}: {}", p.new_short, p.old_short),
                            });
                        } else {
                            file_edits.push(TextEdit {
                                span: u.span,
                                new_text: p.new_short.clone(),
                            });
                        }
                    }
                    UsageKind::DotMember => {
                        let owner_changed =
                            p.kind != DeclKind::Field && p.old_owner != p.new_owner;
                        if !owner_changed {
                            file_edits.push(TextEdit {
                                span: u.span,
                                new_text: p.new_short.clone(),
                            });
                        } else {
                            // Method moved to a different namespace: `x.old(a)` -> `New::new(x, a)`.
                            let new_scope =
                                scope_after_for_pos(&ast, entry, &planned, u.span.start);
                            let sym_id = after.symbol_id(&p.module, &p.old_qualified);
                            let callee_str = choose_spelling(
                                &after,
                                &entry.module,
                                &new_scope,
                                &local_scopes,
                                sym_id,
                                &p.module,
                                &p.old_qualified,
                                &p.new_qualified,
                                &p.new_qualified,
                                u.span,
                                &mut warnings,
                                &entry.path,
                            );
                            if let Some((e1, e2)) =
                                rewrite_dot_to_free_call(&entry.text, &ast, u.span, &callee_str)
                            {
                                file_edits.push(e1);
                                file_edits.push(e2);
                                warnings.push(format!(
                                    "{}: rewrote dot-call `.{}` to `{callee_str}(...)` because method moved out of `{}`",
                                    files::label(&entry.path),
                                    p.old_short,
                                    p.old_owner.as_deref().unwrap_or("")
                                ));
                            } else {
                                file_edits.push(TextEdit {
                                    span: u.span,
                                    new_text: p.new_short.clone(),
                                });
                            }
                        }
                    }
                    UsageKind::Reference => {
                        if dot_rewritten_calls.contains(&u.full_span.start) {
                            continue;
                        }
                        let written = entry
                            .text
                            .get(u.full_span.start as usize..u.full_span.end as usize)
                            .unwrap_or("");
                        // Check recursive self-call inside `p`'s own body.
                        let is_self_call = entry.path == p.def_path
                            && p.decl_full_span.start <= u.full_span.start
                            && u.full_span.end <= p.decl_full_span.end
                            && u.full_span != p.header_span;
                        if is_self_call
                            && matches!(p.kind, DeclKind::Fn | DeclKind::Method | DeclKind::Theorem)
                        {
                            let repl = if !local_scopes.is_local_in_scope(&p.new_short, u.full_span)
                            {
                                p.new_short.clone()
                            } else {
                                warnings.push(format!(
                                    "{}: recursive call in `{}` shadowed by local `{}`; qualifying",
                                    files::label(&entry.path),
                                    p.new_qualified,
                                    p.new_short
                                ));
                                p.new_qualified.clone()
                            };
                            file_edits.push(TextEdit {
                                span: u.full_span,
                                new_text: repl,
                            });
                            continue;
                        }
                        let new_scope =
                            scope_after_for_pos(&ast, entry, &planned, u.full_span.start);
                        // For bare constructor usages (e.g. `Some` instead of `Option::Some`),
                        // keep bare spelling when valid in `after`.
                        let (old_key, new_full) = if p.kind == DeclKind::Constructor
                            && p.bare_ctor
                            && written == p.old_short
                        {
                            (
                                format!("{}{}", p.ns_prefix, p.old_short),
                                format!("{}{}", p.ns_prefix, p.new_short),
                            )
                        } else {
                            (p.old_qualified.clone(), p.new_qualified.clone())
                        };
                        let sym_id = after
                            .symbol_id(&p.module, &old_key)
                            .or_else(|| after.symbol_id(&p.module, &p.old_qualified));
                        let repl = choose_spelling(
                            &after,
                            &entry.module,
                            &new_scope,
                            &local_scopes,
                            sym_id,
                            &p.module,
                            &old_key,
                            &new_full,
                            written,
                            u.full_span,
                            &mut warnings,
                            &entry.path,
                        );
                        file_edits.push(TextEdit {
                            span: u.full_span,
                            new_text: repl,
                        });
                    }
                    UsageKind::Comment => {}
                }
            }
        }

        // 4c. Scope-shift safety check: if any declaration in THIS file moved into a
        // new namespace, check non-renamed global uses inside its body to ensure
        // they didn't get silently shadowed by a symbol in the new namespace!
        check_scope_shifted_uses(
            entry,
            ef,
            &ast,
            &local_scopes,
            &planned,
            &before,
            &after,
            &rename_map,
            file_edits,
            &mut warnings,
        );

        // 4d. Opt-in `--comments` rewriting in `//` comments.
        if !comment_map.is_empty() {
            let full_span = Span {
                start: 0,
                end: entry.text.len() as u32,
            };
            let c_edits = comment_edits_in_range(&entry.text, &ast, full_span, &comment_map);
            comments_updated += c_edits.len();
            file_edits.extend(c_edits);
        }
    }

    let summary = RenameSummary {
        targets_renamed: planned.len(),
        dot_calls_rewritten,
        comments_updated,
        ..Default::default()
    };
    finalize_plan(snapshot, edits_by_file, warnings, summary)
}

pub(super) fn build_planned_global(
    target: &ResolvedTarget,
    new_name: &str,
    warnings: &mut Vec<String>,
) -> Result<PlannedGlobal, RefactorError> {
    let ResolvedTarget::Global {
        path,
        module,
        qualified,
        short,
        ns_prefix,
        owner_qualified,
        kind,
        full_span,
        qualified_name_span,
        name_span,
        bare_ctor,
        first_explicit_param_type,
        ..
    } = target
    else {
        unreachable!()
    };

    let has_qual = new_name.contains("::");
    match kind {
        DeclKind::Field | DeclKind::Constructor => {
            if has_qual {
                return Err(RefactorError::InvalidNewName(format!(
                    "cannot move a {} into another namespace: `{new_name}` must be a plain identifier",
                    if *kind == DeclKind::Field { "field" } else { "constructor" }
                )));
            }
            validate_ident(new_name)?;
            let new_qualified = match owner_qualified {
                Some(o) => format!("{o}::{new_name}"),
                None => new_name.to_owned(),
            };
            Ok(PlannedGlobal {
                target: target.clone(),
                module: module.clone(),
                def_path: path.clone(),
                old_qualified: qualified.clone(),
                old_short: short.clone(),
                old_owner: owner_qualified.clone(),
                new_qualified,
                new_short: new_name.to_owned(),
                new_owner: owner_qualified.clone(),
                header_span: *name_span,
                header_text: new_name.to_owned(),
                kind: *kind,
                bare_ctor: *bare_ctor,
                ns_prefix: ns_prefix.clone(),
                decl_full_span: *full_span,
                moved_namespace: false,
                first_explicit_param_type: first_explicit_param_type.clone(),
            })
        }
        _ => {
            validate_path(new_name)?;
            if !has_qual {
                let new_qualified = match owner_qualified {
                    Some(o) => format!("{o}::{new_name}"),
                    None => new_name.to_owned(),
                };
                Ok(PlannedGlobal {
                    target: target.clone(),
                    module: module.clone(),
                    def_path: path.clone(),
                    old_qualified: qualified.clone(),
                    old_short: short.clone(),
                    old_owner: owner_qualified.clone(),
                    new_qualified,
                    new_short: new_name.to_owned(),
                    new_owner: owner_qualified.clone(),
                    header_span: *name_span,
                    header_text: new_name.to_owned(),
                    kind: *kind,
                    bare_ctor: *bare_ctor,
                    ns_prefix: ns_prefix.clone(),
                    decl_full_span: *full_span,
                    moved_namespace: false,
                    first_explicit_param_type: first_explicit_param_type.clone(),
                })
            } else {
                // Qualified target name `Ns::bar` -> move into namespace!
                let (header_text, new_qualified) = if !ns_prefix.is_empty() {
                    if let Some(rest) = new_name.strip_prefix(ns_prefix.as_str()) {
                        (rest.to_owned(), new_name.to_owned())
                    } else {
                        warnings.push(format!(
                            "`{qualified}` is inside `namespace {}`; writing `{new_name}` produces `{ns_prefix}{new_name}`",
                            ns_prefix.trim_end_matches("::")
                        ));
                        (new_name.to_owned(), format!("{ns_prefix}{new_name}"))
                    }
                } else {
                    (new_name.to_owned(), new_name.to_owned())
                };
                let (new_owner, new_short) = match new_qualified.rsplit_once("::") {
                    Some((o, s)) => (Some(o.to_owned()), s.to_owned()),
                    None => (None, new_qualified.clone()),
                };
                let moved_namespace = *owner_qualified != new_owner;
                Ok(PlannedGlobal {
                    target: target.clone(),
                    module: module.clone(),
                    def_path: path.clone(),
                    old_qualified: qualified.clone(),
                    old_short: short.clone(),
                    old_owner: owner_qualified.clone(),
                    new_qualified,
                    new_short,
                    new_owner,
                    header_span: *qualified_name_span,
                    header_text,
                    kind: *kind,
                    bare_ctor: *bare_ctor,
                    ns_prefix: ns_prefix.clone(),
                    decl_full_span: *full_span,
                    moved_namespace,
                    first_explicit_param_type: first_explicit_param_type.clone(),
                })
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn choose_spelling(
    after: &ScopeView,
    module: &str,
    new_scope: &[String],
    local_scopes: &LocalScopes,
    sym_id: Option<usize>,
    def_module: &str,
    old_full: &str,
    new_full: &str,
    written: &str,
    span: Span,
    warnings: &mut Vec<String>,
    file_path: &Path,
) -> String {
    let Some(id) = sym_id else {
        return new_full.to_owned();
    };
    let ok = |cand: &str| {
        let shadowed_by_local =
            !cand.contains("::") && local_scopes.is_local_in_scope(cand, span);
        !shadowed_by_local && after.resolve(module, new_scope, cand) == Found::One(id)
    };
    // Preserve shorter spelling when the source already omitted a common prefix.
    let cut = old_full.len().saturating_sub(written.len());
    let short_cand = (old_full.ends_with(written)
        && new_full.starts_with(&old_full[..cut])
        && cut < new_full.len())
    .then(|| new_full[cut..].to_owned());

    // Also try suffix relative to `new_scope` (e.g. inside `Point::`, `Point::bar` -> `bar`).
    let scope_rel = if !new_scope.is_empty() {
        let prefix = format!("{}::", new_scope.join("::"));
        new_full.strip_prefix(&prefix).map(str::to_owned)
    } else {
        None
    };

    for cand in [short_cand, scope_rel, Some(new_full.to_owned())]
        .into_iter()
        .flatten()
    {
        if ok(&cand) {
            return cand;
        }
    }

    let full_mod = format!("{def_module}::{new_full}");
    if ok(&full_mod) {
        warnings.push(format!(
            "{}: qualified `{written}` as `{full_mod}` to avoid name collision",
            files::label(file_path)
        ));
        return full_mod;
    }

    warnings.push(format!(
        "{}: `{new_full}` may collide or be shadowed at `{written}`",
        files::label(file_path)
    ));
    new_full.to_owned()
}

pub(super) fn scope_after_for_pos(
    ast: &Ast<'_>,
    entry: &FileEntry,
    planned: &[PlannedGlobal],
    pos: u32,
) -> Vec<String> {
    // If `pos` is inside a declaration that itself moved to a new namespace in this batch,
    // use its new enclosing namespace stack!
    for p in planned {
        if p.def_path == entry.path
            && p.decl_full_span.start <= pos
            && pos <= p.decl_full_span.end
        {
            if let Some(owner) = &p.new_owner {
                return owner.split("::").map(str::to_owned).collect();
            } else {
                return Vec::new();
            }
        }
    }
    enclosing_scope_at(ast, pos)
}

/// Fast `ScopeView` + lexical pre-filter to discover importing modules that may
/// not mention any old target name, yet could suffer:
/// - Bug #4: shadowing inside a pre-existing declaration in the destination namespace, or
/// - Bug #5: cross-module ambiguity on an existing call to another module's symbol.
pub(super) fn collision_candidate_modules(
    snapshot: &WorkspaceSnapshot,
    planned: &[PlannedGlobal],
    rename_map: &BTreeMap<(String, String), String>,
    before: &ScopeView,
    after: &ScopeView,
) -> BTreeSet<String> {
    struct ChangedSym<'a> {
        leaf: &'a str,
        splits: Vec<(Vec<String>, &'a str)>,
        after_id: usize,
    }

    let mut def_modules: BTreeSet<&str> = BTreeSet::new();
    let mut importers: BTreeSet<String> = BTreeSet::new();
    for p in planned {
        def_modules.insert(p.module.as_str());
        if let ResolvedTarget::Global { private: false, .. } = &p.target {
            importers.extend(snapshot.importers_of(&p.module, false));
        }
    }
    importers.retain(|m| !def_modules.contains(m.as_str()));
    if importers.is_empty() {
        return BTreeSet::new();
    }

    let mut changed: Vec<ChangedSym<'_>> = Vec::new();
    for ((def_mod, old_name), new_name) in rename_map {
        if old_name == new_name {
            continue;
        }
        let Some(after_id) = after.symbol_id(def_mod, old_name) else {
            continue;
        };
        let leaf = new_name.rsplit("::").next().unwrap_or(new_name.as_str());
        let mut splits: Vec<(Vec<String>, &str)> = vec![(Vec::new(), new_name.as_str())];
        let mut prefix_parts: Vec<String> = Vec::new();
        let mut rest = new_name.as_str();
        while let Some((head, tail)) = rest.split_once("::") {
            prefix_parts.push(head.to_owned());
            splits.push((prefix_parts.clone(), tail));
            rest = tail;
        }
        changed.push(ChangedSym {
            leaf,
            splits,
            after_id,
        });
    }
    if changed.is_empty() {
        return BTreeSet::new();
    }

    let mut out = BTreeSet::new();
    for m in importers {
        let Some(entry) = snapshot.module_file(&m) else {
            continue;
        };
        // Collect all non-empty namespace scope prefixes present in `entry`'s declarations.
        let mut entry_scopes: HashSet<Vec<String>> = HashSet::new();
        for d in &entry.decls {
            if matches!(d.kind, DeclKind::Field | DeclKind::Constructor) {
                continue;
            }
            let mut parts: Vec<String> = Vec::new();
            let ns = d.ns_prefix.trim_end_matches("::");
            if !ns.is_empty() {
                parts.extend(ns.split("::").map(str::to_owned));
            }
            if let Some(hq) = &d.header_qualifier
                && !hq.is_empty()
            {
                parts.extend(hq.split("::").map(str::to_owned));
            }
            for k in 1..=parts.len() {
                entry_scopes.insert(parts[..k].to_vec());
            }
        }

        let mut hit = false;
        'sym: for cs in &changed {
            if !after.is_visible(&m, cs.after_id) {
                continue;
            }
            for (prefix, rel_spelling) in &cs.splits {
                if !prefix.is_empty() && !entry_scopes.contains(prefix) {
                    continue;
                }
                let Found::One(before_id) = before.resolve(&m, prefix, rel_spelling) else {
                    continue;
                };
                let old_mod = before.module_of(before_id);
                let old_sym = before.name_of(before_id);
                if rename_map.contains_key(&(old_mod.to_owned(), old_sym.to_owned())) {
                    continue;
                }
                let Some(expected_after) = after.symbol_id(old_mod, old_sym) else {
                    continue;
                };
                if matches!(
                    after.resolve(&m, prefix, rel_spelling),
                    Found::One(resolved) if after.same_symbol(resolved, expected_after)
                ) {
                    continue;
                }
                if entry.text.contains(cs.leaf) {
                    hit = true;
                    break 'sym;
                }
            }
        }
        if hit {
            out.insert(m);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_scope_shifted_uses(
    entry: &FileEntry,
    ef: &ElaboratedFile,
    ast: &Ast<'_>,
    local_scopes: &LocalScopes,
    planned: &[PlannedGlobal],
    before: &ScopeView,
    after: &ScopeView,
    rename_map: &BTreeMap<(String, String), String>,
    file_edits: &mut Vec<TextEdit>,
    warnings: &mut Vec<String>,
) {
    let shifted_decls: Vec<&PlannedGlobal> = planned
        .iter()
        .filter(|p| p.def_path == entry.path && p.moved_namespace)
        .collect();
    // Snapshot existing edit spans so we never emit overlapping edits.
    let existing_edit_spans: Vec<Span> = file_edits.iter().map(|e| e.span).collect();
    // Constructor patterns resolve against the scrutinee's inductive type,
    // never enclosing namespace scope, and cannot be module-qualified.
    let pattern_spans: BTreeSet<(u32, u32)> = ast
        .patterns
        .iter()
        .filter_map(|p| match &p.kind {
            Pattern::Path(segs, _) => {
                Some((segs.first()?.span.start, segs.last()?.span.end))
            }
            _ => None,
        })
        .collect();
    let mut handled_spans: HashSet<(u32, u32)> = HashSet::new();
    for item in &ef.info.items {
        let InfoKind::Global(id) = item.kind else { continue };
        if pattern_spans.contains(&(item.span.start, item.span.end)) {
            continue;
        }
        if !handled_spans.insert((item.span.start, item.span.end)) {
            continue;
        }
        if entry
            .imports
            .iter()
            .any(|im| im.span.start <= item.span.start && item.span.end <= im.span.end)
        {
            continue;
        }
        if entry
            .decls
            .iter()
            .any(|d| d.qualified_name_span == item.span || d.name_span == item.span)
        {
            continue;
        }
        if existing_edit_spans.iter().any(|sp| {
            if sp.start == sp.end {
                item.span.start < sp.start && sp.start < item.span.end
            } else {
                sp.start < item.span.end && item.span.start < sp.end
            }
        }) {
            continue;
        }
        let raw_name = item.ty.as_deref().unwrap_or("");
        let (sym_mod, sym_name) =
            resolve_slot_name(id, raw_name, &ef.info.slots, &entry.module);
        if rename_map.contains_key(&(sym_mod.to_owned(), sym_name.to_owned())) {
            continue;
        }
        let Some(written) = entry
            .text
            .get(item.span.start as usize..item.span.end as usize)
        else {
            continue;
        };
        let enclosing = shifted_decls
            .iter()
            .copied()
            .find(|p| p.decl_full_span.start <= item.span.start && item.span.end <= p.decl_full_span.end);
        let old_scope = enclosing_scope_at(ast, item.span.start);
        let new_scope: Vec<String> = match enclosing {
            Some(p) => p
                .new_owner
                .as_deref()
                .map(|o| o.split("::").map(str::to_owned).collect())
                .unwrap_or_default(),
            None => old_scope.clone(),
        };
        let Some(before_id) = before.symbol_id(sym_mod, sym_name) else {
            continue;
        };
        if !matches!(
            before.resolve(&entry.module, &old_scope, written),
            Found::One(resolved) if before.same_symbol(resolved, before_id)
        ) {
            continue;
        }
        let Some(after_id) = after.symbol_id(sym_mod, sym_name) else {
            continue;
        };
        let after_res = after.resolve(&entry.module, &new_scope, written);
        if matches!(
            after_res,
            Found::One(resolved) if after.same_symbol(resolved, after_id)
        ) {
            continue;
        }
        // Meaning changed (shadowed or made ambiguous)! Qualify it cleanly.
        let target_name = after.name_of(after_id);
        let target_mod = after.module_of(after_id);
        let replacement = if matches!(
            after.resolve(&entry.module, &new_scope, target_name),
            Found::One(r) if after.same_symbol(r, after_id)
        ) && !(!target_name.contains("::") && local_scopes.is_local_in_scope(target_name, item.span))
        {
            target_name.to_owned()
        } else {
            format!("{target_mod}::{target_name}")
        };
        match (enclosing, after_res) {
            (Some(enc), _) => {
                warnings.push(format!(
                    "{}: moving `{}` into `{}` shadowed `{written}`; qualified as `{replacement}`",
                    files::label(&entry.path),
                    enc.old_qualified,
                    enc.new_owner.as_deref().unwrap_or(""),
                ));
            }
            (None, Found::Many) => {
                warnings.push(format!(
                    "{}: rename made `{written}` ambiguous; qualified as `{replacement}`",
                    files::label(&entry.path),
                ));
            }
            (None, Found::One(other)) => {
                let scope_desc = if new_scope.is_empty() {
                    String::new()
                } else {
                    format!(" in `{}`", new_scope.join("::"))
                };
                let shadower = after.name_of(other);
                warnings.push(format!(
                    "{}: rename introduced `{shadower}` which shadowed `{written}`{scope_desc}; qualified as `{replacement}`",
                    files::label(&entry.path),
                ));
            }
            (None, Found::Absent) => {
                warnings.push(format!(
                    "{}: rename changed resolution of `{written}`; qualified as `{replacement}`",
                    files::label(&entry.path),
                ));
            }
        }
        file_edits.push(TextEdit {
            span: item.span,
            new_text: replacement,
        });
    }
}

