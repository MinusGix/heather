//! Return tuples (issues/named-dependent-return-tuples.md), lowered onto
//! generated records before any declaration is elaborated.
//!
//! A `fn`'s result written `→ (lo: u64, hi: u64, f: &{line[lo .. hi]}
//! List<u8>)`, or the flat tuple the parser writes for a `fn` with several
//! `&mut` parameters (`(a: A, b: B, value: R)`), is a [`TyKind::Tuple`]. It
//! becomes an ordinary `record` declared just before the function, named
//! after it and unspellable (`f#ret`), whose fields are the components in
//! order, and the function's result is that record applied to what the
//! components' types mention of the function's own parameters:
//!
//! ```text
//! fn f<A>(n: Nat, x: A) → (v: [A; n], k: Fin(n))
//! ⇒ record f#ret<A>(n: Nat) { v: [A; n], k: Fin(n) }
//!   fn f<A>(n: Nat, x: A) → f#ret<A>(n)
//! ```
//!
//! So everything downstream is the record machinery as it stands: `⟨…⟩` and
//! the tuple expression `(e1, e2)` build one at the expected type, `.lo`
//! projects, and `let (a, b) = e;` destructures positionally, with the
//! components' dependency carried by the record's Σ telescope. Nothing here
//! reaches the kernel but a record.

use heather_syntax::{
    Decl, InductiveDecl, CtorDecl, Expr, ExprKind, FieldDecl, InstanceBody, Item, Param, ParamMode,
    ParamOrigin, ReturnView, Ty, TyKind, TupleField, tuple_field_name,
};

use crate::{err, R};
use crate::alpha::rename_ty;
use crate::measure::mentions_ty;

/// The record a `fn` named `name`'s `k`-th return tuple (in pre-order,
/// `k = 0` the outermost) lowers to.
pub(crate) fn record_name(name: &str, k: usize) -> String {
    if k == 0 { format!("{name}#ret") } else { format!("{name}#ret{k}") }
}

/// Lower every return tuple in `items`, each record declared just before
/// the item whose declaration wrote it.
pub(crate) fn expand(items: &mut Vec<Item>) -> R<()> {
    if !items.iter().any(item_has_tuple) {
        return Ok(());
    }
    let mut out = Vec::with_capacity(items.len() + 1);
    for mut item in std::mem::take(items) {
        let mut records = Vec::new();
        match &mut item {
            Item::Decl(d) => lower_decl(d, &mut records)?,
            Item::Prefixed(p) => lower_decl(&mut p.decl, &mut records)?,
            Item::Instance(i) => {
                if let InstanceBody::Block(ds) = &mut i.body {
                    for d in ds {
                        lower_decl(d, &mut records)?;
                    }
                }
            }
            _ => {}
        }
        out.extend(records.into_iter().map(Item::Inductive));
        out.push(item);
    }
    *items = out;
    Ok(())
}

fn item_has_tuple(item: &Item) -> bool {
    match item {
        Item::Decl(d) => has_tuple(&d.result),
        Item::Prefixed(p) => has_tuple(&p.decl.result),
        Item::Instance(i) => matches!(&i.body, InstanceBody::Block(ds) if ds.iter().any(|d| has_tuple(&d.result))),
        _ => false,
    }
}

fn has_tuple(t: &Ty) -> bool {
    match &t.kind {
        TyKind::Tuple { .. } => true,
        TyKind::Named { args, .. } => args.iter().any(has_tuple),
        _ => false,
    }
}

/// One declaration's return tuples, the records pushed innermost first.
/// The outermost tuple's components' views stay on the declaration, as
/// [`ReturnView::Components`], for the judgments that read a declaration's
/// returned views (the tactic host's `ReturnTuple` request).
fn lower_decl(d: &mut Decl, records: &mut Vec<InductiveDecl>) -> R<()> {
    if !has_tuple(&d.result) {
        return Ok(());
    }
    if d.return_view.is_some() {
        return err(
            format!("`{}` returns a tuple: a returned view is written on its component, `→ (x: &{{…}} T, …)`", d.name),
            d.result.span,
        );
    }
    let mut result = d.result.clone();
    let mut next = 0;
    let mut views = None;
    lower_ty(d, &mut result, &mut next, records, &mut views)?;
    d.result = result;
    d.return_view = views.map(ReturnView::Components);
    Ok(())
}

/// A tuple where a result may hold one: the result itself, or the answer of
/// the `Mutated` pair a single `&mut` parameter wraps it in.
fn lower_ty(
    d: &Decl,
    t: &mut Ty,
    next: &mut usize,
    records: &mut Vec<InductiveDecl>,
    views: &mut Option<Vec<(String, Option<ReturnView>)>>,
) -> R<()> {
    match &mut t.kind {
        TyKind::Named { args, .. } => {
            for a in args {
                lower_ty(d, a, next, records, views)?;
            }
            Ok(())
        }
        TyKind::Tuple { fields, dependent } => {
            let name = record_name(&d.name, *next);
            if *next == 0 {
                *views = Some(component_views(fields));
            }
            *next += 1;
            let mut fields = std::mem::take(fields);
            for f in &mut fields {
                lower_ty(d, &mut f.ty, next, records, views)?;
            }
            let (mut record, applied) = record_of(d, &name, fields, *dependent, t.span)?;
            // The record is an item of its own, and a cached module replays
            // an item whose source text is unchanged (its span's,
            // docs/infrastructure/declaration-slice-replay-design.md §3): the
            // record's text is its function's, which names it and spells its
            // fields, not the tuple's (`u8`, the flat tuple of a function
            // with two `&mut` parameters, is any such function's)
            // (issues/decl-replay-prefix-generator-stale.md).
            record.span = d.span;
            records.push(record);
            *t = applied;
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Each component's name and returned view. A nested tuple's components
/// are its own record's, and not listed.
fn component_views(fields: &[TupleField]) -> Vec<(String, Option<ReturnView>)> {
    fields.iter().enumerate().map(|(i, f)| (tuple_field_name(f, i), f.view.clone())).collect()
}

/// Every name a component's view reads is a parameter of `d` or a component
/// before it: what the declaration checks of the [`ReturnView::Components`]
/// its lowering left, so a wrong one refuses the declaration, not its module.
pub(crate) fn check_component_views(d: &Decl, components: &[(String, Option<ReturnView>)]) -> R<()> {
    for (i, (name, view)) in components.iter().enumerate() {
        if matches!(view, Some(ReturnView::Elided)) && !d.params.iter().any(|p| !p.implicit) {
            return err(
                format!("component `{name}`'s elided view `&T` on `{}` needs an explicit parameter to borrow from", d.name),
                d.result.span,
            );
        }
        let Some(ReturnView::Places(places)) = view else { continue };
        let known = |x: &str| d.params.iter().any(|p| p.name == x) || components[..i].iter().any(|(n, _)| n == x);
        if places.is_empty() {
            return err("returned-view region `&{…}` must name at least one parameter or place", d.result.span);
        }
        for place in places {
            let Some(root) = heather_syntax::place_root(place) else {
                return err(
                    "a returned-view region `&{…}` names a parameter or a place of one (`x`, `x.f`, `x[lo..hi]`)",
                    place.span,
                );
            };
            let mut read = vec![root];
            place_indices(place, &mut read);
            if let Some(x) = read.into_iter().find(|x| !known(x)) {
                return err(
                    format!("component `{name}`'s returned view names `{x}`, which is no parameter of `{}` or a component before it", d.name),
                    place.span,
                );
            }
        }
    }
    Ok(())
}

/// The names a place's indices and bounds read (`lo`, `hi` in
/// `line[lo .. hi]`).
fn place_indices<'a>(place: &'a Expr, out: &mut Vec<&'a str>) {
    let mut atom = |e: &'a Expr| {
        if let ExprKind::Var(x) = &e.kind {
            out.push(x.as_str());
        }
    };
    match &place.kind {
        ExprKind::Dot { recv, .. } => place_indices(recv, out),
        ExprKind::Index { recv, idx, .. } => {
            atom(idx);
            place_indices(recv, out);
        }
        ExprKind::Slice { recv, lo, hi } => {
            if let Some(lo) = lo {
                atom(lo);
            }
            if let Some(hi) = hi {
                atom(hi);
            }
            place_indices(recv, out);
        }
        _ => {}
    }
}

/// The record a tuple's components declare, and the type the function's
/// result becomes: the record at the type and value parameters the
/// components mention, transitively through those parameters' own types.
fn record_of(
    d: &Decl,
    name: &str,
    fields: Vec<TupleField>,
    dependent: bool,
    span: heather_syntax::Span,
) -> R<(InductiveDecl, Ty)> {
    let names: Vec<String> = fields.iter().enumerate().map(|(i, f)| tuple_field_name(f, i)).collect();
    for (i, n) in names.iter().enumerate() {
        if names[..i].contains(n) {
            return err(format!("the return tuple names `{n}` twice"), fields[i].span);
        }
    }
    // Which parameter each component's type reads: a name is a component
    // where a written tuple put one before it, and the parameter otherwise.
    let reads = |i: usize, p: &str| {
        mentions_ty(&fields[i].ty, p) && !(dependent && names[..i].iter().any(|n| n == p))
    };
    let mut captured: Vec<bool> = d.params.iter().map(|p| (0..fields.len()).any(|i| reads(i, &p.name))).collect();
    // A captured parameter's type is the record's to state too.
    for k in (0..d.params.len()).rev() {
        if captured[k] {
            for j in 0..k {
                if mentions_ty(&d.params[k].ty, &d.params[j].name) {
                    captured[j] = true;
                }
            }
        }
    }
    let valparams: Vec<&Param> = d.params.iter().zip(&captured).filter(|(_, c)| **c).map(|(p, _)| p).collect();
    // A parameter the record states under a component's name is renamed in
    // the record, where it reads the parameter.
    let renamed = |p: &str| if names.iter().any(|n| n == p) { format!("{p}#in") } else { p.to_string() };
    let mut record_fields = Vec::with_capacity(fields.len());
    for (i, f) in fields.iter().enumerate() {
        let mut ty = f.ty.clone();
        for p in &valparams {
            let to = renamed(&p.name);
            if to != p.name && reads(i, &p.name) {
                rename_ty(&mut ty, &p.name, &to);
            }
        }
        record_fields.push(FieldDecl { name: Some(names[i].clone()), ty, default: None, span: f.span });
    }
    let record_params: Vec<Param> = valparams
        .iter()
        .map(|p| {
            let mut ty = p.ty.clone();
            for q in &valparams {
                let to = renamed(&q.name);
                if to != q.name {
                    rename_ty(&mut ty, &q.name, &to);
                }
            }
            Param {
                name: renamed(&p.name),
                ty,
                implicit: false,
                is_self: false,
                solver: None,
                default: None,
                origin: ParamOrigin::Written,
                symbol: None,
                mode: ParamMode::default(),
                span: p.span,
            }
        })
        .collect();
    let mentioned = |a: &str| {
        record_fields.iter().any(|f| mentions_ty(&f.ty, a)) || record_params.iter().any(|p| mentions_ty(&p.ty, a))
    };
    let tyvars: Vec<String> = d.tyvars.iter().filter(|a| mentioned(&a.name)).map(|a| a.name.clone()).collect();
    let record = InductiveDecl {
        visibility: d.visibility,
        name: name.to_string(),
        params: tyvars.clone(),
        valparams: record_params,
        varies: None,
        ctors: vec![CtorDecl { name: name.to_string(), fields: record_fields, result: None, span }],
        is_record: true,
        is_codata: false,
        index: None,
        extends: Vec::new(),
        span,
    };
    let tyargs: Vec<Ty> = tyvars.iter().map(|a| Ty { kind: TyKind::Named { name: a.clone(), args: Vec::new() }, span }).collect();
    let applied = if valparams.is_empty() {
        Ty { kind: TyKind::Named { name: name.to_string(), args: tyargs }, span }
    } else {
        let var = |n: &str| Expr { kind: ExprKind::Var(n.to_string()), span };
        let head = if tyargs.is_empty() {
            var(name)
        } else {
            Expr { kind: ExprKind::TyApp { head: Box::new(var(name)), args: tyargs }, span }
        };
        let app = Expr {
            kind: ExprKind::App {
                head: Box::new(head),
                args: valparams.iter().map(|p| var(&p.name)).collect(),
                named: Vec::new(),
                explicit: false,
                goal_oriented: false,
            },
            span,
        };
        Ty { kind: TyKind::OfExpr(Box::new(app)), span }
    };
    Ok((record, applied))
}
