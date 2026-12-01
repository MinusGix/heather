//! `record R extends P(…), Q as q { … }` — record composition by flattening
//! (docs/language/surface-records.md §6.4, issues/record-extends.md).
//!
//! The class discipline (docs/language/classes/traits-layer1-design.md §3),
//! read off the parent records' registered declarations rather than a class
//! table: each untagged parent's already flattened fields, in order, ahead
//! of the record's own; a shared ancestor once; two unrelated ancestors with
//! one field name refused. A tagged parent is one ordinary field
//! `q: Q(…)`. The flattened declaration is then an ordinary record, lowered
//! by the tier-0 path with nothing to know about `extends`.
//!
//! After it, one **projection** per untagged ancestor, the record analogue
//! of a class's canonical parent (traits-layer1 §4.4):
//!
//! ```text
//! fn R::P<A…>({v…}, self r: R<A…>(v…)) -> P<…>(…) { P { f: r.f, … } }
//! ```
//!
//! so `r.P().f` is `r.f` by β and Σ-β, and every lemma about `P` applies to
//! `r.P()`.
//!
//! Instantiating a parent at the written arguments is a **rename**: the
//! first slice restricts every argument to one of the record's own type or
//! value parameters, as `class extends` does (traits-layer1 §7.2).

use heather_kernel::rc::Rc;

use heather_syntax::{
    Block, ClassRef, Decl, DeclKind, Expr, ExprKind, FieldDecl, InductiveDecl, Param, ParamOrigin,
    RecordLitField, Span, Stmt, Ty, TyKind, TyParam, class_ty,
};

use crate::inductive::{Inductive, InductivesMut, Lineage};
use crate::names::NameKind;
use crate::name_lookup::NameLookup;
use crate::traits::{Classes, Ren, render_expr, render_ty, rename_expr, rename_ty};
use crate::{Elaborator, R, err};

/// Records' `extends` part of the elaborator that writes.
pub(crate) struct RecordsMut<'e>(pub(crate) &'e mut Elaborator);

impl std::ops::Deref for RecordsMut<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl std::ops::DerefMut for RecordsMut<'_> {
    fn deref_mut(&mut self) -> &mut Elaborator {
        self.0
    }
}

/// An ancestor as written in the descendant's names, for messages and for
/// identity: two references are one ancestor exactly when they render alike.
fn written(r: &ClassRef) -> String {
    let base = r.name.rsplit("::").next().unwrap_or(&r.name);
    let mut s = base.to_string();
    if !r.args.is_empty() {
        s.push('<');
        s.push_str(&r.args.iter().map(render_ty).collect::<Vec<_>>().join(", "));
        s.push('>');
    }
    if !r.index.is_empty() {
        s.push('(');
        s.push_str(&r.index.iter().map(render_expr).collect::<Vec<_>>().join(", "));
        s.push(')');
    }
    s
}

fn shown(key: &str) -> &str {
    key.rsplit("::").next().unwrap_or(key)
}

impl RecordsMut<'_> {
    pub(crate) fn elab_extending_record(&mut self, d: &InductiveDecl) -> R<()> {
        if !d.is_record || d.ctors.len() != 1 {
            return err(format!("`{}` writes `extends`, which only a `record` takes", d.name), d.span);
        }
        if d.name.contains("::") {
            return err(
                format!(
                    "`{}` is declared in a type's namespace and writes `extends`: its \
                     projections would be members of a member; declare the composed \
                     record at the top level",
                    d.name
                ),
                d.span,
            );
        }
        let own_params: Vec<&str> =
            d.params.iter().map(String::as_str).chain(d.valparams.iter().map(|p| p.name.as_str())).collect();
        let mut fields: Vec<FieldDecl> = Vec::new();
        let mut owner: Vec<Option<usize>> = Vec::new();
        let mut ancestors: Vec<ClassRef> = Vec::new();
        for parent in &d.extends {
            let (pind, rename, key) = self.parent_view(d, parent)?;
            let at = ClassRef {
                name: key.clone(),
                args: parent.args.clone(),
                index: parent.index.clone(),
                path: Vec::new(),
                span: parent.span,
            };
            // `extends Q as q`: one real field, and nothing flattened.
            if let Some(tag) = parent.path.first() {
                fields.push(FieldDecl {
                    name: Some(tag.clone()),
                    ty: class_ty(key.clone(), parent.args.clone(), parent.index.clone(), parent.span),
                    default: None,
                    span: parent.span,
                });
                owner.push(None);
                continue;
            }
            // The parent's ancestors come with it, renamed the same way;
            // `amap` takes the parent's owner indices to the child's.
            let mut amap = Vec::new();
            for a in &pind.ancestors {
                let a = ClassRef {
                    name: a.name.clone(),
                    args: a.args.iter().map(|t| rename_ty(&rename, t)).collect(),
                    index: a.index.iter().map(|e| rename_expr(&rename, e)).collect(),
                    path: Vec::new(),
                    span: parent.span,
                };
                amap.push(add_ancestor(d, &mut ancestors, a)?);
            }
            let me = add_ancestor(d, &mut ancestors, at)?;
            let qualify = self.qualifier(&pind);
            let ctor = &pind.ctors[0];
            for (k, (name, ty)) in ctor.fields.iter().enumerate() {
                let name = name.clone().unwrap_or_default();
                let from = pind.field_owner.get(k).copied().flatten().map_or(me, |i| amap[i]);
                if let Some(prev) = fields.iter().position(|g| g.name.as_deref() == Some(name.as_str())) {
                    // A shared ancestor reached twice contributes once. Two
                    // unrelated declarations contributing one name is a
                    // collision, not a merge.
                    if owner[prev] == Some(from) {
                        continue;
                    }
                    let prev_from = match owner[prev] {
                        Some(i) => format!("`{}`", written(&ancestors[i])),
                        None => format!("the tagged parent field `{name}`"),
                    };
                    return err(
                        format!(
                            "field `{name}` of `{}` is inherited from both {prev_from} and `{}`, \
                             which are unrelated: flattening collapses a shared ancestor reached \
                             by two paths, it does not merge two different fields; hold one \
                             parent as a field with `extends … as name`",
                            d.name,
                            written(&ancestors[from])
                        ),
                        parent.span,
                    );
                }
                if own_params.contains(&name.as_str()) {
                    return err(
                        format!(
                            "`{}` inherits a field `{name}` from `{}`, and `{name}` is also one of \
                             `{}`'s parameters: inside the flattened record the field would \
                             capture it; rename the parameter",
                            d.name,
                            written(&ancestors[from]),
                            d.name
                        ),
                        parent.span,
                    );
                }
                let ty = rename_ty(&qualify, &rename_ty(&rename, ty));
                let default = ctor.defaults.get(k).cloned().flatten().map(|e| {
                    Box::new(rename_expr(&qualify, &rename_expr(&rename, &e)))
                });
                fields.push(FieldDecl { name: Some(name), ty, default, span: parent.span });
                owner.push(Some(from));
            }
        }
        for f in &d.ctors[0].fields {
            if let Some(prev) = fields.iter().position(|g| g.name == f.name) {
                let name = f.name.clone().unwrap_or_default();
                let what = match owner[prev] {
                    Some(i) => format!("a field `{name}` inherited from `{}`", written(&ancestors[i])),
                    None => format!("a parent field `{name}` (`extends … as {name}`)"),
                };
                return err(
                    format!(
                        "`{}` already has {what}: a record does not redeclare an inherited field",
                        d.name
                    ),
                    f.span,
                );
            }
            fields.push(f.clone());
            owner.push(None);
        }
        let mut flat = d.clone();
        flat.extends.clear();
        flat.ctors[0].fields = fields;
        let lineage = Lineage { ancestors: ancestors.clone(), field_owner: owner };
        InductivesMut(self).elab_inductive_lineage(&flat, Vec::new(), lineage)?;
        for anc in &ancestors {
            let decl = self.projection(d, anc)?;
            self.elab_decl(&decl)?;
        }
        Ok(())
    }

    /// The parent's declaration, the rename that instantiates it at the
    /// written arguments, and its declaration key.
    fn parent_view(&self, d: &InductiveDecl, parent: &ClassRef) -> R<(Rc<Inductive>, Ren, String)> {
        let Some(key) = NameLookup(self).key_of_kinds(&parent.name, &[NameKind::Inductive]) else {
            return Err(self.name_miss(
                &parent.name,
                format!("`{}` is not a record in scope, so `{}` cannot extend it", parent.name, d.name),
                parent.span,
            ));
        };
        let Some(pind) = self.types.inductive(&key).cloned() else {
            return err(format!("`{}` is not a record in scope", parent.name), parent.span);
        };
        if Classes(self).lookup_class(&key).is_some() {
            return err(
                format!(
                    "`{}` is a class: a record extends records, and a class's parents are \
                     extended by a `class` (docs/language/classes/traits-layer1-design.md §3)",
                    parent.name
                ),
                parent.span,
            );
        }
        if !pind.is_record || pind.ctors.len() != 1 || pind.index.is_some() || pind.codata {
            return err(
                format!(
                    "`{}` is not a record: `extends` flattens a record's named fields, and an \
                     `inductive` has constructors, not fields",
                    parent.name
                ),
                parent.span,
            );
        }
        if pind.params.len() != parent.args.len() {
            return err(
                format!(
                    "`{}` takes {} type argument(s), {} given",
                    parent.name,
                    pind.params.len(),
                    parent.args.len()
                ),
                parent.span,
            );
        }
        if pind.valparams.len() != parent.index.len() {
            return err(
                format!(
                    "`{}` takes {} value argument(s), {} given: write `extends {}({})`",
                    parent.name,
                    pind.valparams.len(),
                    parent.index.len(),
                    parent.name,
                    pind.valparams.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(", ")
                ),
                parent.span,
            );
        }
        let restriction = |what: String, span: Span| {
            err::<(Rc<Inductive>, Ren, String)>(
                format!(
                    "an `extends` argument must be one of `{}`'s own {what}, and this one is \
                     not: instantiating a parent record at a computed argument is not \
                     supported yet (docs/language/surface-records.md §6.4); add the parameter \
                     to `{}`, or hold the parent as a field with `as`",
                    d.name, d.name
                ),
                span,
            )
        };
        let mut rename = Ren::new();
        for (p, a) in pind.params.iter().zip(&parent.args) {
            match &a.kind {
                TyKind::Named { name, args } if args.is_empty() && d.params.contains(name) => {
                    rename.insert(p.clone(), name.clone());
                }
                _ => return restriction(format!("type parameters (`{}`)", d.params.join(", ")), a.span),
            }
        }
        for ((p, _), a) in pind.valparams.iter().zip(&parent.index) {
            match &a.kind {
                ExprKind::Var(n) if d.valparams.iter().any(|q| q.name == *n) => {
                    rename.insert(p.clone(), n.clone());
                }
                _ => {
                    let own: Vec<&str> = d.valparams.iter().map(|q| q.name.as_str()).collect();
                    return restriction(format!("value parameters (`{}`)", own.join(", ")), a.span);
                }
            }
        }
        Ok((pind, rename, key))
    }

    /// A parent declared in another module wrote its field types in that
    /// module's scope, and the flattened record's are read in this one: each
    /// free name that resolves differently here is replaced by the
    /// declaration key it resolves to there. Best effort over what a field
    /// type can mention (types, globals); a binder name is never touched.
    fn qualifier(&self, pind: &Inductive) -> Ren {
        let mut m = Ren::new();
        if pind.scope.module == self.names.module() {
            return m;
        }
        let mut names = Vec::new();
        let mut bound: Vec<String> = pind.params.clone();
        bound.extend(pind.valparams.iter().map(|(n, _)| n.clone()));
        for (name, ty) in &pind.ctors[0].fields {
            bound.extend(name.iter().cloned());
            ty_names(ty, &mut names, &mut bound);
        }
        for d in pind.ctors[0].defaults.iter().flatten() {
            expr_names(d, &mut names, &mut bound);
        }
        names.sort();
        names.dedup();
        let there: Vec<(String, Option<String>)> = {
            let _scope = self.use_inductive_scope(pind);
            names
                .iter()
                .filter(|n| !bound.contains(n))
                .map(|n| (n.clone(), self.key_of(n)))
                .collect()
        };
        for (n, k) in there {
            if let Some(k) = k
                && self.key_of(&n).as_deref() != Some(k.as_str())
            {
                m.insert(n, k);
            }
        }
        m
    }

    /// `fn R::P<A…>({v…}, self r: R<A…>(v…)) -> P<…>(…) { P { f: r.f, … } }`.
    fn projection(&self, d: &InductiveDecl, anc: &ClassRef) -> R<Decl> {
        let span = anc.span;
        let Some(aind) = self.types.inductive(&anc.name).cloned() else {
            return err(format!("`{}` is not a record in scope", anc.name), span);
        };
        let var = |n: &str| Expr { kind: ExprKind::Var(n.to_string()), span };
        let mut recv = "r".to_string();
        while d.valparams.iter().any(|p| p.name == recv) || d.params.contains(&recv) {
            recv.push('\'');
        }
        let tyargs: Vec<Ty> = d
            .params
            .iter()
            .map(|p| Ty { kind: TyKind::Named { name: p.clone(), args: Vec::new() }, span })
            .collect();
        let self_ty = class_ty(d.name.clone(), tyargs, d.valparams.iter().map(|v| var(&v.name)).collect(), span);
        let mut params: Vec<Param> = d
            .valparams
            .iter()
            .map(|v| Param {
                implicit: true,
                is_self: false,
                solver: None,
                default: None,
                origin: ParamOrigin::Written,
                symbol: None,
                span,
                ..v.clone()
            })
            .collect();
        params.push(Param {
            name: recv.clone(),
            ty: self_ty,
            implicit: false,
            is_self: true,
            solver: None,
            default: None,
            origin: ParamOrigin::Written,
            symbol: None,
            span,
        });
        let fields = aind.ctors[0]
            .fields
            .iter()
            .filter_map(|(n, _)| n.clone())
            .map(|f| RecordLitField {
                expr: Expr {
                    kind: ExprKind::Dot {
                        recv: Box::new(var(&recv)),
                        name: f.clone(),
                        tyargs: Vec::new(),
                        args: None,
                        named: Vec::new(),
                    },
                    span,
                },
                name: f,
                span,
            })
            .collect();
        let body = Expr { kind: ExprKind::RecordLit { name: anc.name.clone(), tyargs: Vec::new(), fields }, span };
        Ok(Decl {
            kind: DeclKind::Fn,
            is_meta: false,
            is_evidence: false,
            is_interface: false,
            partial: None,
            value: false,
            elaborates: None,
            name: format!("{}::{}", d.name, shown(&anc.name)),
            tyvars: d.params.iter().map(|p| TyParam { name: p.clone(), level: 0, span }).collect(),
            params,
            result: class_ty(anc.name.clone(), anc.args.clone(), anc.index.clone(), span),
            decreases: None,
            depth: None,
            unfolding: Vec::new(),
            body: Block { stmts: Vec::new(), result: Box::new(body), ons: Vec::new(), span },
            span,
        })
    }
}

/// Record `candidate` among `ancestors`, returning its position. One
/// declaration at one instantiation is one ancestor however it is reached;
/// at two instantiations it is refused, since its fields would collide and
/// `R::P` would name two projections.
fn add_ancestor(d: &InductiveDecl, ancestors: &mut Vec<ClassRef>, candidate: ClassRef) -> R<usize> {
    let w = written(&candidate);
    for (i, a) in ancestors.iter().enumerate() {
        if a.name != candidate.name {
            continue;
        }
        if written(a) == w {
            return Ok(i);
        }
        return err(
            format!(
                "`{}` inherits `{}` at two instantiations (`{}` and `{w}`): flattened, their \
                 fields would collide; hold one as a field with `extends … as name`",
                d.name,
                shown(&a.name),
                written(a)
            ),
            candidate.span,
        );
    }
    ancestors.push(candidate);
    Ok(ancestors.len() - 1)
}

/// The names a field type mentions where a type or a global could stand
/// (`names`), and the names its binders introduce (`bound`).
fn ty_names(t: &Ty, names: &mut Vec<String>, bound: &mut Vec<String>) {
    match &t.kind {
        TyKind::Nat | TyKind::Univ { .. } | TyKind::Ctx | TyKind::TyCode { .. } | TyKind::Splice { .. } => {}
        TyKind::Eq(a, b) => {
            expr_names(a, names, bound);
            expr_names(b, names, bound);
        }
        TyKind::OfExpr(e) | TyKind::TypeOf(e) | TyKind::Fin(e) => expr_names(e, names, bound),
        TyKind::Named { name, args } => {
            names.push(name.clone());
            for a in args {
                ty_names(a, names, bound);
            }
        }
        TyKind::Vec { elem, len } => {
            ty_names(elem, names, bound);
            expr_names(len, names, bound);
        }
        TyKind::Squash(inner) => ty_names(inner, names, bound),
        TyKind::Fn { binder, dom, cod, .. } => {
            bound.extend(binder.iter().cloned());
            ty_names(dom, names, bound);
            ty_names(cod, names, bound);
        }
        TyKind::Code { ty, .. } => ty_names(ty, names, bound),
    }
}

fn expr_names(e: &Expr, names: &mut Vec<String>, bound: &mut Vec<String>) {
    crate::surface::walk_expr(e, &mut |x| match &x.kind {
        ExprKind::Var(n) => names.push(n.clone()),
        ExprKind::Lam { binders, .. } => bound.extend(binders.iter().map(|b| b.name.clone())),
        ExprKind::Block(b) => {
            for s in &b.stmts {
                match s {
                    Stmt::Let { name, .. } | Stmt::LetCode { name, .. } => bound.push(name.clone()),
                    Stmt::LetRecord { fields, .. } => {
                        for f in fields {
                            crate::measure::pat_names(&f.pat, bound);
                        }
                    }
                }
            }
        }
        ExprKind::Match { eqbind, arms, .. } => {
            bound.extend(eqbind.iter().cloned());
            for a in arms {
                for p in &a.binders {
                    crate::measure::pat_names(p, bound);
                }
            }
        }
        _ => {}
    });
}
