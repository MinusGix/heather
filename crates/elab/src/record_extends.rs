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
//! Instantiating a parent at the written arguments is a **substitution**
//! (`traits::Ren`, the walk a class's computed index goes through): an
//! argument that is one of the record's own parameters renames, any other
//! (`Bounded(n + 1)`, `Pair<Nat>`) is substituted whole. The walk knows the
//! binders of the parent's field types and of its Σ spine, so a substituted
//! argument a binder would capture is refused by name rather than captured.
//!
//! Last, one evidence rule per inherited `Pos<A>` field, `R::f_positive`,
//! as the parser declares for a record's own (positivity-evidence-design
//! §11, §13).

use heather_kernel::rc::Rc;
use heather_kernel::term::Numeral;

use heather_syntax::{
    Block, ClassRef, Decl, DeclKind, Expr, ExprKind, FieldDecl, InductiveDecl, OpFixity, Param,
    ParamOrigin, RecordLitField, Span, Ty, TyKind, TyParam, class_ty,
};

use crate::inductive::{Inductive, InductivesMut, Lineage};
use crate::names::NameKind;
use crate::name_lookup::NameLookup;
use crate::traits::{
    Classes, Ren, free_names_of_expr, free_names_of_ty, render_expr, render_ty, rename_expr, rename_ty,
};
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
        let own_params: Vec<&str> =
            d.params.iter().map(String::as_str).chain(d.valparams.iter().map(|p| p.name.as_str())).collect();
        let mut fields: Vec<FieldDecl> = Vec::new();
        let mut owner: Vec<Option<usize>> = Vec::new();
        let mut ancestors: Vec<ClassRef> = Vec::new();
        // Inherited `Pos<A>` fields, `(field, fact, parent)`, for their rules.
        let mut positive: Vec<(String, String, String)> = Vec::new();
        for parent in &d.extends {
            let (pind, inst, key) = self.parent_view(d, parent)?;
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
                    args: a.args.iter().map(|t| rename_ty(&inst, t)).collect(),
                    index: a.index.iter().map(|e| rename_expr(&inst, e)).collect(),
                    path: Vec::new(),
                    span: parent.span,
                };
                amap.push(add_ancestor(d, &mut ancestors, a)?);
            }
            let me = add_ancestor(d, &mut ancestors, at)?;
            let ctor = &pind.ctors[0];
            let pnames: Vec<String> = ctor.fields.iter().map(|(n, _)| n.clone().unwrap_or_default()).collect();
            for (f, fact) in pnames.iter().zip(pnames.iter().skip(1)) {
                if *fact == format!("{f}_pos")
                    && self.names.global(&format!("{key}::{f}_positive")).is_some()
                    && !positive.iter().any(|(g, ..)| g == f)
                {
                    positive.push((f.clone(), fact.clone(), shown(&key).to_string()));
                }
            }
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
                // The parent's earlier fields are binders of its Σ spine.
                let mark = inst.bind(pnames[..k].iter().cloned());
                let ty = rename_ty(&inst, ty);
                let default = ctor.defaults.get(k).cloned().flatten().map(|e| Box::new(rename_expr(&inst, &e)));
                let captured = inst.take_captured();
                inst.unbind(mark);
                if let Some((binder, param)) = captured.first() {
                    let by = if pnames[..k].contains(binder) {
                        format!("the field `{binder}` before it binds `{binder}`")
                    } else {
                        format!("its type binds `{binder}` around `{param}`")
                    };
                    return err(
                        format!(
                            "`{}` instantiates `{}`'s `{param}` at an argument that mentions \
                             `{binder}`, and in field `{name}` {by}: substituted there, the \
                             argument would be captured; rename `{binder}` on one side",
                            d.name,
                            written(&ancestors[me])
                        ),
                        parent.span,
                    );
                }
                // In the flattened record the fields before this one are
                // binders too: one inherited from another parent must not
                // capture a name this field's type reads free.
                let mut free = free_names_of_ty(&ty);
                if let Some(e) = &default {
                    free.extend(free_names_of_expr(e));
                }
                if let Some(x) = free
                    .iter()
                    .find(|x| !pnames[..k].contains(x) && fields.iter().any(|g| g.name.as_deref() == Some(x.as_str())))
                {
                    return err(
                        format!(
                            "field `{name}` of `{}` reads `{x}`, and `{}` already has a field \
                             `{x}` from another parent, which would capture it in the flattened \
                             record; hold one parent as a field with `extends … as name`",
                            written(&ancestors[me]),
                            d.name
                        ),
                        parent.span,
                    );
                }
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
        // Every refusal comes before the first declaration is registered: a
        // refused item leaves nothing behind in the module's delta.
        if let Some(pos) = positive.first() {
            self.mentions_every_parameter(d, &flat, pos)?;
        }
        let lineage = Lineage { ancestors: ancestors.clone(), field_owner: owner };
        InductivesMut(self).elab_inductive_lineage(&flat, Vec::new(), lineage)?;
        for anc in &ancestors {
            let decl = self.projection(d, anc)?;
            self.elab_decl(&decl)?;
        }
        for (field, fact, _) in &positive {
            let decl = positive_rule(d, field, fact);
            self.elab_decl(&decl)?;
        }
        Ok(())
    }

    /// An inherited `Pos<A>` field's rule finds the record's parameters by
    /// unifying the receiver's type, so each must appear in a field's type —
    /// the parser's rule for a record's own `Pos` field.
    fn mentions_every_parameter(&self, d: &InductiveDecl, flat: &InductiveDecl, pos: &(String, String, String)) -> R<()> {
        let mut free = Vec::new();
        for f in &flat.ctors[0].fields {
            free.extend(free_names_of_ty(&f.ty));
        }
        let all = d.params.iter().chain(d.valparams.iter().map(|p| &p.name));
        if let Some(p) = all.into_iter().find(|p| !free.contains(p)) {
            let (field, _, parent) = pos;
            return err(
                format!(
                    "`{}` inherits the `Pos<A>` field `{field}` from `{parent}`, whose rule \
                     `0 < r.{field}` finds the parameters by unifying the record's type, and \
                     `{p}` appears in no field's type: every instantiation of `{}` would be one \
                     type",
                    d.name, d.name
                ),
                d.span,
            );
        }
        Ok(())
    }

    /// The parent's declaration, the substitution that instantiates it at
    /// the written arguments (and re-qualifies the names its field types read
    /// in its own module's scope), and its declaration key.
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
        // An argument is written in R's head: each name it reads is one of
        // R's parameters or a global in scope here. An inherited field is
        // neither (the head is before the fields).
        let own = |n: &str| d.params.iter().any(|p| p == n) || d.valparams.iter().any(|q| q.name == n);
        let mut free: Vec<(String, Span)> = Vec::new();
        for a in &parent.args {
            free.extend(free_names_of_ty(a).into_iter().map(|n| (n, a.span)));
        }
        for a in &parent.index {
            free.extend(free_names_of_expr(a).into_iter().map(|n| (n, a.span)));
        }
        if let Some((n, span)) = free.into_iter().find(|(n, _)| !own(n) && self.key_of(n).is_none()) {
            return Err(self.name_miss(
                &n,
                format!(
                    "`{n}` in `extends {}` is neither a parameter of `{}` nor in scope: an \
                     `extends` argument is written in the record's head, before its fields",
                    written(parent),
                    d.name
                ),
                span,
            ));
        }
        let mut inst = self.qualifier(&pind);
        for (p, a) in pind.params.iter().zip(&parent.args) {
            match &a.kind {
                TyKind::Named { name, args } if args.is_empty() && d.params.contains(name) => {
                    inst.insert(p.clone(), name.clone());
                }
                _ => inst.insert_ty(p.clone(), a.clone()),
            }
        }
        for ((p, _), a) in pind.valparams.iter().zip(&parent.index) {
            match &a.kind {
                ExprKind::Var(n) if d.valparams.iter().any(|q| q.name == *n) => inst.insert(p.clone(), n.clone()),
                _ => inst.insert_expr(p.clone(), a.clone()),
            }
        }
        Ok((pind, inst, key))
    }

    /// A parent declared in another module wrote its field types in that
    /// module's scope, and the flattened record's are read in this one: each
    /// free name that resolves differently here is replaced by the
    /// declaration key it resolves to there. The names are the field types',
    /// defaults' and ancestors' arguments' free names, each read under its
    /// binders (`traits::free_names_of_ty`): the parent's parameters, its
    /// earlier fields, and every binder inside the term.
    fn qualifier(&self, pind: &Inductive) -> Ren {
        let mut m = Ren::new();
        if pind.scope.module == self.names.module() {
            return m;
        }
        let mut names = Vec::new();
        let mut bound: Vec<String> = pind.params.clone();
        bound.extend(pind.valparams.iter().map(|(n, _)| n.clone()));
        let ctor = &pind.ctors[0];
        for (k, (name, ty)) in ctor.fields.iter().enumerate() {
            let free = free_names_of_ty(ty);
            let default = ctor.defaults.get(k).cloned().flatten();
            let free = free.into_iter().chain(default.iter().flat_map(free_names_of_expr));
            names.extend(free.filter(|n| !bound.contains(n)));
            bound.extend(name.iter().cloned());
        }
        for a in &pind.ancestors {
            let free = a.args.iter().flat_map(free_names_of_ty).chain(a.index.iter().flat_map(free_names_of_expr));
            names.extend(free.filter(|n| !bound[..pind.params.len() + pind.valparams.len()].contains(n)));
        }
        names.sort();
        names.dedup();
        let there: Vec<(String, Option<String>)> = {
            let _scope = self.use_inductive_scope(pind);
            names.iter().map(|n| (n.clone(), self.key_of(n))).collect()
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
            mode: heather_syntax::ParamMode::Read,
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
            visibility: heather_syntax::Visibility::Public,
            kind: DeclKind::Fn,
            is_meta: false,
            is_evidence: false,
            is_csimp: false,
            is_interface: false, is_spec: false,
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
            return_view: None,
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

/// `evidence theorem R::f_positive<A…>({v…}, {r: R<A…>(v…)}): 0 < r.f { r.f_pos }`
/// for an inherited `Pos<A>` field `f`: the rule the parser declares beside
/// a record's own (positivity-evidence-design §11), at R's parameters. A
/// projection of a local is not in scope, so without it `0 < r.f` would be
/// found only at `r.P().f`.
fn positive_rule(d: &InductiveDecl, field: &str, fact: &str) -> Decl {
    let span = d.span;
    let var = |n: &str| Expr { kind: ExprKind::Var(n.to_string()), span };
    let mut recv = "r".to_string();
    while d.valparams.iter().any(|p| p.name == recv) || d.params.contains(&recv) {
        recv.push('\'');
    }
    let tyargs: Vec<Ty> =
        d.params.iter().map(|p| Ty { kind: TyKind::Named { name: p.clone(), args: Vec::new() }, span }).collect();
    let recv_ty = class_ty(d.name.clone(), tyargs, d.valparams.iter().map(|v| var(&v.name)).collect(), span);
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
        ty: recv_ty,
        implicit: true,
        is_self: false,
        solver: None,
        default: None,
        origin: ParamOrigin::Written,
        mode: heather_syntax::ParamMode::Read,
        symbol: None,
        span,
    });
    let project = |n: &str| Expr {
        kind: ExprKind::Dot {
            recv: Box::new(var(&recv)),
            name: n.to_string(),
            tyargs: Vec::new(),
            args: None,
            named: Vec::new(),
        },
        span,
    };
    let zero = Expr { kind: ExprKind::Num(Numeral::ZERO), span };
    let head = Expr { kind: ExprKind::OpSymbol { symbol: "<".to_string(), fixity: OpFixity::Infix }, span };
    let stmt = Expr {
        kind: ExprKind::App {
            head: Box::new(head),
            args: vec![zero, project(field)],
            named: Vec::new(),
            explicit: false,
            goal_oriented: false,
        },
        span,
    };
    Decl {
        visibility: heather_syntax::Visibility::Public,
        kind: DeclKind::Theorem,
        is_meta: false,
        is_evidence: true,
        is_csimp: false,
        is_interface: false, is_spec: false,
        partial: None,
        value: false,
        elaborates: None,
        name: format!("{}::{field}_positive", d.name),
        tyvars: d.params.iter().map(|p| TyParam { name: p.clone(), level: 0, span }).collect(),
        params,
        result: Ty { kind: TyKind::OfExpr(Box::new(stmt)), span },
        decreases: None,
        depth: None,
        unfolding: Vec::new(),
        return_view: None,
        body: Block { stmts: Vec::new(), result: Box::new(project(fact)), ons: Vec::new(), span },
        span,
    }
}
