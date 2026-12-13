//! `invert h;` — take a hypothesis apart through the Boolean connectives,
//! the `Option`/`Bool::then` pipelines and the reflections it states, the
//! rest of the block seeing the parts as propositions
//! (issues/invert-monadic-bool-pipelines.md).
//!
//! `h: stage(n).and_then(λ m => …) = Some(r)` or `h: same3(…) && b.same(c) =
//! True` is what a checker's soundness proof starts from, and what it did by
//! hand was a chain of `Option::and_then_some`, `Bool::then_some`,
//! `Bool::and_true_parts` and `T::same_sound`. One step of `invert` is one
//! link of that chain, written as the hand proof writes it:
//!
//! - `absurd(h)` when `h` equates two different constructors, and
//!   `subst(h, rest)` when it equates two applications of one constructor
//!   with a local in a field (`Some(x) = Some(r)`), as `cases h` does;
//! - otherwise the first of the library's *split lemmas* that applies to
//!   `h` (`Bool::and_true_split(h)`, `Option::and_then_split(h)`, …, each
//!   taking `h` with everything else implicit, so applying it is unifying
//!   its premise with `h`'s statement, through the definitions that compute
//!   to the combinator: `same3(…) = True` is an `&&`), its result
//!   destructured (`let ⟨x, hx, hf⟩ = …;`) or, for a disjunction, matched,
//!   and the parts taken apart in turn;
//! - a guard `f(x̄) = True` (or `= False`) with no split lemma is read
//!   through the reflections registered for `f` (`Reflection`,
//!   lib/std/tactic/reflect.hthr, the table `by reflect(h)` reads: a
//!   `ReflectsBy`/`ReflectsEq` lemma by `reflects_true_split_k`, a
//!   `ReflectsLaws` law by `iff_true_split_k`), and failing one through a lemma
//!   named `f_reflects` (`Nat::same_reflects`, where `reflect` is not
//!   imported);
//! - `xs.all_bit(p) = True` (and `any_bit` false) whose element test has a
//!   reflection is read under the binder, as `∀ a, Mem(a, xs) → P(a)`
//!   (`List::all_bit_true_by`);
//! - a part nothing applies to is left in scope: under the next name of
//!   `invert h as x, hx, …;` if one is left, else under a hidden one that
//!   `known`, `omega` and `grind` still read.
//!
//! The names go, in order, to each witness a split introduces (the value
//! an `and_then` passed on) as it is introduced, and to each part left as
//! it is left, depth first and left to right. Each step is an unspellable
//! head (`heather_syntax::INVERT_HYPOTHESIS`) carrying the parts still to
//! take apart and the names still to give, checked at the goal; the proof
//! built is the hand proof, so nothing new is trusted.

use heather_kernel::layer::Layer;
use heather_kernel::term::{Term, Type};
use heather_syntax::{Expr, ExprKind, Item, Span, parse_file};

use crate::{Cx, Elaborator, R, err};

/// How many parts one `invert` takes apart along one path before it
/// decides it is looping.
const MAX_PARTS: usize = 256;

/// What a split lemma's result is, and so how it is taken apart.
#[derive(Clone, Copy)]
enum Shape {
    /// `A ∧ B`: both parts, in turn (`let ⟨a, b⟩ = …;`).
    Pair,
    /// `∃ x, B(x)`: the witness named, bound by `exists_elim`'s
    /// continuation (a binder, so a later `subst` can replace it; a `match`
    /// on the record binds a projection), then `B(x)` in turn.
    Witness,
    /// One statement, taken apart in turn.
    One,
    /// `A ∨ B`: the rest of the block in each case.
    Either,
}

/// The split lemmas, each `(name, shape)`, tried in order. A lemma whose
/// module the block does not see does not resolve and is skipped.
/// `and_parts` and `exists_parts` are the identity at a conjunction and an
/// existential, so a part that is one is taken apart too.
const SPLITS: &[(&str, Shape)] = &[
    ("and_parts", Shape::Pair),
    ("exists_parts", Shape::Witness),
    ("Bool::and_true_split", Shape::Pair),
    ("Bool::or_false_split", Shape::Pair),
    ("Bool::then_split", Shape::Pair),
    ("Option::and_then_split", Shape::Witness),
    ("Option::map_split", Shape::Witness),
    ("Result::and_then_split", Shape::Witness),
    ("Bool::not_true_split", Shape::One),
    ("Bool::not_false_split", Shape::One),
    ("Bool::or_true_split", Shape::Either),
    ("Bool::and_false_split", Shape::Either),
    ("List::all_bit_true_split", Shape::One),
    ("List::any_bit_false_split", Shape::One),
    ("List::any_bit_true_split", Shape::Witness),
    ("List::all_bit_false_split", Shape::Witness),
];

/// The Boolean tests a guard part is split by, as written.
const CONNECTIVES: &[&str] = &["bool::Bool::and", "bool::Bool::or", "bool::Bool::not", "list::List::all_bit", "list::List::any_bit"];

/// The expression one step of `invert` checks at the goal: see the module
/// doc. `head` carries the parts still to take apart and the names still to
/// give; `args` is the rest of the block.
pub(crate) fn step(elab: &Elaborator, cx: &Cx, head: &str, args: &[Expr], span: Span) -> R<Expr> {
    let Some((mut pending, mut names)) = heather_syntax::invert_of_head(head) else {
        return err("internal `invert` form has a malformed head", span);
    };
    let [body] = args else {
        return err("internal `invert` form has the wrong arity", span);
    };
    if pending.is_empty() {
        if let Some(extra) = names.first() {
            return err(format!("`invert` left no part to name `{extra}`: it takes apart fewer parts than the names given"), span);
        }
        return Ok(body.clone());
    }
    if pending.len() > MAX_PARTS {
        return err(format!("`invert` took apart {MAX_PARTS} parts and stopped"), span);
    }
    let h = pending.remove(0);
    // The hypothesis the user named, rather than a part taken out of it.
    let root = !h.starts_with("__inv");
    let var = |name: &str| Expr { kind: ExprKind::Var(name.into()), span };
    let app = |head: &str, args: Vec<Expr>| Expr {
        kind: ExprKind::App { head: Box::new(var(head)), args, named: vec![], explicit: false, goal_oriented: false },
        span,
    };
    let next = |pending: &[String], names: &[String]| app(&heather_syntax::invert_head(pending, names), vec![body.clone()]);
    let (term, written, _) = elab.resolve_reading(cx, &h, span)?;
    let reduced = elab.whnf(cx, &written, span).ok();
    if matches!(reduced, Some(Type::Id { .. })) {
        // A clash: this case cannot happen.
        if crate::inductive::Inductives(elab).refuted_by_computation(cx, &var(&h)) {
            return Ok(app("absurd", vec![var(&h)]));
        }
        // `Some(x) = Some(r)`: `r` is `x` from here on.
        if let Some(ty) = &reduced
            && crate::subst_local::LocalSubsts(elab).injected(cx, term.clone(), ty, span, true, 0).is_some()
        {
            return Ok(app("subst", vec![var(&h), next(&pending, &names)]));
        }
    }
    let applies = |text: &str| -> Option<Expr> {
        let e = parse_expr(text, span).ok()?;
        // Inferred and then checked by the kernel: inference may leave a
        // mismatch of the premise with `h` for later, which would make a
        // lemma that does not apply look as if it did.
        let fits = elab.probe(|| match elab.elab_infer(cx, &e) {
            Ok((t, ty, level)) => elab.kernel_check_term(&elab.goal_psi(), Layer::Prog, &cx.gamma, &t, &ty, &level).is_ok(),
            Err(_) => false,
        });
        fits.then_some(e)
    };
    let mut fresh_count = 0usize;
    let mut fresh = |cx: &Cx| {
        fresh_count += 1;
        crate::goal_combinators::fresh(elab, cx, format!("__inv{}_{}", cx.names.len(), fresh_count))
    };
    // A guard taken out of the hypothesis is split only by the connective
    // it is written with: `facts.reads(…) = True` is kept (or read by its
    // reflection) rather than split by what `reads` unfolds to. The
    // hypothesis itself, and an `Option` a chain passed on (`stage(n) =
    // Some(m)`), are read through their definitions.
    let guard_part = !root
        && matches!(&reduced, Some(Type::Id { rhs, .. }) if elab.spell_term_source(cx, rhs).is_some_and(|v| v == "True" || v == "False"))
        && !matches!(&written, Type::Id { lhs, .. } if CONNECTIVES.iter().any(|c| crate::omega_cert::named_args(elab, &crate::goal_combinators::beta_below(lhs), c).is_some()));
    // `xs.all_bit(p) = True` (or `any_bit` false) whose element test has a
    // reflection: every member's proposition, read under the binder.
    if let Some(Type::Id { lhs, rhs, .. }) = &reduced
        && let Some(verdict) = elab.spell_term_source(cx, rhs)
    {
        let lhs = crate::goal_combinators::beta_below(match &written { Type::Id { lhs, .. } => lhs, _ => lhs });
        let by = match verdict.as_str() {
            "True" => crate::omega_cert::named_args(elab, &lhs, "list::List::all_bit").map(|a| ("List::all_bit_true_by", a)),
            "False" => crate::omega_cert::named_args(elab, &lhs, "list::List::any_bit").map(|a| ("List::any_bit_false_by", a)),
            _ => None,
        };
        if let Some((lemma, args)) = by
            && let Some(p) = args.last()
        {
            let mut entries = None;
            for r in pointwise(elab, cx, p, &mut entries, span) {
                if let Some(read) = applies(&format!("{lemma}({r}, {h})")) {
                    let a = fresh(cx);
                    let rest = next(&[vec![a.clone()], pending].concat(), &names);
                    return Ok(let_named(&a, read, rest, span));
                }
            }
        }
    }
    for (lemma, shape) in SPLITS {
        if guard_part {
            break;
        }
        let Some(split) = applies(&format!("{lemma}({h})")) else { continue };
        return Ok(match shape {
            Shape::Pair => {
                let (a, b) = (fresh(cx), fresh(cx));
                let rest = next(&[vec![a.clone(), b.clone()], pending].concat(), &names);
                let_positional(&[a, b], split, rest, span)
            }
            Shape::Witness => {
                let x = if names.is_empty() { fresh(cx) } else { names.remove(0) };
                let w = fresh(cx);
                let rest = next(&[vec![w.clone()], pending].concat(), &names);
                eliminated(split, &x, &w, rest, span)
            }
            Shape::One => {
                let a = fresh(cx);
                let rest = next(&[vec![a.clone()], pending].concat(), &names);
                let_named(&a, split, rest, span)
            }
            Shape::Either => {
                let (a, b) = (fresh(cx), fresh(cx));
                let left = next(&[vec![a.clone()], pending.clone()].concat(), &names);
                let right = next(&[vec![b.clone()], pending].concat(), &names);
                either(split, &a, left, &b, right, span)?
            }
        });
    }
    // A guard read through its test's registered reflection, or failing
    // one, a lemma named `f_reflects`.
    if let Some(Type::Id { lhs, rhs, .. }) = &reduced
        && let Some(verdict) = elab.spell_term_source(cx, rhs).filter(|v| v == "True" || v == "False")
    {
        let lhs = crate::goal_combinators::beta_below(match &written { Type::Id { lhs, .. } => lhs, _ => lhs });
        let polarity = if verdict == "True" { "true" } else { "false" };
        let mut entries = None;
        for read in readings(elab, cx, &lhs, &mut entries, span) {
            let text = match read {
                Reading::Reflects { lemma, arity } => format!("reflects_{polarity}_split_{arity}({lemma}, {h})"),
                // A law between statements reads the `= True` form only.
                Reading::Law { law, arity } if polarity == "true" => format!("iff_true_split_{arity}({law}, {h})"),
                Reading::Law { .. } => continue,
            };
            if let Some(read) = applies(&text) {
                let a = fresh(cx);
                let rest = next(&[vec![a.clone()], pending].concat(), &names);
                return Ok(let_named(&a, read, rest, span));
            }
        }
    }
    if root {
        return err(
            format!(
                "`invert {h}`: nothing takes `{h}` apart (it reads `{}`): `invert` takes apart `&&`, `||` and `!` \
                 verdicts, `and_then`, `map` and `Bool::then` results, `all_bit`/`any_bit` verdicts, constructor \
                 equations, and a test `f` with a lemma `f_reflects`",
                elab.display_type(cx, &written)
            ),
            span,
        );
    }
    // A part left as it is: under the next name, if one is left.
    match names.first().cloned() {
        Some(name) => {
            names.remove(0);
            Ok(let_named(&name, var(&h), next(&pending, &names), span))
        }
        None => Ok(next(&pending, &names)),
    }
}

/// One registered `Reflection` (lib/std/tactic/reflect.hthr), read where
/// the `invert` is: its test's key and what reads its verdict.
struct Entry {
    head: String,
    read: EntryRead,
}

enum EntryRead {
    /// `ReflectsBy(head, prop, arity, lemma)` and `ReflectsEq(head, lemma)`
    /// (arity 2): `lemma: (x̄) → Reflects(P(x̄), head(x̄))`.
    Reflects { lemma: String, arity: usize },
    /// `ReflectsLaws(head, laws)`: each `(x̄) → (head(x̄) = True ↔ …)` of 1
    /// or 2 arguments is read; a law of another shape is skipped.
    Laws(Vec<String>),
}

/// How one guard may be read: a reflection lemma of `arity` arguments, or
/// a `↔` law of as many.
enum Reading {
    Reflects { lemma: String, arity: usize },
    Law { law: String, arity: usize },
}

/// The values registered at `Reflection` that the block's module sees, each
/// unfolded and read back as the constructor call it is
/// (`ReflectsEq("nat::Nat::same", "nat::Nat::same_reflects")`). None where
/// `Reflection` is not in scope: `invert` then reads by the name rule only.
fn registered(elab: &Elaborator, cx: &Cx, span: Span) -> Vec<Entry> {
    let Some(key) = crate::name_lookup::NameLookup(elab).key_of_kinds("Reflection", &[crate::names::NameKind::Inductive]) else {
        return Vec::new();
    };
    let ty_leaf = key.rsplit("::").next().unwrap_or(&key);
    elab.demand_with(|d, active, tac| d.check_registered(active, Some(ty_leaf), tac));
    let globals: Vec<String> = elab
        .traits
        .registered(&key)
        .iter()
        .filter(|global| crate::names::split_qual(global).is_some_and(|(module, _)| elab.names.reaches(module)))
        .inspect(|global| elab.record_import_registered(global, &key))
        .cloned()
        .collect();
    let mut out = Vec::new();
    for global in globals {
        let read = elab.probe(|| {
            let (t, _, _) = elab.elab_infer(cx, &Expr { kind: ExprKind::Var(global.clone()), span }).ok()?;
            let value = elab.whnf_tm(cx, &t, span).ok()?;
            elab.spell_term_source(cx, &value)
        });
        let Some(text) = read else { continue };
        let Ok(e) = parse_expr(&text, span) else { continue };
        let ExprKind::App { head, args, .. } = &e.kind else { continue };
        let ExprKind::Var(ctor) = &head.kind else { continue };
        let string = |e: &Expr| match &e.kind {
            ExprKind::Str(s) => Some(s.clone()),
            _ => None,
        };
        let ctor = ctor.rsplit("::").next().unwrap_or(ctor);
        let entry = match (ctor, args.as_slice()) {
            ("ReflectsBy", [h, _, arity, lemma]) => {
                let ExprKind::Num(n) = &arity.kind else { continue };
                let Ok(arity) = n.to_string().parse::<usize>() else { continue };
                string(h).zip(string(lemma)).map(|(head, lemma)| Entry { head, read: EntryRead::Reflects { lemma, arity } })
            }
            ("ReflectsEq", [h, lemma]) => {
                string(h).zip(string(lemma)).map(|(head, lemma)| Entry { head, read: EntryRead::Reflects { lemma, arity: 2 } })
            }
            ("ReflectsLaws", [h, laws]) => {
                let laws: Option<Vec<String>> = list_items(laws).and_then(|items| items.into_iter().map(string).collect());
                string(h).zip(laws).map(|(head, laws)| Entry { head, read: EntryRead::Laws(laws) })
            }
            _ => None,
        };
        out.extend(entry);
    }
    out
}

/// A list as spelled back: a literal `[a, …]`, or `Cons(a, …)` down to
/// `Nil` (spelled `Nil<String>`).
fn list_items(e: &Expr) -> Option<Vec<&Expr>> {
    match &e.kind {
        ExprKind::CollectionLit(items) => Some(items.iter().collect()),
        ExprKind::Var(nil) if nil.rsplit("::").next() == Some("Nil") => Some(Vec::new()),
        // `Nil<String>`.
        ExprKind::TyApp { head, .. } if matches!(&head.kind, ExprKind::Var(nil) if nil.rsplit("::").next() == Some("Nil")) => {
            Some(Vec::new())
        }
        ExprKind::App { head, args, .. } => {
            let ExprKind::Var(cons) = &head.kind else { return None };
            let ([first, rest], Some("Cons")) = (args.as_slice(), cons.rsplit("::").next()) else { return None };
            let mut out = vec![first];
            out.extend(list_items(rest)?);
            Some(out)
        }
        _ => None,
    }
}

/// The test at the head of `test` (a guard's left side, β-contracted), its
/// arguments, and its spelling.
fn test_head<'t>(elab: &Elaborator, cx: &Cx, test: &'t Term) -> Option<(&'t Term, Vec<&'t heather_kernel::rc::Rc<Term>>, String)> {
    let mut head: &Term = test;
    let mut args = Vec::new();
    while let Some((fun, arg)) = crate::spelling::app_of(head) {
        args.push(arg);
        head = fun;
    }
    args.reverse();
    if !matches!(head, Term::GlobalTm { .. }) {
        return None;
    }
    let name = elab.spell_term_source(cx, head)?;
    Some((head, args, name))
}

/// How the guard `test = v` may be read, best first: through each
/// `Reflection` registered for its test, then through `f_reflects` by name
/// at the test's argument count and at 1 and 2 (a test with type
/// parameters counts them on its spine). The registry is read once per
/// step, on the first guard that needs it.
fn readings(elab: &Elaborator, cx: &Cx, test: &Term, entries: &mut Option<Vec<Entry>>, span: Span) -> Vec<Reading> {
    let Some((_, args, name)) = test_head(elab, cx, test) else { return Vec::new() };
    let entries = entries.get_or_insert_with(|| registered(elab, cx, span));
    let mut out = Vec::new();
    for entry in entries.iter() {
        if crate::omega_cert::named_args(elab, test, &entry.head).is_none() {
            continue;
        }
        match &entry.read {
            EntryRead::Reflects { lemma, arity } => out.push(Reading::Reflects { lemma: lemma.clone(), arity: *arity }),
            EntryRead::Laws(laws) => {
                for law in laws {
                    for arity in 1..=2 {
                        out.push(Reading::Law { law: law.clone(), arity });
                    }
                }
            }
        }
    }
    let mut arities = vec![args.len()];
    arities.extend([1, 2].into_iter().filter(|k| *k != args.len()));
    for arity in arities.into_iter().filter(|k| (1..=2).contains(k)) {
        out.push(Reading::Reflects { lemma: format!("{name}_reflects"), arity });
    }
    out
}

/// Reflections of an element test `p` (`all_bit`'s argument), each as the
/// text of a function `(a) → Reflects(P(a), p(a))`: `p`'s own reflection
/// lemma where `p` is a test, or `λ x => L(…)` where `p` is a λ whose body
/// is a test call with the reflection lemma `L`, its arguments spelled
/// under the binder.
fn pointwise(elab: &Elaborator, cx: &Cx, p: &Term, entries: &mut Option<Vec<Entry>>, span: Span) -> Vec<String> {
    let mut out = Vec::new();
    let Term::Lam { dom, dom_level, body, .. } = p else {
        // `xs.all_bit(Nat::is_zero)`: the test itself, of one argument.
        if let Some((_, args, name)) = test_head(elab, cx, p)
            && args.is_empty()
        {
            let entries = entries.get_or_insert_with(|| registered(elab, cx, span));
            for entry in entries.iter() {
                if let EntryRead::Reflects { lemma, arity: 1 } = &entry.read
                    && elab.global_abs(&entry.head).is_some()
                    && crate::omega_cert::named_args(elab, p, &entry.head).is_some()
                {
                    out.push(lemma.clone());
                }
            }
            out.push(format!("{name}_reflects"));
        }
        return out;
    };
    let x = crate::goal_combinators::fresh(elab, cx, format!("__inv_x{}", cx.names.len()));
    let mut below = cx.clone();
    below.push(x.clone(), (**dom).clone(), dom_level.clone());
    let body = crate::goal_combinators::beta_below(body);
    let Some((_, args, name)) = test_head(elab, &below, &body) else { return out };
    let spelled: Option<Vec<String>> = args.iter().map(|a| elab.spell_term_source(&below, a)).collect();
    let Some(spelled) = spelled else { return out };
    let mut lemmas: Vec<(String, usize)> = Vec::new();
    let entries = entries.get_or_insert_with(|| registered(elab, cx, span));
    for entry in entries.iter() {
        if let EntryRead::Reflects { lemma, arity } = &entry.read
            && crate::omega_cert::named_args(elab, &body, &entry.head).is_some()
        {
            lemmas.push((lemma.clone(), *arity));
        }
    }
    lemmas.push((format!("{name}_reflects"), spelled.len()));
    for (lemma, arity) in lemmas {
        // The test's last `arity` arguments: what precedes them are its type
        // arguments, which the lemma infers.
        let Some(from) = spelled.len().checked_sub(arity) else { continue };
        out.push(format!("λ {x} => {lemma}({})", spelled[from..].join(", ")));
    }
    out
}

/// `text` parsed as an expression.
fn parse_expr(text: &str, span: Span) -> R<Expr> {
    let source = format!("fn generated() -> Type {{ {text} }}");
    let mut file = parse_file(&source).map_err(|e| crate::ElabError::Elab { msg: e.msg, span })?;
    let Some(Item::Decl(d)) = file.items.pop() else { return err("internal: `invert` built no expression", span) };
    Ok(*d.body.result)
}

/// `{ let ⟨x̄⟩ = e; rest }`.
fn let_positional(xs: &[String], e: Expr, rest: Expr, span: Span) -> Expr {
    let fields = xs
        .iter()
        .enumerate()
        .map(|(i, x)| heather_syntax::RecordPatField {
            name: heather_syntax::positional_field_name(i),
            pat: heather_syntax::Pat::Var { name: x.clone(), span },
            span,
        })
        .collect();
    block(heather_syntax::Stmt::LetRecord { fields, expr: e, span }, rest, span)
}

/// `{ let x = e; rest }`.
fn let_named(x: &str, e: Expr, rest: Expr, span: Span) -> Expr {
    block(heather_syntax::Stmt::Let { name: x.to_string(), ty: None, expr: e, span, opaque: false }, rest, span)
}

fn block(stmt: heather_syntax::Stmt, rest: Expr, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Block(Box::new(heather_syntax::Block { stmts: vec![stmt], result: Box::new(rest), ons: vec![], span })),
        span,
    }
}

/// `match e { Inl(a) => left, Inr(b) => right }`.
fn either(e: Expr, a: &str, left: Expr, b: &str, right: Expr, span: Span) -> R<Expr> {
    let mut m = parse_expr("match __invert_scrut { Inl(__invert_a) => __invert_left, Inr(__invert_b) => __invert_right }", span)?;
    let ExprKind::Match { scrut, arms, .. } = &mut m.kind else { return err("internal: `invert` built no match", span) };
    **scrut = e;
    for (arm, (x, body)) in arms.iter_mut().zip([(a, left), (b, right)]) {
        arm.binders = vec![heather_syntax::Pat::Var { name: x.to_string(), span }];
        arm.body = body;
        arm.span = span;
    }
    m.span = span;
    Ok(m)
}

/// `exists_elim(e, λ x w => body)`: the witness a binder of its own.
fn eliminated(e: Expr, x: &str, w: &str, body: Expr, span: Span) -> Expr {
    let binder = |name: &str| heather_syntax::LamBinder { name: name.to_string(), ty: None, implicit: false, span };
    let lam = Expr { kind: ExprKind::Lam { binders: vec![binder(x), binder(w)], body: Box::new(body) }, span };
    Expr {
        kind: ExprKind::App {
            head: Box::new(Expr { kind: ExprKind::Var("exists_elim".into()), span }),
            args: vec![e, lam],
            named: vec![],
            explicit: false,
            goal_oriented: false,
        },
        span,
    }
}
